/-
The shell and the reductions of the fast `pN` programs of the binary64 `sin`, `cos` and `tan`, on
`lo ≤ |x| < 2^20`:

    kf0 = fma(x, 128/π, SHIFT);  k = kf0 - SHIFT
    rh = fma(k, -P1, x)          exact
    y = kernel(row k + off, k, rh)

and any other input goes to a whole program `slow` of the same function, by a call that is not
cold, so that a vector runs it once on its lanes there. The kernel
finishes the reduction to what its accuracy needs (`shR1`, `shR2`, `shRH`), with `x - kπ/128 = ρ`:

    r1 = fma(k, -P2, rh)         one rounding, and an absolute 2^-88
    r2 = fma(k, -P3, r1)         two roundings, and an absolute 2^-140
    rh itself                    within 2^-34, enough for the higher terms of the lowest tiers

`ShIn` is what a kernel may assume, `ShKerOK` what it promises, and `shFn_cases` puts it together.
-/
module

public import Mathri.Sin.F64.FnIR
public import Mathri.F64.Err
import Mathri.Sin.F64.RelLower
import Mathri.Sin.F64.CW
import Mathri.Sin.F64.Core
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## What a kernel may assume -/

/-- The input of a kernel: the row `K`, `kf = k` and `rh = ρ + k·(π/128 - P1)`. -/
structure ShIn (i : BitVec 32) (kf rh : Binary64) (K k : ℤ) (ρ : ℝ) : Prop where
  idx : (i.toNat : ℤ) % 256 = K % 256
  fk : Fin64 kf
  vk : val kf = k
  bk : |(k : ℝ)| ≤ 42800000
  fr : Fin64 rh
  vr : val rh = ρ + k * (Real.pi / 128 - qP1)
  bρ : |ρ| ≤ 12273 / 1000000
  hρ : |ρ| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)
  /-- `rh` is a multiple of `2^-59`, unless `k = 0`. -/
  gr : (∃ j : ℤ, val rh = j * 2 ^ (-59 : ℤ)) ∨ k = 0
  /-- What errs in proportion to `k` is small against the result. -/
  rel : |(k : ℝ)| ≤ 2 ^ 80 *
    (|Real.sin (K * Real.pi / 128 + ρ)| * |Real.cos (K * Real.pi / 128 + ρ)|)

/-- **A kernel's promise**: within `2^p` ulps of `sin(Kπ/128 + ρ)`. -/
def ShKerOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ}, ShIn i kf rh K k ρ →
    1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + ρ)| →
    Fin64 (ker i kf rh) ∧ |val (ker i kf rh) - Real.sin (K * Real.pi / 128 + ρ)| ≤
      2 ^ p * ulp (Real.sin (K * Real.pi / 128 + ρ))

/-! ## The program -/

/-- The end of the range. -/
def wShHi : BitVec 64 := 0x4130000000000000#64

/-- `(kf0, kf, rh)`. -/
def shRed (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let kf0 := ExecFloat.Binary.fma x (ExecFloat.Binary.ofNatBits wMK) (ExecFloat.Binary.ofNatBits wC)
  let kf := kf0 - (ExecFloat.Binary.ofNatBits wC : Binary64)
  (kf0, kf, ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wNP1) x)

/-- The kernel on the reduction, at the row `k + off`. -/
def shKF (off : BitVec 32) (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) :
    Binary64 :=
  ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (shRed x).1)).setWidth 32 + off) (shRed x).2.1
    (shRed x).2.2

/-- The Lean model. -/
def shF (lo : BitVec 64) (off : BitVec 32) (ker : BitVec 32 → Binary64 → Binary64 → Binary64)
    (slow : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
      (wShHi - lo).toNat then shKF off ker x
  else slow x

/-- The row's index `i + off`. -/
def shIdx {Γ : List Ty} (off : BitVec 32) (i : Exp Γ .u32) : Exp Γ .u32 :=
  if off = 0#32 then i else .iadd i (.word off)

theorem shIdx_eval {Γ : List Ty} (pool : Nat → Binary32) (off : BitVec 32) (i : Exp Γ .u32)
    (ρ : Env Γ) : (shIdx off i).evalP pool ρ = (i.evalP pool ρ : BitVec 32) + off := by
  unfold shIdx
  split_ifs with h
  · rw [h]; exact (BitVec.add_zero _).symm
  · simp only [Exp.evalP]

/-- A kernel as a call of the C function `kname` on `i, kf, rh`. -/
def shCall {Γ : List Ty} (kname : String)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (i : Exp Γ .u32)
    (kf rh : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.u32, .f64, .f64]) kname .hot (kerIR (Γ := []))
    (.tcons i (.tcons kf (.tcons rh .tnil))) (params := ["i", "kf", "rh"])

theorem shCall_eval {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) {Γ : List Ty}
    (kname : String) (i : Exp Γ .u32) (kf rh : Exp Γ .f64) (ρ : Env Γ) :
    (shCall kname kerIR i kf rh).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ker (i.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (kf.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (rh.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) :=
  hk (i.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
    (kf.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
    (rh.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil

/-- The program around a kernel. -/
def shIR (lo : BitVec 64) (off : BitVec 32) (kname : String)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (sname : String)
    (slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "One short path for |x| from the first bound to 2^20, the whole program for any other x.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.ite (.expect (.ult (.isub (v# 0) (.word lo)) (.word (wShHi - lo))) true)
    (.note (.rem "kf = round(x*128/pi), its low bits in kf0; rh = x - kf*P1, exactly, P1 the head of pi/128.") <|
     .let_ "kf0" (.fma64 (v# 1) (.f64 wMK) (.f64 wC))
    (.let_ "kf" (.sub64 (v# 0) (.f64 wC))
    (.let_ "rh" (.fma64 (v# 0) (.f64 wNP1) (v# 3))
      (shCall kname kerIR (shIdx off (.trunc (.bits64 (v# 2)))) (v# 1) (v# 0)))))
    (.call (ps := [.f64]) sname .dontCare slow (.tcons (v# 1) .tnil) (params := ["x"])))

/-- The function. -/
def shFn (name : String) (lo : BitVec 64) (off : BitVec 32) (kname : String)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (sname : String) (slow : Fn1D) :
    Fn1D := ⟨name, shIR lo off kname kerIR sname slow.body⟩

private theorem fn1D_run (f : Fn1D) (x : Binary64) :
    f.run x = f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := (rfl)

theorem shFn_run {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (name : String)
    (lo : BitVec 64) (off : BitVec 32) (kname sname : String) (slow : Fn1D) (x : Binary64) :
    (shFn name lo off kname kerIR sname slow).run x = shF lo off ker slow.run x := by
  rw [shFn, fn1D_run, shIR, shF, shKF, fn1D_run]
  simp only [Exp.evalP, Env.get, shCall_eval hk, shIdx_eval, Env.pushT, decide_eq_true_eq]
  simp only [shRed]
  rfl

/-! ## The reduction -/

/-- `ShIn.rel` for the row `k` itself. -/
theorem k_rel {X ρ : ℝ} {k : ℤ} (hX : OnGrid X) (hhi : |X| < 2 ^ 20) (hρ : |ρ| ≤ 12273 / 1000000)
    (e : ρ = X - k * Real.pi / 128) : |(k : ℝ)| ≤ 2 ^ 80 * (|Real.sin X| * |Real.cos X|) := by
  by_cases hk0 : k = 0
  · rw [hk0]; simp only [Int.cast_zero, abs_zero]; positivity
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
  have hp := Real.pi_gt_d4
  have hkp : 31415 / 10000 * |(k : ℝ)| ≤ |k * Real.pi| := by
    rw [abs_mul, abs_of_pos Real.pi_pos, mul_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [hp]) (abs_nonneg _)
  have h1 : |k * Real.pi| ≤ 128 * (|X| + |ρ|) := by
    rw [show (k : ℝ) * Real.pi = 128 * (X - ρ) by rw [e]; ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 128)]
    exact mul_le_mul_of_nonneg_left (abs_sub _ _) (by norm_num)
  rcases le_or_gt 1 |X| with h | h
  · have := sc_lower_rel20 hX h hhi
    linarith only [this, hkp, h1, hρ, h]
  · have hXl : 1 / 100 ≤ |X| := by linarith only [hkp, h1, hρ, hk1]
    have hc : 1 / 2 ≤ |Real.cos X| := by
      have := Real.one_sub_sq_div_two_le_cos (x := X)
      have h2 : X ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h.le
      exact le_trans (by linarith only [this, h2]) (le_abs_self _)
    have hs : 1 / 200 ≤ |Real.sin X| := by
      have a := Real.mul_abs_le_abs_sin (x := X) (by linarith only [h, hp])
      have b : 1 / 2 ≤ 2 / Real.pi := by
        rw [le_div_iff₀ Real.pi_pos]; linarith only [Real.pi_le_four]
      have c := mul_le_mul_of_nonneg_right b (abs_nonneg X)
      linarith only [a, c, hXl]
    have hsc := mul_le_mul hs hc (by norm_num) (abs_nonneg _)
    linarith only [hsc, hkp, h1, hρ, h]

theorem shRed_spec {x : Binary64} (hx : Fin64 x) (hhi : |val x| < 2 ^ 20) (off : BitVec 32)
    (ho : off = 0#32 ∨ off = 64#32) :
    ∃ k : ℤ, ShIn ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (shRed x).1)).setWidth 32 + off)
      (shRed x).2.1 (shRed x).2.2 (k + off.toNat) k (val x - k * Real.pi / 128) := by
  have hhi' : |val x| < 2 ^ 30 := hhi.trans (by norm_num)
  obtain ⟨k, hidx, -, hkff, hkv, hKp, hKb⟩ := d1CW_index hx hhi'
  obtain ⟨⟨hNP1f, hNP1v⟩, -, -⟩ := d1CW_consts
  obtain ⟨-, hrb, hr0⟩ := d1CW_r_bounds hhi' hKp
  have hKb' : |(k : ℝ)| ≤ 2 ^ 36 := by exact_mod_cast hKb
  obtain ⟨hz1, j, hj, hg⟩ := d1CW_r1_grid (onGrid_val hx) hKb' hKp hr0
  have hd : (shRed x).2 = ((d1CWF x).1 - ExecFloat.Binary.ofNatBits wC,
      ExecFloat.Binary.fma ((d1CWF x).1 - ExecFloat.Binary.ofNatBits wC)
        (ExecFloat.Binary.ofNatBits wNP1) x) := rfl
  have h1 : (shRed x).1 = (d1CWF x).1 := rfl
  rw [hd, h1]
  dsimp only
  have frh : Fin64 (ExecFloat.Binary.fma ((d1CWF x).1 - ExecFloat.Binary.ofNatBits wC)
      (ExecFloat.Binary.ofNatBits wNP1) x) := fma_fin hkff hNP1f hx (by
    rw [hkv, hNP1v]; refine fin_le ?_
    rw [show (k : ℝ) * -(qP1 : ℝ) + val x = val x - k * qP1 by ring]; linarith only [hz1])
  have vrh := fma_exact frh (by rw [hkv, hNP1v]; convert hg using 1; ring)
  rw [hkv, hNP1v] at vrh
  refine ⟨k, ⟨?_, hkff, hkv, ?_, frh, by rw [vrh]; ring, hr0, ?_, ?_, ?_⟩⟩
  · rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := toNatBits_lt64 (d1CWF x).1
    omega
  · have h := abs_le_of_sub hKp
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h
    linarith only [h, hhi]
  · have := Real.pi_pos
    exact hrb.trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  · rcases hj with h | h
    · left; exact ⟨j, by rw [vrh, ← h]; ring⟩
    · right; exact h
  · have g := k_rel (onGrid_val hx) hhi hr0 rfl
    rcases ho with rfl | rfl
    · have e : ((k + ((0#32).toNat : ℤ) : ℤ) : ℝ) * Real.pi / 128 + (val x - k * Real.pi / 128) = val x := by
        simp
      rw [e]; exact g
    · have e : ((k + ((64#32).toNat : ℤ) : ℤ) : ℝ) * Real.pi / 128 + (val x - k * Real.pi / 128) =
          val x + Real.pi / 2 := by
        rw [show ((64#32).toNat : ℤ) = 64 from rfl]; push_cast; ring
      rw [e, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, abs_neg, mul_comm |Real.cos _|]; exact g

/-- **The shell**: at every input it is the slow path's value, or the kernel's on a reduction. -/
theorem shF_or {lo : BitVec 64} {T0 : ℕ} (hT : lo.toNat = T0 * 2 ^ 52) (hT1 : 996 ≤ T0)
    (hT2 : T0 ≤ 1000) (off : BitVec 32) (ho : off = 0#32 ∨ off = 64#32) (ker : BitVec 32 → Binary64 → Binary64 → Binary64)
    (slow : Binary64 → Binary64) (x : Binary64) :
    shF lo off ker slow x = slow x ∨
      (Fin64 x ∧ 2 ^ ((T0 : ℤ) - 1023) ≤ |val x| ∧
        ∃ (i : BitVec 32) (kf rh : Binary64) (k : ℤ),
          ShIn i kf rh (k + off.toNat) k (val x - k * Real.pi / 128) ∧
          shF lo off ker slow x = ker i kf rh) := by
  unfold shF
  split_ifs with h1
  · right
    have hw := toNatBits_lt64 x
    have c20 : wShHi.toNat = 1043 * 2 ^ 52 := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_sub, F64.word64_abs_toNat, hT, c20] at h1
    have hb : T0 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1043 * 2 ^ 52 := by omega
    have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have hlo := (le_abs_of_word hx (T := T0) (by omega) (by omega)).1
    have hhi := abs_lt_of_word hx (T := 1043) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1043 : ℕ) - 1023 : ℤ) = 2 ^ 20 by norm_num] at hhi
    obtain ⟨k, hin⟩ := shRed_spec hx hhi off ho
    exact ⟨hx, hlo, _, _, _, k, hin, rfl⟩
  · left; rfl

/-- The shell over a kernel within `2^p` ulps: `sin(x + off·π/128)` within `2^p` ulps, for an `x` with
`2^-27 ≤ |x|`, or the slow path's value. -/
theorem shF_cases {lo : BitVec 64} {T0 : ℕ} (hT : lo.toNat = T0 * 2 ^ 52) (hT1 : 996 ≤ T0)
    (hT2 : T0 ≤ 1000) {off : BitVec 32} (ho : off = 0#32 ∨ off = 64#32) {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ}
    (hk : ShKerOK ker p) (slow : Binary64 → Binary64) (x : Binary64) :
    shF lo off ker slow x = slow x ∨
      (Fin64 x ∧ 2 ^ ((T0 : ℤ) - 1023) ≤ |val x| ∧
        (1 / 2 ^ 61 ≤ |Real.sin (val x + off.toNat * Real.pi / 128)| →
          Fin64 (shF lo off ker slow x) ∧
          |val (shF lo off ker slow x) - Real.sin (val x + off.toNat * Real.pi / 128)| ≤
            2 ^ p * ulp (Real.sin (val x + off.toNat * Real.pi / 128)))) := by
  rcases shF_or hT hT1 hT2 off ho ker slow x with h | ⟨hx, hlo, i, kf, rh, k, hin, h⟩
  · exact .inl h
  refine .inr ⟨hx, hlo, fun hlow => ?_⟩
  have e : val x + off.toNat * Real.pi / 128 =
      ((k + off.toNat : ℤ) : ℝ) * Real.pi / 128 + (val x - k * Real.pi / 128) := by
    push_cast; ring
  rw [h]
  rw [e] at hlow ⊢
  exact hk hin hlow

/-- **`sin`**: over a slow path within `2^p` ulps, within `2^p` ulps. -/
theorem shSin_spec {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hk : ShKerOK ker p)
    {slow : Binary64 → Binary64} (hs : SinSpec64 slow p) :
    SinSpec64 (shF 0x3e50000000000000#64 0#32 ker slow) p := by
  have key := shF_cases (lo := 0x3e50000000000000#64) (T0 := 997) rfl (by norm_num) (by norm_num)
    (off := 0#32) (.inl rfl) hk slow
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rcases key x with h | ⟨-, hlo, h⟩
    · rw [h]; exact hs.1 x hx
    · rw [show (2 : ℝ) ^ (((997 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 26 by norm_num] at hlo
      have e : val x + ((0#32).toNat : ℝ) * Real.pi / 128 = val x := by simp
      rw [e] at h
      exact h (d1_sin_lower (onGrid_val hx) hlo (abs_val_lt_1024 hx))
  · rcases key x with h | ⟨h, -⟩
    · rw [h]; exact hs.2.1 x hx
    · exact absurd h hx
  · rcases key x with h | ⟨-, h, -⟩
    · rw [h]; exact hs.2.2 x hx h0
    · rw [h0, abs_zero] at h; exact absurd h (not_le.2 (two_zpow_pos _))

/-- A slow path within `2^q` ulps, `q ≤ p`, is one within `2^p`. -/
theorem SinSpec64.mono {f : Binary64 → Binary64} {q p : ℤ} (h : SinSpec64 f q) (hq : q ≤ p) :
    SinSpec64 f p :=
  ⟨fun x hx => ⟨(h.1 x hx).1, (h.1 x hx).2.trans (mul_le_mul_of_nonneg_right
    (zpow_le_zpow_right₀ (by norm_num) hq)
    ((mul_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (-53 : ℤ)) (abs_nonneg _)).trans (ulp_ge _)))⟩, h.2⟩

/-! ## The rest of the reduction -/

def wNP2 : Nat := 0xbc31a62633145c07
def wNP3 : Nat := 0x38bf1976b7ed8fbc

private theorem np_vals : (Fin64 (ExecFloat.Binary.ofNatBits wNP2 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wNP2 : Binary64) = -qP2) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wNP3 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wNP3 : Binary64) = -qP3) := by
  have h2 := of_decodes (w := wNP2) (q := -qP2) (by decide +kernel)
  have h3 := of_decodes (w := wNP3) (q := -qP3) (by decide +kernel)
  push_cast at h2 h3; exact ⟨h2, h3⟩

theorem wNP3_val : Fin64 (ExecFloat.Binary.ofNatBits wNP3 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wNP3 : Binary64) = -qP3 := np_vals.2

/-- `fma(k, -P2, rh)`. -/
def shR1 (kf rh : Binary64) : Binary64 := ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wNP2) rh
/-- `fma(k, -P3, r1)`. -/
def shR2 (kf r1 : Binary64) : Binary64 := ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wNP3) r1

/-- `|π/128 - P1| ≤ 9.57e-19`, so `rh` is within `4.1e-11` of `ρ`. -/
theorem ShIn.rh_near {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShIn i kf rh K k ρ) :
    |val rh - ρ| ≤ 41 / 10 ^ 12 := by
  have h1 : |Real.pi / 128 - qP1| ≤ 957 / 10 ^ 21 := by
    have h3 := d1_P123
    have h2 : |(qP2 : ℝ) + qP3| ≤ 9569 / 10 ^ 22 := by
      unfold qP2 qP3; push_cast; norm_num [abs_le]
    have e : Real.pi / 128 - qP1 = (Real.pi / 128 - (qP1 + qP2 + qP3)) + (qP2 + qP3) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [h3, h2]
  rw [h.vr, add_sub_cancel_left]
  exact (pm h.bk h1).trans (by norm_num)

/-- **One more step**: `r1`, one rounding of a value within `1.01e-27` of `ρ`. -/
theorem ShIn.r1 {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShIn i kf rh K k ρ) :
    Fin64 (shR1 kf rh) ∧ ∃ a : ℝ, |a - ρ| ≤ 101 / 10 ^ 29 ∧ a = ρ + k * (qP3 + (Real.pi / 128 - (qP1 + qP2 + qP3))) ∧
      val (shR1 kf rh) = Model.roundAt fmt a := by
  obtain ⟨⟨f2, v2⟩, -⟩ := np_vals
  have hn := h.rh_near
  have h3 := d1_P123
  have hq2 : |(-qP2 : ℝ)| ≤ 957 / 10 ^ 21 := by unfold qP2; push_cast; norm_num [abs_le]
  have hq3 : |(qP3 : ℝ)| ≤ 23398 / 10 ^ 39 := by unfold qP3; push_cast; norm_num [abs_le]
  have b1 := pm h.bk hq2
  have hρ := h.bρ
  have brh := abs_le_of_sub hn
  have f : Fin64 (shR1 kf rh) := fma_fin h.fk f2 h.fr (fin_le (by
    rw [h.vk, v2]; refine (abs_add_le _ _).trans ?_; linarith only [b1, brh, hρ]))
  refine ⟨f, _, ?_, rfl, ?_⟩
  · rw [add_sub_cancel_left]
    refine (pm h.bk ((abs_add_le _ _).trans (add_le_add hq3 h3))).trans (by norm_num)
  · unfold shR1 at f ⊢
    rw [fma_val f, h.vk, v2, h.vr]; congr 1; ring

/-- `r1` against `ρ`: one rounding, relatively, and an absolute part. -/
theorem ShIn.r1_err {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShIn i kf rh K k ρ) :
    |val (shR1 kf rh) - ρ| ≤ 1 / 9007199254740992 * |ρ| + 1001 / 1000 * (101 / 10 ^ 29) := by
  obtain ⟨-, a, ha, -, hv⟩ := h.r1
  have h1 := weaken_η (roundAt_err a)
  have h2 := abs_le_of_sub ha
  rw [hv, show Model.roundAt fmt a - ρ = (Model.roundAt fmt a - a) + (a - ρ) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, ha]

/-- **The whole reduction**: `r2` is within `2^-142` of `ρ + e1 + e2`, with `e1` the rounding of `r1` and
`e2` its own, which is also below `1.01e-27`. -/
theorem ShIn.r2 {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShIn i kf rh K k ρ) :
    Fin64 (shR2 kf (shR1 kf rh)) ∧ ∃ a b : ℝ, |a - ρ| ≤ 101 / 10 ^ 29 ∧
      val (shR1 kf rh) = Model.roundAt fmt a ∧
      val (shR2 kf (shR1 kf rh)) = Model.roundAt fmt b ∧
      |b - (ρ + (Model.roundAt fmt a - a))| ≤ 1 / 2 ^ 142 ∧
      |Model.roundAt fmt b - b| ≤ 101 / 10 ^ 29 := by
  obtain ⟨-, f3, v3⟩ := np_vals
  obtain ⟨f1, a, ha, hae, hv⟩ := h.r1
  have h3 := d1_P123
  have hq3 : |(-qP3 : ℝ)| ≤ 23398 / 10 ^ 39 := by unfold qP3; push_cast; norm_num [abs_le]
  have b1 : |(k : ℝ) * -qP3| ≤ 101 / 10 ^ 29 := (pm h.bk hq3).trans (by norm_num)
  have hr := h.r1_err
  have hρ := h.bρ
  have br := abs_le_of_sub hr
  have f : Fin64 (shR2 kf (shR1 kf rh)) := fma_fin h.fk f3 f1 (fin_le (by
    rw [h.vk, v3]; refine (abs_add_le _ _).trans ?_; linarith only [b1, br, hρ]))
  refine ⟨f, a, k * -qP3 + val (shR1 kf rh), ha, hv, ?_, ?_, ?_⟩
  · unfold shR2 at f ⊢
    rw [fma_val f, h.vk, v3]
  · rw [hv]
    have e : (k : ℝ) * -qP3 + Model.roundAt fmt a - (ρ + (Model.roundAt fmt a - a)) =
        k * (Real.pi / 128 - (qP1 + qP2 + qP3)) := by rw [hae]; ring
    rw [e]; exact (pm h.bk h3).trans (by norm_num)
  · refine (round_nearest (onGrid_val f1) _).trans ?_
    rw [show val (shR1 kf rh) - (k * -qP3 + val (shR1 kf rh)) = -((k : ℝ) * -qP3) by ring, abs_neg]
    exact b1

/-- `r2` against `ρ`: two roundings, relatively. -/
theorem ShIn.r2_err {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShIn i kf rh K k ρ) :
    |val (shR2 kf (shR1 kf rh)) - ρ| ≤ 201 / 100 * (1 / 9007199254740992) * |ρ| + 1 / 2 ^ 138 := by
  obtain ⟨-, a, b, ha, -, hv2, hb, -⟩ := h.r2
  have h1 := weaken_η (roundAt_err a)
  have h2 := weaken_η (roundAt_err b)
  have h3 := abs_le_of_sub ha
  have h4 := abs_le_of_sub hb
  have h5 := abs_add_le ρ (Model.roundAt fmt a - a)
  have h0 := abs_nonneg ρ
  rw [hv2, show Model.roundAt fmt b - ρ = (Model.roundAt fmt b - b) + (b - (ρ + (Model.roundAt fmt a - a))) +
    (Model.roundAt fmt a - a) by ring]
  refine (abs_add_three _ _ _).trans ?_
  linarith only [h1, h2, h3, h4, h5, hb, h0]

end Mathri.Sin
