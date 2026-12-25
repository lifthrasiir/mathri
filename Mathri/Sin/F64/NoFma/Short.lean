/-
The shell and the reduction of the `pN` programs of the binary64 `sin`, `cos` and `tan` without FMA, on
`lo ≤ |x| < 2^11`, after `Mathri.Sin.F64.Short`:

    kf0 = x·(128/π) + SHIFT;  k = kf0 - SHIFT
    r1 = x - k·M1                exact
    y = kernel(row k + off, k, r1)

and any other input goes to a whole program `slow` of the same function, by a call that is not cold.
`π/128 = M1 + M2 + M3` with 36 bits in `M1` and `M2`, so that their products with `k`, of 17 bits, are
exact. The kernel finishes the reduction, with `x - kπ/128 = ρ`:

    r = r1 - k·M2                one rounding, and an absolute 1.4e-20
    r' = r - k·M3                one more, and an absolute 5e-41·|k|

`ShInN` is what a kernel may assume, `ShnKerOK` what it promises, and `shnF_cases` puts it together.
-/
module

public import Mathri.Sin.F64.Short
public import Mathri.Sin.F64.ShortHigh
import Mathri.Sin.F64.CW
import Mathri.Sin.F64.Core
import Mathri.F64.Word
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.F64.PiDistHCert
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The constants -/

def wM1 : Nat := 0x3f9921fb54440000
def wM2 : Nat := 0x3d268c234c4c0000
def wM3 : Nat := 0x3ac98a2e03707345

def qM1 : ℚ := 26986075409 / 2 ^ 40
def qM2 : ℚ := 24210101011 / 2 ^ 79
def qM3 : ℚ := 7188804648596293 / 2 ^ 135

private theorem m_vals :
    (Fin64 (ExecFloat.Binary.ofNatBits wM1 : Binary64) ∧ val (ExecFloat.Binary.ofNatBits wM1 : Binary64) = qM1) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wM2 : Binary64) ∧ val (ExecFloat.Binary.ofNatBits wM2 : Binary64) = qM2) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wM3 : Binary64) ∧ val (ExecFloat.Binary.ofNatBits wM3 : Binary64) = qM3) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

private theorem m_pi : |Real.pi / 128 - (qM1 + qM2 + qM3)| ≤ 83 / 10 ^ 43 ∧
    |Real.pi / 128 - (qM1 + qM2)| ≤ 16505 / 10 ^ 29 ∧ |Real.pi / 128 - (qM1 : ℝ)| ≤ 1 / 2 ^ 44 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  unfold Mathri.Real.piLo at h1; unfold Mathri.Real.piHi at h2
  unfold qM1 qM2 qM3
  push_cast at h1 h2 ⊢
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith only [h1, h2]

/-! ## What a kernel may assume -/

/-- The input of a kernel: the row `K`, `kf = k` and `r1 = ρ + k·(π/128 - M1)`. -/
structure ShInN (i : BitVec 32) (kf r1 : Binary64) (K k : ℤ) (ρ : ℝ) : Prop where
  idx : (i.toNat : ℤ) % 256 = K % 256
  fk : Fin64 kf
  vk : val kf = k
  bk : |(k : ℝ)| ≤ 83445
  fr : Fin64 r1
  vr : val r1 = ρ + k * (Real.pi / 128 - qM1)
  /-- `r1` is on a grid coarse enough for `r1 - r` to be exact. -/
  gr : (∃ j : ℤ, val r1 = j * 2 ^ (-59 : ℤ)) ∨ k = 0
  bρ : |ρ| ≤ 12273 / 1000000
  hρ : |ρ| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10)
  /-- What errs in proportion to `k` is small against the result. -/
  rel : |(k : ℝ)| ≤ 2 ^ 78 *
    (|Real.sin (K * Real.pi / 128 + ρ)| * |Real.cos (K * Real.pi / 128 + ρ)|)

/-- **A kernel's promise**: within `2^p` ulps of `sin(Kπ/128 + ρ)`. -/
def ShnKerOK (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (p : ℤ) : Prop :=
  ∀ {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ}, ShInN i kf rh K k ρ →
    1 / 2 ^ 61 ≤ |Real.sin (K * Real.pi / 128 + ρ)| →
    Fin64 (ker i kf rh) ∧ |val (ker i kf rh) - Real.sin (K * Real.pi / 128 + ρ)| ≤
      2 ^ p * ulp (Real.sin (K * Real.pi / 128 + ρ))

/-! ## The program -/

/-- The end of the range. -/
def wShnHi : BitVec 64 := 0x40a0000000000000#64

/-- `(kf0, kf, r1)`. -/
def shnRed (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let kf0 := x * ExecFloat.Binary.ofNatBits wMK + ExecFloat.Binary.ofNatBits wC
  let kf := kf0 - (ExecFloat.Binary.ofNatBits wC : Binary64)
  (kf0, kf, x - kf * ExecFloat.Binary.ofNatBits wM1)

/-- The kernel on the reduction, at the row `k + off`. -/
def shnKF (off : BitVec 32) (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (x : Binary64) :
    Binary64 :=
  ker ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (shnRed x).1)).setWidth 32 + off) (shnRed x).2.1
    (shnRed x).2.2

/-- The Lean model. -/
def shnF (lo : BitVec 64) (off : BitVec 32) (ker : BitVec 32 → Binary64 → Binary64 → Binary64)
    (slow : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) - lo).toNat <
      (wShnHi - lo).toNat then shnKF off ker x
  else slow x

/-- The program around a kernel. -/
def shnIR (lo : BitVec 64) (off : BitVec 32) (kname : String)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (sname : String)
    (slow : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .note (.rem "Without FMA: a short path for |x| up to 2^11, the whole program for any other x.") <|
  .let_ "ax" (.and (.bits64 (v# 0)) (.word (0x7fffffffffffffff#64)))
  (.ite (.expect (.ult (.isub (v# 0) (.word lo)) (.word (wShnHi - lo))) true)
    (.note (.rem "kf = round(x*128/pi), its low bits in kf0; rh = x - kf*M1, exactly: pi/128 = M1 + M2 + M3.") <|
     .let_ "kf0" (.add64 (.mul64 (v# 1) (.f64 wMK)) (.f64 wC))
    (.let_ "kf" (.sub64 (v# 0) (.f64 wC))
    (.let_ "rh" (.sub64 (v# 3) (.mul64 (v# 0) (.f64 wM1)))
      (shCall kname kerIR (shIdx off (.trunc (.bits64 (v# 2)))) (v# 1) (v# 0)))))
    (.call (ps := [.f64]) sname .dontCare slow (.tcons (v# 1) .tnil) (params := ["x"])))

/-- The function. -/
def shnFn (name : String) (lo : BitVec 64) (off : BitVec 32) (kname : String)
    (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (sname : String) (slow : Fn1D) :
    Fn1D := ⟨name, shnIR lo off kname kerIR sname slow.body⟩

private theorem fn1D_runN (f : Fn1D) (x : Binary64) :
    f.run x = f.body.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := (rfl)

theorem shnFn_run {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (name : String)
    (lo : BitVec 64) (off : BitVec 32) (kname sname : String) (slow : Fn1D) (x : Binary64) :
    (shnFn name lo off kname kerIR sname slow).run x = shnF lo off ker slow.run x := by
  rw [shnFn, fn1D_runN, shnIR, shnF, shnKF, fn1D_runN]
  simp only [Exp.evalP, Env.get, shCall_eval hk, shIdx_eval, Env.pushT, decide_eq_true_eq]
  simp only [shnRed]
  rfl

/-! ## The reduction -/

/-- The integer `k`: `|k - x·128/π| ≤ 1/2 + 2^-36`, and its word. -/
private theorem shn_index {x : Binary64} (hx : Fin64 x) (hhi : |val x| < 2048) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (shnRed x).1 : ℤ) % 256 = K % 256 ∧
      Fin64 ((shnRed x).1 - ExecFloat.Binary.ofNatBits wC) ∧
      val ((shnRed x).1 - ExecFloat.Binary.ofNatBits wC) = K ∧
      |(K : ℝ) - val x * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 36 ∧
      |(K : ℝ)| ≤ 83445 := by
  obtain ⟨-, -, ⟨hMKf, hMKv⟩, ⟨hCf, hCv⟩⟩ := crRed_consts
  push_cast at hMKv hCv
  set MK : Binary64 := ExecFloat.Binary.ofNatBits wMK
  set C : Binary64 := ExecFloat.Binary.ofNatBits wC
  have hXMK : |val x * (5734161139222659 / 140737488355328)| ≤ 83445 - 3 / 4 := by
    refine (abs_mul_le_const (by norm_num) hhi.le).trans ?_; norm_num
  have htf : Fin64 (x * MK) := mul_fin hx hMKf (by rw [hMKv]; exact fin_le (by linarith only [hXMK]))
  have hte : |val (x * MK) - val x * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ^ 36 := by
    rw [mul_val htf, hMKv]
    have := weaken_η (roundAt_err (val x * (5734161139222659 / 140737488355328)))
    linarith only [this, hXMK]
  have hkf0 : (shnRed x).1 = x * MK + C := rfl
  rw [hkf0]
  set t := x * MK with htdef
  have htb : |val t| ≤ 83445 := by
    have := abs_le_of_sub hte; linarith only [this, hXMK]
  have hkff : Fin64 (t + C) := add_fin htf hCf (by
    rw [hCv]; refine fin_le ?_
    have := abs_add_le (val t) 6755399441055744
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744)] at this
    linarith only [this, htb])
  set kf := t + C with hkf
  have hkfn : |val kf - (val t + 6755399441055744)| ≤ 1 / 2 := by
    rw [hkf, add_val hkff, hCv]
    set z := val t + 6755399441055744
    have hzb : |z| ≤ 2 ^ 53 - 2 ^ 40 := by
      rw [abs_le] at htb ⊢; constructor <;> linarith only [htb]
    obtain ⟨n0, hn0⟩ : ∃ n0 : ℤ, |(n0 : ℝ) - z| ≤ 1 / 2 ∧ |n0| < 2 ^ 53 := by
      refine ⟨round z, by rw [abs_sub_comm]; exact abs_sub_round z, ?_⟩
      have h1 := abs_sub_round z
      have : |(round z : ℝ)| < 2 ^ 53 := by
        rw [abs_le] at h1 hzb; rw [abs_lt]; constructor <;> linarith only [h1, hzb]
      exact_mod_cast this
    exact (round_nearest (onGrid_int n0 hn0.2) z).trans hn0.1
  have hkfr : 4503599627370496 ≤ val kf ∧ val kf < 9007199254740992 := by
    rw [abs_le] at htb hkfn; constructor <;> linarith only [htb, hkfn]
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val kf = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hkff) 52 (by
      rw [abs_of_pos (by linarith only [hkfr])]; norm_num; linarith only [hkfr])
    exact ⟨n, by rw [hn]; norm_num⟩
  have hNr : 4503599627370496 ≤ N := by rw [hN] at hkfr; exact_mod_cast hkfr.1
  have hNr' : N < 9007199254740992 := by rw [hN] at hkfr; exact_mod_cast hkfr.2
  set K : ℤ := N - 6755399441055744 with hK
  have hKN : (N : ℝ) - 6755399441055744 = K := by rw [hK]; push_cast; ring
  have hKp : |(K : ℝ) - val x * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 36 := by
    rw [← hKN, ← hN]
    have e : val kf - 6755399441055744 - val x * (5734161139222659 / 140737488355328) =
        (val kf - (val t + 6755399441055744)) +
          (val t - val x * (5734161139222659 / 140737488355328)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [hkfn, hte])
  have hKb : |(K : ℝ)| ≤ 83445 := by
    rw [abs_le] at hKp hXMK ⊢; constructor <;> linarith only [hKp, hXMK]
  have hKz : |K| < 2 ^ 53 := by
    have : |(K : ℝ)| < 2 ^ 53 := by linarith only [hKb]
    exact_mod_cast this
  have hkf' : Fin64 (kf - C) := sub_fin hkff hCf (by
    rw [hCv, hN, hKN]; exact fin_le (by linarith only [hKb]))
  refine ⟨K, ?_, hkf', ?_, hKp, hKb⟩
  · have hw := toNatBits_int kf hkff N hN hNr hNr'
    omega
  · rw [sub_val hkf', hCv, hN, hKN]; exact roundAt_of_onGrid (onGrid_int K hKz)

/-- The reduced argument `r = x - kπ/128`: `|r| ≤ π/256·(1 + 2^-17)`, and `|r| ≤ 0.012273`. -/
private theorem shn_r_bounds {X : ℝ} {K : ℤ} (hhi : |X| < 2048)
    (hKp : |(K : ℝ) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 36) :
    |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 17) ∧
      |X - K * Real.pi / 128| ≤ 12273 / 1000000 := by
  have hpi3 := Real.pi_gt_three
  have hpi4 := Real.pi_lt_d4
  have hT : |X * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 18 := by
    obtain ⟨hip1, hip2⟩ := ip_bounds
    have hd : |128 / Real.pi - 5734161139222659 / 140737488355328| ≤ 1 / 2 ^ 48 := by
      rw [abs_le]; unfold ipLo ipHi at *; push_cast at *; constructor <;> linarith
    have : |X * (128 / Real.pi) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ^ 37 := by
      rw [← mul_sub, abs_mul]
      calc |X| * |128 / Real.pi - 5734161139222659 / 140737488355328| ≤ 2048 * (1 / 2 ^ 48) :=
            mul_le_mul hhi.le hd (abs_nonneg _) (by norm_num)
        _ = 1 / 2 ^ 37 := by norm_num
    have e : X * (128 / Real.pi) - K = (X * (128 / Real.pi) - X * (5734161139222659 / 140737488355328)) -
        ((K : ℝ) - X * (5734161139222659 / 140737488355328)) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_; linarith only [this, hKp]
  have hre : X - K * Real.pi / 128 = (X * (128 / Real.pi) - K) * (Real.pi / 128) := by
    field_simp
  have hrb : |X - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 17) := by
    rw [hre, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)]
    calc |X * (128 / Real.pi) - K| * (Real.pi / 128) ≤ (1 / 2 + 1 / 2 ^ 18) * (Real.pi / 128) :=
          mul_le_mul_of_nonneg_right hT (by positivity)
      _ = _ := by ring
  exact ⟨hrb, by linarith only [hrb, hpi4]⟩

/-- `r1 = x - k·M1` is a grid point of size `≤ 0.012274`, and a multiple of `2^-59` unless `k = 0`
(for `k ≠ 0`, `|x| ≥ 2^-7`). -/
private theorem shn_r1_grid {X : ℝ} {K : ℤ} (hX : OnGrid X) (hKb : |(K : ℝ)| ≤ 83445)
    (hKp : |(K : ℝ) - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 + 1 / 2 ^ 36)
    (hr0 : |X - K * Real.pi / 128| ≤ 12273 / 1000000) :
    |X - K * qM1| ≤ 12274 / 1000000 ∧
      ∃ j : ℤ, (X - K * qM1 = j * 2 ^ (-59 : ℤ) ∨ K = 0) ∧ OnGrid (X - K * qM1) := by
  have hq1 : (qM1 : ℝ) = 26986075409 / 2 ^ 40 := by unfold qM1; push_cast; ring
  have hKP1 : |(K : ℝ) * (Real.pi / 128 - qM1)| ≤ 1 / 2 ^ 27 := by
    rw [abs_mul]
    calc |(K : ℝ)| * |Real.pi / 128 - qM1| ≤ 2 ^ 17 * (1 / 2 ^ 44) :=
          mul_le_mul (hKb.trans (by norm_num)) m_pi.2.2 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 27 := by norm_num
  have e1 : X - K * qM1 = (X - K * Real.pi / 128) + K * (Real.pi / 128 - qM1) := by ring
  have hz1 : |X - K * qM1| ≤ 12274 / 1000000 := by
    rw [e1]; refine (abs_add_le _ _).trans ?_; linarith only [hr0, hKP1]
  have hX7 : K ≠ 0 → (2 : ℝ) ^ (-7 : ℤ) ≤ |X| := by
    intro hK0
    have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by
      have : (1 : ℤ) ≤ |K| := Int.one_le_abs hK0
      exact_mod_cast this
    have h1 : (1 : ℝ) / 2 - 1 / 2 ^ 36 ≤ |X * (5734161139222659 / 140737488355328)| := by
      have := abs_sub_abs_le_abs_sub (K : ℝ) (X * (5734161139222659 / 140737488355328))
      linarith only [this, hKp, hK1]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h1
    rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]
    linarith only [h1]
  obtain ⟨j1, hj1⟩ : ∃ j : ℤ, X - K * qM1 = j * 2 ^ (-59 : ℤ) ∨ K = 0 := by
    by_cases hK0 : K = 0
    · exact ⟨0, Or.inr hK0⟩
    obtain ⟨n, hn⟩ := exists_int_of_le hX (-7) (hX7 hK0)
    refine ⟨n - K * 26986075409 * 2 ^ 19, Or.inl ?_⟩
    rw [hn, hq1]; push_cast
    rw [show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]
    ring
  refine ⟨hz1, j1, hj1, ?_⟩
  rcases hj1 with h | h
  · rw [h]
    refine onGrid_of_int j1 (-59) ?_ (by norm_num)
    have : |(j1 : ℝ)| < 2 ^ 53 := by
      have e : (j1 : ℝ) = (X - K * qM1) * 2 ^ 59 := by
        rw [h, show (2 : ℝ) ^ (-59 : ℤ) = 1 / 2 ^ 59 by norm_num]; field_simp
      rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 59)]
      linarith only [hz1]
    exact_mod_cast this
  · rw [h]; simp only [Int.cast_zero, zero_mul, sub_zero]; exact hX

/-- `ShInN.rel` for the row `k` itself: `2x` is `17·2^-64` away from the multiples of `π`. -/
private theorem shn_k_rel {X ρ : ℝ} {k : ℤ} (hX : OnGrid X) (hhi : |X| < 2 ^ 11) (hk : |(k : ℝ)| ≤ 83445)
    (hρ : |ρ| ≤ 12273 / 1000000) (e : ρ = X - k * Real.pi / 128) :
    |(k : ℝ)| ≤ 2 ^ 78 * (|Real.sin X| * |Real.cos X|) := by
  by_cases hk0 : k = 0
  · rw [hk0]; simp only [Int.cast_zero, abs_zero]; positivity
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
  have hp := Real.pi_gt_d4
  have hp4 := Real.pi_lt_d4
  have hs : |Real.sin X| * |Real.cos X| = |Real.sin (2 * X)| / 2 := by
    rw [Real.sin_two_mul, abs_mul, abs_mul, abs_two]; ring
  obtain ⟨m, hm, -⟩ := sin_ge_dist (2 * X)
  have hd : 17 / 2 ^ 64 ≤ |2 * X - m * Real.pi| := by
    by_cases hm0 : m = 0
    · have h1 : |(k : ℝ) * (Real.pi / 128)| ≤ |X| + |ρ| := by
        rw [show (k : ℝ) * (Real.pi / 128) = X - ρ by rw [e]; ring]; exact abs_sub _ _
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 128)] at h1
      have h2 := mul_le_mul_of_nonneg_right hk1 (by positivity : (0 : ℝ) ≤ Real.pi / 128)
      rw [hm0, Int.cast_zero, zero_mul, sub_zero, abs_mul, abs_two]
      linarith only [h1, h2, hρ, hp]
    · refine Mathri.F64.PiDistHCert.pi_dist (onGrid_two_mul hX) ?_ m hm0
      rw [abs_mul, abs_two]
      exact (show 2 * |X| < 2 ^ 12 by linarith only [hhi]).trans (by norm_num)
  have h2 : 63 / 100 ≤ 2 / Real.pi := by
    rw [le_div_iff₀ Real.pi_pos]; linarith only [hp4]
  have h3 := mul_le_mul h2 hd (by norm_num) (by positivity)
  rw [hs]
  linarith only [h3, hm, hk]

/-- **The reduction.** -/
theorem shnRed_spec {x : Binary64} (hx : Fin64 x) (hhi : |val x| < 2 ^ 11) (off : BitVec 32)
    (ho : off = 0#32 ∨ off = 64#32) :
    ∃ k : ℤ, ShInN ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (shnRed x).1)).setWidth 32 + off)
      (shnRed x).2.1 (shnRed x).2.2 (k + off.toNat) k (val x - k * Real.pi / 128) := by
  have hhi' : |val x| < 2048 := hhi.trans_le (by norm_num)
  obtain ⟨k, hidx, hkff, hkv, hKp, hKb⟩ := shn_index hx hhi'
  obtain ⟨⟨f1, v1⟩, -, -⟩ := m_vals
  obtain ⟨hrb, hr0⟩ := shn_r_bounds hhi' hKp
  obtain ⟨hz1, j, hj, hg⟩ := shn_r1_grid (onGrid_val hx) hKb hKp hr0
  have hd : (shnRed x).2 = ((shnRed x).1 - ExecFloat.Binary.ofNatBits wC,
      x - ((shnRed x).1 - ExecFloat.Binary.ofNatBits wC) * ExecFloat.Binary.ofNatBits wM1) := rfl
  rw [hd]
  dsimp only
  generalize (shnRed x).1 - ExecFloat.Binary.ofNatBits wC = kf at *
  have hkz : |k| ≤ 83445 := by exact_mod_cast hKb
  have gp : OnGrid ((k : ℝ) * qM1) := by
    have := onGrid_of_int_le (k * 26986075409) (-40) (by
      rw [abs_mul, show |(26986075409 : ℤ)| = 26986075409 from rfl]; omega) (by norm_num)
    rwa [show (k : ℝ) * qM1 = ((k * 26986075409 : ℤ) : ℝ) * 2 ^ (-40 : ℤ) by
      unfold qM1; push_cast; norm_num; ring]
  have hq1 : |(qM1 : ℝ)| ≤ 1 := by unfold qM1; push_cast; norm_num [abs_le]
  have fp : Fin64 (kf * ExecFloat.Binary.ofNatBits wM1) := mul_fin hkff f1 (by
    rw [hkv, v1]; exact fin_le ((pm hKb hq1).trans (by norm_num)))
  have vp : val (kf * ExecFloat.Binary.ofNatBits wM1) = k * qM1 := by
    rw [mul_exact fp (by rw [hkv, v1]; exact gp), hkv, v1]
  have fr : Fin64 (x - kf * ExecFloat.Binary.ofNatBits wM1) := sub_fin hx fp (by
    rw [vp]; exact fin_le (by linarith only [hz1]))
  have vr : val (x - kf * ExecFloat.Binary.ofNatBits wM1) = val x - k * qM1 := by
    rw [sub_exact fr (by rw [vp]; exact hg), vp]
  refine ⟨k, ⟨?_, hkff, hkv, hKb, fr, by rw [vr]; ring,
    hj.imp (fun h => ⟨j, by rw [vr, h]⟩) id, hr0, ?_, ?_⟩⟩
  · rw [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have := toNatBits_lt64 (shnRed x).1
    omega
  · have := Real.pi_pos
    exact hrb.trans (mul_le_mul_of_nonneg_left (by norm_num) (by positivity))
  · have g := shn_k_rel (onGrid_val hx) hhi hKb hr0 rfl
    rcases ho with rfl | rfl
    · have e : ((k + ((0#32).toNat : ℤ) : ℤ) : ℝ) * Real.pi / 128 + (val x - k * Real.pi / 128) = val x := by
        simp
      rw [e]; exact g
    · have e : ((k + ((64#32).toNat : ℤ) : ℤ) : ℝ) * Real.pi / 128 + (val x - k * Real.pi / 128) =
          val x + Real.pi / 2 := by
        rw [show ((64#32).toNat : ℤ) = 64 from rfl]; push_cast; ring
      rw [e, Real.sin_add_pi_div_two, Real.cos_add_pi_div_two, abs_neg, mul_comm |Real.cos _|]; exact g

/-- **The shell**: at every input it is the slow path's value, or the kernel's on a reduction. -/
theorem shnF_or {lo : BitVec 64} {T0 : ℕ} (hT : lo.toNat = T0 * 2 ^ 52) (hT1 : 996 ≤ T0)
    (hT2 : T0 ≤ 1000) (off : BitVec 32) (ho : off = 0#32 ∨ off = 64#32) (ker : BitVec 32 → Binary64 → Binary64 → Binary64)
    (slow : Binary64 → Binary64) (x : Binary64) :
    shnF lo off ker slow x = slow x ∨
      (Fin64 x ∧ 2 ^ ((T0 : ℤ) - 1023) ≤ |val x| ∧
        ∃ (i : BitVec 32) (kf rh : Binary64) (k : ℤ),
          ShInN i kf rh (k + off.toNat) k (val x - k * Real.pi / 128) ∧
          shnF lo off ker slow x = ker i kf rh) := by
  unfold shnF
  split_ifs with h1
  · right
    have hw := toNatBits_lt64 x
    have c11 : wShnHi.toNat = 1034 * 2 ^ 52 := rfl
    rw [BitVec.toNat_sub, BitVec.toNat_sub, F64.word64_abs_toNat, hT, c11] at h1
    have hb : T0 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 63 < 1034 * 2 ^ 52 := by omega
    have hx : Fin64 x := (fin_iff_word64 x).2 (by omega)
    have hlo := (le_abs_of_word hx (T := T0) (by omega) (by omega)).1
    have hhi := abs_lt_of_word hx (T := 1034) (by norm_num) (by omega)
    rw [show (2 : ℝ) ^ ((1034 : ℕ) - 1023 : ℤ) = 2 ^ 11 by norm_num] at hhi
    obtain ⟨k, hin⟩ := shnRed_spec hx hhi off ho
    exact ⟨hx, hlo, _, _, _, k, hin, rfl⟩
  · left; rfl

/-- The shell over a kernel within `2^p` ulps: `sin(x + off·π/128)` within `2^p` ulps, for an `x` with
`2^-27 ≤ |x|`, or the slow path's value. -/
theorem shnF_cases {lo : BitVec 64} {T0 : ℕ} (hT : lo.toNat = T0 * 2 ^ 52) (hT1 : 996 ≤ T0)
    (hT2 : T0 ≤ 1000) {off : BitVec 32} (ho : off = 0#32 ∨ off = 64#32) {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ}
    (hk : ShnKerOK ker p) (slow : Binary64 → Binary64) (x : Binary64) :
    shnF lo off ker slow x = slow x ∨
      (Fin64 x ∧ 2 ^ ((T0 : ℤ) - 1023) ≤ |val x| ∧
        (1 / 2 ^ 61 ≤ |Real.sin (val x + off.toNat * Real.pi / 128)| →
          Fin64 (shnF lo off ker slow x) ∧
          |val (shnF lo off ker slow x) - Real.sin (val x + off.toNat * Real.pi / 128)| ≤
            2 ^ p * ulp (Real.sin (val x + off.toNat * Real.pi / 128)))) := by
  rcases shnF_or hT hT1 hT2 off ho ker slow x with h | ⟨hx, hlo, i, kf, rh, k, hin, h⟩
  · exact .inl h
  refine .inr ⟨hx, hlo, fun hlow => ?_⟩
  have e : val x + off.toNat * Real.pi / 128 =
      ((k + off.toNat : ℤ) : ℝ) * Real.pi / 128 + (val x - k * Real.pi / 128) := by
    push_cast; ring
  rw [h]
  rw [e] at hlow ⊢
  exact hk hin hlow

/-- **`sin`**: over a slow path within `2^p` ulps, within `2^p` ulps. -/
theorem shnSin_spec {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hk : ShnKerOK ker p)
    {slow : Binary64 → Binary64} (hs : SinSpec64 slow p) :
    SinSpec64 (shnF 0x3e50000000000000#64 0#32 ker slow) p := by
  have key := shnF_cases (lo := 0x3e50000000000000#64) (T0 := 997) rfl (by norm_num) (by norm_num)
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

/-! ## The rest of the reduction -/

/-- `r1 - k·M2`. -/
def shnR (kf r1 : Binary64) : Binary64 := r1 - kf * ExecFloat.Binary.ofNatBits wM2
/-- `r - k·M3`. -/
def shnR' (kf r : Binary64) : Binary64 := r - kf * ExecFloat.Binary.ofNatBits wM3

/-- **One more step**: `r`, one rounding of `ρ + k·(π/128 - M1 - M2)`; `w` is `k·M2`, exactly. -/
theorem ShInN.r {i : BitVec 32} {kf r1 : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShInN i kf r1 K k ρ) :
    Fin64 (kf * ExecFloat.Binary.ofNatBits wM2) ∧ val (kf * ExecFloat.Binary.ofNatBits wM2) = k * qM2 ∧
      Fin64 (shnR kf r1) ∧ ∃ a : ℝ, a = ρ + k * (Real.pi / 128 - (qM1 + qM2)) ∧
        |a - ρ| ≤ 16505 / 10 ^ 29 * |(k : ℝ)| ∧ val (shnR kf r1) = Model.roundAt fmt a := by
  obtain ⟨-, ⟨f2, v2⟩, -⟩ := m_vals
  obtain ⟨-, hp, hp1⟩ := m_pi
  have hkz : |k| ≤ 83445 := by exact_mod_cast h.bk
  have gp : OnGrid ((k : ℝ) * qM2) := by
    have := onGrid_of_int_le (k * 24210101011) (-79) (by
      rw [abs_mul, show |(24210101011 : ℤ)| = 24210101011 from rfl]; omega) (by norm_num)
    rwa [show (k : ℝ) * qM2 = ((k * 24210101011 : ℤ) : ℝ) * 2 ^ (-79 : ℤ) by
      unfold qM2; push_cast; norm_num; ring]
  have hq2 : |(qM2 : ℝ)| ≤ 1 / 2 ^ 40 := by unfold qM2; push_cast; norm_num [abs_le]
  have b2 := pm h.bk hq2
  have fp : Fin64 (kf * ExecFloat.Binary.ofNatBits wM2) := mul_fin h.fk f2 (by
    rw [h.vk, v2]; exact fin_le (b2.trans (by norm_num)))
  have vp : val (kf * ExecFloat.Binary.ofNatBits wM2) = k * qM2 := by
    rw [mul_exact fp (by rw [h.vk, v2]; exact gp), h.vk, v2]
  have hd : |(k : ℝ) * (Real.pi / 128 - (qM1 + qM2))| ≤ 16505 / 10 ^ 29 * |(k : ℝ)| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hp (abs_nonneg _)
  have e : val r1 - k * qM2 = ρ + k * (Real.pi / 128 - (qM1 + qM2)) := by rw [h.vr]; ring
  have f : Fin64 (shnR kf r1) := sub_fin h.fr fp (by
    rw [vp, e]; refine fin_le ((abs_add_le _ _).trans ?_)
    linarith only [hd, h.bk, h.bρ])
  refine ⟨fp, vp, f, _, rfl, by rw [add_sub_cancel_left]; exact hd, ?_⟩
  unfold shnR at f ⊢
  rw [sub_val f, vp, e]

/-- `r` against `ρ`. -/
theorem ShInN.r_err {i : BitVec 32} {kf r1 : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShInN i kf r1 K k ρ) :
    ShNear (val (shnR kf r1)) ρ ∧ |val (shnR kf r1)| ≤ 12274 / 10 ^ 6 := by
  obtain ⟨-, -, -, a, -, ha, hv⟩ := h.r
  have h1 := weaken_η (roundAt_err a)
  have h2 := abs_le_of_sub ha
  have h3 := h.bk
  have h4 := h.bρ
  have e : |val (shnR kf r1) - ρ| ≤ 1001 / 1000 * (1 / 9007199254740992) * |ρ| + 14 / 10 ^ 20 := by
    rw [hv, show Model.roundAt fmt a - ρ = (Model.roundAt fmt a - a) + (a - ρ) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, h2, ha, h3, abs_nonneg ρ]
  exact ⟨e, by have := abs_le_of_sub e; linarith only [this, h4]⟩

/-- **The whole reduction**: `r'` is `ρ`, the rounding of `r`, its own, and little else. -/
theorem ShInN.r' {i : BitVec 32} {kf r1 : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShInN i kf r1 K k ρ) :
    Fin64 (kf * ExecFloat.Binary.ofNatBits wM3) ∧
      |val (kf * ExecFloat.Binary.ofNatBits wM3) - k * (Real.pi / 128 - (qM1 + qM2))| ≤
        27 / 10 ^ 42 * |(k : ℝ)| + 1 / 2 ^ 200 ∧
      Fin64 (shnR' kf (shnR kf r1)) ∧
      |val (shnR' kf (shnR kf r1)) - ρ| ≤ 201 / 100 * (1 / 9007199254740992) * |ρ| +
        47 / 10 ^ 42 * |(k : ℝ)| + 4 / 2 ^ 200 ∧
      |val (shnR' kf (shnR kf r1)) - ρ| ≤ 2 / 2 ^ 60 + 1 / 10 ^ 30 := by
  obtain ⟨-, -, ⟨f3, v3⟩⟩ := m_vals
  obtain ⟨hp, hp2, -⟩ := m_pi
  obtain ⟨-, -, f, a, ha, had, hv⟩ := h.r
  obtain ⟨-, hb⟩ := h.r_err
  have hk := h.bk
  have hk0 := abs_nonneg (k : ℝ)
  have hρ := h.bρ
  have hρ0 := abs_nonneg ρ
  have hq3 : |(qM3 : ℝ)| ≤ 16505 / 10 ^ 29 := by unfold qM3; push_cast; norm_num [abs_le]
  obtain ⟨fp, ep, -⟩ := rn_mul (A := 83445) (B := 16505 / 10 ^ 29) h.fk f3 (by rw [h.vk]; exact hk) (by rw [v3]; exact hq3) (by norm_num)
  replace ep := weaken_η ep
  rw [h.vk, v3] at ep
  have b3 : |(k : ℝ) * qM3| ≤ 16505 / 10 ^ 29 * |(k : ℝ)| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hq3 hk0
  have h3 : |(k : ℝ) * (Real.pi / 128 - (qM1 + qM2 + qM3))| ≤ 83 / 10 ^ 43 * |(k : ℝ)| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hp hk0
  have hP : |val (kf * ExecFloat.Binary.ofNatBits wM3) - k * (Real.pi / 128 - (qM1 + qM2))| ≤
      27 / 10 ^ 42 * |(k : ℝ)| + 1 / 2 ^ 200 := by
    have := abs_sub (val (kf * ExecFloat.Binary.ofNatBits wM3) - k * qM3)
      ((k : ℝ) * (Real.pi / 128 - (qM1 + qM2 + qM3)))
    rw [show val (kf * ExecFloat.Binary.ofNatBits wM3) - k * qM3 - k * (Real.pi / 128 - (qM1 + qM2 + qM3)) =
      val (kf * ExecFloat.Binary.ofNatBits wM3) - k * (Real.pi / 128 - (qM1 + qM2)) by ring] at this
    linarith only [this, ep, b3, h3, hk0]
  have hPb := abs_le_of_sub ep
  have fr : Fin64 (shnR' kf (shnR kf r1)) := sub_fin f fp (fin_le ((abs_sub _ _).trans (by
    linarith only [hb, hPb, b3, hk])))
  have vr := sub_val fr
  change val (shnR' kf (shnR kf r1)) = _ at vr
  have e1 := weaken_η (roundAt_err a)
  have e2 := weaken_η (roundAt_err (val (shnR kf r1) - val (kf * ExecFloat.Binary.ofNatBits wM3)))
  rw [← vr] at e2
  have ha' := abs_le_of_sub had
  set b := val (shnR kf r1) - val (kf * ExecFloat.Binary.ofNatBits wM3) with hbd
  have hbρ : b - ρ = (Model.roundAt fmt a - a) -
      (val (kf * ExecFloat.Binary.ofNatBits wM3) - k * (Real.pi / 128 - (qM1 + qM2))) := by
    rw [hbd, hv, ha]; ring
  have eb := abs_sub (Model.roundAt fmt a - a)
    (val (kf * ExecFloat.Binary.ofNatBits wM3) - k * (Real.pi / 128 - (qM1 + qM2)))
  rw [← hbρ] at eb
  have hbb := abs_le_of_sub eb
  have t := abs_add_le (val (shnR' kf (shnR kf r1)) - b) (b - ρ)
  rw [sub_add_sub_cancel] at t
  refine ⟨fp, hP, fr, by linarith only [t, e2, eb, e1, hP, ha', hbb, hk0, hρ0], ?_⟩
  have g1 := rn_6 (v := a) (by linarith only [ha', hρ, hk])
  have g2 : |val (shnR' kf (shnR kf r1)) - b| ≤ 1 / 2 ^ 60 := by
    rw [vr]; exact rn_6 (by linarith only [hbb, g1, hP, hρ, hk])
  linarith only [t, g1, g2, eb, hP, hk]

end Mathri.Sin
