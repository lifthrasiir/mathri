/-
Single-shifter, signed-`x` fast path for binary64 `tanpi` (`p0`, `p2`, `p10`, `p27` and `cr`, with
FMA and without), as `Mathri.Pi.F64.Fast` has for `sinpi` and `cospi`:

For `2^-60 ≤ |x| < 2^43` (`ax - 0x3c30000000000000 < 0x0670000000000000`, one branch):
  kf   = x + 1.5·2^45          (rounds x to the nearest multiple K/128)
  t128 = x - (kf - 1.5·2^45)   (exact, |t128| ≤ 1/256)
  i    = (uint32_t)bits(kf)    (i ≡ K mod 256)
  t128 = 0 and i ≡ 0 (mod 64), i.e. x = n/2 with n = K/64:
    n even ((i >> 6) & 1 = 0): the zero of sign the sign of x xor the parity of n/2,
      ((ux >> 63) + ((i >> 7) & 1)) << 63;
    n odd: the infinity of sign (i >> 7) & 1, with divide-by-zero;
  otherwise the `tan` kernel at i on the double-double t128·π: no absolute value, no final sign.

Outside `[2^-60, 2^43)` a cold call runs the program of `Mathri.Pi.F64.Fn` (or `CR.Fn`).
-/
module

public import Mathri.Tan.F64.TableRot
public import Mathri.Pi.F64.Fast
public import Mathri.Tan.F64.CR.Fn
public import Mathri.Tan.F64.CR.NoFma
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pi

open Mathri.IR Mathri.Sin Mathri.Tan Mathri.F64 Mathri.NoFma Mathri.TMD FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The exact points -/

/-- The bit `(i >> 7) & 1` as a word: the parity of `K/128` at an exact point. -/
def ppTanPar (i : BitVec 32) : BitVec 64 := ((i >>> 7) &&& 1#32).setWidth 64

/-- `tanpi` at an exact point (`t128 = 0`, `i ≡ 0 (mod 64)`) of the signed `x` of word `ux`. -/
def ppExactTan (ux : BitVec 64) (i : BitVec 32) : Binary64 :=
  if ((i >>> 6) &&& 1#32) = 0#32 then
    ExecFloat.Binary.ofNatBits (((ux >>> 63) + ppTanPar i) <<< 63).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64 + (ppTanPar i <<< 63)).toNat

/-- `ppExactTan` in the context `[i, t128, kf, ax, ux, x]`, with divide-by-zero at the poles. -/
def ppExactTanIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64 :=
  .note (.rem "tanpi at x = n/2 (i = 64*n mod 256).") <|
  .ite (.eq (.and (.shr (v# 0) 6) (.word 1#32)) (.word 0#32))
    (.note (.rem "n even: a zero, its sign that of x, flipped when n/2 is odd.") <|
    .ofBits64 (.shl (.iadd (.shr (v# 4) 63) (.zext (.and (.shr (v# 0) 7) (.word 1#32)))) 63))
    (.note (.rem "n odd: a pole, the infinity of sign bit (i >> 7) & 1, with divide-by-zero.") <|
    .flag .divByZero (.f64 0)
      (.ofBits64 (.iadd (.word 0x7ff0000000000000#64)
        (.shl (.zext (.and (.shr (v# 0) 7) (.word 1#32))) 63))))

private theorem ppExactTanIR_eval (i : BitVec 32) (t128 kf : Binary64) (ax ux : BitVec 64)
    (x : Binary64) :
    ppExactTanIR.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons i (.cons t128 (.cons kf (.cons ax (.cons ux (.cons x .nil)))))) = ppExactTan ux i := by
  simp only [ppExactTanIR, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

/-- **The exact points**: at `x = n` the zero of sign `sign(x) xor (n mod 2)`, at `x = n + 1/2`
the infinity of sign `n mod 2`. -/
private theorem ppExactTan_spec {x t128 : Binary64} {i : BitVec 32} {K : ℤ}
    (vt : val t128 = val x - (K : ℝ) / 128) (hidx : (i.toNat : ℤ) % 256 = K % 256)
    (htb : |val t128| ≤ 1 / 256) :
    (∀ n : ℤ, val x = n →
      ExecFloat.Binary.toNatBits (ppExactTan (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) i) =
        (ExecFloat.Binary.toNatBits x / 2 ^ 63 + n.natAbs) % 2 * 2 ^ 63) ∧
    (∀ n : ℤ, val x = n + 1 / 2 →
      ExecFloat.Binary.toNatBits (ppExactTan (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) i) =
        0x7ff0000000000000 + n.natAbs % 2 * 2 ^ 63) := by
  have hK : ∀ N : ℤ, 2 * val x = N → K = 64 * N := by
    intro N hN
    have h1 : |(64 * (N : ℝ) - (K : ℝ)) / 128| ≤ 1 / 256 := by
      have : (64 * (N : ℝ) - (K : ℝ)) / 128 = val t128 := by rw [vt]; linarith only [hN]
      rw [this]; exact htb
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at h1
    have h2 : |((64 * N - K : ℤ) : ℝ)| < 1 := by push_cast; linarith only [h1]
    rw [← Int.cast_abs] at h2
    have h3 : |64 * N - K| < 1 := by exact_mod_cast h2
    rw [abs_lt] at h3; omega
  have hw := toNatBits_lt64 x
  have hi := i.isLt
  have h6 : ((i >>> 6) &&& 1#32).toNat = i.toNat / 64 % 2 := by
    rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have hpar : (ppTanPar i).toNat = i.toNat / 128 % 2 := by
    unfold ppTanPar
    rw [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      show (1#32).toNat = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    omega
  have hux : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) >>> 63).toNat =
      ExecFloat.Binary.toNatBits x / 2 ^ 63 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftRight_eq_div_pow]
  have habs : ∀ n : ℤ, ((n.natAbs % 2 : ℕ) : ℤ) = n % 2 := by
    intro n; rcases Int.natAbs_eq n with h | h <;> omega
  constructor
  · intro n hn
    have hKn := hK (2 * n) (by push_cast; linarith only [hn])
    have he : ((i >>> 6) &&& 1#32) = 0#32 := by
      rw [← BitVec.toNat_inj, h6, show (0#32).toNat = 0 from rfl]; omega
    have hn2 := habs n
    unfold ppExactTan
    rw [ite_eq_left_of_eq_true _ _ (eq_true he), BitVec.toNat_shiftLeft, BitVec.toNat_add, hux, hpar, Nat.shiftLeft_eq,
      toNatBits_ofNatBits64 _ (Nat.mod_lt _ (by norm_num))]
    omega
  · intro n hn
    have hKn := hK (2 * n + 1) (by push_cast; linarith only [hn])
    have he : ¬ ((i >>> 6) &&& 1#32) = 0#32 := by
      rw [← BitVec.toNat_inj, h6, show (0#32).toNat = 0 from rfl]; omega
    have hn2 := habs n
    unfold ppExactTan
    rw [ite_eq_right_of_eq_false _ _ (eq_false he), BitVec.toNat_add, BitVec.toNat_shiftLeft, hpar, Nat.shiftLeft_eq,
      show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl,
      toNatBits_ofNatBits64 _ (Nat.mod_lt _ (by norm_num))]
    omega

/-! ## The program -/

/-- The fast path of `tanpi` on a rest `restIR` in the context `[i, t128, kf, ax, ux, x]`, and a
cold call of `slowBody` outside `[2^-60, 2^43)`. -/
def fastTanIR (restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64)
    (slowName : String) (slowBody : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  -- [ux, x]
  .note (.rem "For 2^-60 <= |x| < 2^43: x = K/128 + t128 with |t128| <= 1/256, computed exactly") <|
  .note (.rem "(i = K mod 2^32). The result is the tan kernel at table entry i.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  -- [ax, ux, x]
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (.isub (v# 0) (.word wLoPi)) (.word wSpanPi))
    (-- [kf, ax, ux, x]
     .let_ "kf" (.add64 (v# 2) (.f64 wC45)) <|
     -- [t128, kf, ax, ux, x]
     .let_ "t128" (.sub64 (v# 3) (.sub64 (v# 0) (.f64 wC45))) <|
     -- [i, t128, kf, ax, ux, x]
     .let_ "i" (.trunc (.bits64 (v# 1))) <|
     .ite (.ult (.or (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
         (.zext (.and (v# 0) (.word 63#32)))) (.word 1#64))
       (.note (.rem "x is a multiple of 1/2: a zero or a pole.") ppExactTanIR)
       restIR)
    (.note (.rem "\nSmall, large or non-finite x: the general program.") <|
      .call (ps := [.f64]) (params := ["x"]) slowName .cold slowBody (.tcons (v# 2) .tnil))

private theorem fastTanIR_eval {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {rest : BitVec 64 → BitVec 32 → Binary64 → Binary64} (hr : FastRestOK restIR rest)
    (name slowName : String) (slowBody : Exp [.f64] .f64) (x : Binary64) :
    (Fn1D.mk name (fastTanIR restIR slowName slowBody)).run x =
      let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
      let ax := ux &&& 0x7fffffffffffffff#64
      if (ax - wLoPi).toNat < wSpanPi.toNat then
        let t128 := (ppRed45 x).1
        let i := ppIdx (ppRed45 x).2
        if ppExact t128 i then ppExactTan ux i else rest ux i t128
      else (Fn1D.mk name slowBody).run x := by
  unfold Fn1D.run Exp.eval fastTanIR
  simp only [Exp.evalP, Env.get, Env.pushT, decide_eq_true_eq]
  rw [hr, ppExactTanIR_eval]
  rfl

/-! ## Soundness -/

/-- **`tanpi` on the fast path**, for a rest that keeps the promise off the exact points of
`[2^-60, 2^43)`, and a cold program that keeps it everywhere. -/
theorem fastTan_spec {p : Option ℤ} {restIR : Exp [.u32, .f64, .f64, .u64, .u64, .f64] .f64}
    {rest : BitVec 64 → BitVec 32 → Binary64 → Binary64} (hr : FastRestOK restIR rest)
    (hrest : ∀ x : Binary64, Fin64 x → (2 : ℝ) ^ (-60 : ℤ) ≤ |val x| → |val x| < 2 ^ 43 →
      (∀ n : ℤ, 2 * val x ≠ n) →
      Acc64 p (rest (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (ppIdx (ppRed45 x).2)
        (ppRed45 x).1) (Real.tan (Real.pi * val x)))
    (slow : Fn1D) (hslow : PiSpec64 .tan slow.run p) (name slowName : String) :
    PiSpec64 .tan (Fn1D.mk name (fastTanIR restIR slowName slow.body)).run p := by
  have hev := fun x => fastTanIR_eval hr name slowName slow.body x
  have hslow_eq : (Fn1D.mk name slow.body).run = slow.run := rfl
  refine ⟨fun x hx hn2 => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hnf => ?_⟩
  · rw [hev x, hslow_eq]; dsimp only
    split_ifs with hfast hex
    · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
      obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
      obtain ⟨n, hn⟩ := (ppExact45_iff ft vt hidx htb).1 hex
      exact absurd hn (hn2 n)
    · obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
      exact hrest x hx hlo hhi hn2
    · exact hslow.1 x hx hn2
  · rw [hev x, hslow_eq]; dsimp only
    by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
        wLoPi).toNat < wSpanPi.toNat
    · simp only [hfast, ↓reduceIte]
      obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
      obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
      have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
        (ppExact45_iff ft vt hidx htb).2 ⟨2 * n, by push_cast; linarith only [hn]⟩
      simp only [hex, ↓reduceIte]
      exact (ppExactTan_spec vt hidx htb).1 n hn
    · simp only [hfast, ↓reduceIte]; exact hslow.2.1 x hx n hn
  · rw [hev x, hslow_eq]; dsimp only
    by_cases hfast : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
        wLoPi).toNat < wSpanPi.toNat
    · simp only [hfast, ↓reduceIte]
      obtain ⟨hlo, hhi⟩ := (ax_fast_iff hx).1 hfast
      obtain ⟨K, -, hidx, ft, vt, htb, -⟩ := ppRed45_spec hx hlo hhi
      have hex : ppExact (ppRed45 x).1 (ppIdx (ppRed45 x).2) :=
        (ppExact45_iff ft vt hidx htb).2 ⟨2 * n + 1, by push_cast; linarith only [hn]⟩
      simp only [hex, ↓reduceIte]
      exact (ppExactTan_spec vt hidx htb).2 n hn
    · simp only [hfast, ↓reduceIte]; exact hslow.2.2.1 x hx n hn
  · rw [hev x, hslow_eq]; dsimp only
    have hnf_fast : ¬ ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
        wLoPi).toNat < wSpanPi.toNat := by
      have hw := (fin_iff_word64 x).not.1 hnf; push Not at hw
      have hlt := toNatBits_lt64 x
      rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt,
        show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        show wLoPi.toNat = 0x3c30000000000000 from rfl,
        show wSpanPi.toNat = 0x0670000000000000 from rfl]
      omega
    simp only [hnf_fast, ↓reduceIte]; exact hslow.2.2.2 x hnf

/-- What a double-double of `t128·π` gives the `tan` kernels, at `ε` relative and `δ` absolute,
its low part at most `2^-51` of the high one and `lam` (`ppDD128_specT`, `ppnDD128_spec`). -/
def DD128OK (dd : Binary64 → Binary64 × Binary64) (lam ε δ : ℝ) : Prop :=
  ∀ {t128 : Binary64}, Fin64 t128 → |val t128| ≤ 1 / 256 →
    (∃ z : ℤ, 128 * val t128 = z * 2 ^ (-105 : ℤ)) →
    Fin64 (dd t128).1 ∧ Fin64 (dd t128).2 ∧ |val (dd t128).1| ≤ 1 / 80 ∧
      |val (dd t128).2| ≤ 1 / 2 ^ 51 * |val (dd t128).1| + lam ∧
      (val (dd t128).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (dd t128).1|) ∧
      |val (dd t128).1 + val (dd t128).2 - val t128 * Real.pi| ≤ ε * |val t128 * Real.pi| + δ

/-- The facts on the fast path off the exact points that a `tan` kernel asks. -/
private theorem fastTan_in {dd : Binary64 → Binary64 × Binary64} {lam ε δ : ℝ} (hd : DD128OK dd lam ε δ)
    {x : Binary64} (hx : Fin64 x) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x|) (hhi : |val x| < 2 ^ 43)
    (hn2 : ∀ n : ℤ, 2 * val x ≠ n) :
    ∃ K : ℤ, ((ppIdx (ppRed45 x).2).toNat : ℤ) % 256 = K % 256 ∧
      Fin64 (dd (ppRed45 x).1).1 ∧ Fin64 (dd (ppRed45 x).1).2 ∧ |val (dd (ppRed45 x).1).1| ≤ 1 / 80 ∧
      |val (dd (ppRed45 x).1).2| ≤ 1 / 2 ^ 51 * |val (dd (ppRed45 x).1).1| + lam ∧
      (val (dd (ppRed45 x).1).1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (dd (ppRed45 x).1).1|) ∧
      |Real.pi * val x - K * Real.pi / 128| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) ∧
      |val (dd (ppRed45 x).1).1 + val (dd (ppRed45 x).1).2 - (Real.pi * val x - K * Real.pi / 128)| ≤
        ε * |Real.pi * val x - K * Real.pi / 128| + δ ∧
      1 / 2 ^ 61 ≤ |Real.sin (Real.pi * val x)| ∧ 1 / 2 ^ 61 ≤ |Real.cos (Real.pi * val x)| := by
  obtain ⟨K, -, hidx, ft, vt, htb, hz⟩ := ppRed45_spec hx hlo hhi
  obtain ⟨frh, frl, hh, hl, hrh0, hred⟩ := hd ft htb hz
  have hxr : Real.pi * val x - K * Real.pi / 128 = val (ppRed45 x).1 * Real.pi := by rw [vt]; ring
  have hrb : |val (ppRed45 x).1 * Real.pi| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10) := by
    rw [abs_mul, abs_of_pos Real.pi_pos]; nlinarith only [htb, Real.pi_pos]
  refine ⟨K, hidx, frh, frl, hh, hl, hrh0, by rw [hxr]; exact hrb, by rw [hxr]; exact hred, ?_, ?_⟩
  · exact sin_pi_lower64_signed (onGrid_val hx) hlo
      (fun n h => hn2 (2 * n) (by rw [h]; push_cast; ring))
  · exact cos_pi_lower64_signed (onGrid_val hx)
      (fun n h => hn2 (2 * n + 1) (by rw [h]; push_cast; ring))

/-- **A kernel within `2^p` ulps** on the fast path. -/
theorem fastTanP_rest {dd : Binary64 → Binary64 × Binary64} {ε δ : ℝ} (hd : DD128OK dd (1 / 2 ^ 76) ε δ)
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hk : PPKerOKe .tan ker p ε δ)
    {x : Binary64} (hx : Fin64 x) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x|) (hhi : |val x| < 2 ^ 43)
    (hn2 : ∀ n : ℤ, 2 * val x ≠ n) :
    Acc64 (some p) (ker (ppIdx (ppRed45 x).2) (dd (ppRed45 x).1).1 (dd (ppRed45 x).1).2)
      (Real.tan (Real.pi * val x)) := by
  obtain ⟨K, hidx, frh, frl, hh, hl, hrh0, hrb, hred, hS, hC⟩ := fastTan_in hd hx hlo hhi hn2
  exact hk (m := 0) (A := val x) hidx frh frl hh hl hrh0 hrb hred (by push_cast; ring) hS hC

/-- **A correctly rounded kernel with its test, then the accurate path**, on the fast path. -/
theorem fastTanCR_rest {dd : Binary64 → Binary64 × Binary64} {lam ε δ : ℝ} (hd : DD128OK dd lam ε δ)
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : TanCRKerOKe ker lam ε δ)
    {x : Binary64} (hx : Fin64 x) (hlo : (2 : ℝ) ^ (-60 : ℤ) ≤ |val x|) (hhi : |val x| < 2 ^ 43)
    (hn2 : ∀ n : ℤ, 2 * val x ≠ n) :
    Acc64 none
      (let k := ker (ppIdx (ppRed45 x).2) (dd (ppRed45 x).1).1 (dd (ppRed45 x).1).2
       if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
          (0x7ff0000000000000#64).toNat then k
       else accFT (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))
      (Real.tan (Real.pi * val x)) := by
  obtain ⟨K, hidx, frh, frl, hh, hl, hrh0, hrb, hred, hS, hC⟩ := fastTan_in hd hx hlo hhi hn2
  have hres := hk (x := Real.pi * val x) hidx frh frl hh hl hrh0 hrb hred hS hC
  dsimp only
  split_ifs with hf
  · rcases hres with h | h
    · refine absurd ?_ h
      unfold Fin64
      rw [fin_iff_word64]
      rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
        show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
        show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at hf
      omega
    · exact h
  · unfold accFT
    have hns : ¬ pifSpecial .tan |val x| := by
      rintro ⟨n, hn⟩
      rcases abs_choice (val x) with h | h
      · exact hn2 n (by rw [← h]; exact hn)
      · exact hn2 (-n) (by push_cast; linarith only [h, hn])
    exact accCallTP_eval _ (.cons _ .nil) rfl hx
      (by rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]; exact hlo)
      (hhi.trans (by norm_num)) hns

/-! ## The programs -/

/-- `tanpi` within `2^p` ulps with FMA, on the `tan` kernel program `kerIR`. -/
def fastTanFmaFn (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastTanIR (dd128FmaIR kerIR) (slowTag name "_slow") slow.body⟩

/-- `tanpi` within `2^p` ulps without FMA, on the `tan` kernel program `kerIR`. -/
def fastTanNfFn (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastTanIR (dd128NfIR kerIR) (slowTag name "_nf_slow") slow.body⟩

/-- The correctly rounded `tanpi` with FMA: the kernel `tan_cr_kernel` of `mathri_tan_cr`. -/
def fastTanCRFmaFn (ws : List (BitVec 64)) (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastTanIR (fastCRRestFmaIR (kerCall "tan_cr_kernel" (tanKerZIR ws)) (accCallTP _))
    (slowTag name "_slow") slow.body⟩

/-- The correctly rounded `tanpi` without FMA: the kernel `tan_cr_nf_kernel`. -/
def fastTanCRNfFn (ws : List (BitVec 64)) (slow : Fn1D) (name : String) : Fn1D :=
  ⟨name, fastTanIR (fastCRRestNfIR (kerCall "tan_cr_nf_kernel" (nfTanKerZIR ws)) (accCallTP _))
    (slowTag name "_nf_slow") slow.body⟩

theorem fastTanFmaFn_spec {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hir : D1KerIR kerIR ker)
    (hk : PPKerOK .tan ker p) (slow : Fn1D) (hslow : PiSpec64 .tan slow.run (some p))
    (name : String) : PiSpec64 .tan (fastTanFmaFn kerIR slow name).run (some p) :=
  fastTan_spec (rest := fun _ i t128 => ker i (ppDD128 t128).1 (ppDD128 t128).2)
    (fun i t128 kf ax ux x => by
      simp only [dd128FmaIR, Exp.evalP, Env.get]; rw [hir]; rfl)
    (fun _ hx hlo hhi hn2 => fastTanP_rest (fun ht hb hz => ppDD128_spec ht hb hz) hk hx hlo hhi hn2)
    slow hslow name _

theorem fastTanNfFn_spec {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p : ℤ} (hir : D1KerIR kerIR ker)
    (hk : PPKerOKe .tan ker p (1 / 2 ^ 71) (1 / 2 ^ 180)) (slow : Fn1D)
    (hslow : PiSpec64 .tan slow.run (some p)) (name : String) :
    PiSpec64 .tan (fastTanNfFn kerIR slow name).run (some p) :=
  fastTan_spec (rest := fun _ i t128 => ker i (ppnDD128 t128).1 (ppnDD128 t128).2)
    (fun i t128 kf ax ux x => by
      simp only [dd128NfIR, hiIR, Exp.evalP, Env.get]; rw [hir]
      unfold ppnDD128 hi hiWord; rfl)
    (fun _ hx hlo hhi hn2 => fastTanP_rest (fun ht hb hz => ppnDD128_spec ht hb hz) hk hx hlo hhi hn2)
    slow hslow name _

theorem fastTanCRFmaFn_spec {ws : List (BitVec 64)} (hw : Mathri.Tan.tabRot ws = true)
    (hk : C64KerPTOK (c64FKP ws)) (slow : Fn1D)
    (hslow : PiSpec64 .tan slow.run none) (name : String) :
    PiSpec64 .tan (fastTanCRFmaFn ws slow name).run none :=
  fastTan_spec
    (fastCRRestFma_ok (kerCall_eval _ (tanKerZIR_eval hw)) (fun w ρ => accCallTP_top _ w ρ))
    (fun _ hx hlo hhi hn2 =>
      fastTanCR_rest (fun ht hb hz => ppDD128_specT ht hb hz) (TanKerCROK.of_abs (tanKerZ_ok hk)) hx hlo hhi hn2)
    slow hslow name _

theorem fastTanCRNfFn_spec {ws : List (BitVec 64)} (hw : Mathri.Tan.tabRot ws = true)
    (hk : C64NfKerPOK (c64FKPN true ws))
    (slow : Fn1D) (hslow : PiSpec64 .tan slow.run none) (name : String) :
    PiSpec64 .tan (fastTanCRNfFn ws slow name).run none :=
  fastTan_spec
    (fastCRRestNf_ok (kerCall_eval _ (nfTanKerZIR_eval hw)) (fun w ρ => accCallTP_top _ w ρ))
    (fun _ hx hlo hhi hn2 =>
      fastTanCR_rest (ε := 1 / 2 ^ 69) (δ := 1 / 2 ^ 126)
        (fun {t128} ht hb hz => by
          obtain ⟨f1, f2, h1, h2, h3, h4⟩ := ppnDD128_spec ht hb hz
          exact ⟨f1, f2, h1, h2, h3, by linarith only [h4, abs_nonneg (val t128 * Real.pi)]⟩)
        (nfTanKerZ_ok hk) hx hlo hhi hn2)
    slow hslow name _

end Mathri.Pi
