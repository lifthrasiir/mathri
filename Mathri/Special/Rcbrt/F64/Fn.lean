/-
`rcbrt` in binary64 as MathriIR and its correctness, in round-to-nearest, with FMA or without: the kernel
of degree 6 (`Mathri.Special.Rcbrt.rV`) on a normal `x`; on a subnormal one, the kernel of `x·2^54` times
`2^18`, exactly; and `1/x` on `±0`, `±∞` and NaN.
-/
module

public import Mathri.Special.Rcbrt.Kernel
public import Mathri.Special.Rcbrt.Spec
public import Mathri.IR.Cold
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation
import Mathri.Special.Rcbrt.Err
import Mathri.Cbrt.F64.CR.D6Word
import Mathri.Rsqrt.F64.P43.Core
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.EndsX
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Rcbrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Rsqrt (nzero64)
open Mathri.Cbrt.F64 (dNormal dNormal_iff and_mask63)

set_option exponentiation.threshold 2000

/-- The word of `2^54`. -/
def w54 : Nat := 0x4350000000000000
/-- The word of `2^18`. -/
def w18 : Nat := 0x4110000000000000

/-- The word test of the nonzero subnormals. -/
def Sub (w : BitVec 64) : Prop :=
  ((w &&& 0x7fffffffffffffff#64) - 1#64).toNat < (0xfffffffffffff#64).toNat

instance (w : BitVec 64) : Decidable (Sub w) := inferInstanceAs (Decidable (_ < _))

/-- The model. -/
noncomputable def rF (b : Bool) (x : Binary64) : Binary64 :=
  if dNormal (bits64 x) then rV b (bits64 x) .d6
  else if Sub (bits64 x) then rV b (bits64 (x * d64 w54)) .d6 * d64 w18
  else d64 wOne64 / x

/-- The program on the other `x`. -/
def slowFn (b : Bool) : Fn1D := ⟨"rcbrt_slow",
  -- a0: [a0, x]
  .let_ "a0" (.note (.rem "Subnormals: scaled by 2^54, the result by 2^18.")
    (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
  (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0xfffffffffffff#64))
    -- w: [w, a0, x]
    (.let_ "w" (.bits64 (.mul64 (v# 1) (.f64 w54)))
    (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
    (.let_ "y" (kerIR b .d6) (.mul64 (v# 0) (.f64 w18)))))
    (.note (.rem "\nZero, infinities and NaN.") (.div64 (.f64 wOne64) (v# 1))))⟩

/-- The program. -/
def rFn (b : Bool) (slowName name : String) : Fn1D := ⟨name,
  -- w: [w, x]
  .let_ "w" (.note (.rem "1/cbrt(x), normal x.") (.bits64 (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x10000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    (kerIR b .d6)
    (.note (.rem "\nSubnormals, zero, infinities and NaN.") ((slowFn b).cold slowName (v# 2)))))⟩

private theorem slowFn_run (b : Bool) (x : Binary64) : (slowFn b).run x =
    if Sub (bits64 x) then rV b (bits64 (x * d64 w54)) .d6 * d64 w18 else d64 wOne64 / x := by
  unfold slowFn Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  exact if_congr Iff.rfl (congrArg (· * d64 w18) (kerIR_eval b .d6 (bits64 (x * d64 w54)) _)) rfl

theorem rFn_run (b : Bool) (slowName name : String) (x : Binary64) :
    (rFn b slowName name).run x = rF b x := by
  unfold rFn rF Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  exact if_congr Iff.rfl (kerIR_eval b .d6 (bits64 x) _) (slowFn_run b x)

/-- `1/∛(v·2^54)·2^18 = 1/∛v`. -/
private theorem rcbrtR_scale (v : ℝ) : rcbrtR (v * 2 ^ 54) * 2 ^ (18 : ℤ) = rcbrtR v := by
  unfold rcbrtR
  rw [Real.cbrt_mul, show (2 : ℝ) ^ 54 = 2 ^ (3 * (18 : ℤ)) by norm_num, Real.cbrt_two_zpow_three,
    mul_inv, mul_assoc, inv_mul_cancel₀ (two_zpow_pos 18).ne', mul_one]

private theorem c_val {w : ℕ} {q : ℚ} (h : decodes w q = true) : Fin64 (d64 w) ∧ val (d64 w) = q :=
  of_decodes h

/-- The nonzero subnormals. -/
theorem sub_spec {x : Binary64} (h : Sub (bits64 x)) :
    Fin64 x ∧ val x ≠ 0 ∧ |val x| < 2 ^ (-1022 : ℤ) := by
  have hw := toNatBits_lt64 x
  unfold Sub at h
  rw [BitVec.toNat_sub, and_mask63 hw, show (1#64).toNat = 1 from rfl,
    show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl] at h
  have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52 := by omega
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  exact ⟨fx, (val_word_sign x fx).2.2.1 (by omega), abs_val_lt_of_word h1⟩

/-- A normal value has a normal word. -/
theorem normal_of_abs {x : Binary64} (hx : Fin64 x) (h : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val x|) :
    dNormal (bits64 x) := by
  refine (dNormal_iff (toNatBits_lt64 x)).2 ⟨?_, sp64_fin_lt hx⟩
  by_contra hc
  exact absurd h (not_le.2 (abs_val_lt_of_word (not_le.1 hc)))

/-- `Y = x·2^54` for a nonzero subnormal `x`: normal, and its result times `2^18` is the one of `x`, exactly. -/
theorem sub_scale {x Y : Binary64} (h : Sub (bits64 x)) (fy : Fin64 Y) (vy : val Y = val x * 2 ^ 54) :
    dNormal (bits64 Y) ∧
    ∀ r : Binary64, Fin64 r → |val r - rcbrtR (val Y)| ≤ ulp (rcbrtR (val Y)) →
      Fin64 (r * d64 w18) ∧ val (r * d64 w18) = val r * 2 ^ 18 ∧ |val r * 2 ^ 18| ≤ 2 ^ (1023 : ℤ) ∧
        |val (r * d64 w18) - rcbrtR (val x)| ≤ ulp (rcbrtR (val x)) := by
  obtain ⟨fx, x0, xs⟩ := sub_spec h
  obtain ⟨f18, v18⟩ := c_val (show decodes w18 (2 ^ 18) = true by decide +kernel)
  push_cast at v18
  have hy : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val Y| := by
    rw [vy, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 54)]
    exact le_trans (by norm_num)
      (mul_le_mul_of_nonneg_right (abs_ge_of_grid (onGrid_val fx) x0) (by positivity))
  have hn := normal_of_abs fy hy
  refine ⟨hn, fun r fr er => ?_⟩
  obtain ⟨-, -, W, V, R⟩ := red hn
  rw [← rcbrtR_scale (val x), ← vy]
  have hW := abs_le.1 R.w
  have hv := R.v
  generalize rcbrtR (val Y) = y at *
  have g1 := R.h1
  have g2 := R.h2
  have hya : |y| = |val (rH (bits64 Y))| * (1 + W) := by
    rw [hv, abs_mul, abs_of_pos (show 0 < 1 + W by linarith only [hW.1])]
  have p2 : (0 : ℝ) < 2 ^ (400 : ℤ) := two_zpow_pos _
  have p9 : (0 : ℝ) < 2 ^ (-900 : ℤ) := two_zpow_pos _
  have y2 : |y| ≤ 2 ^ (400 : ℤ) * 2 := by
    rw [hya]
    exact mul_le_mul g2 (by linarith only [hW.2]) (by linarith only [hW.1]) p2.le
  have y1 : (2 : ℝ) ^ (-900 : ℤ) * (1 / 2) ≤ |y| := by
    rw [hya]
    exact mul_le_mul g1 (by linarith only [hW.1]) (by norm_num) (abs_nonneg _)
  have y1' : (2 : ℝ) ^ (-1022 : ℤ) ≤ |y| := le_trans (by norm_num) y1
  have y0 : y ≠ 0 := by
    intro h; rw [h, abs_zero] at y1; linarith only [y1, p9]
  have hu : ulp y ≤ 2 ^ ((402 : ℤ) - 53) := ulp_le_of_lt y0 (by norm_num) (y2.trans_lt (by norm_num))
  have hr := (abs_le_of_sub er).trans (add_le_add y2 hu)
  obtain ⟨fz, vz⟩ := Rsqrt.F64.P43.mul_pow2 fr f18 18 v18
    ((mul_le_mul_of_nonneg_right hr (by positivity)).trans (by norm_num))
  refine ⟨fz, vz, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 18)]
    exact (mul_le_mul_of_nonneg_right hr (by positivity)).trans (by norm_num)
  have e18 : (2 : ℝ) ^ (18 : ℤ) = 2 ^ 18 := by norm_num
  rw [vz, ulp_mul_two_zpow 18 y1' (by
    rw [abs_mul, abs_of_pos (two_zpow_pos 18), e18]
    have := abs_nonneg y
    linarith only [y1', this, show |y| * 2 ^ 18 = |y| * 262144 by norm_num]), e18, ← sub_mul, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 18)]
  exact mul_le_mul_of_nonneg_right er (by positivity)

/-- The subnormals. -/
private theorem sub_err (b : Bool) {x : Binary64} (h : Sub (bits64 x)) :
    Fin64 (rV b (bits64 (x * d64 w54)) .d6 * d64 w18) ∧
      |val (rV b (bits64 (x * d64 w54)) .d6 * d64 w18) - rcbrtR (val x)| ≤ ulp (rcbrtR (val x)) := by
  obtain ⟨fx, -, xs⟩ := sub_spec h
  obtain ⟨f54, v54⟩ := c_val (show decodes w54 (2 ^ 54) = true by decide +kernel)
  push_cast at v54
  obtain ⟨fy, vy⟩ := Rsqrt.F64.P43.mul_pow2 fx f54 54 v54 (by
    refine (mul_le_mul_of_nonneg_right xs.le (by positivity)).trans ?_
    norm_num)
  obtain ⟨hn, hr⟩ := sub_scale h fy vy
  obtain ⟨fr, er⟩ := rV_d6 b hn
  obtain ⟨f, -, -, e⟩ := hr _ fr er
  exact ⟨f, e⟩

/-- A finite nonzero value is normal or a nonzero subnormal. -/
theorem sub_of_not_normal {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) (h1 : ¬ dNormal (bits64 x)) :
    Sub (bits64 x) := by
  have hw := toNatBits_lt64 x
  have z := (val_word_sign x hx).2.2
  have hlt : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52 := by
    by_contra hn
    exact h1 ((dNormal_iff hw).2 ⟨not_lt.1 hn, sp64_fin_lt hx⟩)
  have hne : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun h => h0 (z.2 h)
  unfold Sub
  rw [BitVec.toNat_sub, and_mask63 hw, show (1#64).toNat = 1 from rfl,
    show (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 from rfl]
  omega

/-- **The program is within one ulp of `1/∛x`.** -/
theorem rFn_spec (b : Bool) (slowName name : String) : Spec64 (rFn b slowName name).run 0 := by
  rw [show (rFn b slowName name).run = rF b from funext (rFn_run b slowName name)]
  have hdiv : ∀ {x : Binary64}, ¬ dNormal (bits64 x) → ¬ Sub (bits64 x) → rF b x = d64 wOne64 / x := by
    intro x h1 h2
    unfold rF; rw [ite_eq_right h1, ite_eq_right h2]
  refine ⟨fun x hx h0 => ?_, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [zpow_zero, one_mul]
    unfold rF
    split_ifs with h1 h2
    · exact rV_d6 b h1
    · exact sub_err b h2
    · exact absurd (sub_of_not_normal hx h0 h1) h2
  · rw [hdiv (by decide) (by decide)]; decide +kernel
  · rw [hdiv (by decide) (by decide)]; decide +kernel
  · rw [hdiv (by decide) (by decide)]; decide +kernel
  · rw [hdiv (by decide) (by decide)]; decide +kernel
  · rw [hdiv (fun h => sp64_nan_not_fin hx (red h).1) (fun h => sp64_nan_not_fin hx (sub_spec h).1)]
    unfold ExecFloat.Binary.isNaN
    rw [ExecFloat.Binary.toModel_hDiv]
    exact Model.isNaN_div_of_isNaN (Or.inr hx) _

end Mathri.Special.Rcbrt.F64
