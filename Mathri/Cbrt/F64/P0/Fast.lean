/-
The directed p0 tier of binary64 cbrt. Use the correction P of the correctly
rounded kernel as a double-double g + g·P. The faithful sum removes the need
for an agreement test or an integer fallback on normal inputs.
-/
module

public import Mathri.Cbrt.F64.CR.FastNoFma
public import Mathri.Cbrt.F64.Spec
public import Mathri.F64.ModeOut
import Mathri.Cbrt.F64.CR.Any
import Mathri.Cbrt.F64.CR.Directed
import Mathri.Cbrt.F64.Red
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Sign
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Cbrt.F64.P0

open Mathri.IR Mathri.F64 Mathri.Cbrt Mathri.Real
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- Share the cold integer fallback with the nearest program. -/
def fastIR (fma : Bool) : Exp [.f64] .f64 :=
  let desc := "\nP ~= cbrt(x)/g - 1, within 25*2^-64."
  .let_ "w" (.note (.rem "cbrt(x) in directed modes: correct a double-double on normal x.") (.bits64 (v# 0)))
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x10000000000000#64)) (.word 0x7fe0000000000000#64)) true)
    (if fma then d6LetsIR (desc := desc)
       (.let_ "h" (v# 3) (.let_ "b" (.mul64 (v# 0) (v# 1)) fixDDIR))
     else n6LetsIR (desc := desc)
       (.let_ "h" (v# 5) (.let_ "b" (.mul64 (v# 0) (v# 1)) fixDDIR)))
    (.call (ps := [.f64]) (params := ["x"]) "cbrt_p0_slow" .cold cbIR (.tcons (v# 2) .tnil))))

/-- The alternate p0 program for directed modes. -/
def fastFn (fma : Bool) : Fn1D := ⟨"mathri_cbrt_p0_any", fastIR fma⟩

private theorem run (m : Mode) (fma : Bool) (x : Binary64) :
    (fastFn fma).runM m x =
      if dNormal (bits64 x) then
        fixDD m (dG (bits64 x)) (ExecFloat.Binary.mul (dG (bits64 x)) (Directed.corr m fma (bits64 x)) m)
      else fn.runM m x := by
  cases fma <;>
    simp only [fastFn, Fn1D.runM, fastIR, Bool.false_eq_true, ite_false, ite_true,
      d6LetsIR, n6LetsIR, dGLetsIR, dSigIR, dRIR, Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq] <;>
    rfl

private theorem close {g P : Binary64} {W v : ℝ} (m : Mode) (fg : Fin64 g) (fp : Fin64 P)
    (g1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val g|) (g2 : |val g| ≤ 2 ^ (400 : ℤ))
    (hv : v = val g * (1 + W)) (hw : |W| ≤ 16 / 10000)
    (ep : |val P - W| ≤ 25 / 2 ^ 64)
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Fin64 (fixDD m g (ExecFloat.Binary.mul g P m)) ∧
    |val (fixDD m g (ExecFloat.Binary.mul g P m)) - v| ≤ ulp v := by
  have g0 := abs_nonneg (val g)
  have hp : |val P| ≤ 1 / 2 ^ 9 := by linarith only [abs_le_of_sub ep, hw]
  have hz : |val g * val P| ≤ |val g| * (1 / 2 ^ 9) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp g0
  obtain ⟨fl, e⟩ := mulM_err m fg fp (hz.trans ((mul_le_mul_of_nonneg_right g2 (by norm_num)).trans
    (by norm_num)))
  have hη : η ≤ 1 / 2 ^ 100 * |val g| := by
    have : η ≤ 1 / 2 ^ 100 * (2 : ℝ) ^ (-900 : ℤ) := by norm_num [η]
    exact this.trans (mul_le_mul_of_nonneg_left g1 (by norm_num))
  rw [show u = 1 / 2 ^ 53 by norm_num [u]] at e
  have el : |val (ExecFloat.Binary.mul g P m) - val g * val P| ≤ |val g| * (9 / 2 ^ 64) := by
    linarith only [e, hz, hη, g0]
  have gv : |val g| / 2 ≤ |v| := by
    rw [hv, abs_mul, div_eq_mul_one_div]
    apply mul_le_mul_of_nonneg_left _ g0
    exact le_trans (by linarith only [(abs_le.1 hw).1]) (le_abs_self _)
  refine fixDD_faithful hm fg fl (le_trans (by norm_num) g1) (g2.trans (by norm_num))
    (by linarith only [abs_le_of_sub el, hz, g0]) ?_ ?_
  · exact le_trans (by norm_num) ((div_le_div_of_nonneg_right g1 (by norm_num)).trans gv)
  have ew := mul_le_mul_of_nonneg_left ep g0
  rw [← abs_mul] at ew
  exact abs_le.2 ⟨by linarith only [hv, gv, (abs_le.1 el).1, (abs_le.1 ew).1, g0],
    by linarith only [hv, gv, (abs_le.1 el).2, (abs_le.1 ew).2, g0]⟩

/-- Within one ulp in the three directed modes. -/
theorem fast_spec (m : Mode) (fma : Bool) (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    CbrtSpec64 ((fastFn fma).runM m) 0 := by
  have cold (x : Binary64) (h : ¬ dNormal (bits64 x)) :
      (fastFn fma).runM m x = fn.runM m x := by rw [run, ite_eq_right h]
  obtain ⟨h, i1, i2, nan, zero⟩ := CR.Any.any_ulp m
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [run]
    split_ifs with hn
    · obtain ⟨-, -, W, V, R⟩ := w_red hn
      obtain ⟨fp, ep⟩ := Directed.corr_err m fma R
      rw [zpow_zero, one_mul]
      exact close m R.fg fp R.g1 R.g2 R.v R.w ep hm
    exact h x hx
  · rw [cold _ (by unfold dNormal inf64; decide)]; exact i1
  · rw [cold _ (by unfold dNormal ninf64; decide)]; exact i2
  · rw [cold _ (fun h => sp64_nan_not_fin hx (w_red h).1)]; exact nan x hx
  · rw [cold _ (fun h => (w_red h).2.1 h0)]; exact zero x hx h0

end Mathri.Cbrt.F64.P0
