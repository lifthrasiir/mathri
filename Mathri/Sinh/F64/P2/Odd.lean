/-
The shell of the binary64 `sinh_p2` and `tanh_p2` (`Mathri.Sinh.h2OddG`): `f0` off `[2^-27, wh)` in
magnitude, every non-finite input and `±0` included (`h2OddG_off`, `h2_nonfin_word`); on it the
path of `|x|` (`lo` below `wm`, `hi` from it up) with the sign of `x` put back (`h2OddG_on`), which
keeps a bound of an odd function (`h2Sgn_spec`).
-/
module

public import Mathri.Sinh.F64.P2.Fn
public import Mathri.F64.Ops
public import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The sign of `x` on `r`. -/
def h2Sgn (x r : Binary64) : Binary64 := if ExecFloat.Binary.toNatBits x < 2 ^ 63 then r else -r

theorem h2_lo27 : wLo27.toNat = 0x3e40000000000000 := rfl
theorem h2_wordAbsLo27 : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- Off `[2^-27, wh)` in magnitude, the shell runs `f0`. -/
theorem h2OddG_off (wm wh : BitVec 64) (lo hi f0 : Binary64 → Binary64) (x : Binary64)
    (h : ¬ (0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < wh.toNat)) :
    h2OddG wm wh lo hi f0 x = f0 x := by
  unfold h2OddG
  simp only [word64_abs_toNat, h2_lo27]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000
  · simp only [h1, ite_true]
  · have h2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wh.toNat := fun h2 => h ⟨by omega, h2⟩
    simp only [h1, h2, ite_false]

set_option maxRecDepth 100000 in
/-- On `[2^-27, wh)` in magnitude, the path of `|x|` with the sign of `x`. -/
theorem h2OddG_on (wm wh : BitVec 64) (lo hi f0 : Binary64 → Binary64) (x : Binary64)
    (h1 : 0x3e40000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wh.toNat) :
    h2OddG wm wh lo hi f0 x = h2Sgn x (if ExecFloat.Binary.toNatBits x % 2 ^ 63 < wm.toNat
      then lo (ExecFloat.Binary.abs x) else hi (ExecFloat.Binary.abs x)) := by
  unfold h2OddG h2Sgn
  simp only [word64_abs_toNat, h2_lo27, word64_toNat, ← abs_eq_word,
    show ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e40000000000000 by omega, h2, ite_false,
    ite_true, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]

set_option maxRecDepth 100000 in
/-- A non-finite input has the word of `|x|` at least `2047·2^52`. -/
theorem h2_nonfin_word {x : Binary64} (hx : ¬ Fin64 x) :
    2047 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have hw := toNatBits_lt64 x
  have : ¬ ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 ≠ 2047 := fun h =>
    hx ((fin_iff_word64 x).2 h)
  omega

theorem h2_ulp_neg (v : ℝ) : ulp (-v) = ulp v :=
  le_antisymm (Model.ulpAt_mono fmt (by rw [abs_neg])) (Model.ulpAt_mono fmt (by rw [abs_neg]))

/-- **The sign put back**: a bound on an odd `F` at `|x|` gives it at `x`. -/
theorem h2Sgn_spec {F : ℝ → ℝ} (hF : ∀ v, F (-v) = -F v) {B : ℝ} {x r : Binary64} (hx : Fin64 x)
    (hr : Fin64 r) (h : |val r - F (|val x|)| ≤ B * ulp (F (|val x|))) :
    Fin64 (h2Sgn x r) ∧ |val (h2Sgn x r) - F (val x)| ≤ B * ulp (F (val x)) := by
  obtain ⟨hs0, hs1, -, -⟩ := val_word_sign x hx
  have hw := toNatBits_lt64 x
  unfold h2Sgn
  split_ifs with hs
  · rw [abs_of_nonneg (hs0 hs)] at h; exact ⟨hr, h⟩
  · refine ⟨neg_fin hr, ?_⟩
    have hv := hs1 (by omega)
    rw [abs_of_nonpos hv, hF, h2_ulp_neg] at h
    rw [val_neg hr, show -val r - F (val x) = -(val r - -F (val x)) by ring, abs_neg]
    exact h

end Mathri.Sinh
