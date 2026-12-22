/-
The shells of the binary64 `atanpi` pN programs around a core `K` on `a = |x|` (`atpGF`), the
program `atp64IRk` of it, and the promise (`atpGF_spec`): a core within `2^p` ulp of `atanpi a` on
`2^-27 ≤ a < 2^54` gives the whole function within `2^p` ulp, `2 ≤ p`. The special inputs are those
of `atanpi_p0` (`Mathri.Atanpi.atp64F`): NaN, `±∞` (`±1/2`), `±0`, tiny inputs (`RN(x/RN(π))`,
here below `2^-27`, `pn_tinypi`) and huge ones (`±1/2`).

`atanpiCoreOK_mul`: the product by `1/π` (`pn_mulpi`) turns a core of `atan` within `2^p` ulp into
a core of `atanpi` within `2^(p+1)` ulp.
-/
module

public import Mathri.Atanpi.F64.PnMul
public import Mathri.Atanpi.Spec
public import Mathri.Atan.F64.PnShell
public import Mathri.Atan.F64.FnEval
import Mathri.Atanpi.F64.P0.Spec
import Mathri.Atan.F64.PnAtanKer
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.SpecWord
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.Atan Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real

set_option exponentiation.threshold 2000

/-! ## The rounding and the tiny inputs -/

/-- **The tiny path**: `RN(x/RN(π))` is within `4` ulp of `s/π` for `x` within `2^-53` relative of
`s` (`arctan x` below `2^-27`, `arcsin x` below `2^-26`). -/
theorem pn_tinypi {x : Binary64} {s : ℝ} (hx : Fin64 x) (hxb : |val x| ≤ 1 / 2 ^ 20)
    (hs : |val x - s| ≤ |s| / 2 ^ 53) :
    Fin64 (x / d64 wPIh) ∧ |val (x / d64 wPIh) - s / π| ≤ 4 * ulp (s / π) := by
  obtain ⟨fp, vp⟩ := piH_word
  obtain ⟨fd, vd⟩ := div_ok hx fp (by rw [vp]; norm_num) (by
    rw [vp, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 884279719003555 / 2 ^ 48),
      div_le_iff₀ (by norm_num)]
    linarith only [hxb])
  refine ⟨fd, ?_⟩
  rw [vd, vp]
  set X := val x
  set v := X / (884279719003555 / 2 ^ 48) with hvd
  have hip : 0 < 1 / π := by positivity
  obtain ⟨d0, d1⟩ := ipi_close
  set ip := 1 / π with hipd
  set r : ℝ := 2 ^ 48 / 884279719003555 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hfd : s / π = s * ip := by rw [hipd]; ring
  have hvr : v = X * r := by rw [hvd, hr]; field_simp
  have hf : |s * ip| = |s| * ip := by rw [abs_mul, abs_of_pos hip]
  have hrb : r ≤ ip * (1 + 1 / 2 ^ 52) := by
    have h2 : 703 / 1000 / 2 ^ 54 * ip ≤ ip * (1 / 2 ^ 52) := by
      have : (0 : ℝ) ≤ ip := hip.le
      nlinarith only [this]
    linarith only [d1, h2]
  have e : v - s * ip = (X - s) * r + s * (r - ip) := by rw [hvr]; ring
  have b1 : |(X - s) * r| ≤ |s| / 2 ^ 53 * (ip * (1 + 1 / 2 ^ 52)) := by
    rw [abs_mul, abs_of_pos hr0]
    exact mul_le_mul hs hrb hr0.le (by positivity)
  have b2 : |s * (r - ip)| ≤ |s| * (703 / 1000 / 2 ^ 54 * ip) := by
    rw [abs_mul, abs_of_nonneg d0]
    exact mul_le_mul_of_nonneg_left d1 (abs_nonneg s)
  have hvf : |v - s * ip| ≤ 3 / 2 / 2 ^ 53 * |s * ip| := by
    rw [e, hf]
    have := abs_add_le ((X - s) * r) (s * (r - ip))
    have h0 : 0 ≤ |s| * ip := mul_nonneg (abs_nonneg s) hip.le
    have k : |s| / 2 ^ 53 * (ip * (1 + 1 / 2 ^ 52)) + |s| * (703 / 1000 / 2 ^ 54 * ip) =
        (1 + 1 / 2 ^ 52 + 703 / 1000 / 2) / 2 ^ 53 * (|s| * ip) := by ring
    have k2 : (1 + 1 / 2 ^ 52 + 703 / 1000 / 2) / 2 ^ 53 * (|s| * ip) ≤ 3 / 2 / 2 ^ 53 * (|s| * ip) :=
      mul_le_mul_of_nonneg_right (by norm_num) h0
    exact this.trans ((add_le_add b1 b2).trans (k.le.trans k2))
  have hhalf : |v - s * ip| ≤ |s * ip| / 2 := by
    have h0 : 0 ≤ |s * ip| := abs_nonneg _
    have : 3 / 2 / 2 ^ 53 * |s * ip| ≤ |s * ip| / 2 := by nlinarith only [h0]
    linarith only [hvf, this]
  have hr2 := pn_round_two (z := v) (f := s * ip) (by
    have : |s * ip| / 2 ≤ 2 ^ 52 * ulp (s * ip) := by
      have hu := ulp_ge (s * ip)
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
      nlinarith only [hu, abs_nonneg (s * ip)]
    linarith only [hhalf, this])
  have hu := ulp_ge (s * ip)
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have s1 := abs_add_le (Model.roundAt fmt v - v) (v - s * ip)
  rw [show Model.roundAt fmt v - v + (v - s * ip) = Model.roundAt fmt v - s * ip by ring] at s1
  have k3 : 3 / 2 / 2 ^ 53 * |s * ip| = 3 / 2 * (1 / 2 ^ 53 * |s * ip|) := by ring
  have k4 := mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 3 / 2)
  have k5 : 0 ≤ 1 / (2 : ℝ) ^ 53 * |s * ip| := by positivity
  rw [hfd]
  linarith only [s1, hr2, hvf, k3, k4, hu, k5]

end Mathri.Atanpi
