/-
The FMA-free binary64 `log2_p0` (`Mathri.Log2.l64nFn`) against its promise: faithful, with no axiom.
The kernel is `p0`'s with the body `l64nBody`, which meets the same obligation as `p0`'s
(`Mathri.Log2.l64nBody_ok`, `c = 2^-55`), so the proof is `l64pFn_faithful`'s.
-/
module

public import Mathri.Log2.F64.P0.NoFma.Fn
public import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 Mathri.Sin FloatLib.Floats

set_option exponentiation.threshold 2000

/-- **`log2_p0` without FMA**: faithful, with no axiom. -/
theorem l64nFn_faithful {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) (name : String) :
    Log2Spec64 (l64nFn W name).run 0 := by
  rw [show (l64nFn W name).run = l64Shell (l64nMainF W) from funext (l64nFn_run W name)]
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  rw [l64Shell_pos _ hx hpos, zpow_zero, one_mul]
  unfold l64nMainF
  dsimp only
  obtain ⟨g1, g2, e1, -, -⟩ := l64MainB_spec (by norm_num) (by norm_num) (l64nBody_ok hI hP)
    hI.tab hx hpos
  have hyb := abs_logb2_le64 hx hpos
  set y := Real.logb 2 (val x)
  set h := (l64nKer W (l64Pre x).1 (l64Pre x).2.1).1
  set l := (l64nKer W (l64Pre x).1 (l64Pre x).2.1).2
  have hy0 := abs_nonneg y
  have hs : |val h + val l| ≤ 2 * 1074 := by
    have := abs_le_of_sub e1; nlinarith only [this, hyb, hy0]
  have fs : Fin64 (h + l) := add_fin g1 g2 (hs.trans (by norm_num))
  refine ⟨fs, ?_⟩
  rw [add_val fs]
  refine faithful (le_trans e1 ?_)
  have := ulp_ge y
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  have : (11 / 10 * (1 / 2 ^ 55) + 1 / 2 ^ 80) * |y| ≤ 1 / 2 ^ 54 * |y| :=
    mul_le_mul_of_nonneg_right (by norm_num) hy0
  linarith

end Mathri.Log2
