/-
The FMA-free binary64 `log2_p1` and `log_p1` (`Mathri.Log2.lq64nFn`) against their promise: within
2 ulp, with no axiom.

The shell of `cr` (`l64Shell`) keeps the ends (`l64Shell_ends`). On a finite `x > 0`, `l64Pre`
gives a normal `x'` and the offset `a`: `x' = x`, `a = 1024`, or `x' = x·2^52`, `a = 1076`, and the
fast path is within 2 ulp of `log_b(x'·2^(1024 - a)) = log_b x` (`lq64nFast_spec`).
-/
module

public import Mathri.Log2.F64.P1.NoFma.Core
import Mathri.Log2.F64.P1.Spec
public import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats

/-- **The main path**: within 2 ulp of `log_b x` on every finite `x > 0`. -/
theorem lq64nMain_spec {b2 : Bool} {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst b2 P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {x : Binary64} (hx : Fin64 x)
    (hpos : 0 < val x) :
    Fin64 (lq64nMainF P x) ∧
      |val (lq64nMainF P x) - Real.log (val x) / baseL b2| ≤
        2 ^ (1 : ℤ) * ulp (Real.log (val x) / baseL b2) := by
  have hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    have := word_pos64 hx hpos; omega
  obtain ⟨f1, hlo, fa, hcase⟩ := l64Pre_spec hx hpos hw63
  unfold lq64nMainF
  rw [zpow_one]
  rcases hcase with ⟨va, vx, -⟩ | ⟨va, vx, -⟩
  · have h := lq64nFast_spec hI f1 hlo fa (e := 0) (Or.inl rfl) (by rw [va]; norm_num)
    rwa [vx, Nat.cast_zero, neg_zero, zpow_zero, mul_one] at h
  · have h := lq64nFast_spec hI f1 hlo fa (e := 52) (Or.inr rfl) (by rw [va]; norm_num)
    rwa [vx, mul_assoc, show ((52 : ℕ) : ℤ) = 52 from rfl,
      show (2 : ℝ) ^ 52 * 2 ^ (-(52 : ℤ)) = 1 by norm_num, mul_one] at h

/-- **`log2_p1` without FMA**: within 2 ulp, with no axiom. -/
theorem lq64nFn_log2 {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) (name : String) :
    Log2Spec64 (lq64nFn P name).run 1 := by
  rw [show (lq64nFn P name).run = l64Shell (lq64nMainF P) from funext (lq64nFn_run P name)]
  refine ⟨fun x hx hpos => ?_, l64Shell_ends _⟩
  rw [l64Shell_pos _ hx hpos]
  have e : ∀ v : ℝ, Real.log v / baseL true = Real.logb 2 v := fun v => by rw [baseL_true]; rfl
  have := lq64nMain_spec hI hx hpos
  rwa [e] at this

end Mathri.Log2
