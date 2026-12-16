/-
The cubic of the kernel of the binary64 `asinh_p26`, `acosh_p26` and `atanh_p26`:
`w·(1 + q1·w + q2·w² + q3·w³)` against `log(1 + w)`, within `3·2^-30·|w|` on the interval of the
tables of `mathri_log_p1` (checked by `interval` against eleven terms of the series).
-/
module

public import Mathri.Log2.P1.Poly
public import FloatLib.Tactic.Interval
public import FloatLib.Tactic.Interval.Constraints

@[expose] public section

namespace Mathri.Asinh

open Mathri.Log2

/-- The words of `q1`, `q2`, `q3`. -/
def wQ1 : Nat := 0xbfe000005e6d5347
def wQ2 : Nat := 0x3fd55601eb2bcc92
def wQ3 : Nat := 0xbfcfcd0a0b6a8072

/-- Their values. -/
def q1 : ℚ := -4503601211593543 / 9007199254740992
def q2 : ℚ := 3002770375697993 / 9007199254740992
def q3 : ℚ := -4475583651463225 / 18014398509481984

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- **The cubic**, checked. -/
theorem q26_poly : ∀ w ∈ Set.Icc (-(1 / 69) : ℝ) (1 / 54),
    |hornR (subCoefs ([1, q1, q2, q3].map (fun q : ℚ => (q : ℝ))) (logCoefs 1 0 11)) w| ≤
      3 / 2 ^ 30 := by
  simp only [List.map_cons, List.map_nil, logCoefs, subCoefs, hornR, q1, q2, q3]
  norm_num
  interval (precision := 128) (degree := 40) (depth := 20)

end Mathri.Asinh
