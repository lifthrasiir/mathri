/-
The two polynomials of the fast path of `powf_cr` (`Mathri.Pow.F32.Fast`), interpolants at Chebyshev
nodes, against `log2(1 + w)` and `2^r - 1` on real numbers. Their obligations, on the differences
from Taylor's coefficients in Horner form, are checked by `interval`.

* `polyL w = w·(c1 + … + c5·w⁴)` is within `1.15·2^-46·|w|` of `log2(1 + w)` for `|w| ≤ 1/256`;
* `polyE r = r·(e1 + e2·r + e3·r²)` is within `0.65·2^-40` of `2^r - 1` for `|r| ≤ 1/256`.
-/
module

public import Mathri.Real.Exp2
public import Mathri.Real.Log2
import Mathri.Log2.F32.Err
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Pow.F32.Fast

noncomputable def polyL (w : ℝ) : ℝ :=
  w * (3248660424278399 / 2251799813685248 + w * (-6497320848403259 / 9007199254740992 +
    w * (8663094464479187 / 18014398509481984 + w * (-3248701200132921 / 9007199254740992 +
      w * (5197926580339579 / 18014398509481984)))))

noncomputable def polyE (r : ℝ) : ℝ :=
  r * (6243314768165359 / 9007199254740992 + r * (4327538011760849 / 18014398509481984 +
    r * (7998987258274125 / 144115188075855872)))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certL : ∀ w ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256),
    |(3248660424278399 / 2251799813685248 - 1 / Real.log 2) +
      w * ((-6497320848403259 / 9007199254740992 + 1 / (2 * Real.log 2)) +
      w * ((8663094464479187 / 18014398509481984 - 1 / (3 * Real.log 2)) +
      w * ((-3248701200132921 / 9007199254740992 + 1 / (4 * Real.log 2)) +
      w * ((5197926580339579 / 18014398509481984 - 1 / (5 * Real.log 2)) +
        w * (1 / (6 * Real.log 2) + w * (-1 / (7 * Real.log 2)))))))| ≤ 114 / 100 / 2 ^ 46 := by
  interval (precision := 128) (degree := 40) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem certE : ∀ r ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256),
    |(6243314768165359 / 9007199254740992 - Real.log 2) +
      r * ((4327538011760849 / 18014398509481984 - Real.log 2 ^ 2 / 2) +
      r * ((7998987258274125 / 144115188075855872 - Real.log 2 ^ 3 / 6) +
        r * (-(Real.log 2 ^ 4 / 24) + r * (-(Real.log 2 ^ 5 / 120)))))| ≤ 64 / 100 / 2 ^ 32 := by
  interval (precision := 128) (degree := 40) (depth := 20)

theorem polyL_spec {w : ℝ} (hw : |w| ≤ 1 / 256) :
    |polyL w - Real.logb 2 (1 + w)| ≤ 115 / 100 / 2 ^ 46 * |w| := by
  have hc := certL w ⟨by linarith only [(abs_le.1 hw).1], (abs_le.1 hw).2⟩
  have hT := Mathri.Log2.l2Rem hw
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L := Real.log 2
  set R := (3248660424278399 / 2251799813685248 - 1 / L) +
      w * ((-6497320848403259 / 9007199254740992 + 1 / (2 * L)) +
      w * ((8663094464479187 / 18014398509481984 - 1 / (3 * L)) +
      w * ((-3248701200132921 / 9007199254740992 + 1 / (4 * L)) +
      w * ((5197926580339579 / 18014398509481984 - 1 / (5 * L)) +
        w * (1 / (6 * L) + w * (-1 / (7 * L))))))) with hR
  have e : polyL w - Real.logb 2 (1 + w) = w * R -
      (Real.log (1 + w) - (w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 + w ^ 5 / 5 - w ^ 6 / 6 + w ^ 7 / 7)) / L := by
    rw [Mathri.Real.logb2_eq, polyL, hR]; field_simp; ring
  rw [e]
  have h1 : |w * R| ≤ |w| * (114 / 100 / 2 ^ 46) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hc (abs_nonneg w)
  have := abs_sub (w * R) ((Real.log (1 + w) -
    (w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 + w ^ 5 / 5 - w ^ 6 / 6 + w ^ 7 / 7)) / L)
  linarith only [this, h1, hT, abs_nonneg w]

theorem polyE_spec {r : ℝ} (hr : |r| ≤ 1 / 256) :
    |polyE r - ((2 : ℝ) ^ r - 1)| ≤ 65 / 100 / 2 ^ 40 := by
  have hc := certE r ⟨by linarith only [(abs_le.1 hr).1], (abs_le.1 hr).2⟩
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL1 := Mathri.Real.log2_lt
  set L := Real.log 2
  set R := (6243314768165359 / 9007199254740992 - L) +
      r * ((4327538011760849 / 18014398509481984 - L ^ 2 / 2) +
      r * ((7998987258274125 / 144115188075855872 - L ^ 3 / 6) +
        r * (-(L ^ 4 / 24) + r * (-(L ^ 5 / 120))))) with hR
  have ht : |r * L| ≤ 7 / 2560 := by
    rw [abs_mul, abs_of_pos hL0]
    calc |r| * L ≤ 1 / 256 * (7 / 10) := mul_le_mul hr (by linarith only [hL1]) hL0.le (by norm_num)
      _ = 7 / 2560 := by norm_num
  have hT := Mathri.Real.exp_taylor5 (ht.trans (by norm_num))
  have e : polyE r - ((2 : ℝ) ^ r - 1) = r * R - (Real.exp (r * L) - (1 + r * L + (r * L) ^ 2 / 2 +
      (r * L) ^ 3 / 6 + (r * L) ^ 4 / 24 + (r * L) ^ 5 / 120)) := by
    rw [Mathri.Real.two_rpow_eq, polyE, hR]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have h1 : |r| * |R| ≤ 1 / 256 * (64 / 100 / 2 ^ 32) := mul_le_mul hr hc (abs_nonneg _) (by norm_num)
  have h6 := pow_le_pow_left₀ (abs_nonneg _) ht 6
  have h7 : ((7 : ℝ) / 2560) ^ 6 * (7 / 4320) ≤ 1 / 100 / 2 ^ 41 := by norm_num
  linarith only [h1, h6, h7, hT]

end Mathri.Pow.F32.Fast
