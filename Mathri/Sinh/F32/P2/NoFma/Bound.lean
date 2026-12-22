module

public import Mathri.Sinh.F32.P2.Bound
public import Mathri.Sinh.F32.P2.NoFma.Kernel
public import FloatLib.Tactic.Interval

@[expose] public section

/-!
The certificates of the FMA-free kernel of `cosh` (`Mathri.Sinh.shTn`), as
`Mathri.Sinh.F32.P2.Bound`: the same `c`, with the reduction's error `shDelN` (two roundings).
-/

namespace Mathri.Sinh

open Mathri.F32

/-- The relative move of `e^R` under the FMA-free reduction's error. -/
noncomputable def shDelN : ℝ := 1 / 2 ^ 26 + 1 / 2 ^ 34

/-- **The certificate** at `R`, `W`. -/
def ShCertN (R W : ℝ) : Prop :=
  shKEn qE2 qE3 qE4 qE5 qE6 R W (u * |1 + W| + η) (u * |1 - W| + η) + |shRes R W| +
      (1 + |W|) / 2 ^ 36 + (Real.exp R + |W| * Real.exp (-R)) * shDelN + 1 / 2 ^ 148 ≤
    shC * (Real.exp R + W * Real.exp (-R) - (Real.exp R + |W| * Real.exp (-R)) * shDelN -
      1 / 2 ^ 148)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- `cosh`, `n = 0`. -/
theorem certN0 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000), ShCertN R 1 := by
  intro R hR
  simp only [ShCertN, shKEn, shECPS, shnQO, shnX, shES, shnT1, shn35, shnV, shnD, shnP, shECMR,
    shEG, fn, fe, fx,
    u, η, shRes, shDelN, shC]
  interval (precision := 128) (degree := 20) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- `cosh`, `n = 1`. -/
theorem certN1 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000), ShCertN R (1 / 4) := by
  intro R hR
  simp only [ShCertN, shKEn, shECPS, shnQO, shnX, shES, shnT1, shn35, shnV, shnD, shnP, shECMR,
    shEG, fn, fe, fx,
    u, η, shRes, shDelN, shC]
  interval (precision := 128) (degree := 20) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- `cosh`, `2 ≤ n ≤ 11`. -/
theorem certN2 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
    ∀ W ∈ Set.Icc (1 / 2 ^ 22 : ℝ) (1 / 16), ShCertN R W := by
  intro R hR W hW
  simp only [ShCertN, shKEn, shECPS, shnQO, shnX, shES, shnT1, shn35, shnV, shnD, shnP, shECMR,
    shEG, fn, fe, fx,
    u, η, shRes, shDelN, shC]
  interval (precision := 128) (degree := 20) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- `cosh`, `n ≥ 12`. -/
theorem certN3 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
    ∀ W ∈ Set.Icc (-1 / 2 ^ 148 : ℝ) (1 / 2 ^ 23), ShCertN R W := by
  intro R hR W hW
  simp only [ShCertN, shKEn, shECPS, shnQO, shnX, shES, shnT1, shn35, shnV, shnD, shnP, shECMR,
    shEG, fn, fe, fx,
    u, η, shRes, shDelN, shC]
  interval (precision := 128) (degree := 20) (depth := 20)

end Mathri.Sinh
