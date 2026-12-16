/-
The certificates of the kernel of the binary32 `sinhf_p2` and `coshf_p2` (`Mathri.Sinh.shT`),
checked by `interval` on each range of `r` and `w = ±2^-2n` the reduction gives.

`ShCert R W` bounds, relative to `e^R + W·e^-R` less the reduction's error, with
`c = 2.99·2^-24`, the sum of

* the rounding errors of the kernel (`shKE`);
* the distance of its polynomial to the Taylor polynomial of degree 9 of `e^R + W·e^-R`
  (`shRes`, exact rational coefficients) and that polynomial's error (`2^-36` per exponential);
* the reduction's error: `R` within `2^-26 + 126·2^-53` of `r`, which moves the exponentials by
  `shDel` times their sizes, and `W` within `2^-149` of `w`.
-/
module

public import Mathri.Sinh.F32.P2.Kernel
public import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32

/-- The coefficients of `mathri_expf_p1`'s polynomial, `c2 … c6`. -/
noncomputable abbrev qE2 : ℝ := 4194303 / 8388608
noncomputable abbrev qE3 : ℝ := 5592355 / 33554432
noncomputable abbrev qE4 : ℝ := 5592793 / 134217728
noncomputable abbrev qE5 : ℝ := 280819 / 33554432
noncomputable abbrev qE6 : ℝ := 11811927 / 8589934592

/-- `1 + T` less the Taylor polynomial of degree 9 of `e^R + W·e^-R`, in exact arithmetic. -/
noncomputable def shRes (R W : ℝ) : ℝ :=
  (1 + W) * R ^ 2 * ((qE2 - 1 / 2) + R ^ 2 * ((qE4 - 1 / 24) + R ^ 2 * ((qE6 - 1 / 720) -
    R ^ 2 / 40320))) +
  (1 - W) * R ^ 3 * ((qE3 - 1 / 6) + R ^ 2 * ((qE5 - 1 / 120) - R ^ 2 * (1 / 5040 +
    R ^ 2 / 362880)))

/-- The relative move of `e^R` under the reduction's error. -/
noncomputable def shDel : ℝ := 1 / 2 ^ 26 + 1 / 2 ^ 45

/-- The kernel's error bound `c`. -/
noncomputable def shC : ℝ := 299 / 100 / 2 ^ 24

/-- **The certificate** at `R`, `W`. -/
def ShCert (R W : ℝ) : Prop :=
  shKE qE2 qE3 qE4 qE5 qE6 R W (u * |1 + W| + η) (u * |1 - W| + η) + |shRes R W| +
      (1 + |W|) / 2 ^ 36 + (Real.exp R + |W| * Real.exp (-R)) * shDel + 1 / 2 ^ 148 ≤
    shC * (Real.exp R + W * Real.exp (-R) - (Real.exp R + |W| * Real.exp (-R)) * shDel -
      1 / 2 ^ 148)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- `cosh`, `n = 0`. -/
theorem certC0 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000), ShCert R 1 := by
  intro R hR
  simp only [ShCert, shKE, shECPS, shEQO, shEX, shES, shET1, shE35, shEV, shECMR, shEG, fe, fx,
    u, η, shRes, shDel, shC]
  interval (precision := 128) (degree := 20) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- `cosh`, `n = 1`. -/
theorem certC1 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000), ShCert R (1 / 4) := by
  intro R hR
  simp only [ShCert, shKE, shECPS, shEQO, shEX, shES, shET1, shE35, shEV, shECMR, shEG, fe, fx,
    u, η, shRes, shDel, shC]
  interval (precision := 128) (degree := 20) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- `cosh`, `2 ≤ n ≤ 11`. -/
theorem certC2 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
    ∀ W ∈ Set.Icc (1 / 2 ^ 22 : ℝ) (1 / 16), ShCert R W := by
  intro R hR W hW
  simp only [ShCert, shKE, shECPS, shEQO, shEX, shES, shET1, shE35, shEV, shECMR, shEG, fe, fx,
    u, η, shRes, shDel, shC]
  interval (precision := 128) (degree := 20) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- `cosh`, `n ≥ 12`. -/
theorem certC3 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
    ∀ W ∈ Set.Icc (-1 / 2 ^ 148 : ℝ) (1 / 2 ^ 23), ShCert R W := by
  intro R hR W hW
  simp only [ShCert, shKE, shECPS, shEQO, shEX, shES, shET1, shE35, shEV, shECMR, shEG, fe, fx,
    u, η, shRes, shDel, shC]
  interval (precision := 128) (degree := 20) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- `sinh`, `n = 2` (from `|x| ≥ 1.25`). -/
theorem certS2 : ∀ R ∈ Set.Icc (-1364 / 10000 : ℝ) (1733 / 5000), ShCert R (-1 / 16) := by
  intro R hR
  simp only [ShCert, shKE, shECPS, shEQO, shEX, shES, shET1, shE35, shEV, shECMR, shEG, fe, fx,
    u, η, shRes, shDel, shC]
  interval (precision := 128) (degree := 20) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- `sinh`, `3 ≤ n ≤ 11`. -/
theorem certS3 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
    ∀ W ∈ Set.Icc (-1 / 64 : ℝ) (-1 / 2 ^ 22), ShCert R W := by
  intro R hR W hW
  simp only [ShCert, shKE, shECPS, shEQO, shEX, shES, shET1, shE35, shEV, shECMR, shEG, fe, fx,
    u, η, shRes, shDel, shC]
  interval (precision := 128) (degree := 20) (depth := 20)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
/-- `sinh`, `n ≥ 12`. -/
theorem certS4 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
    ∀ W ∈ Set.Icc (-1 / 2 ^ 23 : ℝ) (1 / 2 ^ 148), ShCert R W := by
  intro R hR W hW
  simp only [ShCert, shKE, shECPS, shEQO, shEX, shES, shET1, shE35, shEV, shECMR, shEG, fe, fx,
    u, η, shRes, shDel, shC]
  interval (precision := 128) (degree := 20) (depth := 20)

end Mathri.Sinh
