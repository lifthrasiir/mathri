/-
The obligations of the data of the binary64 `atan`/`asin`/`acos` accurate path
(`Mathri.Atan.ArcAccData`): the seeds' relative errors on their intervals, `Q` the floors of
`2^24/(t + 1025)`, the table `T` and the constants within a unit of fixed point of their values.
-/
module

public import Mathri.Atan.F64.CR.Acc
public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

/-- The obligations of an instance (proved for the generated data by the kernel's checks). -/
structure ArcAccInst (D : ArcAccData) : Prop where
  lenSD : D.SD.length = 1024
  lenRD : D.RD.length = 1024
  lenQ : D.Q.length = 1024
  lenT : D.T.length = 256
  lenC : D.C.length = 11
  /-- `SD[i]·2^-12·√z` is within `1/950` of `1` on `z ∈ [i/1024, (i+1)/1024]`, `256 ≤ i < 1024`
  (the product increases with `z`, so the ends suffice). -/
  sd : ∀ i, 256 ≤ i → i < 1024 →
    (1 - 1 / 950 : ℝ) ^ 2 * 2 ^ 24 ≤ (D.SD.getD i 0 : ℝ) ^ 2 * (i / 1024) ∧
    (D.SD.getD i 0 : ℝ) ^ 2 * ((i + 1) / 1024) ≤ (1 + 1 / 950 : ℝ) ^ 2 * 2 ^ 24
  /-- `RD[i]·2^-12·z` is within `1/500` of `1` on the same intervals. -/
  rd : ∀ i, 256 ≤ i → i < 1024 →
    (1 - 1 / 500 : ℝ) * 2 ^ 12 ≤ (D.RD.getD i 0 : ℝ) * (i / 1024) ∧
    (D.RD.getD i 0 : ℝ) * ((i + 1) / 1024) ≤ (1 + 1 / 500 : ℝ) * 2 ^ 12
  /-- `Q[t] = ⌊2^24/(t + 1025)⌋`. -/
  q : ∀ t, t < 1024 → D.Q.getD t 0 * (t + 1025) ≤ 2 ^ 24 ∧ 2 ^ 24 < (D.Q.getD t 0 + 1) * (t + 1025)
  /-- `T[j]` within `1` of `arctan(j/128)·F`, `j ≤ 128`. -/
  tab : ∀ j, j ≤ 128 → |(D.T.getD j 0 : ℝ) - Real.arctan (j / 128) * 2 ^ 190| ≤ 1
  /-- `c_{2n+1}` within `1/2` of `F/(2n+1)`, and `c₁ = F`. -/
  coef : ∀ n, n < 11 → |(D.C.getD n 0 : ℝ) - 2 ^ 190 / (2 * n + 1)| ≤ 1 / 2
  c1 : D.C.getD 0 0 = 2 ^ 190
  /-- `PI2` within `1` of `(π/2)·F`. -/
  pi : |(D.PI2 : ℝ) - Real.pi / 2 * 2 ^ 190| ≤ 1

end Mathri.Atan
