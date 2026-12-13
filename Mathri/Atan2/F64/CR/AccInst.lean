/-
The obligations of the data of the binary64 `atan2` accurate path (`Mathri.Atan2.A2AccData`): the
seeds `RD` and the table `Q` as for the binary64 `atan` (`Mathri.Atan.ArcAccInst`), `T[j]` within
`3/4` of `arctan(j/128)·F` (so `T[0] = 0`) and `PI2` within `1` of `(π/2)·F`; and the
coefficients `bC`, which are definitions.
-/
module

public import Mathri.Atan2.F64.CR.Acc
public import Mathri.Atan.F64.CR.AccInst

@[expose] public section

namespace Mathri.Atan2

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The obligations of an instance (proved for the generated data by the kernel's checks). -/
structure A2AccInst (D : A2AccData) : Prop where
  /-- `RD[i]·2^-12·z` is within `1/500` of `1` on `z ∈ [i/1024, (i+1)/1024]`, `256 ≤ i < 1024`. -/
  rd : ∀ i, 256 ≤ i → i < 1024 →
    (1 - 1 / 500 : ℝ) * 2 ^ 12 ≤ (D.RD.getD i 0 : ℝ) * (i / 1024) ∧
    (D.RD.getD i 0 : ℝ) * ((i + 1) / 1024) ≤ (1 + 1 / 500 : ℝ) * 2 ^ 12
  /-- `Q[t] = ⌊2^24/(t + 1025)⌋`. -/
  q : ∀ t, t < 1024 → D.Q.getD t 0 * (t + 1025) ≤ 2 ^ 24 ∧ 2 ^ 24 < (D.Q.getD t 0 + 1) * (t + 1025)
  /-- `T[j]` within `3/4` of `arctan(j/128)·F`, `j ≤ 128`. -/
  tab : ∀ j, j ≤ 128 → |(D.T.getD j 0 : ℝ) - Real.arctan (j / 128) * 2 ^ 254| ≤ 3 / 4
  /-- `PI2` within `1` of `(π/2)·F`. -/
  pi : |(D.PI2 : ℝ) - Real.pi / 2 * 2 ^ 254| ≤ 1

/-- `RD` and `Q` from an instance of the binary64 `atan`'s data. -/
theorem A2AccInst.of_arc {E : Mathri.Atan.ArcAccData} (hE : Mathri.Atan.ArcAccInst E)
    {D : A2AccData} (hRD : D.RD = E.RD) (hQ : D.Q = E.Q)
    (htab : ∀ j, j ≤ 128 → |(D.T.getD j 0 : ℝ) - Real.arctan (j / 128) * 2 ^ 254| ≤ 3 / 4)
    (hpi : |(D.PI2 : ℝ) - Real.pi / 2 * 2 ^ 254| ≤ 1) : A2AccInst D :=
  ⟨fun i h0 h1 => hRD ▸ hE.rd i h0 h1, fun t h => hQ ▸ hE.q t h, htab, hpi⟩

/-- `T[0] = 0`. -/
theorem A2AccInst.t0 {D : A2AccData} (hD : A2AccInst D) : D.T.getD 0 0 = 0 := by
  have h := hD.tab 0 (by norm_num)
  simp only [Nat.cast_zero, zero_div, Real.arctan_zero, zero_mul, sub_zero] at h
  have : (D.T.getD 0 0 : ℝ) < 1 := by
    have := (abs_le.1 h).2; linarith only [this]
  exact_mod_cast Nat.lt_one_iff.mp (by exact_mod_cast this)

/-- The coefficients: `c_{2n+1}` within `1/2` of `F/(2n + 1)`, `n < 18`, and `c₁ = F`. -/
theorem bC_len : bC.length = 18 := by simp [bC]

private theorem bC_c1 : bC.getD 0 0 = 2 ^ 254 := by decide +kernel

theorem bC_coef (n : ℕ) (hn : n < 18) : |(bC.getD n 0 : ℝ) - 2 ^ 254 / (2 * n + 1)| ≤ 1 / 2 := by
  have e : bC.getD n 0 = (2 * bF + (2 * n + 1)) / (2 * (2 * n + 1)) := by
    simp [bC, List.getD_eq_getElem?_getD, hn]
  rw [e]
  have hk : 0 < 2 * (2 * n + 1) := by omega
  have h1 := Nat.div_mul_le_self (2 * bF + (2 * n + 1)) (2 * (2 * n + 1))
  have h2 := Nat.lt_div_mul_add (a := 2 * bF + (2 * n + 1)) hk
  generalize (2 * bF + (2 * n + 1)) / (2 * (2 * n + 1)) = c at h1 h2
  have h1' : (c : ℝ) * (2 * (2 * n + 1)) ≤ 2 * 2 ^ 254 + (2 * n + 1) := by
    exact_mod_cast h1
  have h2' : (2 * 2 ^ 254 + (2 * n + 1) : ℝ) < c * (2 * (2 * n + 1)) + 2 * (2 * n + 1) := by
    exact_mod_cast h2
  have hk' : (0 : ℝ) < 2 * n + 1 := by positivity
  have l : 2 ^ 254 / (2 * n + 1) ≤ (c : ℝ) + 1 / 2 := by
    rw [div_le_iff₀ hk']; linarith only [h2']
  have u : (c : ℝ) - 1 / 2 ≤ 2 ^ 254 / (2 * n + 1) := by
    rw [le_div_iff₀ hk']; linarith only [h1']
  rw [abs_le]; constructor <;> linarith only [l, u]

end Mathri.Atan2
