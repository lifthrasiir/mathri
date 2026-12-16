/-
The certificates of the binary32 `tanhf_p3`, checked by `interval` on each range of `r` and
`m = 2^-n` the reduction gives: the bound `dvT` of `Mathri.Sinh.tanh_div` stays below
`7·2^-24·v + 2^-149` for the least value `v` of `(e^ρ - m)/(e^ρ + m)`.

`E0` bounds both `|X - e^R|` (`X = s·q + r + 1`: product, polynomial and Taylor remainder) and
`|e^ρ - e^R|` (`δ`, the reduction); `K` and `Kh` bound `X` and `e^ρ`.
-/
module

public import Mathri.Sinh.F32.P3.Kernel
public import Mathri.Sinh.F32.P3.Div
public import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32

/-- The Taylor remainder of `e^R` at degree 9. -/
noncomputable def thTau (R : ℝ) : ℝ := |R| ^ 10 / 1814400

section
variable (R M ecm ecp δ : ℝ)

noncomputable def thE0 : ℝ := thEP R + |thRes R| + thTau R + Real.exp R * δ
noncomputable def thK : ℝ := Real.exp R - thE0 R δ
noncomputable def thKh : ℝ := Real.exp R + thE0 R δ

/-- The certificate. -/
def ThCert : Prop :=
  1 / 2 ^ 13 ≤ thK R δ - M - thEA R (1 - M) ecm ∧ 1 / 2 ≤ dvBmin M (thEA R (1 + M) ecp) (thK R δ) ∧
    dvT M (thE0 R δ) (thEA R (1 - M) ecm) (thEA R (1 + M) ecp) (thK R δ) (thKh R δ) ≤
      7 / 2 ^ 24 * ((thK R δ - M) / (thK R δ + M)) + 1 / 2 ^ 149

end


set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The unfolded parts of the certificates. -/
macro "th_unfold" : tactic => `(tactic| simp only [ThCert, dvT, dvEn, dvAmax, dvBmax, dvBmin, thE0,
  thK, thKh, thEA, thEP, thEQ, thE1, thE2, thE3, shES, thQ, fe, fx, u, η, thRes, thTau, shDel])

macro "th_iv" : tactic =>
  `(tactic| interval (precision := 80) (degree := 10) (depth := 20))

/-- `n = 0`: `m = 1`, `r = 2|x|` exactly, `1 ∓ m` exact. -/
theorem thCert0 : ∀ R ∈ Set.Icc (1 / 2048 : ℝ) (1733 / 5000), ThCert R 1 0 0 0 := by
  intro R hR
  refine ⟨?_, ?_, ?_⟩ <;> th_unfold <;> th_iv

/-- `n = 1`. -/
theorem thCert1 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000), ThCert R (1 / 2) 0 0 shDel := by
  intro R hR
  refine ⟨?_, ?_, ?_⟩ <;> th_unfold <;> th_iv

end Mathri.Sinh
