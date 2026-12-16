/-
The certificates of the binary32 `tanhf_p3` for `24 ≤ n ≤ 29` (`Mathri.Sinh.ThCert`, in
`Mathri.Sinh.F32.P3.Bound`), apart so that they compile in parallel.
-/
module

public import Mathri.Sinh.F32.P3.Bound

@[expose] public section

namespace Mathri.Sinh

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- `n = 24`: `1 - m` exact, `1 + m` within `m`. -/
theorem thCert4 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
    ThCert R (1 / 2 ^ 24) 0 (1 / 2 ^ 24) shDel := by
  intro R hR
  refine ⟨?_, ?_, ?_⟩ <;> th_unfold <;> th_iv

/-- `25 ≤ n ≤ 29`: `1 ∓ m` within `m`. -/
theorem thCert5 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
    ∀ M ∈ Set.Icc (1 / 2 ^ 29 : ℝ) (1 / 2 ^ 25), ThCert R M M M shDel := by
  intro R hR M hM
  refine ⟨?_, ?_, ?_⟩ <;> th_unfold <;> th_iv

end Mathri.Sinh
