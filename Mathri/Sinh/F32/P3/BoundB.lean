/-
The certificates of the binary32 `tanhf_p3` for `2 ≤ n ≤ 23` (`Mathri.Sinh.ThCert`, in
`Mathri.Sinh.F32.P3.Bound`), apart so that they compile in parallel.
-/
module

public import Mathri.Sinh.F32.P3.Bound

@[expose] public section

namespace Mathri.Sinh

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- `n = 2`. -/
theorem thCert2 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000), ThCert R (1 / 4) 0 0 shDel := by
  intro R hR
  refine ⟨?_, ?_, ?_⟩ <;> th_unfold <;> th_iv

/-- `3 ≤ n ≤ 23`: `1 ∓ m` exact. -/
theorem thCert3 : ∀ R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000),
    ∀ M ∈ Set.Icc (1 / 2 ^ 23 : ℝ) (1 / 8), ThCert R M 0 0 shDel := by
  intro R hR M hM
  refine ⟨?_, ?_, ?_⟩ <;> th_unfold <;> th_iv

end Mathri.Sinh
