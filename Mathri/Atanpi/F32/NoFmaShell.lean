/-
The FMA-free `_pN` tiers of `atanpif`, `asinpif` and `acospif`: the shells of
`Mathri.Atanpi.Pn.TierShell` around a binary64 kernel rounded to binary32 by the hardware's
conversion (`R`, `.rnd`), the result times `RN(1/π)` in binary32, so that no binary64 product
(and no FMA) is needed.

`nearK`: a kernel within `c·F` of `F`, rounded by `R` at least as close as `RN`, is within `2^N`
ulp of `F` when `1/2 + 2^25·c ≤ 2^N`: the hypothesis `hk` of `atanpifGK_spec`, `asinpifGK_spec`
and `acospifGK_spec` with `K ax = R (ker ax)`.
-/
module

public import Mathri.Atanpi.F32.TierShell
public import Mathri.F32.LastRnd
import Mathri.F32.NearClose
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Atanpi.Pn

open Mathri.F64 (Fin64)
open FloatLib.Floats

/-- **The kernel of an FMA-free tier**: a binary64 value within `c·F` of `F ∈ [0, 4]` rounded by
`R` is within `2^N` ulp of `F`, `1/2 + 2^25·c ≤ 2^N`. -/
theorem nearK {R : Binary64 → Binary32} (hR : F32.NearLast R) {K : Binary64} {F c : ℝ} {N : ℕ}
    (hK : Fin64 K) (hF0 : 0 ≤ F) (hF4 : F ≤ 4) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hp : 1 / 2 + 2 ^ 25 * c ≤ 2 ^ (N : ℤ)) (hb : |F64.val K - F| ≤ c * F) :
    F32.Fin32 (R K) ∧ |F32.val (R K) - F| ≤ 2 ^ (N : ℤ) * F32.ulp F := by
  have hKa : |F64.val K| ≤ 8 := by
    have h1 := F64.abs_le_of_sub hb
    have k := mul_le_mul hc1 hF4 hF0 zero_le_one
    rw [abs_of_nonneg hF0] at h1; linarith only [h1, hF4, k]
  have hb' : |F64.val K - F| ≤ c * |F| := by rwa [abs_of_nonneg hF0]
  exact hR.close hK (hKa.trans (by norm_num)) hb' hc0 hp

end Mathri.Atanpi.Pn
