/-
Chunk 1 of the hard cases of `mathri_acoshf_in` (`Mathri.Asinh.F32.IN.Hard`).
-/
module

public import Mathri.Asinh.F32.IN.Hard

@[expose] public section

namespace Mathri.Asinh

open Mathri.Sin

set_option maxRecDepth 100000 in
theorem acoshHard1 : (chunk 26 1 Mathri.TMD.acoshfInHard).all
    (hardAt acoshHardF) = true := by
  decide +kernel

end Mathri.Asinh
