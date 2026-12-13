/-
Chunk 3 of the hard cases of `mathri_asinhf_in` (`Mathri.Asinh.F32.IN.Hard`).
-/
module

public import Mathri.Asinh.F32.IN.Hard

@[expose] public section

namespace Mathri.Asinh

open Mathri.Sin
open Mathri.F32 (signHard)

set_option maxRecDepth 100000 in
theorem asinhHard3 : (chunk 27 3 (signHard true Mathri.TMD.asinhfInHard)).all
    (hardAt asinhHardF) = true := by
  decide +kernel

end Mathri.Asinh
