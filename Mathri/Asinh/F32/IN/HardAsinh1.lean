/-
Chunk 1 of the hard cases of `mathri_asinhf_in` (`Mathri.Asinh.F32.IN.Hard`).
-/
import Mathri.Asinh.F32.IN.Hard

namespace Mathri.Asinh

open Mathri.Sin
open Mathri.F32 (signHard)

set_option maxRecDepth 100000 in
theorem asinhHard1 : (chunk 27 1 (signHard true Mathri.TMD.asinhfInHard)).all
    (hardAt asinhHardF) = true := by
  decide +kernel

end Mathri.Asinh
