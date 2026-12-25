/-
The `csqrtf` and `csqrt` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Sqrt.Spec

@[expose] public section

namespace Mathri.Complex.Sqrt

open Mathri.IR

def csqrtf : CFamily Fn2I where
  name := "csqrtf"
  promise f p := CsqrtSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_csqrtf_peN(z) is within 2^N ulp of the part of
   the principal square root of z; on the cut along the negative real axis the sign of a zero
   imaginary part says the side; the special values are those of ISO C23, G.6.4.2."

def csqrt : CFamily Fn2DI where
  name := "csqrt"
  promise f p := CsqrtSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_csqrt_peN(z) is within 2^N ulp of the part of
   the principal square root of z; on the cut along the negative real axis the sign of a zero
   imaginary part says the side; the special values are those of ISO C23, G.6.4.2."

end Mathri.Complex.Sqrt
