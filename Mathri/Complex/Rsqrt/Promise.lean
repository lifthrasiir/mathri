/-
The `crsqrtf` and `crsqrt` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Rsqrt.Spec

@[expose] public section

namespace Mathri.Complex.Rsqrt

open Mathri.IR

def crsqrtf : CFamily Fn2I where
  name := "crsqrtf"
  promise f p := CrsqrtSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy h0 => (h.1 x y hx hy h0).mono hmn, h.2⟩
  doc := "for every finite z other than 0, each part of mathri_crsqrtf_peN(z) is within 2^N ulp of
   the part of the reciprocal of the principal square root of z; on the cut along the negative real
   axis the sign of a zero imaginary part says the side; +-0 +- i0 gives +inf -+ i0 with
   divide-by-zero, an infinite part +0 -+ i0, else a NaN gives NaN + i NaN."

def crsqrt : CFamily Fn2DI where
  name := "crsqrt"
  promise f p := CrsqrtSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy h0 => (h.1 x y hx hy h0).mono hmn, h.2⟩
  doc := "for every finite z other than 0, each part of mathri_crsqrt_peN(z) is within 2^N ulp of
   the part of the reciprocal of the principal square root of z; on the cut along the negative real
   axis the sign of a zero imaginary part says the side; +-0 +- i0 gives +inf -+ i0 with
   divide-by-zero, an infinite part +0 -+ i0, else a NaN gives NaN + i NaN."

end Mathri.Complex.Rsqrt
