/-
The `catanpif` and `catanpi` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Atanpi.Spec

@[expose] public section

namespace Mathri.Complex.Atanpi

def catanpif : CFamily IR.Fn2I where
  name := "catanpif"
  promise f p := Spec32 f.run p
  weaken h hmn := h.mono hmn
  doc := "for all finite binary32 x and y, each part of mathri_catanpif_peN(x + iy) is within 2^N
   ulp of that part of atan(x + iy) / pi, whose cuts are x = +-0 with |y| > 1 (there the sign of x says
   the side), and a zero part of the result has the sign of that part of the argument;
   catanpi(+-0 +- i) is +-0 +- i inf with divide-by-zero; an infinite part gives +-1/2 +- i0; NaN as
   in ISO C Annex G, by catan(z) = -i catanh(iz)."

def catanpi : CFamily IR.Fn2DI where
  name := "catanpi"
  promise f p := Spec64 f.run p
  weaken h hmn := h.mono hmn
  doc := "for all finite binary64 x and y, each part of mathri_catanpi_peN(x + iy) is within 2^N
   ulp of that part of atan(x + iy) / pi, whose cuts are x = +-0 with |y| > 1 (there the sign of x says
   the side), and a zero part of the result has the sign of that part of the argument;
   catanpi(+-0 +- i) is +-0 +- i inf with divide-by-zero; an infinite part gives +-1/2 +- i0; NaN as
   in ISO C Annex G, by catan(z) = -i catanh(iz)."

end Mathri.Complex.Atanpi
