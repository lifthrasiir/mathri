/-
The `catanhf` and `catanh` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Atanh.Spec

@[expose] public section

namespace Mathri.Complex.Atanh

def catanhf : CFamily IR.Fn2I where
  name := "catanhf"
  promise f p := Spec32 f.run p
  weaken h hmn := h.mono hmn
  doc := "for all finite binary32 x and y, each part of mathri_catanhf_peN(x + iy) is within 2^N
   ulp of that part of atanh(x + iy), whose cuts are y = +-0 with |x| > 1 (there the sign of y says
   the side), and a zero part of the result has the sign of that part of the argument;
   catanh(+-1 +- i0) is +-inf +- i0 with divide-by-zero; an infinite part gives +-0 +- i pi/2; NaN
   as in ISO C Annex G."

def catanh : CFamily IR.Fn2DI where
  name := "catanh"
  promise f p := Spec64 f.run p
  weaken h hmn := h.mono hmn
  doc := "for all finite binary64 x and y, each part of mathri_catanh_peN(x + iy) is within 2^N
   ulp of that part of atanh(x + iy), whose cuts are y = +-0 with |x| > 1 (there the sign of y says
   the side), and a zero part of the result has the sign of that part of the argument;
   catanh(+-1 +- i0) is +-inf +- i0 with divide-by-zero; an infinite part gives +-0 +- i pi/2; NaN
   as in ISO C Annex G."

end Mathri.Complex.Atanh
