/-
The `ctanhf` and `ctanh` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Tanh.Spec

@[expose] public section

namespace Mathri.Complex.Tanh

def ctanhf : CFamily IR.Fn2I where
  name := "ctanhf"
  promise f p := Spec32 f.run p
  weaken h hmn := h.mono hmn
  doc := "for all finite binary32 x and y, each part of mathri_ctanhf_peN(x + iy) is within 2^N ulp
   of that part of tanh(x + iy), and a part of the argument that is +-0 is returned as it is; for
   x = +-inf the result is +-1 and a zero with the sign of sin(2y); NaN and an infinite y give NaN
   in the other parts (ISO C Annex G)."

def ctanh : CFamily IR.Fn2DI where
  name := "ctanh"
  promise f p := Spec64 f.run p
  weaken h hmn := h.mono hmn
  doc := "for all finite binary64 x and y, each part of mathri_ctanh_peN(x + iy) is within 2^N ulp
   of that part of tanh(x + iy), and a part of the argument that is +-0 is returned as it is; for
   x = +-inf the result is +-1 and a zero with the sign of sin(2y); NaN and an infinite y give NaN
   in the other parts (ISO C Annex G)."

end Mathri.Complex.Tanh
