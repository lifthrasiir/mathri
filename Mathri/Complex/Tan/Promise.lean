/-
The `ctanf` and `ctan` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Tan.Spec

@[expose] public section

namespace Mathri.Complex.Tan

def ctanf : CFamily IR.Fn2I where
  name := "ctanf"
  promise f p := Spec32 f.run p
  weaken h hmn := h.mono hmn
  doc := "for all finite binary32 x and y, each part of mathri_ctanf_peN(x + iy) is within 2^N ulp
   of that part of tan(x + iy), and a part of the argument that is +-0 is returned as it is; for
   y = +-inf the result is a zero with the sign of sin(2x) and +-1; NaN and an infinite x give NaN
   in the other parts (ISO C Annex G, by ctan(z) = -i ctanh(iz))."

def ctan : CFamily IR.Fn2DI where
  name := "ctan"
  promise f p := Spec64 f.run p
  weaken h hmn := h.mono hmn
  doc := "for all finite binary64 x and y, each part of mathri_ctan_peN(x + iy) is within 2^N ulp
   of that part of tan(x + iy), and a part of the argument that is +-0 is returned as it is; for
   y = +-inf the result is a zero with the sign of sin(2x) and +-1; NaN and an infinite x give NaN
   in the other parts (ISO C Annex G, by ctan(z) = -i ctanh(iz))."

end Mathri.Complex.Tan
