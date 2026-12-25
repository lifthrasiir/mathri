/-
The `ctanpif` and `ctanpi` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Tanpi.Spec

@[expose] public section

namespace Mathri.Complex.Tanpi

def ctanpif : CFamily IR.Fn2I where
  name := "ctanpif"
  promise f p := Spec32 f.run p
  weaken h hmn := h.mono hmn
  doc := "for all finite binary32 x and y but the poles, each part of mathri_ctanpif_peN(x + iy) is
   within 2^N ulp of that part of tan(pi (x + iy)), and a zero where that is exactly 0; at the poles
   x = n + 1/2, y = +-0 it is +inf (n even) or -inf (n odd) and y, with the divide-by-zero flag. A
   part of the argument that is +-0 is returned as it is elsewhere; for y = +-inf the result is a
   zero with the sign of sin(2 pi x) and +-1; NaN and an infinite x give NaN in the other parts (as
   ctanf, ISO C Annex G)."

def ctanpi : CFamily IR.Fn2DI where
  name := "ctanpi"
  promise f p := Spec64 f.run p
  weaken h hmn := h.mono hmn
  doc := "for all finite binary64 x and y but the poles, each part of mathri_ctanpi_peN(x + iy) is
   within 2^N ulp of that part of tan(pi (x + iy)), and a zero where that is exactly 0; at the poles
   x = n + 1/2, y = +-0 it is +inf (n even) or -inf (n odd) and y, with the divide-by-zero flag. A
   part of the argument that is +-0 is returned as it is elsewhere; for y = +-inf the result is a
   zero with the sign of sin(2 pi x) and +-1; NaN and an infinite x give NaN in the other parts (as
   ctan, ISO C Annex G)."

end Mathri.Complex.Tanpi
