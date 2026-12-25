/-
The `clog10p1f` and `clog10p1` families: `log(1 + z)/log(10)`, each part within `2^p` ulp
(`Mathri.Complex.Log.CLogSpec32`, `CLogSpec64`).
-/
module

public import Mathri.Complex.Log.Spec

@[expose] public section

namespace Mathri.Complex.Log10p1

def clog10p1f : CFamily IR.Fn2I where
  name := "clog10p1f"
  promise f p := Log.CLogSpec32 true (Real.log 10) f.run p
  weaken := Log.CLogSpec32.mono
  doc := "for every finite z = x + iy off the pole, the real and the imaginary part of
   mathri_clog10p1f_peN(z) are each within 2^N ulp of the part of log(1 + z)/log(10), with the imaginary part
   in [-pi, pi]/log(10): for z real below -1, +0 for y is on the upper side of the branch cut and -0 on
   the lower. special values after clog's in ISO C Annex G: -1 +- i0 give -inf +- i0, and +-0 +- i0 give themselves
   (divide-by-zero); an infinite part gives a real part +inf and the imaginary part of its
   direction, a multiple of pi/4/log(10); any other NaN gives NaN + i NaN."

def clog10p1 : CFamily IR.Fn2DI where
  name := "clog10p1"
  promise f p := Log.CLogSpec64 true (Real.log 10) f.run p
  weaken := Log.CLogSpec64.mono
  doc := "for every finite z = x + iy off the pole, the real and the imaginary part of
   mathri_clog10p1_peN(z) are each within 2^N ulp of the part of log(1 + z)/log(10), with the imaginary part
   in [-pi, pi]/log(10): for z real below -1, +0 for y is on the upper side of the branch cut and -0 on
   the lower. special values after clog's in ISO C Annex G: -1 +- i0 give -inf +- i0, and +-0 +- i0 give themselves
   (divide-by-zero); an infinite part gives a real part +inf and the imaginary part of its
   direction, a multiple of pi/4/log(10); any other NaN gives NaN + i NaN."

end Mathri.Complex.Log10p1
