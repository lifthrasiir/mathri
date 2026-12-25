/-
The `clog10f` and `clog10` families: `log(z)/log(10)`, each part within `2^p` ulp
(`Mathri.Complex.Log.CLogSpec32`, `CLogSpec64`).
-/
module

public import Mathri.Complex.Log.Spec

@[expose] public section

namespace Mathri.Complex.Log10

def clog10f : CFamily IR.Fn2I where
  name := "clog10f"
  promise f p := Log.CLogSpec32 false (Real.log 10) f.run p
  weaken := Log.CLogSpec32.mono
  doc := "for every finite z = x + iy off the pole, the real and the imaginary part of
   mathri_clog10f_peN(z) are each within 2^N ulp of the part of log(z)/log(10), with the imaginary part
   in [-pi, pi]/log(10): for z on the negative real axis, +0 for y is on the upper side of the branch cut and -0 on
   the lower. special values after clog's in ISO C Annex G: +0 +- i0 give -inf +- i0, -0 +- i0 give -inf +- i pi/log(10)
   (divide-by-zero); an infinite part gives a real part +inf and the imaginary part of its
   direction, a multiple of pi/4/log(10); any other NaN gives NaN + i NaN."

def clog10 : CFamily IR.Fn2DI where
  name := "clog10"
  promise f p := Log.CLogSpec64 false (Real.log 10) f.run p
  weaken := Log.CLogSpec64.mono
  doc := "for every finite z = x + iy off the pole, the real and the imaginary part of
   mathri_clog10_peN(z) are each within 2^N ulp of the part of log(z)/log(10), with the imaginary part
   in [-pi, pi]/log(10): for z on the negative real axis, +0 for y is on the upper side of the branch cut and -0 on
   the lower. special values after clog's in ISO C Annex G: +0 +- i0 give -inf +- i0, -0 +- i0 give -inf +- i pi/log(10)
   (divide-by-zero); an infinite part gives a real part +inf and the imaginary part of its
   direction, a multiple of pi/4/log(10); any other NaN gives NaN + i NaN."

end Mathri.Complex.Log10
