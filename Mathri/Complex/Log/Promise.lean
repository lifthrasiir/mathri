/-
The `clogf` and `clog` families: `log(z)`, each part within `2^p` ulp
(`Mathri.Complex.Log.CLogSpec32`, `CLogSpec64`).
-/
module

public import Mathri.Complex.Log.Spec

@[expose] public section

namespace Mathri.Complex.Log

def clogf : CFamily IR.Fn2I where
  name := "clogf"
  promise f p := Log.CLogSpec32 false 1 f.run p
  weaken := Log.CLogSpec32.mono
  doc := "for every finite z = x + iy off the pole, the real and the imaginary part of
   mathri_clogf_peN(z) are each within 2^N ulp of the part of log(z), with the imaginary part
   in [-pi, pi]: for z on the negative real axis, +0 for y is on the upper side of the branch cut and -0 on
   the lower. the special values of ISO C Annex G: +0 +- i0 give -inf +- i0, -0 +- i0 give -inf +- i pi
   (divide-by-zero); an infinite part gives a real part +inf and the imaginary part of its
   direction, a multiple of pi/4; any other NaN gives NaN + i NaN."

def clog : CFamily IR.Fn2DI where
  name := "clog"
  promise f p := Log.CLogSpec64 false 1 f.run p
  weaken := Log.CLogSpec64.mono
  doc := "for every finite z = x + iy off the pole, the real and the imaginary part of
   mathri_clog_peN(z) are each within 2^N ulp of the part of log(z), with the imaginary part
   in [-pi, pi]: for z on the negative real axis, +0 for y is on the upper side of the branch cut and -0 on
   the lower. the special values of ISO C Annex G: +0 +- i0 give -inf +- i0, -0 +- i0 give -inf +- i pi
   (divide-by-zero); an infinite part gives a real part +inf and the imaginary part of its
   direction, a multiple of pi/4; any other NaN gives NaN + i NaN."

end Mathri.Complex.Log
