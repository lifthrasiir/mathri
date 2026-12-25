/-
The `ctgammaf` and `ctgamma` families: `Γ(z)`, each part within `2^N·(1 + κ)` ulp of the modulus
(`Mathri.Complex.Tgamma.CtgammaSpec64`; `Mathri.Complex.Tgamma.CtgammaSpec32` is stronger).
-/
module

public import Mathri.Complex.Tgamma.Spec
public import Mathri.Complex.Word

@[expose] public section

namespace Mathri.Complex.Tgamma

open Mathri.IR

def ctgammaf : CFamily Fn2I where
  name := "ctgammaf"
  promise f p := CtgammaSpec32 f.run p
  weaken h hmn := h.mono hmn
  doc := "for finite z = x + iy other than 0 and the negative integers with K = |z| * |log(z)| <=
   2^40, each part of mathri_ctgammaf_pnNk(z) is within 2^N + K * 2^-20 ulp of the modulus of
   Gamma(z), hence within 2^N * (1 + K), or is an infinity where a value that near is beyond the
   largest finite one; nothing is promised for a larger K. For y = +-0 the imaginary part is y, for
   x = +inf too; there x = +-0 gives +-inf + i NaN (divide-by-zero), and a negative integer or -inf
   gives NaN + i NaN. Otherwise x = -inf, and y = +-inf with a finite x, give +0 + i0, x = +inf with a
   finite y gives +inf + i NaN, and +inf +- i inf or any other NaN gives NaN + i NaN."

def ctgamma : CFamily Fn2DI where
  name := "ctgamma"
  promise f p := CtgammaSpec64 f.run p
  weaken h hmn := h.mono hmn
  doc := "for finite z = x + iy other than 0 and the negative integers with K = |z| * |log(z)| <=
   2^40, each part of mathri_ctgamma_pnNk(z) is within 2^N * (1 + K) ulp of the modulus of Gamma(z),
   or is an infinity where a value that near is beyond the largest finite one; nothing is promised
   for a larger K. For y = +-0 the real part is Gamma(x) correctly rounded to nearest-even and the
   imaginary part is y, for x = +inf too; there x = +-0 gives +-inf + i NaN (divide-by-zero), and a
   negative integer or -inf gives NaN + i NaN. Otherwise x = -inf, and y = +-inf with a finite x,
   give +0 + i0, x = +inf with a finite y gives +inf + i NaN, and +inf +- i inf or any other NaN
   gives NaN + i NaN."

end Mathri.Complex.Tgamma
