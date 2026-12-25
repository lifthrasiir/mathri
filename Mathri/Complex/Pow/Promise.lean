/-
The `cpowf` and `cpow` families: `z^w`, each part within `2^N·(1 + κ)` ulp of the modulus
(`Mathri.Complex.Pow.CpowSpec64`; `Mathri.Complex.Pow.CpowSpec32` is stronger).
-/
module

public import Mathri.Complex.Pow.Spec

@[expose] public section

namespace Mathri.Complex.Pow

open Mathri.IR

def cpowf : CFamily Fn4I where
  name := "cpowf"
  promise f p := CpowSpec32 false f.run p
  weaken h hmn := h.mono hmn
  doc := "for finite arguments with z != 0 and K = |w| * |log(z)| <= 2^40, each part of mathri_cpowf_pnNk(z,
   w) is within 2^N + K * 2^-20 ulp of the modulus of z^w = exp(w * log(z)), hence within 2^N * (1 +
   K), or is the infinity of its sign where a value that near is beyond the largest finite one; the
   logarithm is the principal one, and on the negative real axis the sign of a zero imaginary part
   says the side; nothing is promised for a larger K. w = 0 gives 1 + i0 for every z, a NaN too;
   otherwise z = 0 gives +0 + i0 for Re w > 0 and inf + i NaN for Re w < 0 (divide-by-zero), an
   infinite z the reverse, both NaN + i NaN for Re w = 0, and any other infinity or NaN gives NaN + i
   NaN."

def cpow : CFamily Fn4DI where
  name := "cpow"
  promise f p := CpowSpec64 false f.run p
  weaken h hmn := h.mono hmn
  doc := "for finite arguments with z != 0 and K = |w| * |log(z)| <= 2^40, each part of mathri_cpow_pnNk(z,
   w) is within 2^N * (1 + K) ulp of the modulus of z^w = exp(w * log(z)), or is the infinity of its
   sign where a value that near is beyond the largest finite one; the logarithm is the principal one,
   and on the negative real axis the sign of a zero imaginary part says the side; nothing is promised
   for a larger K. w = 0 gives 1 + i0 for every z, a NaN too; otherwise z = 0 gives +0 + i0 for Re w
   > 0 and inf + i NaN for Re w < 0 (divide-by-zero), an infinite z the reverse, both NaN + i NaN for
   Re w = 0, and any other infinity or NaN gives NaN + i NaN."

end Mathri.Complex.Pow
