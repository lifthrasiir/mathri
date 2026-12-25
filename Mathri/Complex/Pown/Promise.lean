/-
The `cpownf` and `cpown` families: `z^n`, each part within `2^N·(1 + κ)` ulp of the modulus
(`Mathri.Complex.Pow.CpownSpec64`; `Mathri.Complex.Pow.CpownSpec32` is stronger).
-/
module

public import Mathri.Complex.Pow.Spec

@[expose] public section

namespace Mathri.Complex.Pown

open Mathri.IR
open Mathri.Complex.Pow (CpownSpec32 CpownSpec64)

def cpownf : CFamily Fn3NI where
  name := "cpownf"
  promise f p := CpownSpec32 false f.run p
  weaken h hmn := h.mono hmn
  doc := "for finite arguments with z != 0 and K = |n| * |log(z)| <= 2^40, each part of
   mathri_cpownf_pnNk(z, n) is within 2^N + K * 2^-20 ulp of the modulus of z^n = exp(n * log(z)),
   hence within 2^N * (1 + K), or is the infinity of its sign where a value that near is beyond the
   largest finite one; the logarithm is the principal one, and on the negative real axis the sign of
   a zero imaginary part says the side; nothing is promised for a larger K. n = 0 gives 1 + i0 for
   every z, a NaN too, and n = 1 gives z; otherwise z = 0 gives +0 + i0 for n > 0 and inf + i NaN for
   n < 0 (divide-by-zero), an infinite z the reverse, both NaN + i NaN for n = 0, and any other
   infinity or NaN gives NaN + i NaN."

def cpown : CFamily Fn3NDI where
  name := "cpown"
  promise f p := CpownSpec64 false f.run p
  weaken h hmn := h.mono hmn
  doc := "for finite arguments with z != 0 and K = |n| * |log(z)| <= 2^40, each part of mathri_cpown_pnNk(z,
   n) is within 2^N * (1 + K) ulp of the modulus of z^n = exp(n * log(z)), or is the infinity of its
   sign where a value that near is beyond the largest finite one; the logarithm is the principal one,
   and on the negative real axis the sign of a zero imaginary part says the side; nothing is promised
   for a larger K. n = 0 gives 1 + i0 for every z, a NaN too, and n = 1 gives z; otherwise z = 0
   gives +0 + i0 for n > 0 and inf + i NaN for n < 0 (divide-by-zero), an infinite z the reverse,
   both NaN + i NaN for n = 0, and any other infinity or NaN gives NaN + i NaN."

end Mathri.Complex.Pown
