/-
The `cpowrf` and `cpowr` families: `z^w`, a NaN where `cpow` gives 1 for `w = 0`
and a `z` that is 0, infinite or NaN; each part within `2^N·(1 + κ)` ulp of the modulus
(`Mathri.Complex.Pow.CpowSpec64`; `Mathri.Complex.Pow.CpowSpec32` is stronger).
-/
module

public import Mathri.Complex.Pow.Spec

@[expose] public section

namespace Mathri.Complex.Powr

open Mathri.IR
open Mathri.Complex.Pow (CpowSpec32 CpowSpec64)

def cpowrf : CFamily Fn4I where
  name := "cpowrf"
  promise f p := CpowSpec32 true f.run p
  weaken h hmn := h.mono hmn
  doc := "for finite arguments with z != 0 and K = |w| * |log(z)| <= 2^40, each part of
   mathri_cpowrf_pnNk(z, w) is within 2^N + K * 2^-20 ulp of the modulus of z^w = exp(w * log(z)),
   hence within 2^N * (1 + K), or is the infinity of its sign where a value that near is beyond the
   largest finite one; the logarithm is the principal one, and on the negative real axis the sign of
   a zero imaginary part says the side; nothing is promised for a larger K. w = 0 gives 1 + i0 for a
   finite z != 0 and NaN + i NaN for any other; otherwise z = 0 gives +0 + i0 for Re w > 0 and inf +
   i NaN for Re w < 0 (divide-by-zero), an infinite z the reverse, both NaN + i NaN for Re w = 0, and
   any other infinity or NaN gives NaN + i NaN."

def cpowr : CFamily Fn4DI where
  name := "cpowr"
  promise f p := CpowSpec64 true f.run p
  weaken h hmn := h.mono hmn
  doc := "for finite arguments with z != 0 and K = |w| * |log(z)| <= 2^40, each part of mathri_cpowr_pnNk(z,
   w) is within 2^N * (1 + K) ulp of the modulus of z^w = exp(w * log(z)), or is the infinity of its
   sign where a value that near is beyond the largest finite one; the logarithm is the principal one,
   and on the negative real axis the sign of a zero imaginary part says the side; nothing is promised
   for a larger K. w = 0 gives 1 + i0 for a finite z != 0 and NaN + i NaN for any other; otherwise z
   = 0 gives +0 + i0 for Re w > 0 and inf + i NaN for Re w < 0 (divide-by-zero), an infinite z the
   reverse, both NaN + i NaN for Re w = 0, and any other infinity or NaN gives NaN + i NaN."

end Mathri.Complex.Powr
