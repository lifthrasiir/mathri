/-
The `ccompoundnf` and `ccompoundn` families: `(1 + z)^n`, each part within `2^N·(1 + κ)` ulp of the modulus
(`Mathri.Complex.Pow.CpownSpec64`; `Mathri.Complex.Pow.CpownSpec32` is stronger).
-/
module

public import Mathri.Complex.Pow.Spec

@[expose] public section

namespace Mathri.Complex.Compoundn

open Mathri.IR
open Mathri.Complex.Pow (CpownSpec32 CpownSpec64)

def ccompoundnf : CFamily Fn3NI where
  name := "ccompoundnf"
  promise f p := CpownSpec32 true f.run p
  weaken h hmn := h.mono hmn
  doc := "for finite arguments with 1 + z != 0 and K = |n| * |log(1 + z)| <= 2^40, each part of
   mathri_ccompoundnf_pnNk(z, n) is within 2^N + K * 2^-20 ulp of the modulus of (1 + z)^n = exp(n *
   log(1 + z)), hence within 2^N * (1 + K), or is the infinity of its sign where a value that near is
   beyond the largest finite one; the logarithm is the principal one, and on its cut the sign of a
   zero imaginary part says the side; nothing is promised for a larger K. n = 0 gives 1 + i0 for
   every z, a NaN too; otherwise 1 + z = 0 gives +0 + i0 for n > 0 and inf + i NaN for n < 0
   (divide-by-zero), an infinite z the reverse, both NaN + i NaN for n = 0, and any other infinity or
   NaN gives NaN + i NaN."

def ccompoundn : CFamily Fn3NDI where
  name := "ccompoundn"
  promise f p := CpownSpec64 true f.run p
  weaken h hmn := h.mono hmn
  doc := "for finite arguments with 1 + z != 0 and K = |n| * |log(1 + z)| <= 2^40, each part of
   mathri_ccompoundn_pnNk(z, n) is within 2^N * (1 + K) ulp of the modulus of (1 + z)^n = exp(n *
   log(1 + z)), or is the infinity of its sign where a value that near is beyond the largest finite
   one; the logarithm is the principal one, and on its cut the sign of a zero imaginary part says the
   side; nothing is promised for a larger K. n = 0 gives 1 + i0 for every z, a NaN too; otherwise 1 +
   z = 0 gives +0 + i0 for n > 0 and inf + i NaN for n < 0 (divide-by-zero), an infinite z the
   reverse, both NaN + i NaN for n = 0, and any other infinity or NaN gives NaN + i NaN."

end Mathri.Complex.Compoundn
