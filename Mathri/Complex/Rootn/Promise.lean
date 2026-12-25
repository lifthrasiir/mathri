/-
The `crootnf` and `crootn` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Rootn.Spec

@[expose] public section

namespace Mathri.Complex.Rootn

open Mathri.IR

def crootnf : CFamily Fn3NI where
  name := "crootnf"
  promise f p := CrootnSpec32 f.run p
  weaken h hmn := ⟨fun x y n hx hy hz hn => (h.1 x y n hx hy hz hn).mono hmn, h.2⟩
  doc := "for every finite z != 0 and n != 0, each part of mathri_crootnf_peN(z, n) is within 2^N ulp
   of the part of the principal root z^(1/n), on the negative real axis with the sign of a zero
   imaginary part saying the side, or the infinity of its sign where a value that near is beyond the
   largest finite one; n = 0 gives NaN, z = 0 and n < 0 an infinite real part, and infinities the
   limits of exp(clog(z)/n)."

def crootn : CFamily Fn3NDI where
  name := "crootn"
  promise f p := CrootnSpec64 f.run p
  weaken h hmn := ⟨fun x y n hx hy hz hn => (h.1 x y n hx hy hz hn).mono hmn, h.2⟩
  doc := "for every finite z != 0 and n != 0, each part of mathri_crootn_peN(z, n) is within 2^N ulp
   of the part of the principal root z^(1/n), on the negative real axis with the sign of a zero
   imaginary part saying the side, or the infinity of its sign where a value that near is beyond the
   largest finite one; n = 0 gives NaN, z = 0 and n < 0 an infinite real part, and infinities the
   limits of exp(clog(z)/n)."

end Mathri.Complex.Rootn
