/-
The `cexpf` and `cexp` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Exp.Spec

@[expose] public section

namespace Mathri.Complex.Exp

open Mathri.IR

def cexpf : CFamily Fn2I where
  name := "cexpf"
  promise f p := CexpSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_cexpf_peN(z) is within 2^N ulp of the part of
   e^z, or the infinity of its sign where a value that near is beyond the largest finite one;
   the special values are those of ISO C23, G.6.3.1."

def cexp : CFamily Fn2DI where
  name := "cexp"
  promise f p := CexpSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_cexp_peN(z) is within 2^N ulp of the part of
   e^z, or the infinity of its sign where a value that near is beyond the largest finite one;
   the special values are those of ISO C23, G.6.3.1."

end Mathri.Complex.Exp
