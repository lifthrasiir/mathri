/-
The `cexp2f` and `cexp2` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Exp2.Spec

@[expose] public section

namespace Mathri.Complex.Exp2

open Mathri.IR

def cexp2f : CFamily Fn2I where
  name := "cexp2f"
  promise f p := Mathri.Complex.Exp2.CexpBSpec32 2 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_cexp2f_peN(z) is within 2^N ulp of the part of
   2^z = e^(z log 2), or the infinity of its sign where a value that near is beyond the largest
   finite one; the special values are those of cexp (ISO C23, G.6.3.1) at z log 2."

def cexp2 : CFamily Fn2DI where
  name := "cexp2"
  promise f p := Mathri.Complex.Exp2.CexpBSpec64 2 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_cexp2_peN(z) is within 2^N ulp of the part of
   2^z = e^(z log 2), or the infinity of its sign where a value that near is beyond the largest
   finite one; the special values are those of cexp (ISO C23, G.6.3.1) at z log 2."

end Mathri.Complex.Exp2
