/-
The `cexp10f` and `cexp10` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Exp2.Spec

@[expose] public section

namespace Mathri.Complex.Exp10

open Mathri.IR

def cexp10f : CFamily Fn2I where
  name := "cexp10f"
  promise f p := Mathri.Complex.Exp2.CexpBSpec32 10 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_cexp10f_peN(z) is within 2^N ulp of the part of
   10^z = e^(z log 10), or the infinity of its sign where a value that near is beyond the largest
   finite one; the special values are those of cexp (ISO C23, G.6.3.1) at z log 10."

def cexp10 : CFamily Fn2DI where
  name := "cexp10"
  promise f p := Mathri.Complex.Exp2.CexpBSpec64 10 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_cexp10_peN(z) is within 2^N ulp of the part of
   10^z = e^(z log 10), or the infinity of its sign where a value that near is beyond the largest
   finite one; the special values are those of cexp (ISO C23, G.6.3.1) at z log 10."

end Mathri.Complex.Exp10
