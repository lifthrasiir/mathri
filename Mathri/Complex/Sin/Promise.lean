/-
The `csinf`, `ccosf`, `csin` and `ccos` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Sin.Spec

@[expose] public section

namespace Mathri.Complex.Sin

open Mathri.IR

def csinf : CFamily Fn2I where
  name := "csinf"
  promise f p := CsinSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_csinf_peN(z) is within 2^N ulp of the part of
   sin(z), or the infinity of its sign where a value that near is beyond the largest finite one;
   the special values are those ISO C23, G.6 gives -i csinh(iz)."

def ccosf : CFamily Fn2I where
  name := "ccosf"
  promise f p := CcosSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_ccosf_peN(z) is within 2^N ulp of the part of
   cos(z), or the infinity of its sign where a value that near is beyond the largest finite one;
   the special values are those ISO C23, G.6 gives ccosh(iz)."

def csin : CFamily Fn2DI where
  name := "csin"
  promise f p := CsinSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_csin_peN(z) is within 2^N ulp of the part of
   sin(z), or the infinity of its sign where a value that near is beyond the largest finite one;
   the special values are those ISO C23, G.6 gives -i csinh(iz)."

def ccos : CFamily Fn2DI where
  name := "ccos"
  promise f p := CcosSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_ccos_peN(z) is within 2^N ulp of the part of
   cos(z), or the infinity of its sign where a value that near is beyond the largest finite one;
   the special values are those ISO C23, G.6 gives ccosh(iz)."

end Mathri.Complex.Sin
