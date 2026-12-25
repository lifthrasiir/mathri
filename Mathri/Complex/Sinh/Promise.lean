/-
The `csinhf`, `ccoshf`, `csinh` and `ccosh` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Sinh.Spec

@[expose] public section

namespace Mathri.Complex.Sinh

open Mathri.IR

def csinhf : CFamily Fn2I where
  name := "csinhf"
  promise f p := CsinhSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_csinhf_peN(z) is within 2^N ulp of the part of
   sinh(z), or the infinity of its sign where a value that near is beyond the largest finite one;
   the special values are those of ISO C23, G.6.2.5."

def ccoshf : CFamily Fn2I where
  name := "ccoshf"
  promise f p := CcoshSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_ccoshf_peN(z) is within 2^N ulp of the part of
   cosh(z), or the infinity of its sign where a value that near is beyond the largest finite one;
   the special values are those of ISO C23, G.6.2.4."

def csinh : CFamily Fn2DI where
  name := "csinh"
  promise f p := CsinhSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_csinh_peN(z) is within 2^N ulp of the part of
   sinh(z), or the infinity of its sign where a value that near is beyond the largest finite one;
   the special values are those of ISO C23, G.6.2.5."

def ccosh : CFamily Fn2DI where
  name := "ccosh"
  promise f p := CcoshSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_ccosh_peN(z) is within 2^N ulp of the part of
   cosh(z), or the infinity of its sign where a value that near is beyond the largest finite one;
   the special values are those of ISO C23, G.6.2.4."

end Mathri.Complex.Sinh
