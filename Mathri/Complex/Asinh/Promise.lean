/-
The families of `casinh` and `cacosh`, and of `casinhf` and `cacoshf` (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Asinh.Spec

@[expose] public section

namespace Mathri.Complex.Asinh

open Mathri.IR

def casinhf : CFamily Fn2I where
  name := "casinhf"
  promise f p := CasinhSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_casinhf_peN(z) is within 2^N ulp of the part of
   arsinh(z); on the cuts along the imaginary axis beyond +-i the sign of a zero real part says the
   side; the special values are those of ISO C23, G.6.3.2."

def cacoshf : CFamily Fn2I where
  name := "cacoshf"
  promise f p := CacoshSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_cacoshf_peN(z) is within 2^N ulp of the part of
   arcosh(z); on the cut along the real axis below 1 the sign of a zero imaginary part says the
   side; the special values are those of ISO C23, G.6.3.1."

def casinh : CFamily Fn2DI where
  name := "casinh"
  promise f p := CasinhSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_casinh_peN(z) is within 2^N ulp of the part of
   arsinh(z); on the cuts along the imaginary axis beyond +-i the sign of a zero real part says the
   side; the special values are those of ISO C23, G.6.3.2."

def cacosh : CFamily Fn2DI where
  name := "cacosh"
  promise f p := CacoshSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_cacosh_peN(z) is within 2^N ulp of the part of
   arcosh(z); on the cut along the real axis below 1 the sign of a zero imaginary part says the
   side; the special values are those of ISO C23, G.6.3.1."

end Mathri.Complex.Asinh
