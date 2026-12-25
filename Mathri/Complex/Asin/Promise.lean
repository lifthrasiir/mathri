/-
The families of `casin`, `cacos`, `casinpi` and `cacospi`, and of `casinf`, `cacosf`, `casinpif` and
`cacospif` (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Asin.Spec

@[expose] public section

namespace Mathri.Complex.Asin

open Mathri.IR

def casinf : CFamily Fn2I where
  name := "casinf"
  promise f p := CasinSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_casinf_peN(z) is within 2^N ulp of the part of
   arcsin(z); on the cuts along the real axis beyond +-1 the sign of a zero imaginary part says the
   side; the special values are those of ISO C23, G.6.3.2, by casin(z) = -i casinh(iz)."

def cacosf : CFamily Fn2I where
  name := "cacosf"
  promise f p := CacosSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_cacosf_peN(z) is within 2^N ulp of the part of
   arccos(z); on the cuts along the real axis beyond +-1 the sign of a zero imaginary part says the
   side; the special values are those of ISO C23, G.6.2.1."

def casinpif : CFamily Fn2I where
  name := "casinpif"
  promise f p := CasinpiSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_casinpif_peN(z) is within 2^N ulp of the part of
   arcsin(z)/pi; the cuts and the special values are those of casinf, with the angles in half-turns."

def cacospif : CFamily Fn2I where
  name := "cacospif"
  promise f p := CacospiSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_cacospif_peN(z) is within 2^N ulp of the part of
   arccos(z)/pi; the cuts and the special values are those of cacosf, with the angles in half-turns."

def casin : CFamily Fn2DI where
  name := "casin"
  promise f p := CasinSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_casin_peN(z) is within 2^N ulp of the part of
   arcsin(z); on the cuts along the real axis beyond +-1 the sign of a zero imaginary part says the
   side; the special values are those of ISO C23, G.6.3.2, by casin(z) = -i casinh(iz)."

def cacos : CFamily Fn2DI where
  name := "cacos"
  promise f p := CacosSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_cacos_peN(z) is within 2^N ulp of the part of
   arccos(z); on the cuts along the real axis beyond +-1 the sign of a zero imaginary part says the
   side; the special values are those of ISO C23, G.6.2.1."

def casinpi : CFamily Fn2DI where
  name := "casinpi"
  promise f p := CasinpiSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_casinpi_peN(z) is within 2^N ulp of the part of
   arcsin(z)/pi; the cuts and the special values are those of casin, with the angles in half-turns."

def cacospi : CFamily Fn2DI where
  name := "cacospi"
  promise f p := CacospiSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_cacospi_peN(z) is within 2^N ulp of the part of
   arccos(z)/pi; the cuts and the special values are those of cacos, with the angles in half-turns."

end Mathri.Complex.Asin
