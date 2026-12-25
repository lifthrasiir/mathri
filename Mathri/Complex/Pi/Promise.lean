/-
The `csinpif`, `ccospif`, `csinpi` and `ccospi` families (`Mathri.Complex.CFamily`).
-/
module

public import Mathri.Complex.Pi.Spec

@[expose] public section

namespace Mathri.Complex.Pi

open Mathri.IR

def csinpif : CFamily Fn2I where
  name := "csinpif"
  promise f p := CsinpiSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_csinpif_peN(z) is within 2^N ulp of the part of
   sin(pi z), or the infinity of its sign where a value that near is beyond the largest finite one,
   and a zero where it is exactly 0 at an integer or half-integer real part; the special values are
   those of csinf with sinpi and cospi of the real part."

def ccospif : CFamily Fn2I where
  name := "ccospif"
  promise f p := CcospiSpec32 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_ccospif_peN(z) is within 2^N ulp of the part of
   cos(pi z), or the infinity of its sign where a value that near is beyond the largest finite one,
   and a zero where it is exactly 0 at an integer or half-integer real part; the special values are
   those of ccosf with cospi and sinpi of the real part."

def csinpi : CFamily Fn2DI where
  name := "csinpi"
  promise f p := CsinpiSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_csinpi_peN(z) is within 2^N ulp of the part of
   sin(pi z), or the infinity of its sign where a value that near is beyond the largest finite one,
   and a zero where it is exactly 0 at an integer or half-integer real part; the special values are
   those of csin with sinpi and cospi of the real part."

def ccospi : CFamily Fn2DI where
  name := "ccospi"
  promise f p := CcospiSpec64 f.run p
  weaken h hmn := ⟨fun x y hx hy => (h.1 x y hx hy).mono hmn, h.2⟩
  doc := "for every finite z, each part of mathri_ccospi_peN(z) is within 2^N ulp of the part of
   cos(pi z), or the infinity of its sign where a value that near is beyond the largest finite one,
   and a zero where it is exactly 0 at an integer or half-integer real part; the special values are
   those of ccos with cospi and sinpi of the real part."

end Mathri.Complex.Pi
