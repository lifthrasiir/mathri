/-
The programs of the binary64 `asin` and `acos` `_pN` without FMA outside round-to-nearest: the FMA-free
programs on `x·S(x²)` (`Mathri.Atan.Geo.fnN`, their tables) run, the arguments below the table first, in the caller's mode where
`lo ≤ |x| < 0.998`, and the faithful `anfAsinFn` and `anfAcosFn` on the other finite inputs.

* the tight ones keep the high and low parts of the last sum and end in `fixDD`: faithful;
* the loose ones are the operations of `ops4n` and `ops4nc` as they stand, within `2^18` and `2^19` ulp.
-/
module

public import Mathri.Atan.F64.AnyMode.NoFma.ArcFn
public import Mathri.Atan.F64.NoFma.GeoFn
public import Mathri.Atan.F64.NoFma.GeoSpec
public import Mathri.Atan.F64.P0.GeoAsinData
public import Mathri.Atan.F64.P18.GeoAsinData
public import Mathri.F64.ModeOut

@[expose] public section

namespace Mathri.Atan.F64.AnyMode.NoFma.Pn

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atan.Geo FloatLib.Floats

/-- `ops8n` without the last sum: `f` is the last value, `p` the value 20 before it. -/
def asinOps : List SL.Op := ops8n.dropLast

/-- `ops8nc` without the last sum: `f` is the last value, `s` the value 4 before it. -/
def acosOps : List SL.Op := ops8nc.dropLast

/-- `body` on `[l, h, …]`, the variables `j` and `i` of the `n` binary64 ones. -/
def hlIR {Γ : List Ty} {t : Ty} (n i j : ℕ) (body : Exp (.f64 :: .f64 :: SL.Ctx Γ n) t) :
    Exp (SL.Ctx Γ n) t :=
  .let_ "h" (SL.varIR n i) (.let_ "l" (SL.varIR (n + 1) (j + 1)) body)

/-- `Mathri.Atan.Geo.fnN` with its own end `k` of the kernel. -/
def shellIR (lo hi : BitVec 64) (cs : List Col) (os : List SL.Op)
    (k : Exp (SL.Ctx [.u32, .f64, .f64] (SL.after os (SL.bump cs.length 2))) .f64) (e : Exp [.f64] .f64)
    (slow : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "In any rounding mode, without FMA. Inside the range of the table the polynomial of \
      the cell; below it the result is x (pi/2 - x for acos); every other x takes the full program.") <|
   .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
    (.word (hi - lo))) true) (kerNIR true cs os k)
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo)) e
      (slow.cold cold (v# 0)))⟩

/-- `shellIR` with the test for the arguments below the table first: of the inputs spread over all exponents
nearly every one is there. -/
def shellTIR (lo hi : BitVec 64) (cs : List Col) (os : List SL.Op)
    (k : Exp (SL.Ctx [.u32, .f64, .f64] (SL.after os (SL.bump cs.length 2))) .f64) (e : Exp [.f64] .f64)
    (slow : Fn1D) (cold name : String) : Fn1D :=
  ⟨name, .note (.rem "In any rounding mode, without FMA. Below the range of the table the result is x (pi/2 \
      for acos), inside it the polynomial of the cell; every other x takes the full program.") <|
   .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo)) e
    (.ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word lo))
      (.word (hi - lo))) true) (kerNIR true cs os k) (slow.cold cold (v# 0)))⟩

/-- `RN(π/2)`, within an ulp of `arccos x` for `|x| < 2^-55`. -/
def acosTinyPnIR : Exp [.f64] .f64 := .f64 wPI2h

/-- `asin`, faithful. -/
def asinFn (name : String) : Fn1D :=
  shellTIR (wLoS + 1) wHiS (cols8 P0.GeoAsinData.T P0.GeoAsinData.U) asinOps (hlIR _ 20 0 fixDDIR) (v# 0)
    (anfAsinFn "mathri_asin_full_any_nf") "asin_full_any_nf" name

/-- `acos`, faithful. -/
def acosFn (name : String) : Fn1D :=
  shellTIR wLoC wHiS (cols8 P0.GeoAsinData.T P0.GeoAsinData.U) acosOps (hlIR _ 4 0 fixDDIR) acosTinyPnIR
    (anfAcosFn "mathri_acos_full_any_nf") "acos_full_any_nf" name

/-- `asin` within `2^18` ulp. -/
def asinLoFn (name : String) : Fn1D :=
  shellTIR wLoS wHiS (cols4 P18.GeoAsinData.T P18.GeoAsinData.U) ops4n (SL.varIR _ 0) (v# 0)
    (anfAsinFn "mathri_asin_full_any_nf") "asin_full_any_nf" name

/-- `acos` within `2^19` ulp. -/
def acosLoFn (name : String) : Fn1D :=
  shellTIR wLoC wHiS (cols4 P18.GeoAsinData.T P18.GeoAsinData.U) ops4nc (SL.varIR _ 0) acosTinyPnIR
    (anfAcosFn "mathri_acos_full_any_nf") "acos_full_any_nf" name

end Mathri.Atan.F64.AnyMode.NoFma.Pn
