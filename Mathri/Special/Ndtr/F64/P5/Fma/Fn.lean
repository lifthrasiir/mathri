/-
The binary64 `ndtr` with FMA as MathriIR and its Lean model, in every rounding mode: the ranges of
`Mathri.Special.Ndtr.ndtr64M`, with `a² = p + e` by an FMA, `erfcx z` and `e^(-p/4)` as one binary64 each
(`Mathri.Special.F64.ecP`, `expEF`), and no branch on the sign of `x`:

    C = P - P·(e/2),  r = (E·C)·(E/2) ≈ Φ(-a);  r (x < 0), 1 - r (x > 0)
-/
module

public import Mathri.Special.Ndtr.F32.Fn
public import Mathri.Special.Ndtr.F64.Square
public import Mathri.Erfc.F64.Data
public import Mathri.Special.Ndtr.F64.P5.Fn
public import Mathri.Special.F64.ErfcxFma.Fn

@[expose] public section

namespace Mathri.Special.Ndtr.F64.P5.Fma

open Mathri.IR Mathri.F64 Mathri.Special.Ndtr Mathri.Special.F64 FloatLib.Floats
open Mathri.Exp2.F64.AnyMode.Data (T512)
open Mathri.Exp10m1 (hornerIR_evalM)

/-- `-1/2` and `-1/4` as binary64 words. -/
def wMHalf : Nat := 0xbfe0000000000000
def wMQuart : Nat := 0xbfd0000000000000

/-- `Φ(-a)` from `a` and `z ≈ a/√2`. -/
noncomputable def big64F (m : Mode) (a z : Binary64) : Binary64 :=
  let P := ecP m Erfc.F64.Data.words (bits64 z)
  let p := mul64M m a a
  let e := fma64M m a a (-p)
  let E := expEF T512 m (mul64M m p (f64w wMQuart))
  let C := fma64M m P (mul64M m e (f64w wMHalf)) P
  mul64M m (mul64M m E C) (mul64M m E (f64w wHalf64))

/-- The function on `x`, in the mode `m`. -/
noncomputable def ndtr64FM (m : Mode) (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  let a := f64w ax.toNat
  if ax.toNat < (0x4043400000000000#64).toNat then
    if ax.toNat < (0x3c30000000000000#64).toNat then f64w wHalf64
    else
      let z := mul64M m a (f64w wK)
      if (bits64 z).toNat < (0x3fdc000000000000#64).toNat then
        let e := mul64M m (erfSmall m z) (f64w wHalf64)
        if ux.toNat < (0x8000000000000000#64).toNat then add64M m (f64w wHalf64) e else sub64M m (f64w wHalf64) e
      else
        let r := big64F m a z
        if ux.toNat < (0x8000000000000000#64).toNat then sub64M m (f64w 0x3ff0000000000000) r else r
  else if ax.toNat < (0x7ff0000000000001#64).toNat then
    if ux.toNat < (0x8000000000000000#64).toNat then f64w 0x3ff0000000000000 else f64w 0
  else f64w (0x7ff8000000000000#64).toNat

/-! ## The program -/

/-- `big64F`, in the context `[z, a, …]`. -/
def big64FIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "P" (.let_ "" (.bits64 (v# 0)) (ecPIR Erfc.F64.Data.words)) <|
  .note (.rem "a^2 = p + e, E is about e^(-p/4), and Phi(-a) = E^2*e^(-e/2)*P/2.") <|
  .let_ "p" (.mul64 (v# 2) (v# 2)) <|
  .let_ "e" (.fma64 (v# 3) (v# 3) (.neg64 (v# 0))) <|
  -- [e, p, P, z, a, …]
  .let_ "E" (.let_ "" (.mul64 (v# 1) (.f64 wMQuart)) (expEFIR T512)) <|
  .let_ "C" (.fma64 (v# 3) (.mul64 (v# 1) (.f64 wMHalf)) (v# 3)) <|
  .mul64 (.mul64 (v# 1) (v# 0)) (.mul64 (v# 1) (.f64 wHalf64))

/-- The program. -/
def ndtr64FIR : Exp [.f64] .f64 :=
  -- ux, ax: [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0)) <| .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x4043400000000000#64))
    (.ite (.ult (v# 0) (.word 0x3c30000000000000#64)) (.f64 wHalf64)
      -- a: [a, ax, ux, x];  z: [z, a, ax, ux, x]
      (.let_ "a" (.ofBits64 (v# 0)) (.let_ "z" (.mul64 (v# 0) (.f64 wK))
        (.ite (.ult (.bits64 (v# 0)) (.word 0x3fdc000000000000#64))
          (.let_ "" (.mul64 erfSmallIR (.f64 wHalf64))
            (.let_ "y1" (.add64 (.f64 wHalf64) (v# 0)) <| .let_ "y0" (.sub64 (.f64 wHalf64) (v# 1)) <|
              .ite (.ult (v# 6) (.word 0x8000000000000000#64)) (v# 1) (v# 0)))
          (.let_ "r" big64FIR (.let_ "r1" (.sub64 (.f64 0x3ff0000000000000) (v# 0)) <|
            .ite (.ult (v# 5) (.word 0x8000000000000000#64)) (v# 0) (v# 1)))))))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 0x3ff0000000000000) (.f64 0))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

/-- **The program is the model**, in every mode. -/
theorem ndtr64FIR_runM (name : String) (m : Mode) (x : Binary64) :
    (⟨name, ndtr64FIR⟩ : Fn1D).runM m x = ndtr64FM m x := by
  have h4 : ∀ (pool : Nat → Binary32) {Γ : List Ty} (z : Binary64) (ρ : Env Γ),
      (erfSmallIR (Γ := Γ)).evalM m pool (.cons z ρ) = erfSmall m z := fun pool _ z ρ => by
    simp only [erfSmallIR, Exp.evalM, Env.get, hornerIR_evalM]
    rfl
  unfold Fn1D.runM ndtr64FIR big64FIR ndtr64FM big64F
  simp only [Exp.evalM, h4, ecPIR_evalM, expEFIR_evalM, Env.get, decide_eq_true_eq]

end Mathri.Special.Ndtr.F64.P5.Fma
