/-
The binary64 `ndtr` as MathriIR and its Lean model, in round-to-nearest. On `a = |x|`,
`z = a·K ≈ a/√2`:

    a < 2^-60             1/2
    z < 7/16              1/2 ± (z·Q(z·z))/2         Q: `erff`'s polynomial, erf z ≈ z·Q
    a < 38.5              r ≈ Φ(-a);  r (x < 0), 1 - r (x > 0)
        a² = p + e        exactly, by Dekker's product
        E ≈ e^(-p/4)      `exp`'s kernel of every mode, far from the subnormal range
        Ph + Pl ≈ erfcx z                            `erfc`'s cells
        C = Ph + (Pl - Ph·(e/2))                     ≈ erfcx z·e^(-e/2)
        r = ((E·C)/2)·E
    otherwise             +0 (x < 0), 1 (x > 0)

No FMA: the program serves both ladders.
-/
module

public import Mathri.Special.Ndtr.F32.Fn
public import Mathri.Special.Ndtr.F64.Square
public import Mathri.Erfc.F64.Cell

@[expose] public section

namespace Mathri.Special.Ndtr

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp (expE expEIR expEIR_evalM)
open Mathri.Exp2.F64.AnyMode.Data (T512)
open Mathri.Erfc (c64CellM c64CellIR c64CellIR_evalM)
open Mathri.Exp10m1 (hornerIR_evalM)

/-- `1/4` as a binary64 word. -/
def wQuart : Nat := 0x3fd0000000000000

/-- `Φ(-a)` from `a` and `z ≈ a/√2`. -/
noncomputable def big64 (a z : Binary64) : Binary64 :=
  let P := c64CellM .nearest Erfc.F64.Data.words (bits64 z)
  let E := expE T512 .nearest (-((sqDD a).1 * f64w wQuart))
  let C := P.1 + (P.2 - P.1 * ((sqDD a).2 * f64w wHalf64))
  E * C * f64w wHalf64 * E

/-- The function on `x`. -/
noncomputable def ndtr64F (x : Binary64) : Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  let a := f64w ax.toNat
  if ax.toNat < (0x4043400000000000#64).toNat then
    if ax.toNat < (0x3c30000000000000#64).toNat then f64w wHalf64
    else
      let z := a * f64w wK
      if (bits64 z).toNat < (0x3fdc000000000000#64).toNat then
        let e := erfSmall .nearest z * f64w wHalf64
        if ux.toNat < (0x8000000000000000#64).toNat then f64w wHalf64 + e else f64w wHalf64 - e
      else
        let r := big64 a z
        if ux.toNat < (0x8000000000000000#64).toNat then f64w 0x3ff0000000000000 - r else r
  else if ax.toNat < (0x7ff0000000000001#64).toNat then
    if ux.toNat < (0x8000000000000000#64).toNat then f64w 0x3ff0000000000000 else f64w 0
  else f64w (0x7ff8000000000000#64).toNat

/-! ## The program -/

/-- `big64`, in the context `[z, a, …]`. -/
def big64IR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .unpack (.let_ "" (v# 1) sqDDIR) <|
  -- [e, p, z, a, …]
  .unpack (names := ["Ph", "Pl"]) (.let_ "" (.bits64 (v# 2)) (c64CellIR Erfc.F64.Data.words)) <|
  -- [Pl, Ph, e, p, z, a, …]
  .let_ "E" (.let_ "" (.neg64 (.mul64 (v# 3) (.f64 wQuart))) (expEIR T512)) <|
  -- [E, Pl, Ph, e, p, …]
  .let_ "" (.add64 (v# 2) (.sub64 (v# 1) (.mul64 (v# 2) (.mul64 (v# 3) (.f64 wHalf64))))) <|
  .mul64 (.mul64 (.mul64 (v# 1) (v# 0)) (.f64 wHalf64)) (v# 1)

/-- The program. -/
def ndtr64IR : Exp [.f64] .f64 :=
  -- ux, ax: [ax, ux, x]
  .let_ "ux" (.bits64 (v# 0)) <| .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x4043400000000000#64))
    (.ite (.ult (v# 0) (.word 0x3c30000000000000#64)) (.f64 wHalf64)
      -- a: [a, ax, ux, x];  z: [z, a, ax, ux, x]
      (.let_ "a" (.ofBits64 (v# 0)) (.let_ "z" (.mul64 (v# 0) (.f64 wK))
        (.ite (.ult (.bits64 (v# 0)) (.word 0x3fdc000000000000#64))
          (.let_ "" (.mul64 erfSmallIR (.f64 wHalf64))
            (.ite (.ult (v# 4) (.word 0x8000000000000000#64))
              (.add64 (.f64 wHalf64) (v# 0)) (.sub64 (.f64 wHalf64) (v# 0))))
          (.let_ "" big64IR
            (.ite (.ult (v# 4) (.word 0x8000000000000000#64))
              (.sub64 (.f64 0x3ff0000000000000) (v# 0)) (v# 0)))))))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 0x3ff0000000000000) (.f64 0))
      (.ofBits64 (.word 0x7ff8000000000000#64)))

set_option linter.unusedTactic false in
private theorem evalM_nearest (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t)
    (ρ : Env Γ) : e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

/-- **The program is the model.** -/
theorem ndtr64IR_run (name : String) (x : Binary64) :
    (⟨name, ndtr64IR⟩ : Fn1D).run x = ndtr64F x := by
  have h1 := sqDDIR_Eval
  unfold PairIR.Eval at h1
  have h2 : ∀ (pool : Nat → Binary32) {Γ : List Ty} (w : BitVec 64) (ρ : Env Γ),
      (c64CellIR Erfc.F64.Data.words).evalP pool (.cons w ρ) =
        ((c64CellM .nearest Erfc.F64.Data.words w).1,
          (c64CellM .nearest Erfc.F64.Data.words w).2, ()) := fun pool _ w ρ => by
    rw [← evalM_nearest]; exact c64CellIR_evalM _ _ _ _ _
  have h3 : ∀ (pool : Nat → Binary32) {Γ : List Ty} (y : Binary64) (ρ : Env Γ),
      (expEIR T512).evalP pool (.cons y ρ) = expE T512 .nearest y := fun pool _ y ρ => by
    rw [← evalM_nearest]; exact expEIR_evalM _ _ _ _ _
  have h4 : ∀ (pool : Nat → Binary32) {Γ : List Ty} (z : Binary64) (ρ : Env Γ),
      (erfSmallIR (Γ := Γ)).evalP pool (.cons z ρ) = erfSmall .nearest z := fun pool _ z ρ => by
    rw [← evalM_nearest]
    simp only [erfSmallIR, Exp.evalM, Env.get, hornerIR_evalM]
    rfl
  unfold Fn1D.run ndtr64IR big64IR ndtr64F big64
  simp only [Exp.evalP, h1, h2, h3, h4, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq]

end Mathri.Special.Ndtr
