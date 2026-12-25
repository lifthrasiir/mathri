/-
The general case of the FMA-free binary32 `atan2f` programs of round-to-nearest, in binary64
without FMA around a polynomial `pIR` (the kernel `Mathri.Atan.atNT` of the FMA-free `atanf`):
with `a ≤ b` the magnitudes, exact in binary64,

    q = RN(a/b),   t = RN(q + RN(RN(q·s)·pe(s))) ≈ arctan q,   s = RN(q·q)
    r = t, π/2 - t, π - t or π/2 + t       by the quadrant (`x > 0`, `|y| > |x|`)
    z = (float) r

The choices are selects. `genFN` is the model, `genIRN` the program
on `[ux, ax, ay]` (`genIRN_eval`); the shell is that of every `atan2f` (`Mathri.Atan2.atan2fIR`).
-/
module

public import Mathri.Atan2.F32.Fn
public import Mathri.Atan.F32.Fn
public import Mathri.Atan.F32.NoFma.AtKer

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (atNT wPI2 wPI)
open Mathri.F32 (ofW wordOf)

/-- The binary64 result before the last rounding. -/
def a2fRN (pe : Binary64 → Binary64) (xpos inv : Bool) (q : Binary64) : Binary64 :=
  let t := atNT pe q
  if xpos then (if inv then f64w wPI2 - t else t)
  else (if inv then f64w wPI2 + t else f64w wPI - t)

/-- **The model**: the magnitude word on `ux`, `ax`, `ay` (finite, nonzero). -/
def genFN (pe : Binary64 → Binary64) (ux ax ay : BitVec 32) : BitVec 32 :=
  let inv := decide (ax.toNat < ay.toNat)
  let q := ofW (if inv then ax else ay) / ofW (if inv then ay else ax)
  let xpos := decide (ux.toNat < (0x80000000#32).toNat)
  wordOf (F64.rndF (a2fRN pe xpos inv q)) &&& 0x7fffffff#32

/-- **The program** on `[ux, ax, ay, …]` around the polynomial `pIR` on `[s, …]`. -/
def genIRN (pIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64) {Γ : List Ty} :
    Exp (.u32 :: .u32 :: .u32 :: Γ) .u32 :=
  -- inv: [inv, ux, ax, ay]
  .note (.rem "atan2f without FMA, general case, all in binary64. inv: |y| > |x|; a <= b: the") <|
  .note (.rem "magnitudes; q = RN(a/b).") <|
  .let_ "inv" (.ult (v# 1) (v# 2))
  -- a, b: [b, a, inv, ux, ax, ay]
  (.let_ "a" (.ext (.ofBits (.ite (v# 0) (v# 2) (v# 3))))
  (.let_ "b" (.ext (.ofBits (.ite (v# 1) (v# 4) (v# 3))))
  -- q: [q, b, a, inv, ux, …]
  (.let_ "q" (.div64 (v# 1) (v# 0))
  -- xpos: [xpos, q, b, a, inv, ux, …]
  (.let_ "xpos" (.ult (v# 4) (.word 0x80000000#32))
  -- s: [s, xpos, q, b, a, inv, …]
  (.note (.rem "t = q + q*s*P(s), about arctan q, with s = q^2.") <|
  .let_ "s" (.mul64 (v# 1) (v# 1))
  -- P: [P, s, xpos, q, b, a, inv, …]
  (.let_ "P" (.let_ "s" (v# 0) pIR)
  -- t: [t, P, s, xpos, q, b, a, inv, …]
  (.let_ "t" (.add64 (v# 3) (.mul64 (.mul64 (v# 3) (v# 1)) (v# 0)))
  -- π/2 - t, π/2 + t, π - t: [tn, tp, th, t, P, s, xpos, q, b, a, inv, …]
  (.note (.rem "\nQuadrant: t, pi/2 - t, pi/2 + t or pi - t by x > 0 and inv, selected; then") <|
   .note (.rem "round to binary32 and clear the sign.") <|
  .let_ "th" (.sub64 (.f64 wPI2) (v# 0))
  (.let_ "tp" (.add64 (.f64 wPI2) (v# 1))
  (.let_ "tn" (.sub64 (.f64 wPI) (v# 2))
  (.and (.bits (.rnd (.ite (v# 6) (.ite (v# 10) (v# 2) (v# 3)) (.ite (v# 10) (v# 1) (v# 0)))))
    (.word 0x7fffffff#32))))))))))))

set_option maxRecDepth 20000 in
theorem genIRN_eval (pool : Nat → Binary32) {pIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64}
    {pe : Binary64 → Binary64}
    (hp : ∀ {Γ : List Ty} (s : Binary64) (ρ : Env Γ), pIR.evalP pool (.cons s ρ) = pe s)
    {Γ : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ) :
    (genIRN pIR).evalP pool (.cons ux (.cons ax (.cons ay ρ))) = genFN pe ux ax ay := by
  simp only [genIRN, Exp.evalP, Env.get, hp]
  rfl

/-- `atan2f` without FMA around the polynomial `pIR`. -/
def atan2fFnN (pIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64) (name : String) : Fn2 :=
  ⟨name, atan2fIR (genIRN pIR)⟩

theorem atan2fFnN_run {pIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) .f64} {pe : Binary64 → Binary64}
    (hp : ∀ (pool : Nat → Binary32) {Γ : List Ty} (s : Binary64) (ρ : Env Γ),
      pIR.evalP pool (.cons s ρ) = pe s) (name : String) :
    (atan2fFnN pIR name).run = atan2fG (genFN pe) :=
  funext fun y => funext fun x =>
    atan2fIR_eval _ (fun ux ax ay ρ => genIRN_eval _ (hp _) ux ax ay ρ) y x

end Mathri.Atan2
