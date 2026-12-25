/-
The tails of `atan2pif_cr` and `atan2pif_in` on `r ≈ G` (the magnitude of `atan2(y, x)`), from
`s = r·RN(1/π)`:

    cr:  lo = RN32(s·(1 - 2^-47)),  hi = RN32(s·(1 + 2^-47));  lo = hi → hi,  else RN32(fb)
    in:  the gate of `atan2f_in` on `s` → the ends of `s`,  else the ends of `fb`

with `fb` the fallback of `Mathri.Atanpi.a2pFbIRB`, and the functions on the shell
`Mathri.Atanpi.atan2pfIR` / `atan2pfIRI` around the general case of `Mathri.Atanpi.a2pGenIRA`.
-/
module

public import Mathri.Atanpi.F32.CR.Atan2Fb
public import Mathri.Atanpi.F32.Atan2Body
public import Mathri.Atanpi.F32.Atan2Shell
public import Mathri.Atanpi.F32.CR.Ker
public import Mathri.Atan2.F32.CR.Fn
public import Mathri.Atan2.F32.IN.Gate
public import Mathri.F32.Ends

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (Ends32 k46 m63)
open Mathri.Atan (AtWords ArcAccData)
open Mathri.Atan2 (TailCtx wZlo wZhi a2fGate)

/-! ## The Lean models -/

/-- The tail of `atan2pif_cr`, with the fallback `fb a b xpos inv`. -/
def a2pTailCR (fb : Binary64 → Binary64 → Bool → Bool → Binary64) (r a b : Binary64)
    (xpos inv : Bool) : BitVec 32 :=
  let s := r * f64w wAtpInvPi
  let lo := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (s * f64w wZlo)))
  let hi := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (s * f64w wZhi)))
  if decide (hi = lo) then hi
  else BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (fb a b xpos inv)))

/-- The tail of `atan2pif_in`, with the fallback `fb a b xpos inv`. -/
def a2pTailIn (fb : Binary64 → Binary64 → Bool → Bool → Binary64) (r a b : Binary64)
    (xpos inv : Bool) : Ends32 :=
  let s := r * f64w wAtpInvPi
  if a2fGate s then F32.tailF s else F32.tailF (fb a b xpos inv)

/-! ## The programs -/

/-- The tail of `atan2pif_cr`, in the context `[r, a, b, xpos, inv, …]`, with the fallback `fb` (in
a context `[a, b, xpos, inv, …]`). -/
def a2pTailCRIR (fb : ∀ {Γ' : List Ty}, Exp (.f64 :: .f64 :: .bool :: .bool :: Γ') .f64)
    {Γ : List Ty} : Exp (TailCtx Γ) .u32 :=
  -- [s, r, a, b, xpos, inv, …]
  .let_ "s" (.note (.rem "s ~ atan2/pi. If s*(1 -+ 2^-47) round to the same float, that is it.")
      (.mul64 (v# 0) (.f64 wAtpInvPi)))
  -- [lo, s, r, a, b, xpos, inv, …]
  (.let_ "lo" (.bits (.rnd (.mul64 (v# 0) (.f64 wZlo))))
  -- [hi, lo, s, r, a, b, xpos, inv, …]
  (.let_ "hi" (.bits (.rnd (.mul64 (v# 1) (.f64 wZhi))))
  (.ite (.eq (v# 0) (v# 1)) (v# 0)
    -- [a, b, xpos, inv, hi, lo, s, r, a, b, xpos, inv, …]
    (.note (.rem "Else the fallback decides.") <|
      .bits (.rnd (.let_ "inv" (v# 7) (.let_ "xpos" (v# 7) (.let_ "b" (v# 7) (.let_ "a" (v# 7) fb)))))))))

/-- The tail of `atan2pif_in`, in the context `[r, a, b, xpos, inv, …]`. -/
def a2pTailInIR (fb : ∀ {Γ' : List Ty}, Exp (.f64 :: .f64 :: .bool :: .bool :: Γ') .f64)
    {Γ : List Ty} : Exp (TailCtx Γ) (.tup [.f32, .f32]) :=
  -- [s, r, a, b, xpos, inv, …]
  .let_ "s" (.note (.rem "s ~ atan2/pi") (.mul64 (v# 0) (.f64 wAtpInvPi)))
  (.note (.rem "The gate: take the ends of s unless it is too close to a binary32.") <|
  .ite (.ult (.isub (.and (.bits64 (v# 0)) (.word m63)) (.word k46))
      (.and (.bits64 (.sub64 (v# 0) (.ext (.rnd (v# 0))))) (.word m63)))
    F32.tailIR
    -- [a, b, xpos, inv, s, r, a, b, xpos, inv, …]
    (.note (.rem "Else the ends of the fallback value.") <|
    .let_ "fb" (.let_ "inv" (v# 5) (.let_ "xpos" (v# 5) (.let_ "b" (v# 5) (.let_ "a" (v# 5) fb))))
      F32.tailIR))

/-! ## The programs compute the models -/

section
variable (pool : Nat → Binary32) {fb : ∀ {Γ' : List Ty}, Exp (.f64 :: .f64 :: .bool :: .bool :: Γ') .f64}
  {fbF : Binary64 → Binary64 → Bool → Bool → Binary64}

theorem a2pTailCRIR_eval
    (hfb : ∀ {Γ' : List Ty} (a b : Binary64) (xp iv : Bool) (ρ : Env Γ'),
      fb.evalP pool (.cons a (.cons b (.cons xp (.cons iv ρ)))) = fbF a b xp iv)
    {Γ : List Ty} (r a b : Binary64) (xp iv : Bool) (ρ : Env Γ) :
    (a2pTailCRIR fb).evalP pool (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ))))) =
      a2pTailCR fbF r a b xp iv := by
  simp only [a2pTailCRIR, Exp.evalP, Env.get, hfb]
  rfl

end

theorem a2pTailInIR_eval {fb : ∀ {Γ' : List Ty}, Exp (.f64 :: .f64 :: .bool :: .bool :: Γ') .f64}
    {fbF : Binary64 → Binary64 → Bool → Bool → Binary64}
    (hfb : ∀ {Γ' : List Ty} (a b : Binary64) (xp iv : Bool) (ρ : Env Γ'),
      fb.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons b (.cons xp (.cons iv ρ)))) =
        fbF a b xp iv)
    {Γ : List Ty} (r a b : Binary64) (xp iv : Bool) (ρ : Env Γ) :
    (a2pTailInIR fb).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons r (.cons a (.cons b (.cons xp (.cons iv ρ))))) =
      a2pTailIn fbF r a b xp iv := by
  unfold a2pTailInIR a2pTailIn a2fGate
  simp only [Exp.evalP, Env.get, hfb, F32.tailIR_eval]
  rfl

/-! ## The functions -/

/-- The fallback with the accurate path `D`. -/
abbrev a2pFbIR (D : ArcAccData) {Γ : List Ty} : Exp (.f64 :: .f64 :: .bool :: .bool :: Γ) .f64 :=
  a2pFbIRB (a2pBT D) (a2pBR D)

/-- Its model. -/
abbrev a2pFb (D : ArcAccData) : Binary64 → Binary64 → Bool → Bool → Binary64 :=
  a2pFbFB (fun w => ExecFloat.Binary.ofNatBits w) (a2pBT D) (a2pBR D)

/-- `atan2pif_cr` with the core `W` and the accurate path `D`. -/
def atan2pifCRFn (W : AtWords) (D : ArcAccData) (name : String) : Fn2 :=
  ⟨name, atan2pfIR (a2pGenIRA W (a2pTailCRIR (a2pFbIR D)))⟩

/-- `atan2pif_in` with the core `W` and the accurate path `D`. -/
def atan2pifInFn (W : AtWords) (D : ArcAccData) (name : String) : Fn2I :=
  ⟨name, atan2pfIRI (a2pGenIRA W (a2pTailInIR (a2pFbIR D)))⟩

theorem atan2pifCRFn_run (W : AtWords) (D : ArcAccData) (name : String) (y x : Binary32) :
    (atan2pifCRFn W D name).run y x = atan2pfG (a2pGenA W (a2pTailCR (a2pFb D))) y x := by
  unfold Fn2.run atan2pifCRFn Exp.eval
  rw [atan2pfIR_eval _ (genF := a2pGenA W (a2pTailCR (a2pFb D)))
    (fun ux ax ay ρ => a2pGenIRA_eval _ W
      (fun r a b xp iv ρ => a2pTailCRIR_eval _
        (fun a b xp iv ρ => a2pFbIRB_eval _ _ _ a b xp iv ρ) r a b xp iv ρ) ux ax ay ρ)]

theorem atan2pifInFn_run (W : AtWords) (D : ArcAccData) (name : String) (y x : Binary32) :
    (atan2pifInFn W D name).run y x =
      let e := atan2pfGI (a2pGenA W (a2pTailIn (a2pFb D))) y x
      (e.1, e.2.1) := by
  unfold Fn2I.run atan2pifInFn Exp.eval
  rw [atan2pfIRI_eval _ (genF := a2pGenA W (a2pTailIn (a2pFb D)))
    (fun ux ax ay ρ => a2pGenIRA_eval _ W
      (fun r a b xp iv ρ => a2pTailInIR_eval
        (fun a b xp iv ρ => a2pFbIRB_eval _ _ _ a b xp iv ρ) r a b xp iv ρ) ux ax ay ρ)]

end Mathri.Atanpi
