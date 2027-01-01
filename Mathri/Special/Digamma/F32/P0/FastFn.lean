/-
The programs around the fast kernel of the binary32 `digamma` (`Mathri.Special.Digamma.F32.P0.Ker`):

* `fastFn`, in round-to-nearest: next to a zero of `ψ` and at `±0`, `±∞` and NaN it runs the binary64 `digamma`, out of line;
* `anyFn`, in every mode: next to a zero it returns the NaN of the word `Mathri.undW32`, undecided; the NaN at the negative integers, `-∞` and
  NaN is the result (`Mathri.TryModeN`).
-/
module

public import Mathri.Special.Digamma.F32.P0.Ker
public import Mathri.Special.Digamma.Promise
public import Mathri.Promise.TryNaN
public import Mathri.Special.Digamma.F32.P0.Spec
public import Mathri.Special.F32.XLogAny32
public import Mathri.IR.Cold
import Mathri.Special.Digamma.F32.P0.KerSpec
import Mathri.Special.F32.RndClose26
import Mathri.Special.F32.AnyRnd
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Class
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Digamma.F32.Fast

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.Digamma.F64

/-- `±0`, `±∞` and NaN, without a call: `-∞`, `+∞`, `+∞`, NaN, NaN. -/
def speIR {Γ : List Ty} (x : Var Γ .f32) : Exp Γ .f32 :=
  .ite (.eq (.shl (.bits (.var x)) 1) (.word 0#32))
    (.flag .divByZero (.var x) (.ofBits (.xor (.bits (.var x)) (.word 0xff800000#32)))) <|
  .ite (.eq (.bits (.var x)) (.word 0x7f800000#32)) (.var x)
    (.flag .invalid (.var x) (.ofBits (.word 0x7fc00000#32)))

def rnEnds (b : Bool) (D : Tabs) : Ends where
  last y := .rnd (.var y)
  lastT y := .rnd (.var y)
  und x := (dgfFn b D "").cold (nm b "digammaf_slow") (.var x)
  spe x := (dgfFn b D "").cold (nm b "digammaf_slow") (.var x)
  pol := 0x7fc00000#32

def anyEnds : Ends where
  last y := nrmIR y
  lastT y := Mathri.Special.F32.rsignWIR y
  und _ := .ofBits (.word 0x7fc00001#32)
  spe x := speIR x
  pol := 0x7fc00000#32

/-- The program of round-to-nearest. -/
def fastFn (b : Bool) (D : Tabs) (name : String) : Fn1 := ⟨name, kerIR (rnEnds b D)⟩

/-- The program of every mode. -/
def anyFn : Fn1 := ⟨"mathri_digammaf_p0_any", kerIR anyEnds⟩

/-! ## The program in a mode -/

theorem nrmIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (y : Var Γ .f64) (ρ : Env Γ) :
    (nrmIR y).evalM m pool ρ = nrmF (ρ.get y) := by
  simp only [nrmIR, Exp.evalM, Env.get]; rfl

private theorem sIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (c : Binary64) (ρ : Env Γ) :
    (sIR : Exp (.f64 :: Γ) .f64).evalM m pool (.cons c ρ) = sM m c := by
  simp only [sIR, Exp.evalM, Env.get]; rfl

private theorem lnIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (z : Binary64) (ρ : Env Γ) :
    (lnIR : Exp (.f64 :: Γ) .f64).evalM m pool (.cons z ρ) = lnM m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z)) := by
  simp only [lnIR, Exp.evalM, Env.get]
  erw [SL.compile_evalM, SL.varIR_runM]
  rfl

private theorem posIR_evalM (m : Mode) (pool : Nat → Binary32) (b : Binary64) :
    posIR.evalM m pool (.cons b .nil) = posM m b := by
  simp only [posIR, Exp.evalM, Env.get, lnIR_evalM, sIR_evalM]
  erw [SL.compile_evalM, SL.varIR_runM]
  simp only [posM, decide_eq_true_eq]
  rfl

private theorem frIR_evalM (m : Mode) (pool : Nat → Binary32) (a : Binary64) : frIR.evalM m pool (.cons a .nil) = frM m a := by
  simp only [frIR, Exp.evalM, Env.get]; rfl

private theorem cotIR_evalM (m : Mode) (pool : Nat → Binary32) (v : Binary64) : cotIR.evalM m pool (.cons v .nil) = cotM m v := by
  simp only [cotIR, Exp.evalM, Env.get]
  erw [SL.compile_evalM, SL.varIR_runM]
  rfl

section
variable {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (a : Exp Γ .f64) (ρ : Env Γ)

private theorem posCall_evalM : (posCall a).evalM m pool ρ = posM m (a.evalM m pool ρ) := posIR_evalM m pool _

private theorem frCall_evalM : (frCall a).evalM m pool ρ = frM m (a.evalM m pool ρ) := frIR_evalM m pool _

private theorem cotCall_evalM : (cotCall a).evalM m pool ρ = cotM m (a.evalM m pool ρ) := cotIR_evalM m pool _

end

/-- The program in the mode `m`, for ends that compute `last`, … there. -/
theorem kerIR_evalM (E : Ends) (m : Mode) (pool : Nat → Binary32) {last lastT : Binary64 → Binary32} {und spe : Binary32} {x : Binary32}
    (h1 : ∀ {Γ : List Ty} (y : Var Γ .f64) (ρ : Env Γ), (E.last y).evalM m pool ρ = last (ρ.get y))
    (h2 : ∀ {Γ : List Ty} (y : Var Γ .f64) (ρ : Env Γ), (E.lastT y).evalM m pool ρ = lastT (ρ.get y))
    (h3 : ∀ {Γ : List Ty} (y : Var Γ .f32) (ρ : Env Γ), ρ.get y = x → (E.und y).evalM m pool ρ = und)
    (h4 : ∀ {Γ : List Ty} (y : Var Γ .f32) (ρ : Env Γ), ρ.get y = x → (E.spe y).evalM m pool ρ = spe) :
    (kerIR E).evalM m pool (.cons x .nil) = kerM m last lastT und (ExecFloat.Binary.ofNatBits E.pol.toNat) spe x := by
  simp only [kerIR, Exp.evalM, posCall_evalM, frCall_evalM, cotCall_evalM, Env.get, h1, h2, decide_eq_true_eq]
  rw [h3 _ _ rfl, h4 _ _ rfl]
  unfold kerM
  simp only [decide_eq_true_eq]
  rfl

end Mathri.Special.Digamma.F32.Fast
