/-
The binary32 `log1mexp`, correctly rounded and as an interval, around any binary64 `log1mexp` (`K`)
within `2^3` ulp, as MathriIR programs and their Lean models. With `y = (double)x`, `y < 0`, one
binary64 `v > 0` lies in the cell of the 25-bit grid that holds `-log1mexp x`:

    -104 < y < 0      -K(y)      (or a listed exception)
    y ≤ -104          2^-200

and the result is the rounding of `-v` (`_cr`) or its ends (`_in`, `negEnds`: `[-2^-149, -0]` above
`-2^-149`, where the cells do not apply).
-/
module

public import Mathri.Special.Exprel.Promise
public import Mathri.Special.Logistic.F32.Fn

@[expose] public section

namespace Mathri.Special.Exprel

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Special.Logistic FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tail2FM tail2IR tail2IR_evalM)
open Mathri.Special.Logistic (cF32 cCR cEnds outCR call1 call1_eval body_eval)

/-- `-2^-149` as a binary64 word. -/
def wM149 : Nat := 0xb6a0000000000000

/-! ## The models -/

/-- The binary64 of `-log1mexp x` for the word `ux` of `x < 0` and `y = x`. -/
def lmV (K : Binary64 → Binary64) (X : List (Nat × Nat)) (ux : BitVec 32) (y : Binary64) : Binary64 :=
  if decide (f64w wM104 < y) then Logistic.pick X ux (-(K y)) else f64w wTiny

/-- `log1mexp`, with the output `out` on the binary64 and `c` on a constant word. -/
def lmG {β : Type} (K : Binary64 → Binary64) (X : List (Nat × Nat)) (out : Binary64 → β)
    (c : BitVec 32 → β) (x : Binary32) : β :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffff#32
  if decide (ax.toNat < (0x7f800000#32).toNat) then
    (if decide (extF x < f64w 0) then out (-(lmV K X ux (extF x)))
    else if decide (ax = 0#32) then c 0xff800000#32
    else c 0x7fc00000#32)
  else if decide (ux = 0xff800000#32) then c 0x80000000#32
  else if decide (ux = 0x7f800000#32) then c 0x7fc00000#32
  else c 0x7fc00000#32

/-- The ends of the binary64 `v` of a negative result: `[-2^-149, -0]` above `-2^-149`, and
otherwise those of `Mathri.F32.tail2FM`. -/
def negEnds (m : Mode) (v : Binary64) : Ends32 :=
  if decide (f64w wM149 < v) then endsW 0x80000001#32 0x80000000#32 else tail2FM m v

/-! ## The programs -/

/-- `negEnds`, on the binary64 in front of the context. -/
def negEndsIR {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f32, .f32]) :=
  .ite (.lt64 (.f64 wM149) (v# 0)) (endsWIR 0x80000001#32 0x80000000#32) tail2IR

/-- `lmG`, in the context `[x]`. -/
def lmIR (K : Fn1D) (X : List (Nat × Nat)) (H : ExHash) {t : Ty} (out : Exp [.f64, .u32, .f64, .f32] t)
    (c : BitVec 32 → Exp [.u32, .f64, .f32] t) : Exp [.f32] t :=
  -- y: [y, x]; ux: [ux, y, x]
  .let_ "y" (.ext (v# 0))
  (.let_ "" (.bits (v# 1))
  (.ite (.expect (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) true)
    (.ite (.lt64 (v# 1) (.f64 0))
      (.let_ "" (.neg64 (.ite (.lt64 (.f64 wM104) (v# 1))
          (pickIR H X (.neg64 (call1 "log1mexpf_ker64" .hot K.body (v# 1))))
          (.f64 wTiny)))
        out)
    (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (.flag .divByZero (v# 2) (c 0xff800000#32)) (.flag .invalid (v# 2) (c 0x7fc00000#32))))
  (.ite (.eq (v# 0) (.word 0xff800000#32)) (c 0x80000000#32)
  (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.flag .invalid (v# 2) (c 0x7fc00000#32))
    (c 0x7fc00000#32)))))

def log1mexpCRFn (K : Fn1D) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, lmIR K X H outCR cCR⟩
def log1mexpInFn (K : Fn1D) (X : List (Nat × Nat)) (H : ExHash) (name : String) : Fn1I :=
  ⟨name, lmIR K X H negEndsIR (fun w => endsWIR w w)⟩

/-! ## They agree -/

theorem negEndsIR_eval {Γ : List Ty} (v : Binary64) (ρ : Env Γ) :
    negEndsIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) =
      negEnds .nearest v := by
  unfold negEndsIR negEnds
  simp only [Exp.evalM, Env.get, endsWIR, endsW, tail2IR_evalM]

variable {X : List (Nat × Nat)} {H : ExHash}

theorem lmIR_eval {t : Ty} {out : Exp [.f64, .u32, .f64, .f32] t}
    {c : BitVec 32 → Exp [.u32, .f64, .f32] t} {outF : Binary64 → t.denote}
    {cF : BitVec 32 → t.denote} (K : Fn1D) (hok : cpHashOK H X = true)
    (hout : ∀ v ρ, out.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons v ρ) = outF v)
    (hc : ∀ w ρ, (c w).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ = cF w) (x : Binary32) :
    (lmIR K X H out c).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      lmG K.run X outF cF x := by
  simp only [lmIR, Exp.evalM, hout, hc, pickIR_evalM .nearest hok, call1_eval, body_eval, Env.get]
  rfl

theorem log1mexpCRFn_run (K : Fn1D) (h : cpHashOK H X = true) (name : String) :
    (log1mexpCRFn K X H name).run = lmG K.run X (rndM .nearest) cF32 := by
  funext x; rw [← Fn1.runM_nearest]
  exact lmIR_eval K h (fun _ _ => rfl) (fun _ _ => rfl) x

theorem log1mexpInFn_run (K : Fn1D) (h : cpHashOK H X = true) (name : String) :
    (log1mexpInFn K X H name).run = fun x => ((lmG K.run X (negEnds .nearest) cEnds x).1,
      (lmG K.run X (negEnds .nearest) cEnds x).2.1) := by
  rw [← Fn1I.runM_nearest]; funext x
  unfold Fn1I.runM log1mexpInFn
  have h1 := lmIR_eval (out := negEndsIR) (c := fun w => endsWIR w w) (outF := negEnds .nearest)
    (cF := cEnds) K h (fun v ρ => negEndsIR_eval v ρ) (fun _ _ => rfl) x
  simp only [h1]

end Mathri.Special.Exprel
