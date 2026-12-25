/-
The binary32 `erfi` as MathriIR programs and their Lean models in the rounding mode `m`, every
operation rounding in the caller's mode, on `a = |x|`:

    a < 7/16:               K = a·Q(a²)                 Horner's scheme
    7/16 ≤ a < 9.568077:    K = e^(a²)·P_i(a - C[i])    a² exact, `exp`'s kernel `Mathri.Exp.expE`,
                                                        i = ⌊16a⌋ - 7, P_i ≈ e^(-a²)·erfi a, degree 8
    beyond:                 K = 2^200                   overflow

`mathri_erfif_cr` (`erfiF`) returns `rnd(±K)`, or that of the binary64 listed for the word of `x`
among the exceptions (`Mathri.CellPoly.cpExc`, by a perfect hash); `mathri_erfif_in` (`erfiInF`) the
ends of the same binary64 (`Mathri.F32.tail2FM`), or of the overflow. `±∞ → ±∞`, NaN → NaN.
-/
module

public import Mathri.Erfc.F32.IN.CellFn
public import Mathri.Tgamma.F32.Model

@[expose] public section

namespace Mathri.Special.Erfi

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (Ends32 endsW endsWIR tail2FM tail2IR tail2IR_evalM)
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)
open Mathri.Erf (erfIdx erfIdxIR erfTab hornerTIR hornerTIR_evalM wSmall)
open Mathri.Erfc (ErfcWords erfcZ erfcZIR erfcZIR_evalM)
open Mathri.Tgamma (wHuge wNHuge)

/-- `9.568077`, the least binary32 whose `erfi` is above `2^128`, as a word. -/
def wTop : Nat := 0x411916d8

/-- The kernel, on the word of `|x|`. -/
noncomputable def erfiK (m : Mode) (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords)
    (ax : BitVec 32) : Binary64 :=
  let za := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  if ax.toNat < wSmall then mul64M m za (hornerM m (mul64M m za za) Q)
  else mul64M m (Exp.expE TE m (mul64M m za za))
    (hornerM m (sub64M m za (f64w (erfTab W.C (erfIdx ax)))) (W.T.map fun T => erfTab T (erfIdx ax)))

/-- The kernel with the sign of `x`, and the overflow. -/
noncomputable def erfiY (m : Mode) (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords)
    (ux : BitVec 32) : Binary64 :=
  let ax := ux &&& 0x7fffffff#32
  if ax.toNat < wTop then
    if ux.toNat < (0x80000000#32).toNat then erfiK m TE Q W ax else -erfiK m TE Q W ax
  else if ux.toNat < (0x80000000#32).toNat then f64w wHuge else f64w wNHuge

/-- The correctly rounded program's model. -/
noncomputable def erfiF (m : Mode) (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords)
    (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    cpExc m X ux (rndM m (erfiY m TE Q W ux))
  else
    if ux = 0x7f800000#32 then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    else if ux = 0xff800000#32 then ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
    else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The interval program's model. -/
noncomputable def erfiInF (m : Mode) (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords)
    (X : List (Nat × Nat)) (x : Binary32) : Ends32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if ux &&& 0x7fffffff#32 = 0#32 then (x, x, ())
    else if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wTop).toNat then
      tail2FM m (erfcZ X ux (erfiY m TE Q W ux))
    else if ux.toNat < (0x80000000#32).toNat then endsW 0x7f7fffff#32 0x7f800000#32
    else endsW 0xff800000#32 0xff7fffff#32
  else
    if ux = 0x7f800000#32 then endsW 0x7f800000#32 0x7f800000#32
    else if ux = 0xff800000#32 then endsW 0xff800000#32 0xff800000#32
    else endsW 0x7fc00000#32 0x7fc00000#32

/-- The kernel, in the context `[ax, …]`. -/
def erfiKIR (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords) {Γ : List Ty} :
    Exp (.u32 :: Γ) .f64 :=
  -- za: [za, ax, …], z: [z, za, ax, …]
  .let_ "z" (.ext (.ofBits (v# 0))) <|
  .let_ "i" (.mul64 (v# 0) (v# 0)) <|
  .ite (.ult (v# 2) (.word (BitVec.ofNat 32 wSmall)))
    (.mul64 (v# 1) (hornerIR (v# 0) Q))
    -- i: [i, z, za, ax, …], h: [h, i, z, za, …], P: [P, h, i, z, …]
    (.let_ "" (.let_ "" (v# 2) erfIdxIR) <|
      .let_ "" (.sub64 (v# 2) (.ofBits64 (.table "" W.C (v# 0)))) <|
      .let_ "" (hornerTIR (v# 0) (v# 1) W.T) <|
      .mul64 (.let_ "" (v# 3) (Exp.expEIR TE)) (v# 0))

/-- `±K`, in the context `[ux, …]`. -/
def erfiYIR (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords) {Γ : List Ty} :
    Exp (.u32 :: Γ) .f64 :=
  -- ax: [ax, ux, …]
  .let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) <|
  .ite (.ult (v# 0) (.word (BitVec.ofNat 32 wTop)))
    (.let_ "" (erfiKIR TE Q W) <| .let_ "" (.neg64 (v# 0)) <|
      .ite (.ult (v# 3) (.word 0x80000000#32)) (v# 1) (v# 0))
    (.ite (.ult (v# 1) (.word 0x80000000#32)) (.f64 wHuge) (.f64 wNHuge))

theorem erfiYIR_evalM (m : Mode) (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords)
    {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (erfiYIR TE Q W).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux ρ) =
      erfiY m TE Q W ux := by
  simp only [erfiYIR, erfiKIR, Exp.evalM, Env.get, erfIdxIR, hornerTIR_evalM, hornerIR_evalM,
    Exp.expEIR_evalM, erfiY, erfiK, erfIdx, erfTab, decide_eq_true_eq]
  rfl

/-- The correctly rounded program. -/
def erfiFn (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords) (X : List (Nat × Nat))
    (H : ExHash) (name : String) : Fn1 :=
  ⟨name, .let_ "" (.bits (v# 0))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (cpExcIR H X (.rnd (erfiYIR TE Q W)))
      (.ite (.eq (v# 0) (.word 0x7f800000#32))
        (.ofBits (.word 0x7f800000#32))
        (.ite (.eq (v# 0) (.word 0xff800000#32)) (.ofBits (.word 0xff800000#32))
          (.ofBits (.word 0x7fc00000#32)))))⟩

/-- **The correctly rounded program in the mode `m` is its model.** -/
theorem erfiFn_runM (m : Mode) (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords)
    {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) (name : String)
    (x : Binary32) : (erfiFn TE Q W X H name).runM m x = erfiF m TE Q W X x := by
  unfold erfiFn Fn1.runM erfiF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, cpExcIR_evalM m hok, erfiYIR_evalM]
  rfl

/-- The interval program. -/
def erfiInFn (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords) (X : List (Nat × Nat))
    (H : ExHash) (name : String) : Fn1I :=
  ⟨name, .let_ "" (.bits (v# 0))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
        (.tcons (v# 1) (.tcons (v# 1) .tnil))
        (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wTop)))
          (.let_ "" (erfcZIR H X (erfiYIR TE Q W)) tail2IR)
          (.ite (.ult (v# 0) (.word 0x80000000#32)) (endsWIR 0x7f7fffff#32 0x7f800000#32)
            (endsWIR 0xff800000#32 0xff7fffff#32))))
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (endsWIR 0x7f800000#32 0x7f800000#32)
        (.ite (.eq (v# 0) (.word 0xff800000#32)) (endsWIR 0xff800000#32 0xff800000#32)
          (endsWIR 0x7fc00000#32 0x7fc00000#32))))⟩

/-- **The interval program in the mode `m` is its model.** -/
theorem erfiInFn_runM (m : Mode) (TE : List (BitVec 64)) (Q : List Nat) (W : ErfcWords)
    {X : List (Nat × Nat)} {H : ExHash} (hok : cpHashOK H X = true) (name : String)
    (x : Binary32) : (erfiInFn TE Q W X H name).runM m x =
      ((erfiInF m TE Q W X x).1, (erfiInF m TE Q W X x).2.1) := by
  unfold erfiInFn Fn1I.runM erfiInF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, erfcZIR_evalM m hok, erfiYIR_evalM,
    tail2IR_evalM, endsWIR, endsW]

end Mathri.Special.Erfi
