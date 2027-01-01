/-
The binary32 arcsine and arccosine, and those divided by π, correctly rounded in every rounding mode by one path
for all inputs, for SPMD code: as MathriIR programs and their models in the mode `m`. With `a = |x|` in binary64:

    big = 1/2 < a
    s = big ? (1 - a)/2 : a·a,   r = √(2 - 2a) = 2√s      (1 - a)/2 and 2 - 2a are exact
    G = K + s·Q(s)                                        κ·arcsin(z)/z at z = √s, Q of degree 13 by even and odd powers
    asin:  big ? H - r·G : a·G, with the sign of x        κ·arcsin a = κ·π/2 - 2κ·arcsin √s
    acos:  big ? (x > 0 ? r·G : 2H - r·G) : H - x·G

In round-to-nearest with ties away from zero, which no hardware has, the value at one input of each function but
`asinf` is a tie on the wrong side: that input is an exception (`Coef.ex`).

Each is one fused multiply-add of `±r` or `±x`, `G` and a constant, and its value is within `2^-49` of the function,
relatively (`Mathri.Atan.F32.CR.Lane.Acc`).
-/
module

public import Mathri.Atan.F32.CR.Row.Fn
public import Mathri.Atan.F32.CR.ArcRow.Small
public import Mathri.F64.Mode
public import Mathri.IR.Mode

@[expose] public section

namespace Mathri.Atan.Lane

open Mathri.IR Mathri.F64 Mathri.Atan.ArcRow FloatLib.Floats
open Mathri.F32 (wordOf)

/-- The words of a family: `K`, `H`, `2H`, and the coefficients of `Q`, the last even and odd one first. -/
structure Coef where
  K : Nat
  H : Nat
  H2 : Nat
  e0 : Nat
  e : List Nat
  o0 : Nat
  o : List Nat
  /-- An exception: the word in binary64 of `|x|` (asin) or `x` (acos), and a word for the result. -/
  ex : Option (BitVec 64 × Nat)

def wHalf : Nat := 0x3fe0000000000000
def wMHalf : Nat := 0xbfe0000000000000
def wTwo : Nat := 0x4000000000000000
def wMTwo : Nat := 0xc000000000000000

/-! ## The models -/

section
variable (m : Mode) (C : Coef)

/-- Horner's scheme at `w` from the value `a` on. -/
def horner (w : Binary64) : List Nat → Binary64 → Binary64
  | [], a => a
  | c :: cs, a => horner w cs (fma64M m w a (f64w c))

/-- `G(s)`. -/
def gF (s : Binary64) : Binary64 :=
  fma64M m s (fma64M m s (horner m (mul64M m s s) C.e (f64w C.e0)) (horner m (mul64M m s s) C.o (f64w C.o0)))
    (f64w C.K)

/-- The magnitude of a binary64. -/
def mag (y : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (Row.word64 y &&& 0x7fffffffffffffff#64).toNat

/-- `1/2 < a`. -/
def big (a : Binary64) : Bool := decide (f64w wHalf < a)

/-- `s`. -/
def sF (a : Binary64) : Binary64 :=
  if big a then fma64M m a (f64w wMHalf) (f64w wHalf) else mul64M m a a

/-- `r`. -/
def rF (a : Binary64) : Binary64 := ExecFloat.Binary.sqrt (fma64M m a (f64w wMTwo) (f64w wTwo)) m

/-- The arcsine of `a = |x|`. -/
def asinA (a : Binary64) : Binary64 :=
  fma64M m (if big a then -(rF m a) else a) (gF m C (sF m a)) (if big a then f64w C.H else f64w 0)

/-- The exception. -/
def exF (w : BitVec 64) (y : Binary64) : Binary64 :=
  match C.ex with
  | none => y
  | some p => if w = p.1 then f64w p.2 else y

/-- The arcsine, before the last rounding. -/
def asinL (x : Binary32) : Binary64 :=
  Row.withSign (Row.word64 (extM m x)) (exF C (Row.word64 (mag (extM m x))) (asinA m C (mag (extM m x))))

/-- The arccosine, without the exception. -/
def acosA (x : Binary32) : Binary64 :=
  fma64M m
    (if big (mag (extM m x)) then Row.withSign (Row.word64 (extM m x)) (mag (rF m (mag (extM m x)))) else -(extM m x))
    (gF m C (sF m (mag (extM m x))))
    (if big (mag (extM m x)) then (if extM m x < f64w 0 then f64w C.H2 else f64w 0) else f64w C.H)

/-- The arccosine, before the last rounding. -/
def acosL (x : Binary32) : Binary64 := exF C (Row.word64 (extM m x)) (acosA m C x)

/-- The program around a kernel `L`: NaN outside `[-1, 1]`. -/
def laneF (L : Binary32 → Binary64) (x : Binary32) : Binary32 :=
  if (0x3f800000#32).toNat < (wordOf x &&& 0x7fffffff#32).toNat then ExecFloat.Binary.ofNatBits 0x7fc00000
  else rndM m (L x)

/-- The same with `x·(1 + 2^-25)` below `2^-12`. -/
def laneTinyF (L : Binary32 → Binary64) (x : Binary32) : Binary32 :=
  if (0x3f800000#32).toNat < (wordOf x &&& 0x7fffffff#32).toNat then ExecFloat.Binary.ofNatBits 0x7fc00000
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then asinTiny m x else rndM m (L x)

end

/-! ## The programs -/

/-- `horner` from the variable `a` on, `w` a variable. -/
def hornerIR (n : String) : List Nat → {Γ : List Ty} → Var Γ .f64 → Var Γ .f64 → Exp Γ .f64
  | [], _, _, a => .var a
  | c :: cs, _, w, a => .let_ n (.fma64 (.var w) (.var a) (.f64 c)) (hornerIR n cs w.succ .zero)

/-- `gF` on `[s, …]`. -/
def gIR (C : Coef) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "G = K + s*Q(s): Q by its even and its odd powers, e and o in w = s^2.") <|
  .let_ "w" (.mul64 (v# 0) (v# 0))
  (.let_ "e" (.let_ "e" (.f64 C.e0) (hornerIR "e" C.e (Var.zero.succ) .zero))
  (.let_ "o" (.let_ "o" (.f64 C.o0) (hornerIR "o" C.o (Var.zero.succ.succ) .zero))
  (.fma64 (v# 3) (.fma64 (v# 3) (v# 1) (v# 0)) (.f64 C.K))))

/-- `mag` of a word. -/
def magIR {Γ : List Ty} (w : Exp Γ .u64) : Exp Γ .f64 := .ofBits64 (.and w (.word 0x7fffffffffffffff#64))

/-- `withSign`. -/
def signIR {Γ : List Ty} (w : Exp Γ .u64) (y : Exp Γ .f64) : Exp Γ .f64 :=
  .ofBits64 (.or (.bits64 y) (.and w (.word 0x8000000000000000#64)))

/-- `exF`. -/
def exIR (C : Coef) {Γ : List Ty} (w : Exp Γ .u64) (y : Exp Γ .f64) : Exp Γ .f64 :=
  match C.ex with
  | none => y
  | some p => .note (.rem "One input, whose value would be halfway between two binary32.") <|
      .ite (.eq w (.word p.1)) (.f64 p.2) y

/-- `asinL` on `[x]`. -/
def asinIR (C : Coef) : Exp [.f32] .f64 :=
  .note (.rem "a = |x|. Above 1/2, asin(a) = H - 2*asin(sqrt(s)) with s = (1 - a)/2, exact, and r = 2*sqrt(s);
      else s = a^2. Then asin(a) is H - r*G(s) or a*G(s).") <|
  .let_ "w" (.bits64 (.ext (v# 0))) (.let_ "a" (magIR (v# 0)) (.let_ "big" (.lt64 (.f64 wHalf) (v# 0))
  (.let_ "s1" (.fma64 (v# 1) (.f64 wMHalf) (.f64 wHalf)) (.let_ "s2" (.mul64 (v# 2) (v# 2))
  (.let_ "s" (.ite (v# 2) (v# 1) (v# 0))
  (.let_ "G" (gIR C)
  (.let_ "nr" (.neg64 (.sqrt64 (.fma64 (v# 5) (.f64 wMTwo) (.f64 wTwo))))
  (.let_ "t" (.ite (v# 5) (v# 0) (v# 6))
  (.let_ "h" (.ite (v# 6) (.f64 C.H) (.f64 0))
  (.let_ "y" (.fma64 (v# 1) (v# 3) (v# 0))
  (.let_ "y" (exIR C (.bits64 (v# 9)) (v# 0))
  (signIR (v# 11) (v# 0)))))))))))))

/-- `acosL` on `[x]`. -/
def acosIR (C : Coef) : Exp [.f32] .f64 :=
  .note (.rem "a = |x|. Above 1/2, acos(a) = 2*asin(sqrt(s)) with s = (1 - a)/2, exact, and r = 2*sqrt(s), and
      acos(-a) = 2H - acos(a); else acos(x) = H - asin(x), s = x^2.") <|
  .let_ "z" (.ext (v# 0))
  (.let_ "w" (.bits64 (v# 0)) (.let_ "a" (magIR (v# 0)) (.let_ "big" (.lt64 (.f64 wHalf) (v# 0))
  (.let_ "s1" (.fma64 (v# 1) (.f64 wMHalf) (.f64 wHalf)) (.let_ "s2" (.mul64 (v# 2) (v# 2))
  (.let_ "s" (.ite (v# 2) (v# 1) (v# 0))
  (.let_ "G" (gIR C)
  (.note (.rem "r with the sign of x; |r|, as 2 - 2*a at 1 is -0 in round-down.") <|
   .let_ "r" (signIR (v# 6) (magIR (.bits64 (.sqrt64 (.fma64 (v# 5) (.f64 wMTwo) (.f64 wTwo))))))
  (.let_ "nz" (.neg64 (v# 8))
  (.let_ "t" (.ite (v# 6) (v# 1) (v# 0))
  (.let_ "h1" (.ite (.lt64 (v# 10) (.f64 0)) (.f64 C.H2) (.f64 0))
  (.let_ "h" (.ite (v# 8) (v# 0) (.f64 C.H))
  (.let_ "y" (.fma64 (v# 2) (v# 5) (v# 0))
  (exIR C (v# 12) (v# 0)))))))))))))))

/-- The program around `P`, on `[x]`. -/
def laneIR (P : Exp [.f32] .f64) : Exp [.f32] .f32 :=
  .let_ "y" (.rnd P)
  (.let_ "nan" (.note (.rem "NaN outside [-1, 1].") (.ofBits (.word 0x7fc00000#32)))
    (.ite (.ult (.word 0x3f800000#32) (.and (.bits (v# 2)) (.word 0x7fffffff#32))) (v# 0) (v# 1)))

/-- `laneTinyF`. -/
def laneTinyIR (P : Exp [.f32] .f64) : Exp [.f32] .f32 :=
  .let_ "y" (.rnd P)
  (.let_ "ax" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  (.let_ "t" (.note (.rem "|x| < 2^-12: x and a little more, to round right in every mode.") <|
    .fma (v# 2) (.f32 0x33000000) (v# 2))
  (.let_ "r" (.ite (.ult (v# 1) (.word 0x39800000#32)) (v# 0) (v# 2))
  (.let_ "nan" (.note (.rem "NaN outside [-1, 1].") (.ofBits (.word 0x7fc00000#32)))
    (.ite (.ult (.word 0x3f800000#32) (v# 3)) (v# 0) (v# 1))))))

theorem hornerIR_evalM (m : Mode) (n : String) : ∀ (cs : List Nat) {Γ : List Ty} (w a : Var Γ .f64) (ρ : Env Γ),
    (hornerIR n cs w a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = horner m (ρ.get w) cs (ρ.get a)
  | [], _, _, _, _ => rfl
  | _ :: cs, _, _, _, _ => hornerIR_evalM m n cs _ _ _

theorem gIR_evalM (m : Mode) (C : Coef) {Γ : List Ty} (s : Binary64) (ρ : Env Γ) :
    (gIR C).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons s ρ) = gF m C s := by
  simp only [gIR, Exp.evalM, Env.get, hornerIR_evalM]
  rfl

theorem exIR_evalM (m : Mode) (C : Coef) {Γ : List Ty} (w : Exp Γ .u64) (y : Exp Γ .f64) (ρ : Env Γ) :
    (exIR C w y).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      exF C (w.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  unfold exIR exF
  cases C.ex with
  | none => rfl
  | some p => exact if_congr decide_eq_true_iff rfl rfl

theorem asinIR_evalM (m : Mode) (C : Coef) (x : Binary32) :
    (asinIR C).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = asinL m C x := by
  simp only [asinIR, magIR, signIR, Exp.evalM, Env.get, gIR_evalM, exIR_evalM]
  rfl

theorem acosIR_evalM (m : Mode) (C : Coef) (x : Binary32) :
    (acosIR C).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = acosL m C x := by
  simp only [acosIR, magIR, signIR, Exp.evalM, Env.get, gIR_evalM, exIR_evalM]
  rfl

theorem laneIR_evalM (m : Mode) {P : Exp [.f32] .f64} {L : Binary32 → Binary64}
    (hP : ∀ x, P.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = L x) (x : Binary32) :
    (laneIR P).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = laneF m L x := by
  simp only [laneIR, Exp.evalM, Env.get, decide_eq_true_eq, hP]
  rfl

theorem laneTinyIR_evalM (m : Mode) {P : Exp [.f32] .f64} {L : Binary32 → Binary64}
    (hP : ∀ x, P.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = L x) (x : Binary32) :
    (laneTinyIR P).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = laneTinyF m L x := by
  simp only [laneTinyIR, Exp.evalM, Env.get, decide_eq_true_eq, hP]
  rfl

end Mathri.Atan.Lane
