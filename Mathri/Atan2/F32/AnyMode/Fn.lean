/-
The binary32 `atan2` program that keeps its promise in every rounding mode (`mathri_atan2f_p0`),
and its model in a rounding mode `m` (`Mathri.IR.Exp.evalM`). Against the general case of
`Mathri.Atan2.F32.Fn`:

* the binary64 result (the tiny branch's `pred(q0)`, or `r`) is rounded to binary32 on the words
  (`Mathri.F32.rndWIR`), the same in every mode;
* the tiny branch (`x > 0`, `|y| ≤ |x|`) takes `q0 < 2^-12` rather than `2^-26`: the core rounds
  `64q` to its table index, which rounding upward takes to `1` for a tiny `q`, and the table entry
  then cancels against the polynomial, leaving an error of about `2^-48`, too large against
  `atan q` below `2^-12`; there `q0` itself is within `2^-25` of `atan q`.

The shell (`Mathri.Atan2.atan2fIR`) is that of the other programs, words only.
-/
module

public import Mathri.Atan2.F32.Fn
public import Mathri.Atan.F32.AnyMode.Fn
import Mathri.F32.RndW

@[expose] public section

namespace Mathri.Atan2

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Atan (AtWords atKM atKIR atKIR_evalM ofWM wOne wPI2 wPI)

/-- `2^-12` in binary64. -/
def w2m12 : Nat := 0x3f30000000000000

/-! ## The model in the mode `m` -/

section
variable (m : Mode)

/-- `r` from the core in the mode `m`: `K`, `π/2 - K`, `π - K` or `π/2 + K`. -/
def a2fRM (W : AtWords) (xpos inv : Bool) (q : Binary64) : Binary64 :=
  let k := atKM m W q
  if xpos then (if inv then sub64M m (f64w wPI2) k else k)
  else (if inv then add64M m (f64w wPI2) k else sub64M m (f64w wPI) k)

/-- The general case after the choice of `a`, `b`, in the mode `m`. -/
def a2fBodyM (W : AtWords) (a b : Binary64) (xpos inv : Bool) : BitVec 32 :=
  let q0 := div64M m a b
  if decide ((if xpos then (if inv then f64w wOne else q0) else f64w wOne) < f64w w2m12) then
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (F32.rndWF
      (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits q0) - 1#64).toNat)))
  else
    let q := if decide (q0 < f64w w2m60) then f64w 0 else q0
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (F32.rndWF (a2fRM m W xpos inv q)))

/-- The general case on `ux`, `ax`, `ay` (finite, nonzero) in the mode `m`. -/
def a2fGenM (W : AtWords) (ux ax ay : BitVec 32) : BitVec 32 :=
  let inv := decide (ax.toNat < ay.toNat)
  a2fBodyM m W (ofWM m (if inv then ax else ay)) (ofWM m (if inv then ay else ax))
    (decide (ux.toNat < (0x80000000#32).toNat)) inv

end

/-! ## The program -/

/-- The general case, in a context `[ux, ax, ay, …]`. -/
def a2fGenIRW (W : AtWords) {Γ : List Ty} : Exp (.u32 :: .u32 :: .u32 :: Γ) .u32 :=
  -- [inv, ux, ax, ay]
  .note (.rem "atan2f in every rounding mode, general case (both finite, nonzero): q0 = a/b") <|
  .note (.rem "with a <= b the magnitudes |x|, |y| in binary64. inv: |y| > |x|.") <|
  .let_ "inv" (.ult (v# 1) (v# 2))
  -- [mn, inv, ux, ax, ay]
  (.let_ "mn" (.ite (v# 0) (v# 2) (v# 3))
  -- [mx, mn, inv, ux, ax, ay]
  (.let_ "mx" (.ite (v# 1) (v# 4) (v# 3))
  -- [a, mx, mn, inv, ux, ax, ay]
  (.let_ "a" (.ext (.ofBits (v# 1)))
  -- [b, a, mx, mn, inv, ux, ax, ay]
  (.let_ "b" (.ext (.ofBits (v# 1)))
  -- [q0, b, a, mx, mn, inv, ux, ax, ay]
  (.let_ "q0" (.div64 (v# 1) (v# 0))
  -- [xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
  (.let_ "xpos" (.ult (v# 6) (.word 0x80000000#32))
  (.note (.rem "\nTiny case (x > 0, |y| <= |x|, q0 < 2^-12): atan q0 is within 2^-25 relative") <|
   .note (.rem "of q0 and below it; round the binary64 just below q0 to binary32 on its words.") <|
  .ite (.lt64 (.ite (v# 0) (.ite (v# 6) (.f64 wOne) (v# 1)) (.f64 wOne)) (.f64 w2m12))
    (.bits (F32.rndWIR (.ofBits64 (.isub (.bits64 (v# 1)) (.word 1#64)))))
    -- [q, xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
    (.note (.rem "\nq0 < 2^-60 is replaced by 0 for the core.") <|
    .let_ "q" (.ite (.lt64 (v# 1) (.f64 w2m60)) (.f64 0) (v# 1))
    -- [k, q, xpos, q0, b, a, mx, mn, inv, ux, ax, ay]
    (.let_ "k" (atKIR W)
    (.note (.rem "k = arctan q; the angle is k, pi/2 - k, pi - k or pi/2 + k by x > 0 and inv;") <|
     .note (.rem "rounded on the words, the same in every mode.") <|
    .bits (F32.rndWIR (.ite (v# 2)
        (.ite (v# 8) (.sub64 (.f64 wPI2) (v# 0)) (v# 0))
        (.ite (v# 8) (.add64 (.f64 wPI2) (v# 0)) (.sub64 (.f64 wPI) (v# 0)))))))))))))))

/-- `mathri_atan2f_p0`. -/
def atan2fFnW (W : AtWords) (name : String) : Fn2 := ⟨name, atan2fIR (a2fGenIRW W)⟩

/-! ## The program in the mode `m` is the model -/

section
variable (m : Mode) (pool : Nat → Binary32)

private theorem a2fGenIRW_evalM (W : AtWords) {Γ : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ) :
    (a2fGenIRW W).evalM m pool (.cons ux (.cons ax (.cons ay ρ))) = a2fGenM m W ux ax ay := by
  simp only [a2fGenIRW, Exp.evalM, Env.get, atKIR_evalM, F32.rndWIR_evalM]
  rfl

private theorem a2fMagIR_evalM {Γ : List Ty} {gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32}
    {genF : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ'),
      gen.evalM m pool (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (ax ay ux : BitVec 32) (ρ : Env Γ) :
    (a2fMagIR gen).evalM m pool (.cons ax (.cons ay (.cons ux ρ))) = a2fMag genF ux ax ay := by
  simp only [a2fMagIR, Exp.evalM, Env.get, hgen, decide_eq_true_eq]
  rfl

private theorem atan2fIR_evalM {gen : ∀ {Γ' : List Ty}, Exp (.u32 :: .u32 :: .u32 :: Γ') .u32}
    {genF : BitVec 32 → BitVec 32 → BitVec 32 → BitVec 32}
    (hgen : ∀ {Γ' : List Ty} (ux ax ay : BitVec 32) (ρ : Env Γ'),
      gen.evalM m pool (.cons ux (.cons ax (.cons ay ρ))) = genF ux ax ay)
    (y x : Binary32) :
    (atan2fIR gen).evalM m pool (.cons x (.cons y .nil)) = atan2fG genF y x := by
  simp only [atan2fIR, Exp.evalM, Env.get, a2fMagIR_evalM m pool hgen, decide_eq_true_eq]
  rfl

end

theorem atan2fFnW_runM (m : Mode) (W : AtWords) (name : String) (y x : Binary32) :
    (atan2fFnW W name).runM m y x = atan2fG (a2fGenM m W) y x :=
  atan2fIR_evalM m _ (fun ux ax ay ρ => a2fGenIRW_evalM m _ W ux ax ay ρ) y x

end Mathri.Atan2
