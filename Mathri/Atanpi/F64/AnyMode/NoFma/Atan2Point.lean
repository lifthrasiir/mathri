/-
In the no-FMA p4 and p6 programs, take every gap larger than 61 exponent
steps out of the double-double kernel. In the octant next to zero we have
enough budget to use a quotient and one multiply.
-/
module

public import Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Ratio
public import Mathri.Atanpi.F64.AnyMode.NoFma.Atan2Spec
import Mathri.Atan2.F64.AnyMode.Spec
import Mathri.F64.Special
import Mathri.F64.Sign
import Mathri.Promise

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode.NoFma
open Mathri.IR Mathri.F64 Mathri.Atan2.F64.AnyMode Mathri.Atanpi Mathri.Atanpi.F64.AnyMode
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000

/-- `x` is positive and the magnitude word of `y` is far below it. -/
noncomputable def ratioArm (y x : Binary64) : Bool :=
  aoOk x && aoOk y && !(aoSw y x || aoNeg x) &&
    decide (wA2Gap.toNat < (aoWd y x - aoWn y x).toNat)

noncomputable def a2rF (m : Mode) (y x : Binary64) : Binary64 :=
  if ratioArm y x then ExecFloat.Binary.mul (ExecFloat.Binary.div y x m) (d64 wIvH) m
  else a2nF m y x

/-- Use y/y for lanes taking the half-turn or quarter-turn result, so the
unused quotient cannot overflow. On [gap, wd, wn, neg, sw, wy, wx, x, y]. -/
def a2rGapIR : Exp [.bool, .u64, .u64, .bool, .bool, .u64, .u64, .f64, .f64] .f64 :=
  .let_ "h" a2FarIR <|
  .let_ "side" (.ite (v# 5) (.bconst true) (v# 4)) <|
  .let_ "q" (.mul64 (.div64 (v# 10) (.ite (v# 0) (v# 10) (v# 9))) (.f64 wIvH)) <|
  .ite (v# 1) (v# 2) (v# 0)

/-- The gap test of `a2SelIR`, now independent of the quadrant. -/
def a2rSelIR : Exp [.f64, .f64] .f64 :=
  .let_ "wx" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  .let_ "wy" (.and (.bits64 (v# 2)) (.word 0x7fffffffffffffff#64)) <|
  .let_ "sw" (.ult (v# 1) (v# 0)) <|
  .let_ "neg" (.ult (.word 0x7fffffffffffffff#64) (.bits64 (v# 3))) <|
  .let_ "wn" (.ite (v# 1) (v# 3) (v# 2)) <|
  .let_ "wd" (.ite (v# 2) (v# 3) (v# 4)) <|
  .let_ "gap" (.ult (.word wA2Gap) (.isub (v# 0) (v# 1))) <|
  .ite (.expect (v# 0) false) a2rGapIR
    (.call (ps := [.f64, .f64]) (params := ["y", "x"]) "atan2pi_main_nf" .hot (a2nMainIR fixDDIR)
      (.tcons (v# 8) (.tcons (v# 7) .tnil)))

def a2rFn : Fn2D :=
  ⟨"mathri_atan2pi_p4_any_nf",
    .ite (.expect (.ult (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
        (.word 0x7fefffffffffffff#64)) true)
      (.ite (.expect (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
          (.word 0x7fefffffffffffff#64)) true) a2rSelIR (.ofBits64 (.word 0x7ff8000000000000#64)))
      (.ofBits64 (.word 0x7ff8000000000000#64))⟩

private theorem a2rSel_eval (m : Mode) (pool : Nat → Binary32) (y x : Binary64) :
    a2rSelIR.evalM m pool (.cons x (.cons y .nil)) =
      if decide (wA2Gap.toNat < (aoWd y x - aoWn y x).toNat) then
        if aoSw y x || aoNeg x then a2Far m y x
        else ExecFloat.Binary.mul (ExecFloat.Binary.div y x m) (d64 wIvH) m
      else a2nMain fixDD m y x := by
  have e := a2nMainIR_evalM fixDDIR fixDD
    (fun _ m pool s p ρ => by simp only [fixDDIR_evalM]) m pool y x
  have sw : decide ((bits64 x &&& 0x7fffffffffffffff#64).toNat <
      (bits64 y &&& 0x7fffffffffffffff#64).toNat) = aoSw y x := rfl
  have neg : decide ((0x7fffffffffffffff#64).toNat < (bits64 x).toNat) = aoNeg x := rfl
  simp only [bits64] at sw neg
  simp only [a2rSelIR, a2rGapIR, a2FarIR, Exp.evalM, Env.get, Env.pushT, List.reverseAux, sw, neg, e, aoWn, aoWd, a2Far,
    absW, bits64, d64]
  have side (a b : Bool) : (if a then true else b) = (a || b) := by cases a <;> rfl
  have sel (s : Bool) (z : Binary64) :
      (if s then z else ExecFloat.Binary.mul (ExecFloat.Binary.div y (if s then y else x) m)
        (ExecFloat.Binary.ofNatBits wIvH) m) =
      (if s then z else ExecFloat.Binary.mul (ExecFloat.Binary.div y x m)
        (ExecFloat.Binary.ofNatBits wIvH) m) := by
    cases s <;> rfl
  rw [side, sel]

theorem a2rFn_runM (m : Mode) (y x : Binary64) : a2rFn.runM m y x = a2rF m y x := by
  unfold a2rFn Fn2D.runM
  have ok (z : Binary64) : decide (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) &&&
      0x7fffffffffffffff#64) - 1#64).toNat < (0x7fefffffffffffff#64).toNat) = aoOk z := rfl
  simp only [Exp.evalM, Env.get, a2rSel_eval, ok]
  unfold a2rF ratioArm a2nF a2nG a2FarC
  generalize decide (wA2Gap.toNat < (aoWd y x - aoWn y x).toNat) = g
  generalize (aoSw y x || aoNeg x) = s
  cases aoOk x <;> cases aoOk y <;> cases g <;> cases s <;> rfl

/-- Sixteen ulps in a directed mode. -/
theorem a2rF_spec {m : Mode} (hm : IvDir m) (y x : Binary64) :
    ExecFloat.Binary.isNaN (a2rF m y x) = true ∨
      (Fin64 y ∧ Fin64 x ∧ val y ≠ 0 ∧ val x ≠ 0 ∧ Fin64 (a2rF m y x) ∧
        |val (a2rF m y x) - atan2piR (val y) (val x)| ≤ 2 ^ (4 : ℤ) * ulp (atan2piR (val y) (val x))) := by
  unfold a2rF
  split
  next hr =>
    have no (a b : Bool) : (!(a || b)) = true ↔ a = false ∧ b = false := by
      cases a <;> cases b <;> decide
    simp only [ratioArm, Bool.and_eq_true, no, decide_eq_true_eq] at hr
    obtain ⟨⟨⟨ox, oy⟩, sw, neg⟩, gap⟩ := hr
    obtain ⟨fx, x0, -⟩ := ao_ok ox
    obtain ⟨fy, y0, -⟩ := ao_ok oy
    have pos : 0 < val x := by
      unfold aoNeg at neg
      rw [decide_eq_false_iff_not, sp64_bits] at neg
      exact lt_of_le_of_ne ((val_word_sign x fx).1 (by change ¬(2^63-1 < _) at neg; omega)) x0.symm
    have le : (absW y).toNat ≤ (absW x).toNat := not_lt.1 (of_decide_eq_false sw)
    simp only [aoWn, aoWd, sw, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_sub_of_le (BitVec.le_def.2 le),
      show wA2Gap.toNat = 61 * 2^52 from rfl] at gap
    rw [show (2 : ℝ)^(4 : ℤ) = 16 by norm_num]
    exact .inr ⟨fy, fx, y0, x0, ratio_spec m ox oy pos (by omega)⟩
  next =>
    rcases a2nF_spec hm y x with h | ⟨fy, fx, y0, x0, fr, er⟩
    · exact .inl h
    · exact .inr ⟨fy, fx, y0, x0, fr, er.trans
        (le_mul_of_one_le_left ((abs_nonneg _).trans er) (by norm_num))⟩

end Mathri.Atanpi.F64.AnyMode.NoFma
