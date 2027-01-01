/-
The cells of `mathri_tgammaf_cr` (`Mathri.Tgamma.F32.CR.Estrin.Fn`) in the caller's mode, for the modes
other than round-to-nearest (docs/tgamma.md), with the cell's index and the pole of
`Mathri.Lgamma.lgmI`, `Mathri.Lgamma.lgmT`, which no mode changes:

    |x| < 4, i < 44, |t| > 2^-18:   (float)(g·(1/d))     g on the row i, d = i < 24 ? t : 1
    otherwise:                      the program `g` of every mode

A few listed inputs next to a midpoint take that program too (`X`).
-/
module

public import Mathri.Tgamma.F32.CR.Estrin.Fn
public import Mathri.Erf.EstrinFmaM
public import Mathri.Lgamma.F32.CR.Estrin.NoFma.Fn

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Lgamma FloatLib.Floats

/-! ## The model -/

/-- The divisor. -/
def tgdD (m : Mode) (x : Binary32) : Binary32 :=
  if (lgmI m x).toNat < 24 then lgmT m x else lgmW 0x3f800000#32

/-- The kernel. -/
def tgdKer (m : Mode) (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  ExecFloat.Binary.mul (est14.fltFM m (lgmH m x) (row16 T 14 (lgmI m x)))
    (ExecFloat.Binary.div (f64w 0x3ff0000000000000) (extM m (tgdD m x)) m) m

/-- Whether `|t| > 2^-18`, on its word. -/
def tgdFar (t : Binary32) : Prop := (0x36800000#32 : BitVec 32).toNat < (lgmWd t &&& 0x7fffffff#32).toNat

instance (t : Binary32) : Decidable (tgdFar t) := by unfold tgdFar; infer_instance

/-- Whether `|x| < 4`, on its word. -/
def tgdSmall (x : Binary32) : Prop := (lgmWd x &&& 0x7fffffff#32).toNat < (0x40800000#32 : BitVec 32).toNat

instance (x : Binary32) : Decidable (tgdSmall x) := by unfold tgdSmall; infer_instance

/-- Whether the cells run. -/
def tgdIn (X : List (BitVec 32)) (m : Mode) (x : Binary32) : Prop :=
  tgdSmall x ∧ (lgmI m x).toNat < 44 ∧ tgdFar (lgmT m x) ∧ lgmWd x ∉ X

instance (X : List (BitVec 32)) (m : Mode) (x : Binary32) : Decidable (tgdIn X m x) := by
  unfold tgdIn; infer_instance

/-! ## The program -/

theorem est14IR_evalM (T : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (h : Binary64)
    (i : BitVec 32) (ρ : Env Γ) :
    (est14IR T).evalM m pool (.cons h (.cons i ρ)) = est14.fltFM m h (row16 T 14 i) := by
  simp only [est14, h8, Tr.quad, Tr.h4, Tr.h2, Tr.fltFM, Nat.reduceAdd,
    row16_getD T i (show 0 < 14 by norm_num), row16_getD T i (show 1 < 14 by norm_num),
    row16_getD T i (show 2 < 14 by norm_num), row16_getD T i (show 3 < 14 by norm_num),
    row16_getD T i (show 4 < 14 by norm_num), row16_getD T i (show 5 < 14 by norm_num),
    row16_getD T i (show 6 < 14 by norm_num), row16_getD T i (show 7 < 14 by norm_num),
    row16_getD T i (show 8 < 14 by norm_num), row16_getD T i (show 9 < 14 by norm_num),
    row16_getD T i (show 10 < 14 by norm_num), row16_getD T i (show 11 < 14 by norm_num),
    row16_getD T i (show 12 < 14 by norm_num), row16_getD T i (show 13 < 14 by norm_num)]
  simp only [est14IR, Exp.evalM, Env.get, Nat.reduceAdd, f64w]

/-- The fast path, in the context `[t, i, x]`. -/
def tgdFast (T : List (BitVec 64)) : Exp [.f32, .u32, .f32] .f32 :=
  .note (.rem "The divisor d is t = x - n in the cells next to a pole, and 1 elsewhere.") <|
  .let_ "d" (.ite (.ult (v# 1) (.word 24#32)) (v# 0) (.ofBits (.word 0x3f800000#32))) <|
  -- [d, t, i, x]
  .note (.rem "h = x - (i - 19)/8 is the offset in the cell.") <|
  .let_ "h" (.ext (.sub (v# 3)
    (.sub (.ofBits (.iadd (.word lgmB) (.iadd (v# 2) (v# 2)))) (.ofBits (.word lgmM))))) <|
  .note (.rem "Result g/d in binary32: the reciprocal of d runs beside the polynomial.") <|
  .rnd (.mul64 (.let_ "i" (v# 3) (.let_ "h" (v# 1) (est14IR T)))
    (.div64 (.f64 0x3ff0000000000000) (.ext (v# 1))))

theorem tgdFast_evalM (T : List (BitVec 64)) (m : Mode) (pool : Nat → Binary32) (t x : Binary32)
    (i : BitVec 32) :
    (tgdFast T).evalM m pool (.cons t (.cons i (.cons x .nil))) =
      rndM m (ExecFloat.Binary.mul
        (est14.fltFM m (extM m (ExecFloat.Binary.sub x (lgmC m i) m)) (row16 T 14 i))
        (ExecFloat.Binary.div (f64w 0x3ff0000000000000)
          (extM m (if i.toNat < 24 then t else lgmW 0x3f800000#32)) m) m) := by
  simp only [tgdFast, Exp.evalM, Env.get, est14IR_evalM, decide_eq_true_eq, rndM, extM, f64w, lgmC]
  rfl

/-- `1` where the word `v# 0` is listed. -/
def tgdHardIR {Γ : List Ty} : List (BitVec 32) → Exp (.u32 :: Γ) .u32
  | [] => .word 0#32
  | w :: X => .ite (.eq (v# 0) (.word w)) (.word 1#32) (tgdHardIR X)

theorem tgdHardIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) (u : BitVec 32) :
    ∀ X : List (BitVec 32), (tgdHardIR X).evalM m pool (.cons u ρ) = if u ∈ X then 1#32 else 0#32
  | [] => by simp [tgdHardIR, Exp.evalM]
  | w :: X => by
    simp only [tgdHardIR, Exp.evalM, Env.get, decide_eq_true_eq, tgdHardIR_evalM m pool ρ u X, List.mem_cons]
    by_cases h : u = w <;> simp [h]

/-- The program's body. -/
def tgdBody (X : List (BitVec 32)) (fast : Exp [.f32, .u32, .f32] .f32) (cold : String)
    (g : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .note (.rem "The other modes, in the caller's. |x| >= 4 or NaN: no cell.") <|
  .ite (.expect (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x40800000#32)) true)
    (.note (.rem "s = x + 1.5*2^19 is a multiple of 1/16 within 1/16 of x, in any rounding mode.") <|
    .let_ "s" (.add (v# 0) (.ofBits (.word lgmM))) <|
    .note (.rem "i: the cell of width 1/8 centred on (i - 19)/8 that holds x.") <|
    .let_ "i" (.shr (.iadd (.isub (.bits (v# 0)) (.word lgmB))
      (.ite (.lt (.sub (v# 0) (.ofBits (.word lgmM))) (v# 1)) (.word 1#32) (.word 0#32))) 1) <|
    -- [i, s, x]
    .ite (.expect (.ult (v# 0) (.word 44#32)) true)
      (.note (.rem "n = (i - 19)/8 rounded to an integer, ties to even; t = x - n.") <|
      .let_ "qn" (.shr (.iadd (.iadd (.iadd (v# 0) (.word 13#32)) (.word 3#32))
        (.and (.shr (.iadd (v# 0) (.word 13#32)) 3) (.word 1#32))) 3) <|
      .let_ "t" (.sub (v# 3) (.sub (.ofBits (.iadd (.word 0x4b400000#32) (v# 0)))
        (.ofBits (.word 0x4b400004#32)))) <|
      -- [t, qn, i, s, x]
      .note (.rem "A few listed inputs, and |t| <= 2^-18, need the program of every input.") <|
      .let_ "w" (.bits (v# 4)) <|
      .let_ "hard" (tgdHardIR X) <|
      -- [hard, w, t, qn, i, s, x]
      .ite (.expect (.ult (.ite (.ult (.word 0x36800000#32) (.and (.bits (v# 2)) (.word 0x7fffffff#32)))
          (v# 0) (.word 1#32)) (.word 1#32)) true)
        (.let_ "x" (v# 6) (.let_ "i" (v# 5) (.let_ "t" (v# 4)
          (.call (ps := [.f32, .u32, .f32]) (params := ["x", "i", "t"]) "tgammaf_cr_cells" .hot
            fast (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))
        (.call (ps := [.f32]) (params := ["x"]) cold .cold g (.tcons (v# 6) .tnil)))
      (.call (ps := [.f32]) (params := ["x"]) cold .cold g (.tcons (v# 2) .tnil)))
    (.call (ps := [.f32]) (params := ["x"]) cold .cold g (.tcons (v# 0) .tnil))

private theorem tgdBody_evalM (X : List (BitVec 32)) (fast : Exp [.f32, .u32, .f32] .f32) (cold : String)
    (g : Exp [.f32] .f32) (m : Mode) (pool : Nat → Binary32) (x : Binary32) :
    (tgdBody X fast cold g).evalM m pool (.cons x .nil) =
      if tgdSmall x then
        if (lgmI m x).toNat < 44 then
          if tgdFar (lgmT m x) ∧ lgmWd x ∉ X then
            fast.evalM m pool (.cons (lgmT m x) (.cons (lgmI m x) (.cons x .nil)))
          else g.evalM m pool (.cons x .nil)
        else g.evalM m pool (.cons x .nil)
      else g.evalM m pool (.cons x .nil) := by
  have h44 : (44#32 : BitVec 32).toNat = 44 := rfl
  have h1 : ∀ (p : Prop) [Decidable p] (b : Prop) [Decidable b],
      ((if p then (if b then (1#32 : BitVec 32) else 0#32) else 1#32).toNat < (1#32 : BitVec 32).toNat) ↔
        (p ∧ ¬ b) := fun p _ b _ => by
    by_cases hp : p <;> by_cases hb : b <;> simp [hp, hb]
  simp only [tgdBody, Exp.evalM, Env.get, decide_eq_true_eq, Env.pushT, lgmT, lgmQ, lgmQn, lgmI, lgmS, lgmW,
    h44, tgdSmall, tgdFar, tgdHardIR_evalM]
  simp only [← lgmWd.eq_1, h1]
  rfl

/-- The program of the modes other than round-to-nearest. -/
def tgdFn (T : List (BitVec 64)) (X : List (BitVec 32)) (cold : String) (g : Fn1) (name : String) : Fn1 :=
  ⟨name, tgdBody X (tgdFast T) cold g.body⟩

/-- **The program is its model.** -/
theorem tgdFn_runM (T : List (BitVec 64)) (X : List (BitVec 32)) (cold : String) (g : Fn1) (name : String)
    (m : Mode) (x : Binary32) :
    (tgdFn T X cold g name).runM m x = if tgdIn X m x then rndM m (tgdKer m T x) else g.runM m x := by
  unfold tgdFn Fn1.runM
  simp only
  rw [tgdBody_evalM, tgdFast_evalM]
  unfold tgdIn tgdKer tgdD lgmH
  split_ifs <;> first | rfl | tauto

/-- The program of both: to nearest the cells of `Mathri.Tgamma.tgEstFn`, in the other modes these. -/
def tgEstDirFn (T : List (BitVec 64)) (X : List (BitVec 32)) (cold : String) (g : Fn1) (name : String) : Fn1 :=
  F32.dualFn name (poleRnFn (tgFast T) cold g name) (tgdFn T X cold g name)

theorem tgEstDirFn_runM (T : List (BitVec 64)) (X : List (BitVec 32)) (cold : String) (g : Fn1)
    (name : String) (m : Mode) : (tgEstDirFn T X cold g name).runM m =
      if m = .nearest then (poleRnFn (tgFast T) cold g name).run else (tgdFn T X cold g name).runM m :=
  F32.dualFn_runM _ _ _ _

end Mathri.Tgamma
