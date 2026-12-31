/-
The ends of `powf(x, y)` and `powrf(x, y)` in any rounding mode, or NaN ends: on normal `|x| ≠ 1`
and finite `y ≠ 0`, with `x > 0` or (for `powf`) `y` an integer, `t = y·log2|x|` of
`Mathri.Pow.F32.AnyMode.Fn` and the binary32 cell of `2^t·(1 ∓ 2^-37)`, read on the words
(`Mathri.F32.cwIR`); next to `1`, above `2^128` and below `2^-150` the cell is known from `t`
alone. NaN leaves the rest to the program of round-to-nearest.

`powInFn_runM` is what the program computes, `powIn_spec` its result.
-/
module

public import Mathri.Pow.F32.AnyMode.Fn
public import Mathri.Pow.F32.AnyMode.Inst
public import Mathri.Pow.F32.Fn
public import Mathri.F32.CellWords
public import Mathri.IR.ModeIn
public import Mathri.Pow.Spec
import Mathri.Pow.F32.FastFns
import Mathri.Pow.F32.Word
import Mathri.F32.Interval
import Mathri.F32.EndsX
import Mathri.F32.EndsEx
import Mathri.F32.InShellSpec
import Mathri.F32.Decode
import Mathri.F32.Ops
import Mathri.Pow.F32.AnyMode.Ends
import Mathri.F32.Class
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F64.ModeRound
import Mathri.F64.Bits
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Any

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Exp2 Mathri.Pow.F32.Fast FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (l64TabOK)
open Mathri.F32 (wordOf Ends32 endsW cwIR cwM EnclX)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- `124`. -/
def wMid : Nat := 0x405f000000000000

/-- The ends of the cell of the word `w`, with the sign `s`. -/
def wordEndsIR {Γ : List Ty} (w : Exp Γ .u32) (s : Exp Γ .bool) : Exp Γ (.tup [.f32, .f32]) :=
  .tcons (.ofBits (.ite s (.or (.iadd w (.word 1#32)) (.word 0x80000000#32)) w))
    (.tcons (.ofBits (.ite s (.or w (.word 0x80000000#32)) (.iadd w (.word 1#32)))) .tnil)

def nanInIR {Γ : List Ty} : Exp Γ (.tup [.f32, .f32]) :=
  .tcons (.ofBits (.word 0x7fc00000#32)) (.tcons (.ofBits (.word 0x7fc00000#32)) .tnil)

/-- The ends of `±2^t` on `[t, …]`, the sign `neg`. -/
def endsTIR {Γ : List Ty} (neg : Exp (.f64 :: Γ) .bool) : Exp (.f64 :: Γ) (.tup [.f32, .f32]) :=
  .note (.rem "|t| < 2^-30: 2^t is in the cell below or above 1") <|
  .ite (.lt64 (.mul64 (v# 0) (v# 0)) (.f64 wSqT))
    (.let_ "w" (.ite (.lt64 (v# 0) (.f64 0)) (.word 0x3f7fffff#32) (.word 0x3f800000#32))
      (wordEndsIR (v# 0) (neg.rename fun i => .succ i))) <|
  .note (.rem "Far out the cell is that of the largest float, or of 0") <|
  .ite (.lt64 (v# 0) (.f64 wOvf))
    (.ite (.lt64 (v# 0) (.f64 wUnd)) (wordEndsIR (.word 0#32) neg)
      (.ite (.lt64 (v# 0) (.f64 wMid))
        (.note (.rem "2^t is between E*(1 -+ 2^-37)") <|
          .let_ "E" expIR
          (.let_ "lo" (.mul64 (v# 0) (.f64 wLoE))
          (.let_ "hi" (.mul64 (v# 1) (.f64 wHiE))
          -- [hi, lo, E, t]
          (.let_ "s" (neg.rename fun i => .succ (.succ (.succ i)))
          (.let_ "hb" (.bits64 (v# 1))
          (.let_ "lb" (.bits64 (v# 3)) cwIR))))))
        nanInIR))
    (wordEndsIR (.word 0x7f7fffff#32) neg)

/-- The sign of the result, the magnitude words and the original arguments. -/
abbrev InCtx : List Ty := [.bool, .u32, .u32, .u32, .u32, .f32, .f32]

abbrev InBody := Exp InCtx (.tup [.f32, .f32])

def inCore (nf : Bool) (T : List (BitVec 64)) : InBody :=
  .let_ "yd" (.ext (v# 5))
  (.let_ "x'" (.ofBits (v# 3))
  (fkInIR nf T (gIR nf (.let_ "t" (.mul64 (v# 10) (v# 0)) (endsTIR (v# 12))))))

def inGate (pr : Bool) (body : InBody) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "Only for normal |x| != 1, finite y != 0, and x > 0 or y an integer; NaN leaves") <|
  .note (.rem "the rest to the round-to-nearest program.") <|
  .let_ "ux" (.bits (v# 1))
  (.let_ "uy" (.bits (v# 1))
  (.let_ "ax" (.and (v# 1) (.word 0x7fffffff#32))
  (.let_ "ay" (.and (v# 1) (.word 0x7fffffff#32))
  -- [ay, ax, uy, ux, y, x]
  (.ite (.ult (.isub (v# 1) (.word 0x00800000#32)) (.word 0x7f000000#32))
    (.ite (.eq (v# 1) (.word 0x3f800000#32)) nanInIR
    (.ite (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32))
      (.ite (match pr with
          | true => .ult (v# 3) (.word 0x80000000#32)
          | false => .ite (.ult (v# 3) (.word 0x80000000#32)) (.bconst true) (Mathri.Pow.yIntIR (v# 0)))
        (.let_ "neg" (match pr with
          | true => .bconst false
          | false => .ite (.ult (v# 3) (.word 0x80000000#32)) (.bconst false) (Mathri.Pow.yOddIR (v# 0)))
        body)
        nanInIR)
      nanInIR))
    nanInIR))))

/-- The program on `[y, x]`: `powf`, or `powr` (`pr`). -/
def powInIR (nf pr : Bool) (T : List (BitVec 64)) : Exp [.f32, .f32] (.tup [.f32, .f32]) :=
  inGate pr (inCore nf T)

def powInFn (nf pr : Bool) (name : String) : Fn2I := ⟨name, powInIR nf pr tab⟩

/-! ## The values -/

def nanE : Ends32 := endsW 0x7fc00000#32 0x7fc00000#32

/-- The ends of the cell of the word `w` with the sign `s`. -/
def wordE (w : BitVec 32) (s : Bool) : Ends32 :=
  endsW (if s then (w + 1#32) ||| 0x80000000#32 else w)
    (if s then w ||| 0x80000000#32 else w + 1#32)

def endsTM (m : Mode) (neg : Bool) (t : Binary64) : Ends32 :=
  if mul64M m t t < f64w wSqT then
    wordE (if t < f64w 0 then 0x3f7fffff#32 else 0x3f800000#32) neg
  else if t < f64w wOvf then
    if t < f64w wUnd then wordE 0#32 neg
    else if t < f64w wMid then
      cwM (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mul64M m (expM m t) (f64w wLoE))))
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (mul64M m (expM m t) (f64w wHiE)))) neg
    else nanE
  else wordE 0x7f7fffff#32 neg

/-- The words of the shell. -/
def domIn (pr : Bool) (ux uy : BitVec 32) : Bool :=
  decide (((ux &&& 0x7fffffff#32) - 0x00800000#32).toNat < (0x7f000000#32).toNat) &&
  !decide ((ux &&& 0x7fffffff#32) = 0x3f800000#32) &&
  decide (((uy &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat) &&
  (decide (ux.toNat < (0x80000000#32).toNat) || (!pr && yIntW (uy &&& 0x7fffffff#32)))

def negIn (pr : Bool) (ux uy : BitVec 32) : Bool :=
  !pr && !decide (ux.toNat < (0x80000000#32).toNat) && yOddW (uy &&& 0x7fffffff#32)

/-- `|x|`. -/
def absF (x : Binary32) : Binary32 :=
  ExecFloat.Binary.ofNatBits (wordOf x &&& 0x7fffffff#32).toNat

def powInM (nf pr : Bool) (m : Mode) (T : List (BitVec 64)) (x y : Binary32) : Ends32 :=
  if domIn pr (wordOf x) (wordOf y) = true then
    endsTM m (negIn pr (wordOf x) (wordOf y)) (powT nf m T (absF x) y)
  else nanE

theorem wordEndsIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (w : Exp Γ .u32) (s : Exp Γ .bool) (ρ : Env Γ) :
    (wordEndsIR w s).evalM m pool ρ = wordE (w.evalM m pool ρ) (s.evalM m pool ρ) := by
  simp only [wordEndsIR, Exp.evalM]
  rfl

private theorem endsTIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (neg : Exp (.f64 :: Γ) .bool) (t : Binary64) (ρ : Env Γ) (s : Bool)
    (h1 : neg.evalM m pool (.cons t ρ) = s)
    (h2 : ∀ w : BitVec 32,
      (neg.rename fun i => .succ i : Exp (.u32 :: .f64 :: Γ) .bool).evalM m pool
        (.cons w (.cons t ρ)) = s)
    (h3 : ∀ a b c : Binary64, (neg.rename fun i => .succ (.succ (.succ i)) :
        Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .bool).evalM m pool
      (.cons a (.cons b (.cons c (.cons t ρ)))) = s) :
    (endsTIR neg).evalM m pool (.cons t ρ) = endsTM m s t := by
  unfold endsTIR endsTM
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, wordEndsIR_evalM, h1, h2, h3, expIR_evalM,
    Mathri.F32.cwIR_evalM, nanInIR]
  rfl

private theorem yIntIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ay : Exp Γ .u32)
    (ρ : Env Γ) : (Mathri.Pow.yIntIR ay).evalM m pool ρ = yIntW (ay.evalM m pool ρ) := by
  simp only [Mathri.Pow.yIntIR, yIntW, Mathri.Pow.yFracZeroIR, yFracZero, yShift, Exp.evalM, Env.get]
  rfl

private theorem yOddIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ay : Exp Γ .u32)
    (ρ : Env Γ) : (Mathri.Pow.yOddIR ay).evalM m pool ρ = yOddW (ay.evalM m pool ρ) := by
  simp only [Mathri.Pow.yOddIR, yOddW, Mathri.Pow.yFracZeroIR, yFracZero, yShift, Exp.evalM, Env.get]
  rfl

/-- The pool of `runM`. -/
local notation "consts" => (fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

/-- `absF` is finite and positive, and the domain of the logarithm. -/
theorem in_abs_dom {pr : Bool} {x y : Binary32} (h : domIn pr (wordOf x) (wordOf y) = true) :
    powfG'.evalP P0 (.cons y (.cons (absF x) .nil)) = true ∧ F32.Fin32 x ∧ F32.Fin32 y ∧
      F32.val (absF x) = |F32.val x| ∧ F32.val x ≠ 0 ∧ F32.val y ≠ 0 ∧ |F32.val x| ≠ 1 := by
  unfold domIn at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, -⟩ := h
  have ax : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    Mathri.F32.word_abs_toNat _ (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have bx : ExecFloat.Binary.toNatBits (absF x) = (wordOf x &&& 0x7fffffff#32).toNat :=
    F32.toNatBits_ofNatBits32 _ (BitVec.isLt _)
  have wa : wordOf (absF x) = wordOf x &&& 0x7fffffff#32 := by
    apply BitVec.eq_of_toNat_eq
    rw [Mathri.F32.word32_toNat, bx]
  have g : powfG'.evalP P0 (.cons y (.cons (absF x) .nil)) = true := by
    unfold powfG' Fast.fkDomIR
    simp only [Exp.evalP, Env.get]
    change decide (_ = _) = true
    rw [decide_eq_true_iff]
    change (((if decide ((wordOf (absF x) - 0x00800000#32).toNat < (0x7f000000#32).toNat) = true
        then 0#32 else 1#32) ||| (if decide (((wordOf y &&& 0x7fffffff#32) - 1#32).toNat <
          (0x7f7fffff#32).toNat) = true then 0#32 else 1#32)) |||
      (if decide (wordOf (absF x) = 0x3f800000#32) = true then 1#32 else 0#32)) = 0#32
    rw [wa]
    simp only [h1, h2, h3, decide_true, decide_false, ite_true, Bool.false_eq_true, ite_false]
    decide
  obtain ⟨fa, a0, a1, fy, y0⟩ := powfG'_ends g
  have e : absF x = ExecFloat.Binary.abs x := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs x), F32.toNatBits_abs32,
      ← ax]
    rfl
  have fx : F32.Fin32 x := by
    refine Mathri.F32.fin_of_magword ?_
    have := (F32.fin_iff_word _).1 fa
    rw [bx, ax] at this
    omega
  have va : F32.val (absF x) = |F32.val x| := by rw [e, F32.val_abs fx]
  refine ⟨g, fx, fy, va, ?_, y0, ?_⟩
  · intro c
    rw [va, c, abs_zero] at a0
    exact lt_irrefl _ a0
  · intro c
    have := (powfG'_dom g).2.2.2.1
    exact this (va.trans c)

def inArgs (pr : Bool) (x y : Binary32) : Env InCtx :=
  .cons (negIn pr (wordOf x) (wordOf y)) (.cons (wordOf y &&& 0x7fffffff#32)
    (.cons (wordOf x &&& 0x7fffffff#32) (.cons (wordOf y) (.cons (wordOf x)
      (.cons y (.cons x .nil))))))

theorem inGate_evalM (pr : Bool) (m : Mode) (body : InBody) (x y : Binary32) :
    (inGate pr body).evalM m consts (.cons y (.cons x .nil)) =
      if domIn pr (wordOf x) (wordOf y) = true then body.evalM m consts (inArgs pr x y)
      else nanE := by
  have nanI : ∀ {Γ : List Ty} (ρ : Env Γ), (nanInIR).evalM m consts ρ = nanE := fun _ => rfl
  by_cases h : domIn pr (wordOf x) (wordOf y) = true
  swap
  · rw [ite_eq_right h]
    unfold domIn at h
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
      not_and] at h
    unfold inGate
    simp only [Exp.evalM, Env.get, nanI, decide_eq_true_eq]
    change (if ((wordOf x &&& 0x7fffffff#32) - 0x00800000#32).toNat < (0x7f000000#32).toNat then
      (if wordOf x &&& 0x7fffffff#32 = 0x3f800000#32 then nanE else
        (if ((wordOf y &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat then
          (if _ = true then _ else nanE) else nanE)) else nanE) = nanE
    split_ifs with c1 c2 c3 c4 <;> try rfl
    exfalso
    refine h ⟨⟨c1, c2⟩, c3⟩ ?_
    cases pr
    · simp only [Exp.evalM, Env.get, yIntIR_evalM, decide_eq_true_eq] at c4
      change (if (wordOf x).toNat < (0x80000000#32).toNat then true
        else yIntW (wordOf y &&& 0x7fffffff#32)) = true at c4
      simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq]
      split_ifs at c4 with d
      · exact .inl d
      · exact .inr c4
    · simp only [Exp.evalM, Env.get, decide_eq_true_eq] at c4
      simp only [Bool.not_true, Bool.false_and, Bool.or_false, decide_eq_true_eq]
      exact c4
  rw [ite_eq_left h]
  unfold domIn at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  unfold inGate
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  change (if ((wordOf x &&& 0x7fffffff#32) - 0x00800000#32).toNat < (0x7f000000#32).toNat then
      (if wordOf x &&& 0x7fffffff#32 = 0x3f800000#32 then nanE else
        (if ((wordOf y &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat then
          (if _ = true then _ else nanE) else nanE)) else nanE) = _
  rw [ite_eq_left h1, ite_eq_right h2, ite_eq_left h3, ite_eq_left]
  swap
  · cases pr
    · simp only [Exp.evalM, Env.get, yIntIR_evalM, decide_eq_true_eq]
      change (if (wordOf x).toNat < (0x80000000#32).toNat then true
        else yIntW (wordOf y &&& 0x7fffffff#32)) = true
      simp only [Bool.not_false, Bool.true_and, Bool.or_eq_true, decide_eq_true_eq] at h4
      split_ifs with d
      · rfl
      · exact h4.resolve_left d
    · simp only [Exp.evalM, Env.get, decide_eq_true_eq]
      simp only [Bool.not_true, Bool.false_and, Bool.or_false, decide_eq_true_eq] at h4
      exact h4
  have neg : ∀ (ρ : Env [.u32, .u32, .u32, .u32, .f32, .f32]),
      ρ = .cons (wordOf y &&& 0x7fffffff#32) (.cons (wordOf x &&& 0x7fffffff#32)
        (.cons (wordOf y) (.cons (wordOf x) (.cons y (.cons x .nil))))) →
      (match pr with
        | true => Exp.bconst false
        | false => Exp.ite (.ult (v# 3) (.word 0x80000000#32)) (.bconst false)
            (Mathri.Pow.yOddIR (v# 0))).evalM m consts ρ = negIn pr (wordOf x) (wordOf y) := by
    intro ρ hρ
    subst hρ
    unfold negIn
    cases pr
    · simp only [Exp.evalM, Env.get, yOddIR_evalM, decide_eq_true_eq, Bool.not_false,
        Bool.true_and]
      by_cases d : (wordOf x).toNat < (0x80000000#32).toNat
      · rw [ite_eq_left d, decide_eq_true d]; rfl
      · rw [ite_eq_right d, decide_eq_false d]; rfl
    · rfl
  unfold inArgs
  rw [← neg _ rfl]

theorem powInIR_evalM (nf pr : Bool) (m : Mode) (T : List (BitVec 64)) (x y : Binary32) :
    (powInIR nf pr T).evalM m consts (.cons y (.cons x .nil)) = powInM nf pr m T x y := by
  unfold powInM
  rw [powInIR, inGate_evalM]
  by_cases h : domIn pr (wordOf x) (wordOf y) = true
  swap
  · rw [ite_eq_right h, ite_eq_right h]
  rw [ite_eq_left h, ite_eq_left h]
  obtain ⟨g, _, fy, -, -, -, -⟩ := in_abs_dom h
  have fa : F32.Fin32 (absF x) := (powfG'_ends g).1
  have ey : extM m y = extF y := extM_eq m fy
  unfold inArgs inCore
  obtain ⟨j, u, ix, e1⟩ := fkInIR_evalM (Γ := [.f64, .bool, .u32, .u32, .u32, .u32, .f32, .f32])
    nf m consts T (gIR nf (.let_ "t" (.mul64 (v# 10) (v# 0)) (endsTIR (v# 12)))) fa
    (.cons (extF y) (.cons (negIn pr (wordOf x) (wordOf y)) (.cons (wordOf y &&& 0x7fffffff#32)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons (wordOf y) (.cons (wordOf x) (.cons y (.cons x
      .nil))))))))
  obtain ⟨p, q, w2, e2⟩ := gIR_evalM (Γ := [.u32, .u32, .u64, .f32, .f64, .bool, .u32, .u32, .u32,
      .u32, .f32, .f32]) nf m consts
    (.let_ "t" (.mul64 (v# 10) (v# 0)) (endsTIR (v# 12))) (ktM m T (absF x)) (wM nf m T (absF x))
    (.cons j (.cons u (.cons ix (.cons (absF x) (.cons (extF y) (.cons (negIn pr (wordOf x)
      (wordOf y)) (.cons (wordOf y &&& 0x7fffffff#32) (.cons (wordOf x &&& 0x7fffffff#32) (.cons
      (wordOf y) (.cons (wordOf x) (.cons y (.cons x .nil))))))))))))
  have e3 : (endsTIR (Γ := [.f64, .f64, .f64, .f64, .f64, .f64, .u32, .u32, .u64, .f32, .f64, .bool,
      .u32, .u32, .u32, .u32, .f32, .f32]) (v# 12)).evalM m consts
      (.cons (powT nf m T (absF x) y) (.cons (gM nf m (wM nf m T (absF x)) (ktM m T (absF x)))
        (.cons p (.cons q (.cons w2 (.cons (ktM m T (absF x)) (.cons (wM nf m T (absF x)) (.cons j
        (.cons u (.cons ix (.cons (absF x) (.cons (extF y) (.cons (negIn pr (wordOf x) (wordOf y))
        (.cons (wordOf y &&& 0x7fffffff#32) (.cons (wordOf x &&& 0x7fffffff#32) (.cons (wordOf y)
        (.cons (wordOf x) (.cons y (.cons x .nil))))))))))))))))))) =
      endsTM m (negIn pr (wordOf x) (wordOf y)) (powT nf m T (absF x) y) :=
    endsTIR_evalM m consts _ _ _ _ rfl (fun _ => rfl) (fun _ _ _ => rfl)
  refine Eq.trans (b := (fkInIR nf T (gIR nf (.let_ "t" (.mul64 (v# 10) (v# 0))
      (endsTIR (v# 12))))).evalM m consts ((.cons (absF x) (.cons (extF y)
      (.cons (negIn pr (wordOf x) (wordOf y)) (.cons (wordOf y &&& 0x7fffffff#32)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons (wordOf y) (.cons (wordOf x)
      (.cons y (.cons x .nil))))))))) :
      Env [.f32, .f64, .bool, .u32, .u32, .u32, .u32, .f32, .f32])) ?_ ?_
  · rw [← ey]
    rfl
  · rw [e1, e2, Exp.evalM]
    exact e3

/-! ## The enclosure -/

/-- The words of `wordE`. -/
private theorem wordE_cell {W : ℕ} (W1 : W + 1 < 0x7f800000) {X : ℝ} (aX : F32.wordVal W < X)
    (bX : X < F32.wordVal (W + 1)) (s : Bool) {w : BitVec 32} (hw : w = BitVec.ofNat 32 W) :
    EnclX (wordE w s).1 (wordE w s).2.1 (if s then -X else X) := by
  have e1 : (w + 1#32).toNat = W + 1 := by
    rw [hw, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have e0 : w.toNat = W := by rw [hw, BitVec.toNat_ofNat]; omega
  have sgn : ∀ v : BitVec 32, v.toNat < 2 ^ 31 → (v ||| 0x80000000#32).toNat = v.toNat + 2 ^ 31 := by
    intro v hv
    rw [BitVec.toNat_or, show (0x80000000#32).toNat = 1 <<< 31 by decide, Nat.or_comm,
      ← Nat.shiftLeft_add_eq_or_of_lt hv, Nat.shiftLeft_eq]
    omega
  have h := F32.enclX_words W1 aX bX s
  cases s
  · change F32.EnclX (ExecFloat.Binary.ofNatBits w.toNat) (ExecFloat.Binary.ofNatBits (w + 1#32).toNat) X
    rw [e0, e1]; exact h
  · change F32.EnclX (ExecFloat.Binary.ofNatBits ((w + 1#32) ||| 0x80000000#32).toNat)
      (ExecFloat.Binary.ofNatBits (w ||| 0x80000000#32).toNat) (-X)
    rw [sgn _ (by omega), sgn _ (by omega), e0, e1]; exact h

/-- Above `2^128`. -/
private theorem wordE_big {X : ℝ} (h : 2 ^ 128 ≤ X) (s : Bool) :
    EnclX (wordE 0x7f7fffff#32 s).1 (wordE 0x7f7fffff#32 s).2.1 (if s then -X else X) := by
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := (2 ^ 24 - 1) * 2 ^ 104)
    (by decide +kernel)
  have p : (0 : ℝ) < 2 ^ 128 := by positivity
  have X0 : 0 < X := p.trans_le h
  have hE := F32.encl_max (f := X) (by rw [hMv]; push_cast; linarith only [h])
  have ne : ∀ z : Binary32, F32.Fin32 z → |F32.val z| < 2 ^ 128 := fun z hz =>
    (F32.abs_val_lt z hz).trans_le (le_of_eq (by norm_cast))
  have z0 : F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) ≠ 0 := by
    rw [hMv]; push_cast; norm_num
  cases s
  · change F32.EnclX (ExecFloat.Binary.ofNatBits 0x7f7fffff) (ExecFloat.Binary.ofNatBits 0x7f800000) X
    refine F32.enclX_of hE (fun z hz e => ?_) (fun _ _ e => absurd e z0)
      (fun hn => absurd hn (not_lt.2 X0.le))
    have := (abs_lt.1 (ne z hz)).2
    linarith only [this, e, h]
  · have n1 : (ExecFloat.Binary.ofNatBits 0xff800000 : Binary32) =
        -(ExecFloat.Binary.ofNatBits 0x7f800000 : Binary32) := by decide +kernel
    have n2 : (ExecFloat.Binary.ofNatBits 0xff7fffff : Binary32) =
        -(ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) := by decide +kernel
    change F32.EnclX (ExecFloat.Binary.ofNatBits 0xff800000) (ExecFloat.Binary.ofNatBits 0xff7fffff) (-X)
    rw [n1, n2]
    refine F32.enclX_of (F32.encl_neg hE) (fun z hz e => ?_)
      (fun hn => absurd hn (by rw [not_lt]; linarith only [X0]))
      (fun _ _ e => absurd e (by rw [F32.val_neg hMf, neg_eq_zero]; exact z0))
    have := (abs_lt.1 (ne z hz)).1
    linarith only [this, e, h]

private theorem cst {w : ℕ} {q : ℚ} (h : decodes w q = true) :
    Fin64 (f64w w) ∧ val (f64w w) = (q : ℝ) := of_decodes h

theorem endsTM_spec (m : Mode) {t : Binary64} {X : ℝ} (ft : Fin64 t) (X0 : X ≠ 0)
    (XB : |X| ≤ 2 ^ 140) (h : |val t - X| ≤ 1 / 2 ^ 45 * |X|) (neg : Bool) :
    ExecFloat.Binary.isNaN (endsTM m neg t).1 = true ∨
      EnclX (endsTM m neg t).1 (endsTM m neg t).2.1
        (if neg then -(2 : ℝ) ^ X else (2 : ℝ) ^ X) := by
  have pX := Mathri.Real.two_rpow_pos X
  unfold endsTM
  by_cases c0 : mul64M m t t < f64w wSqT
  · rw [ite_eq_left c0]
    obtain ⟨near, sgn⟩ := tiny_near m ft X0 XB h c0
    obtain ⟨n1, n2⟩ := abs_lt.1 near
    right
    by_cases g : t < f64w 0
    · rw [ite_eq_left g]
      have hX := sgn.1 g
      have below : (2 : ℝ) ^ X < 1 := by
        have := Mathri.Real.two_rpow_lt hX; rwa [Real.rpow_zero] at this
      have w0 : F32.wordVal 0x3f7fffff = 1 - 1 / 2 ^ 24 := by
        unfold F32.wordVal F32.wordAbs32; norm_num
      have w1 : F32.wordVal (0x3f7fffff + 1) = 1 := by unfold F32.wordVal F32.wordAbs32; norm_num
      exact wordE_cell (W := 0x3f7fffff) (by norm_num) (by rw [w0]; linarith only [n1])
        (by rw [w1]; exact below) neg rfl
    · rw [ite_eq_right g]
      have hX : 0 < X := lt_of_le_of_ne (not_lt.1 fun c' => g (sgn.2 c')) X0.symm
      have above : 1 < (2 : ℝ) ^ X := by
        have := Mathri.Real.two_rpow_lt hX; rwa [Real.rpow_zero] at this
      have w0 : F32.wordVal 0x3f800000 = 1 := by unfold F32.wordVal F32.wordAbs32; norm_num
      have w1 : F32.wordVal (0x3f800000 + 1) = 1 + 1 / 2 ^ 23 := by
        unfold F32.wordVal F32.wordAbs32; norm_num
      exact wordE_cell (W := 0x3f800000) (by norm_num) (by rw [w0]; exact above)
        (by rw [w1]; linarith only [n2]) neg rfl
  rw [ite_eq_right c0]
  by_cases c1 : t < f64w wOvf
  swap
  · rw [ite_eq_right c1]
    obtain ⟨fo, vo⟩ := ovf_val
    have c1' : 128 + 1 / 2 ^ 6 ≤ val t := by
      rw [← vo]; exact le_of_not_gt fun g => c1 ((lt_iff ft fo).2 g)
    right
    refine wordE_big ?_ neg
    rw [show (2 : ℝ) ^ (128 : ℕ) = (2 : ℝ) ^ ((128 : ℤ) : ℝ) by
      rw [Mathri.Real.two_rpow_int]; norm_num]
    exact Mathri.Real.two_rpow_le (by push_cast; exact big_X h c1')
  rw [ite_eq_left c1]
  obtain ⟨fo, vo⟩ := ovf_val
  have c1' := (lt_iff ft fo).1 c1
  rw [vo] at c1'
  obtain ⟨fu, vu⟩ := und_val
  by_cases c2 : t < f64w wUnd
  · rw [ite_eq_left c2]
    have c2' := (lt_iff ft fu).1 c2
    rw [vu] at c2'
    have Xs := small_X h c2'
    have w0 : F32.wordVal 0 = 0 := by unfold F32.wordVal; norm_num
    have w1 : F32.wordVal (0 + 1) = 2 ^ (-149 : ℤ) := by unfold F32.wordVal; norm_num
    right
    refine wordE_cell (W := 0) (by norm_num) (by rw [w0]; exact pX) ?_ neg rfl
    rw [w1, ← Mathri.Real.two_rpow_int]
    exact Mathri.Real.two_rpow_lt (by push_cast; linarith only [Xs])
  rw [ite_eq_right c2]
  have c2' : -150 - 1 / 2 ^ 6 ≤ val t := by
    rw [← vu]; exact le_of_not_gt fun g => c2 ((lt_iff ft fu).2 g)
  by_cases c3 : t < f64w wMid
  swap
  · rw [ite_eq_right c3]; exact .inl (by decide +kernel)
  rw [ite_eq_left c3]
  obtain ⟨fm, vm⟩ := cst (w := wMid) (q := 124) (by decide +kernel)
  have c3' := (lt_iff ft fm).1 c3
  rw [vm] at c3'
  push_cast at c3'
  obtain ⟨f1, f2, b1, av, va, a2u, lo⟩ := mid_ends m ft h c2' c1'
  have Xtop : X ≤ 125 := by
    obtain ⟨a, b⟩ := abs_le.1 h
    rcases le_total 0 X with h0 | h0
    · rw [abs_of_nonneg h0] at a b; norm_num at a b ⊢; linarith only [a, b, c3', h0]
    · linarith only [h0]
  have top : val (mul64M m (expM m t) (f64w wHiE)) ≤ 2 ^ 126 := by
    refine a2u.trans ?_
    have : (2 : ℝ) ^ X ≤ 2 ^ (125 : ℕ) := by
      rw [← Real.rpow_natCast 2 125]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact Xtop)
    linarith only [this, (by norm_num : (2 : ℝ) * 2 ^ (125 : ℕ) = 2 ^ 126)]
  have l0 : (1 : ℝ) / 2 ^ 1000 ≤ val (mul64M m (expM m t) (f64w wLoE)) := by
    refine le_trans ?_ b1
    have v0 : (1 : ℝ) / 2 ^ 152 ≤ (2 : ℝ) ^ X := le_trans (le_of_eq (by
      rw [show (-152 : ℝ) = ((-152 : ℤ) : ℝ) by norm_num, Real.rpow_intCast, zpow_neg, one_div]
      norm_num)) lo
    have : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 152 / 2 := by norm_num
    linarith only [this, v0]
  exact F32.cwM_spec f1 f2 l0 av va top neg

/-- A negative `x` to an integer `y`. -/
private theorem powR_abs {x y : ℝ} (x0 : x ≤ 0) (hy : IsInt y) [Decidable (IsOddInt y)] :
    powR x y = if IsOddInt y then -powR |x| y else powR |x| y := by
  obtain ⟨n, rfl⟩ := hy
  have e : x = -|x| := by rw [abs_of_nonpos x0, neg_neg]
  unfold powR
  rw [Real.rpow_intCast, Real.rpow_intCast]
  have o : IsOddInt (n : ℝ) ↔ Odd n := by
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨k, by exact_mod_cast hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by exact_mod_cast hk⟩
  split_ifs with h
  · conv_lhs => rw [e]
    exact (o.1 h).neg_zpow _
  · conv_lhs => rw [e]
    exact (Int.not_odd_iff_even.1 (o.not.1 h)).neg_zpow _

theorem powIn_spec {R Lh Ll : List (BitVec 64)} (hT : l64TabOK R Lh Ll = true) (nf pr : Bool)
    (m : Mode) (x y : Binary32) :
    ExecFloat.Binary.isNaN (powInM nf pr m (Fast.fkTab R Lh Ll) x y).1 = true ∨
      (F32.Fin32 x ∧ F32.Fin32 y ∧ F32.val x ≠ 0 ∧ |F32.val x| ≠ 1 ∧ F32.val y ≠ 0 ∧
        (0 < F32.val x ∨ (pr = false ∧ IsInt (F32.val y)))) ∧
      EnclX (powInM nf pr m (Fast.fkTab R Lh Ll) x y).1 (powInM nf pr m (Fast.fkTab R Lh Ll) x y).2.1
        (powR (F32.val x) (F32.val y)) := by
  unfold powInM
  by_cases h : domIn pr (wordOf x) (wordOf y) = true
  swap
  · rw [ite_eq_right h]; exact .inl (by decide +kernel)
  rw [ite_eq_left h]
  obtain ⟨g, fx, fy, va, x0, y0, x1⟩ := in_abs_dom h
  obtain ⟨ft, et, X0, XB⟩ := powT_spec nf m hT g
  have pa : 0 < F32.val (absF x) := by rw [va]; exact abs_pos.2 x0
  rcases endsTM_spec m ft X0 XB et (negIn pr (wordOf x) (wordOf y)) with c | c
  · exact .inl c
  rw [two_X pa, va] at c
  have h4 : (wordOf x).toNat < (0x80000000#32).toNat ∨
      (pr = false ∧ yIntW (wordOf y &&& 0x7fffffff#32) = true) := by
    unfold domIn at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at h
    exact h.2
  have sx : (wordOf x).toNat < (0x80000000#32).toNat ↔ 0 < F32.val x := by
    rw [F32.word32_toNat, show (0x80000000#32).toNat = 2 ^ 31 by decide]
    obtain ⟨s1, s2, -⟩ := F32.val_word_sign x fx
    constructor
    · intro c'; exact lt_of_le_of_ne (s1 c') x0.symm
    · intro c'
      by_contra d
      exact lt_irrefl _ (c'.trans_le (s2 (not_lt.1 d)))
  have ay : (wordOf y &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits y % 2 ^ 31 :=
    F32.word_abs_toNat _ (ExecFloat.Binary.toModel y).toNatBits_lt_two_pow
  right
  by_cases px : 0 < F32.val x
  · refine ⟨⟨fx, fy, x0, x1, y0, .inl px⟩, ?_⟩
    have n : negIn pr (wordOf x) (wordOf y) = false := by
      unfold negIn
      rw [decide_eq_true (sx.2 px)]
      cases pr <;> rfl
    rw [n, abs_of_pos px] at c
    rw [n]
    exact c
  have pf : pr = false ∧ IsInt (F32.val y) := by
    obtain ⟨p, i⟩ := h4.resolve_left (mt sx.1 px)
    exact ⟨p, (isInt_val_iff fy y0 _ ay).1 i⟩
  refine ⟨⟨fx, fy, x0, x1, y0, .inr pf⟩, ?_⟩
  classical
  have n : negIn pr (wordOf x) (wordOf y) = decide (IsOddInt (F32.val y)) := by
    unfold negIn
    rw [decide_eq_false (mt sx.1 px), pf.1]
    simp only [Bool.not_false, Bool.true_and]
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    exact isOddInt_val_iff fy y0 _ ay
  rw [n] at c ⊢
  simp only [decide_eq_true_eq] at c
  rw [powR_abs (not_lt.1 px) pf.2]
  exact c

end Mathri.Pow.F32.Any
