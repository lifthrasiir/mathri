/-
`mathri_sinhf_cr` and `mathri_coshf_cr` on tables (docs/sinhf.md) are correctly rounded in every rounding
mode, in front of programs that are:

    2^-7 ≤ |x| < 255/128:    rnd of the addition theorem      `Mathri.Sinh.Tab.hypF`
    255/128 ≤ |x| < 88:      rnd of ±(E/2 ∓ 1/(2E))            `Mathri.Sinh.Tab.bigF`
    otherwise:               the program `slow`

The axioms `Mathri.TMD.sinhf_cell` and `coshf_cell` (margin `2^-48·f(x)`) decide the positive inputs that
they do not list; the functions are odd and even, so a negative input has the cell of its magnitude
(`symCell`). The listed inputs, of both signs, are evaluated in each mode.
-/
module

public import Mathri.Exp2.F32.CR.FastM
public import Mathri.Sinh.F32.CR.HypSpec
public import Mathri.Sinh.F32.CR.CellPoly.TMD
public import Mathri.Sinh.F32.CR.Sym
public import Mathri.Sinh.F32.CR.CellPoly.Spec
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Word
import Mathri.Real.Exp
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Sinh.Tab

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The two fast paths: `2^-7 ≤ |x| < 255/128`, `255/128 ≤ |x| < 88`. -/
def range : Range := ⟨0x3c000000, 0x3fff0000, 0⟩
def rangeB : Range := ⟨0x3fff0000, 0x42b00000, 0⟩

/-! ## Both signs -/

theorem hypR_abs (cosh : Bool) (x : ℝ) : |hypR cosh x| = hypR cosh |x| := by
  cases cosh with
  | false => simp only [hypR, Bool.false_eq_true, ite_false]; exact Real.abs_sinh x
  | true => simp only [hypR, ite_true]; rw [Real.cosh_abs, abs_of_pos (Real.cosh_pos x)]

/-! ## The fast paths -/

/-- The checks of an instance: the table, and the listed inputs of the two fast paths. -/
structure HypOK (cosh : Bool) (T : List (BitVec 64)) (near : List (ℕ × ℕ))
    (hard hardB : List (ℕ × List ℕ)) : Prop where
  tab : scOK T = true
  keys : (near.all fun p => p.1 < 2 ^ 31) = true
  small : HardOK range (!cosh) (hypF T cosh) (symNear near) hard
  big : HardOK rangeB (!cosh) (bigF cosh) (symNear near) hardB

private theorem hypR_ne {cosh : Bool} {x : ℝ} (h0 : x ≠ 0) : hypR cosh x ≠ 0 := by
  cases cosh with
  | false => simp only [hypR, Bool.false_eq_true, ite_false]; exact Real.sinh_ne_zero.2 h0
  | true => simp only [hypR, ite_true]; exact (Real.cosh_pos x).ne'

private theorem hypR_sgn (cosh : Bool) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    hypR cosh (F32.val x) < 0 ↔
      ((!cosh) && decide (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x)) = true := by
  cases cosh with
  | false =>
    exact sgn_iff hx h0 (by
      simp only [hypR, Bool.false_eq_true, ite_false]; exact Real.sinh_neg_iff)
  | true =>
    simp only [hypR, ite_true, Bool.not_true, Bool.false_and, Bool.false_eq_true, iff_false, not_lt]
    exact (Real.cosh_pos _).le

private theorem hypR_le (cosh : Bool) {x : ℝ} (hx : |x| < 88) : |hypR cosh x| ≤ 2 ^ (127 : ℤ) := by
  have h1 : |hypR cosh x| ≤ Real.cosh x := by
    cases cosh with
    | false =>
      simp only [hypR, Bool.false_eq_true, ite_false]
      rw [Real.abs_sinh, ← Real.cosh_abs x]; exact (Real.sinh_lt_cosh _).le
    | true => simp only [hypR, ite_true]; rw [abs_of_pos (Real.cosh_pos x)]
  refine h1.trans ?_
  have h2 : Real.exp |x| ≤ 2 ^ (127 : ℤ) := by
    rw [Mathri.Real.exp_eq_two_rpow, ← Mathri.Real.two_rpow_int]
    refine Mathri.Real.two_rpow_le ?_
    rw [div_le_iff₀ Mathri.Real.log2_pos]
    have := Mathri.Real.ln2_mem.1
    have n : (693 / 1000 : ℝ) ≤ (Mathri.Real.ln2Lo : ℚ) := by
      unfold Mathri.Real.ln2Lo; push_cast; norm_num
    push_cast
    linarith only [hx, this, n]
  rw [← Real.cosh_abs x, Real.cosh_eq]
  have h3 : Real.exp (-|x|) ≤ 1 := by
    simp
  have h4 : (1 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  linarith only [h2, h3, h4]

private theorem range_mem {R : Range} {w : ℕ} (h : R.has w = true) :
    R.lo ≤ w % 2 ^ 31 ∧ w % 2 ^ 31 < R.hi := by
  unfold Range.has at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

private theorem range_ok : range.ok := by unfold Range.ok range; norm_num
private theorem rangeB_ok : rangeB.ok := by unfold Range.ok rangeB; norm_num

/-- The MathriIR program. -/
def hypFn (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String) : Fn1 :=
  fast2Fn range (hypIR T cosh) rangeB (bigIR cosh) slow name

private theorem hypFn_runM (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String)
    (m : Mode) (x : Binary32) : (hypFn T cosh slow name).runM m x =
      fastF range (hypF T cosh m) (fastF rangeB (bigF cosh m) (slow.runM m) m) m x :=
  fast2Fn_runM m range rangeB (hypIR_evalM T cosh m) (bigIR_evalM cosh m) slow name x

/-- **Every nonzero input rounds correctly** if it does in `slow`. -/
theorem hyp_round {cosh : Bool} {T : List (BitVec 64)} {near : List (ℕ × ℕ)}
    {hard hardB : List (ℕ × List ℕ)} (h : HypOK cosh T near hard hardB)
    (hax : Mathri.TMD.HypCell (hypR cosh) 0x39800000 0x42b2d4fd near) (m : Mode) {slow : Fn1}
    (hs : ∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
      F32.IsRound m (hypR cosh (F32.val x)) (slow.runM m x)) (name : String) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.IsRound m (hypR cosh (F32.val x)) ((hypFn T cosh slow name).runM m x) := by
  rw [hypFn_runM]
  refine fastF_spec range_ok (P := fun x y => F32.Fin32 x → F32.val x ≠ 0 →
    F32.IsRound m (hypR cosh (F32.val x)) y) (fun x => ?_) (fun x hx hR hlo hhi _ h0 => ?_) x hx h0
  · refine fastF_spec rangeB_ok (P := fun x y => F32.Fin32 x → F32.val x ≠ 0 →
      F32.IsRound m (hypR cosh (F32.val x)) y) hs (fun x hx hR hlo hhi _ h0 => ?_) x
    rw [show F32.wordAbs32 rangeB.lo = 255 / 128 by unfold rangeB F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 rangeB.hi = 88 by unfold rangeB F32.wordAbs32; norm_num] at hhi
    obtain ⟨yf, ye⟩ := bigF_spec cosh m hx hlo hhi
    obtain ⟨w1, w2⟩ := range_mem hR
    exact fast_isRound h.big hR (hypR_sgn cosh hx h0) (hypR_ne h0) (hypR_le cosh hhi)
      (b := 1 / 2 ^ 48) (b' := 13 / 2 ^ 52) (by norm_num) (by norm_num)
      (symCell (hypR_abs cosh) h.keys hax hx ((by decide : 0x39800000 ≤ rangeB.lo).trans w1)
        (w2.trans_le (by decide : rangeB.hi ≤ 0x42b2d4fd))) yf ye
  · rw [show F32.wordAbs32 range.lo = 1 / 128 by unfold range F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 range.hi = 255 / 128 by unfold range F32.wordAbs32; norm_num] at hhi
    obtain ⟨yf, ye⟩ := hypF_spec h.tab cosh m hx hlo hhi
    obtain ⟨w1, w2⟩ := range_mem hR
    exact fast_isRound h.small hR (hypR_sgn cosh hx h0) (hypR_ne h0)
      (hypR_le cosh (hhi.trans (by norm_num))) (b := 1 / 2 ^ 48) (b' := 7 / 2 ^ 52) (by norm_num)
      (by norm_num) (symCell (hypR_abs cosh) h.keys hax hx ((by decide : 0x39800000 ≤ range.lo).trans w1)
        (w2.trans_le (by decide : range.hi ≤ 0x42b2d4fd))) yf ye

/-- Outside both fast paths the program is `slow`. -/
private theorem hyp_off (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String) (m : Mode)
    {x : Binary32} (hx : ¬ (0x3c000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000)) :
    (hypFn T cosh slow name).runM m x = slow.runM m x := by
  rw [hypFn_runM, fastF_off range_ok _ _ (by unfold range; dsimp only; omega),
    fastF_off rangeB_ok _ _ (by unfold rangeB; dsimp only; omega)]

private theorem hyp_nan (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String) (m : Mode)
    {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    (hypFn T cosh slow name).runM m x = slow.runM m x := by
  rw [hypFn_runM, fastF_nan range_ok _ _ hx, fastF_nan rangeB_ok _ _ hx]

/-- **`sinhf`**, in front of a program that keeps the promise in the mode `m`. -/
theorem sinhFn_spec {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {hard hardB : List (ℕ × List ℕ)}
    (h : HypOK false T near hard hardB)
    (hax : Mathri.TMD.HypCell Real.sinh 0x39800000 0x42b2d4fd near) (m : Mode) {slow : Fn1}
    (hs : SinhSpec32RM m (slow.runM m)) (name : String) :
    SinhSpec32RM m ((hypFn T false slow name).runM m) := by
  refine ⟨fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · exact hyp_round h hax m hs.1 name hx h0
  · rw [hyp_off _ _ _ _ _ (by decide)]; exact hs.2.1
  · rw [hyp_off _ _ _ _ _ (by decide)]; exact hs.2.2.1
  · rw [hyp_nan _ _ _ _ _ hx]; exact hs.2.2.2.1 x hx
  · rw [hyp_off _ _ _ _ _ (by rw [F32.word_zero hx h0]; decide)]; exact hs.2.2.2.2 x hx h0

/-- **`coshf`**, in front of a program that keeps the promise in the mode `m`. -/
theorem coshFn_spec {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {hard hardB : List (ℕ × List ℕ)}
    (h : HypOK true T near hard hardB)
    (hax : Mathri.TMD.HypCell Real.cosh 0x39800000 0x42b2d4fd near) (m : Mode) {slow : Fn1}
    (hs : CoshSpec32RM m (slow.runM m)) (name : String) :
    CoshSpec32RM m ((hypFn T true slow name).runM m) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases h0 : F32.val x = 0
    · rw [hyp_off _ _ _ _ _ (by rw [F32.word_zero hx h0]; decide)]; exact hs.1 x hx
    · exact hyp_round h hax m (fun x hx _ => hs.1 x hx) name hx h0
  · rw [hyp_nan _ _ _ _ _ hx]; exact hs.2.1 x hx
  · rw [hyp_off _ _ _ _ _ (by decide)]; exact hs.2.2.1
  · rw [hyp_off _ _ _ _ _ (by decide)]; exact hs.2.2.2

end Mathri.Sinh.Tab
