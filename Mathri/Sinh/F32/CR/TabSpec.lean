/-
`mathri_sinhf_cr` and `mathri_coshf_cr` on tables (docs/sinhf.md) are correctly rounded in every rounding
mode, in front of programs that are:

    2^-7 ≤ |x| < 255/128:    rnd of the addition theorem      `Mathri.Sinh.Tab.hypF`
    255/128 ≤ |x| < 88:      rnd of ±(E/2 ∓ 1/(2E))            `Mathri.Sinh.Tab.bigF`
    2^-12 ≤ |x| < 2^-7:      rnd of a polynomial               `Mathri.Sinh.Tab.smallF`
    |x| < 2^-12, and from the overflow threshold up: one FMA   `Mathri.Sinh.Ends.endF`
    0, ±∞, NaN, 88 ≤ |x| < 89.4: the program `slow`

In a vector the second and third kernels take a constant in place of the lanes outside their range
(`maskIR`): x86 converts a subnormal binary32 to binary64 in microcode. For the first the choice would lie
on the path of nearly every input.

The axioms `Mathri.TMD.sinhf_cell` and `coshf_cell` (margin `2^-48·f(x)`) decide the positive inputs that
they do not list; the functions are odd and even, so a negative input has the cell of its magnitude
(`symCell`). The listed inputs, of both signs, are evaluated in each mode.
-/
module

public import Mathri.Exp2.F32.CR.FastM
public import Mathri.Sinh.F32.CR.HypSpec
public import Mathri.Sinh.F32.CR.SmallKer
public import Mathri.Sinh.F32.CR.Ends
public import Mathri.Sinh.F32.CR.CellPoly.TMD
public import Mathri.Sinh.F32.CR.Sym
public import Mathri.Sinh.F32.CR.CellPoly.Spec
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.Real.Exp
import Mathri.Real.Exp2
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Sinh.Tab

open Mathri.IR Mathri.F64 Mathri.FastM FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The two fast paths: `2^-7 ≤ |x| < 255/128`, `255/128 ≤ |x| < 88`. -/
def range : Range := ⟨0x3c000000, 0x3fff0000, 0⟩
def rangeB : Range := ⟨0x3fff0000, 0x42b00000, 0⟩

/-- Where the polynomials answer to the axioms: `2^-12 ≤ |x| < 2^-7`. -/
def rangeS : Range := ⟨0x39800000, 0x3c000000, 0⟩

/-! ## Both signs -/

theorem hypR_abs (cosh : Bool) (x : ℝ) : |hypR cosh x| = hypR cosh |x| := by
  cases cosh with
  | false => simp only [hypR, Bool.false_eq_true, ite_false]; exact Real.abs_sinh x
  | true => simp only [hypR, ite_true]; rw [Real.cosh_abs, abs_of_pos (Real.cosh_pos x)]

/-! ## The fast paths -/

/-- The checks of an instance: the table, and the listed inputs of the three kernels. -/
structure HypOK (cosh : Bool) (T : List (BitVec 64)) (near : List (ℕ × ℕ))
    (hardS hard hardB : List (ℕ × List ℕ)) : Prop where
  tab : scOK T = true
  keys : (near.all fun p => p.1 < 2 ^ 31) = true
  tiny : HardOK rangeS (!cosh) (smallF cosh) (symNear near) hardS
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

theorem hypR_le (cosh : Bool) {x : ℝ} (hx : |x| < 88) : |hypR cosh x| ≤ 2 ^ (127 : ℤ) := by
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
private theorem rangeS_ok : rangeS.ok := by unfold Range.ok rangeS; norm_num

/-! ## The program -/

/-- The test of a range. -/
def rangeIR (R : Range) : Exp [.u32, .f32] .bool :=
  .ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo)))
    (.word (BitVec.ofNat 32 (R.hi - R.lo)))

/-- `x` in the range, its lower end outside: the kernels' argument. -/
def maskIR (R : Range) : Exp [.u32, .f32] .f32 := .ite (rangeIR R) (v# 1) (.f32 R.lo)

/-- One kernel, on the `x` of `maskIR` in variable 0, and `els` outside its range. -/
def maskBranchIR (R : Range) (ker : Exp [.f32, .u32, .f32] .f64) (els : Exp [.u32, .f32] .f32) :
    Exp [.u32, .f32] .f32 :=
  .ite (.expect (rangeIR R) true) (.rnd (.let_ "xm" (maskIR R) ker)) els

theorem maskBranchIR_evalM (m : Mode) {R : Range} (hR : R.mask = 0)
    {ker : Exp [.f32, .u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ y ux x, ker.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons ux (.cons x .nil))) = K y) {els : Exp [.u32, .f32] .f32}
    {g : Binary32 → Binary32} (x : Binary32)
    (hg : els.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = g x) :
    (maskBranchIR R ker els).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = fastF R K g m x := by
  unfold maskBranchIR maskIR rangeIR fastF Range.mag
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hK, hg, hR, ne_eq, not_true_eq_false, and_false,
    ite_false]
  split_ifs <;> rfl

/-- `bigIR` on the `x` of variable 0. -/
def bigMIR (cosh : Bool) : Exp [.f32, .u32, .f32] .f64 :=
  .note (.rem "E = e^|x|, scaled; the result is E/2 -+ 1/(2 E)") <|
  .let_ "E" (.call (ps := [.f32, .u32]) (params := ["a", "ux"]) "expf_kernel" .hot Mathri.Exp.Tab.kIR
    (.tcons (.abs (v# 0)) (.tcons (v# 1) .tnil)))
  (if cosh then .add64 (.mul64 (.f64 wHalf) (v# 0)) (.div64 (.f64 wHalf) (v# 0))
  else .let_ "h" (.ofBits64 (.table "" halfT (.shr (.bits (v# 1)) 31)))
    (.sub64 (.mul64 (v# 0) (v# 1)) (.div64 (v# 0) (v# 1))))

private theorem bigMIR_evalM (cosh : Bool) (m : Mode) (y : Binary32) (ux : BitVec 32) (x : Binary32) :
    (bigMIR cosh).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons ux (.cons x .nil))) = bigF cosh m y := by
  have h : (Exp.call (Γ := [.f32, .u32, .f32]) (ps := [.f32, .u32])
      (params := ["a", "ux"]) "expf_kernel" .hot
      Mathri.Exp.Tab.kIR (.tcons (.abs (v# 0)) (.tcons (v# 1) .tnil))).evalM m
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons ux (.cons x .nil))) =
      Mathri.Exp.Tab.kF m (ExecFloat.Binary.abs y) :=
    Mathri.Exp.Tab.kIR_evalM m ux (ExecFloat.Binary.abs y)
  unfold bigMIR bigF
  rw [Exp.evalM, Exp.evalM, h]
  generalize Mathri.Exp.Tab.kF m (ExecFloat.Binary.abs y) = e
  cases cosh <;> rfl

/-- `smallF` on the `x` of variable 0. -/
def smallMIR (cosh : Bool) : Exp [.f32, .u32, .f32] .f64 :=
  .note (.rem "Small |x|: the Taylor polynomial, in binary64.") <|
  -- z: [z, r, xm, ux, x]
  .let_ "r" (.ext (v# 0)) (.let_ "z" (.mul64 (v# 0) (v# 0))
    (if cosh then .fma64 (v# 0) (.fma64 (v# 0) (.f64 wH1) (.f64 wH0)) (.f64 wOneS)
    else .fma64 (v# 1) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wG1) (.f64 wG0)) (.f64 wBias)) (v# 1)))

theorem smallMIR_evalM (cosh : Bool) (m : Mode) (y : Binary32) (ux : BitVec 32) (x : Binary32) :
    (smallMIR cosh).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons ux (.cons x .nil))) = smallF cosh m y := by
  cases cosh <;> rfl

/-- The words of the ends. -/
def endW (cosh : Bool) : Ends.W := if cosh then Ends.coshW else Ends.sinhW

/-- The program; with `inf` the overflow is `±∞` in every mode. -/
def hypFn (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String) (inf : Bool := false) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) (branchIR range (hypIR T cosh) (maskBranchIR rangeB (bigMIR cosh)
    (maskBranchIR rangeS (smallMIR cosh) (Ends.endIR (endW cosh) inf slow))))⟩

private theorem hypFn_runM (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String) (inf : Bool)
    (m : Mode) (x : Binary32) : (hypFn T cosh slow name inf).runM m x =
      fastF range (hypF T cosh m) (fastF rangeB (bigF cosh m) (fastF rangeS (smallF cosh m)
        (Ends.endF (endW cosh) inf m (slow.runM m)) m) m) m x :=
  branchIR_evalM m range (hypIR_evalM T cosh m) _ x (maskBranchIR_evalM m rfl (bigMIR_evalM cosh m) x
    (maskBranchIR_evalM m rfl (smallMIR_evalM cosh m) x (Ends.endIR_evalM _ inf slow m x)))

/-- On the inputs of its range a path without a mask is its kernel. -/
theorem fastF_on {m : Mode} {R : Range} (h0 : R.mask = 0) (hR : R.ok) (K : Binary32 → Binary64)
    (s : Binary32 → Binary32) {x : Binary32} (h1 : R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi) : fastF R K s m x = rndM m (K x) := by
  obtain ⟨r1, r2, r3⟩ := hR
  have hm : R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) := by
    unfold Range.mag
    rw [BitVec.toNat_sub, F32.word_abs_toNat _ (F32.bits32_lt x)]
    simp only [BitVec.toNat_ofNat]
    omega
  unfold fastF
  dsimp only
  rw [ite_eq_left hm, h0]
  exact ite_eq_right fun h => h.2 rfl

/-- The bounds of a range of words. -/
theorem range_val {x : Binary32} (hx : F32.Fin32 x) {lo hi : ℕ} (hl : 2 ^ 23 ≤ lo) (hl' : lo < hi)
    (h1 : lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < hi) :
    F32.wordAbs32 lo ≤ |F32.val x| ∧ |F32.val x| < F32.wordAbs32 hi := by
  obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx hl
  refine ⟨?_, (F32.word_cmp32 hx (hl.trans hl'.le)).1 h2⟩
  rcases h1.eq_or_lt with h | h
  · exact (c2 h.symm).ge
  · exact (c3 h).le

private theorem has_of {R : Range} (h0 : R.mask = 0) {w : ℕ} (h1 : R.lo ≤ w % 2 ^ 31)
    (h2 : w % 2 ^ 31 < R.hi) : R.has w = true := by
  unfold Range.has
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, h0, true_or, and_true]
  exact ⟨h1, h2⟩

/-- **Every nonzero input below 88 rounds correctly**, whatever `slow` is. -/
theorem hyp_round {cosh : Bool} {T : List (BitVec 64)} {near : List (ℕ × ℕ)}
    {hardS hard hardB : List (ℕ × List ℕ)} (h : HypOK cosh T near hardS hard hardB)
    (hax : Mathri.TMD.HypCell (hypR cosh) 0x39800000 0x42b2d4fd near) (m : Mode) (slow : Fn1)
    (name : String) (inf : Bool) {x : Binary32} (h0 : F32.val x ≠ 0)
    (hn : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000) :
    F32.IsRound m (hypR cosh (F32.val x)) ((hypFn T cosh slow name inf).runM m x) := by
  have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
  have hr : ∀ {lo : ℕ}, 0x39800000 ≤ lo → lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → _ :=
    fun {lo} a b => symCell (hypR_abs cosh) h.keys hax hx (a.trans b) (hn.trans (by norm_num))
  rw [hypFn_runM]
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x39800000 with h1 | h1
  · rw [fastF_off range_ok _ _ (by unfold range; dsimp only; omega),
      fastF_off rangeB_ok _ _ (by unfold rangeB; dsimp only; omega),
      fastF_off rangeS_ok _ _ (by unfold rangeS; dsimp only; omega)]
    cases cosh with
    | false => exact Ends.sinh_tiny inf m _ hx h0 h1
    | true => exact Ends.cosh_tiny inf m _ hx h0 h1
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3c000000 with h2 | h2
  · rw [fastF_off range_ok _ _ (by unfold range; dsimp only; omega),
      fastF_off rangeB_ok _ _ (by unfold rangeB; dsimp only; omega), fastF_on rfl rangeS_ok _ _ h1 h2]
    obtain ⟨hlo, hhi⟩ := range_val hx (by norm_num) (by norm_num) h1 h2
    rw [show F32.wordAbs32 0x39800000 = 1 / 4096 by unfold F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 0x3c000000 = 1 / 128 by unfold F32.wordAbs32; norm_num] at hhi
    obtain ⟨yf, ye⟩ := smallF_spec cosh m hx hlo hhi
    exact fast_isRound h.tiny (has_of rfl h1 h2) (hypR_sgn cosh hx h0) (hypR_ne h0)
      (hypR_le cosh (hhi.trans (by norm_num))) (b := 1 / 2 ^ 48) (b' := 2 / 2 ^ 52) (by norm_num)
      (by norm_num) (hr le_rfl h1) yf ye
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x3fff0000 with h3 | h3
  · rw [fastF_on rfl range_ok _ _ h2 h3]
    obtain ⟨hlo, hhi⟩ := range_val hx (by norm_num) (by norm_num) h2 h3
    rw [show F32.wordAbs32 0x3c000000 = 1 / 128 by unfold F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 0x3fff0000 = 255 / 128 by unfold F32.wordAbs32; norm_num] at hhi
    obtain ⟨yf, ye⟩ := hypF_spec h.tab cosh m hx hlo hhi
    exact fast_isRound h.small (has_of rfl h2 h3) (hypR_sgn cosh hx h0) (hypR_ne h0)
      (hypR_le cosh (hhi.trans (by norm_num))) (b := 1 / 2 ^ 48) (b' := 7 / 2 ^ 52) (by norm_num)
      (by norm_num) (hr (by norm_num) h2) yf ye
  · rw [fastF_off range_ok _ _ (by unfold range; dsimp only; omega), fastF_on rfl rangeB_ok _ _ h3 hn]
    obtain ⟨hlo, hhi⟩ := range_val hx (by norm_num) (by norm_num) h3 hn
    rw [show F32.wordAbs32 0x3fff0000 = 255 / 128 by unfold F32.wordAbs32; norm_num] at hlo
    rw [show F32.wordAbs32 0x42b00000 = 88 by unfold F32.wordAbs32; norm_num] at hhi
    obtain ⟨yf, ye⟩ := bigF_spec cosh m hx hlo hhi
    exact fast_isRound h.big (has_of rfl h3 hn) (hypR_sgn cosh hx h0) (hypR_ne h0) (hypR_le cosh hhi)
      (b := 1 / 2 ^ 48) (b' := 13 / 2 ^ 52) (by norm_num) (by norm_num) (hr (by norm_num) h3) yf ye

/-- From 88 up, and at `±0`, the program is its end. -/
theorem hyp_end (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String) (inf : Bool) (m : Mode)
    {x : Binary32} (hx : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 ∨
      0x42b00000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    (hypFn T cosh slow name inf).runM m x = Ends.endF (endW cosh) inf m (slow.runM m) x := by
  rw [hypFn_runM, fastF_off range_ok _ _ (by unfold range; dsimp only; omega),
    fastF_off rangeB_ok _ _ (by unfold rangeB; dsimp only; omega),
    fastF_off rangeS_ok _ _ (by unfold rangeS; dsimp only; omega)]

/-- At `±0`, `±∞`, NaN and below the overflow threshold from 88 up the program is `slow`. -/
theorem hyp_slow (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String) (inf : Bool) (m : Mode)
    {x : Binary32} (hx : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 ∨
      0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∨
      (0x42b00000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b2d4fd)) :
    (hypFn T cosh slow name inf).runM m x = slow.runM m x := by
  rw [hyp_end _ _ _ _ _ _ (by omega)]
  have hl : (endW cosh).lo = 0x42b00000 ∧ (endW cosh).len = 0x2d4fd := by cases cosh <;> exact ⟨rfl, rfl⟩
  rcases hx with h | h | ⟨h, h'⟩
  · exact Ends.endF_slow _ (by rw [hl.1, hl.2]; norm_num) _ _ _ (.inl h)
  · exact Ends.endF_slow _ (by rw [hl.1, hl.2]; norm_num) _ _ _ (.inr h)
  · exact Ends.endF_gap _ (by rw [hl.1, hl.2]; norm_num) _ _ _ (by rw [hl.1]; exact h)
      (by rw [hl.1, hl.2]; exact h')

theorem nan_word {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  by_contra h
  exact F32.nan_not_fin hx (F32.fin_of_magword (by omega))

/-- **Every nonzero input** rounds correctly if it does in `slow`. -/
private theorem hyp_all {cosh : Bool} {T : List (BitVec 64)} {near : List (ℕ × ℕ)}
    {hardS hard hardB : List (ℕ × List ℕ)} (h : HypOK cosh T near hardS hard hardB)
    (hax : Mathri.TMD.HypCell (hypR cosh) 0x39800000 0x42b2d4fd near) (m : Mode) {slow : Fn1}
    (name : String) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hs : F32.IsRound m (hypR cosh (F32.val x)) (slow.runM m x)) :
    F32.IsRound m (hypR cosh (F32.val x)) ((hypFn T cosh slow name).runM m x) := by
  have hi := (F32.fin_iff_word x).1 hx
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x42b00000 with h1 | h1
  · exact hyp_round h hax m slow name false h0 h1
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x42b2d4fd with h2 | h2
  · rw [hyp_slow _ _ _ _ _ _ (.inr (.inr ⟨h1, h2⟩))]; exact hs
  · rw [hyp_end _ _ _ _ _ _ (.inr h1)]
    cases cosh with
    | false => exact Ends.sinh_big m _ h2 (by omega)
    | true => exact Ends.cosh_big m _ h2 (by omega)

/-- **`sinhf`**, in front of a program that keeps the promise in the mode `m`. -/
theorem sinhFn_spec {T : List (BitVec 64)} {near : List (ℕ × ℕ)}
    {hardS hard hardB : List (ℕ × List ℕ)} (h : HypOK false T near hardS hard hardB)
    (hax : Mathri.TMD.HypCell Real.sinh 0x39800000 0x42b2d4fd near) (m : Mode) {slow : Fn1}
    (hs : SinhSpec32RM m (slow.runM m)) (name : String) :
    SinhSpec32RM m ((hypFn T false slow name).runM m) := by
  refine ⟨fun x hx h0 => hyp_all h hax m name hx h0 (hs.1 x hx h0), ?_, ?_, fun x hx => ?_,
    fun x hx h0 => ?_⟩
  · rw [hyp_slow _ _ _ _ _ _ (.inr (.inl (by decide)))]; exact hs.2.1
  · rw [hyp_slow _ _ _ _ _ _ (.inr (.inl (by decide)))]; exact hs.2.2.1
  · rw [hyp_slow _ _ _ _ _ _ (.inr (.inl (nan_word hx)))]; exact hs.2.2.2.1 x hx
  · rw [hyp_slow _ _ _ _ _ _ (.inl (F32.word_zero hx h0))]; exact hs.2.2.2.2 x hx h0

/-- **`coshf`**, in front of a program that keeps the promise in the mode `m`. -/
theorem coshFn_spec {T : List (BitVec 64)} {near : List (ℕ × ℕ)}
    {hardS hard hardB : List (ℕ × List ℕ)} (h : HypOK true T near hardS hard hardB)
    (hax : Mathri.TMD.HypCell Real.cosh 0x39800000 0x42b2d4fd near) (m : Mode) {slow : Fn1}
    (hs : CoshSpec32RM m (slow.runM m)) (name : String) :
    CoshSpec32RM m ((hypFn T true slow name).runM m) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases h0 : F32.val x = 0
    · rw [hyp_slow _ _ _ _ _ _ (.inl (F32.word_zero hx h0))]; exact hs.1 x hx
    · exact hyp_all h hax m name hx h0 (hs.1 x hx)
  · rw [hyp_slow _ _ _ _ _ _ (.inr (.inl (nan_word hx)))]; exact hs.2.1 x hx
  · rw [hyp_slow _ _ _ _ _ _ (.inr (.inl (by decide)))]; exact hs.2.2.1
  · rw [hyp_slow _ _ _ _ _ _ (.inr (.inl (by decide)))]; exact hs.2.2.2

end Mathri.Sinh.Tab
