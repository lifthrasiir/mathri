/-
`mathri_sinhf_cr` and `mathri_coshf_cr` on tables (docs/sinhf.md) are correctly rounded in every rounding
mode, in front of programs that are:

    2^-7 ≤ |x| < 255/128:    rnd of the addition theorem      `Mathri.Sinh.Tab.hypF`
    255/128 ≤ |x| < 88:      rnd of ±(E/2 ∓ 1/(2E))            `Mathri.Sinh.Tab.bigF`
    |x| < 2^-7:              rnd of a polynomial               `Mathri.Sinh.Tab.smallF`
      0 < |x| < 2^-12:         of x·(1 + 2^-28), 1 + 2^-28
    otherwise:               the program `slow`

In a vector the second and third kernels take a constant in place of the lanes outside their range
(`maskIR`): x86 converts a subnormal binary32 to binary64 in microcode. For the first the choice would lie
on the path of nearly every input.

The axioms `Mathri.TMD.sinhf_cell` and `coshf_cell` (margin `2^-48·f(x)`) decide the positive inputs that
they do not list; the functions are odd and even, so a negative input has the cell of its magnitude
(`symCell`). The listed inputs, of both signs, are evaluated in each mode.
-/
module

public import Mathri.Exp2.F32.CR.FastM
public import Mathri.Promise.Far
public import Mathri.Sinh.F32.CR.HypSpec
public import Mathri.Sinh.F32.CR.SmallKer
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

private theorem maskBranchIR_evalM (m : Mode) {R : Range} (hR : R.mask = 0)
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

/-- The word of `2^-7`. -/
def wSmallHi : BitVec 32 := 0x3c000000#32

/-- The test of the tiny inputs; `coshf` leaves 0 to its polynomial. -/
def tinyT (cosh : Bool) (ux : BitVec 32) : Prop :=
  if cosh then ((ux &&& 0x7fffffff#32) - 1#32).toNat < (0x397fffff#32).toNat
  else (ux &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat

instance (cosh : Bool) (ux : BitVec 32) : Decidable (tinyT cosh ux) := by
  unfold tinyT; exact inferInstance

/-- What the tiny inputs round. -/
noncomputable def tinyF (cosh : Bool) (m : Mode) (x : Binary32) : Binary64 :=
  if cosh then f64w wHUp else mul64M m (extM m x) (f64w wHUp)

/-- `|x| < 2^-7`, and `els` from there. -/
noncomputable def smallArmF (cosh : Bool) (m : Mode) (els : Binary32 → Binary32) (x : Binary32) :
    Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < wSmallHi.toNat then
    rndM m (if tinyT cosh ux then tinyF cosh m x else smallF cosh m x)
  else els x

/-- Its MathriIR. -/
def smallArmIR (cosh : Bool) (els : Exp [.u32, .f32] .f32) : Exp [.u32, .f32] .f32 :=
  .ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word wSmallHi))
    -- r: [r, ux, x]
    (.rnd (.note (.rem "Small |x|: the Taylor polynomial, in binary64.") <|
    .let_ "r" (.ext (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word wSmallHi)) (v# 1)
        (.f32 0x3b800000)))
    (if cosh then
      .ite (.ult (.isub (.and (v# 1) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x397fffff#32))
        (.opq64 (.f64 wHUp))
        -- z: [z, r, ux, x]
        (.let_ "z" (.mul64 (v# 0) (v# 0))
          (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wH1) (.f64 wH0)) (.f64 wOneS)))
    else
      .ite (.ult (.and (v# 1) (.word 0x7fffffff#32)) (.word 0x39800000#32))
        (.mul64 (v# 0) (.f64 wHUp))
        (.let_ "z" (.mul64 (v# 0) (v# 0))
          (.fma64 (v# 1) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wG1) (.f64 wG0)) (.f64 wBias)) (v# 1))))))
    els

private theorem smallArmIR_evalM (cosh : Bool) (m : Mode) {els : Exp [.u32, .f32] .f32}
    {g : Binary32 → Binary32} (x : Binary32)
    (hg : els.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) = g x) :
    (smallArmIR cosh els).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) =
      smallArmF cosh m g x := by
  unfold smallArmIR smallArmF tinyT tinyF smallF
  cases cosh <;>
    simp only [Exp.evalM, Env.get, decide_eq_true_eq, hg, ite_true, Bool.false_eq_true, ite_false] <;>
    split_ifs <;> rfl

/-- The program; `slow` as a function that is not cold (`Mathri.IR.Fn1.far`). -/
def hypFn (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String) : Fn1 :=
  ⟨name, .let_ "ux" (.bits (v# 0)) (branchIR range (hypIR T cosh) (maskBranchIR rangeB (bigMIR cosh)
    (smallArmIR cosh (slow.far (slow.name.drop 7).toString (v# 1)))))⟩

private theorem hypFn_runM (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String)
    (m : Mode) (x : Binary32) : (hypFn T cosh slow name).runM m x =
      fastF range (hypF T cosh m) (fastF rangeB (bigF cosh m) (smallArmF cosh m (slow.runM m)) m) m x :=
  branchIR_evalM m range (hypIR_evalM T cosh m) _ x (maskBranchIR_evalM m rfl (bigMIR_evalM cosh m) x
    (smallArmIR_evalM cosh m x rfl))

/-- A bound on the word is one on the value. -/
private theorem small_word {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    : (ExecFloat.Binary.toNatBits x % 2 ^ 31 < c → |F32.val x| < F32.wordAbs32 c) ∧
      (¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < c → F32.wordAbs32 c ≤ |F32.val x|) := by
  obtain ⟨c1, c2, c3⟩ := F32.word_cmp32 hx hc
  refine ⟨c1, fun h => ?_⟩
  rcases (not_lt.1 h).eq_or_lt with h | h
  · exact (c2 h.symm).ge
  · exact (c3 h).le

private theorem tinyT_iff (cosh : Bool) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    tinyT cosh (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) ↔
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 := by
  have hw := F32.bits32_lt x
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h => h0 ((F32.val_word_sign x hx).2.2.2 h)
  have hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  unfold tinyT
  cases cosh with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [F32.word_abs_toNat _ hw]; rfl
  | true =>
    simp only [ite_true]
    rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw, show (1#32).toNat = 1 from rfl,
      show (0x397fffff#32).toNat = 0x397fffff from rfl]
    omega

/-- **`|x| < 2^-7`, `x ≠ 0`**. -/
private theorem small_round {cosh : Bool} {near : List (ℕ × ℕ)} {hardS : List (ℕ × List ℕ)}
    (h : HardOK rangeS (!cosh) (smallF cosh) (symNear near) hardS)
    (hk : (near.all fun p => p.1 < 2 ^ 31) = true)
    (hax : Mathri.TMD.HypCell (hypR cosh) 0x39800000 0x42b2d4fd near) (m : Mode)
    {els : Binary32 → Binary32} {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hs : F32.IsRound m (hypR cosh (F32.val x)) (els x)) :
    F32.IsRound m (hypR cosh (F32.val x)) (smallArmF cosh m els x) := by
  have hw := F32.bits32_lt x
  unfold smallArmF
  dsimp only
  rw [F32.word_abs_toNat _ hw, show wSmallHi.toNat = 0x3c000000 from rfl]
  split_ifs with h1 h2
  · have hv := (small_word hx (c := 0x39800000) (by norm_num)).1
      ((tinyT_iff cosh hx h0).1 h2)
    rw [show F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 by unfold F32.wordAbs32; norm_num] at hv
    cases cosh with
    | false => exact hcpTiny_sinh m hx h0 hv
    | true => exact hcpTiny_cosh m h0 hv
  · have hn := mt (tinyT_iff cosh hx h0).2 h2
    have hhi := (small_word hx (c := 0x3c000000) (by norm_num)).1 h1
    have hlo := (small_word hx (c := 0x39800000) (by norm_num)).2 hn
    rw [show F32.wordAbs32 0x3c000000 = 1 / 128 by unfold F32.wordAbs32; norm_num] at hhi
    rw [show F32.wordAbs32 0x39800000 = 1 / 4096 by unfold F32.wordAbs32; norm_num] at hlo
    obtain ⟨yf, ye⟩ := smallF_spec cosh m hx hlo hhi
    refine fast_isRound h ?_ (hypR_sgn cosh hx h0) (hypR_ne h0)
      (hypR_le cosh (hhi.trans (by norm_num))) (b := 1 / 2 ^ 48) (b' := 2 / 2 ^ 52) (by norm_num)
      (by norm_num) (symCell (hypR_abs cosh) hk hax hx (not_lt.1 hn) (h1.trans (by norm_num))) yf ye
    unfold Range.has rangeS
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, true_or, and_true]
    exact ⟨not_lt.1 hn, h1⟩
  · exact hs

/-- **Every nonzero input rounds correctly** if it does in `slow`. -/
theorem hyp_round {cosh : Bool} {T : List (BitVec 64)} {near : List (ℕ × ℕ)}
    {hardS hard hardB : List (ℕ × List ℕ)} (h : HypOK cosh T near hardS hard hardB)
    (hax : Mathri.TMD.HypCell (hypR cosh) 0x39800000 0x42b2d4fd near) (m : Mode) {slow : Fn1}
    (hs : ∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
      F32.IsRound m (hypR cosh (F32.val x)) (slow.runM m x)) (name : String) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.IsRound m (hypR cosh (F32.val x)) ((hypFn T cosh slow name).runM m x) := by
  rw [hypFn_runM]
  refine fastF_spec range_ok (P := fun x y => F32.Fin32 x → F32.val x ≠ 0 →
    F32.IsRound m (hypR cosh (F32.val x)) y) (fun x => ?_) (fun x hx hR hlo hhi _ h0 => ?_) x hx h0
  · refine fastF_spec rangeB_ok (P := fun x y => F32.Fin32 x → F32.val x ≠ 0 →
      F32.IsRound m (hypR cosh (F32.val x)) y)
      (fun x hx h0 => small_round h.tiny h.keys hax m hx h0 (hs x hx h0))
      (fun x hx hR hlo hhi _ h0 => ?_) x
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

/-- Below 88 the program does not depend on `slow`. -/
theorem hyp_on (T : List (BitVec 64)) (cosh : Bool) (slow slow' : Fn1) (name name' : String)
    (m : Mode) {x : Binary32} (hx : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000) :
    (hypFn T cosh slow name).runM m x = (hypFn T cosh slow' name').runM m x := by
  have hw := F32.bits32_lt x
  have cong : ∀ (R : Range) (K : Binary32 → Binary64) {s s' : Binary32 → Binary32}, (¬ R.mag
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) → s x = s' x) → R.mask = 0 →
      fastF R K s m x = fastF R K s' m x := fun R K s s' h h0 => by
    unfold fastF
    dsimp only
    rw [h0]
    simp only [ne_eq, not_true_eq_false, and_false, ite_false]
    split_ifs with h1
    · rfl
    · exact h h1
  rw [hypFn_runM, hypFn_runM]
  refine cong _ _ (fun h1 => cong _ _ (fun h2 => ?_) rfl) rfl
  unfold Range.mag range at h1
  unfold Range.mag rangeB at h2
  rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw] at h1 h2
  simp only [BitVec.toNat_ofNat] at h1 h2
  unfold smallArmF
  dsimp only
  have h3 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c000000 := by omega
  rw [F32.word_abs_toNat _ hw, show wSmallHi.toNat = 0x3c000000 from rfl]
  simp only [h3, ite_true]

/-- From 88 up the program is `slow`. -/
theorem hyp_off (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String) (m : Mode)
    {x : Binary32} (hx : 0x42b00000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    (hypFn T cosh slow name).runM m x = slow.runM m x := by
  rw [hypFn_runM, fastF_off range_ok _ _ (by unfold range; dsimp only; omega),
    fastF_off rangeB_ok _ _ (by unfold rangeB; dsimp only; omega)]
  unfold smallArmF
  dsimp only
  rw [F32.word_abs_toNat _ (F32.bits32_lt x), show wSmallHi.toNat = 0x3c000000 from rfl]
  exact ite_eq_right (by omega)

private theorem hyp_nan (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String) (m : Mode)
    {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    (hypFn T cosh slow name).runM m x = slow.runM m x := by
  refine hyp_off T cosh slow name m ?_
  by_contra h
  exact F32.nan_not_fin hx (F32.fin_of_magword (by omega))

/-- `±0` in the polynomials' arm. -/
private theorem hyp_zero (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1) (name : String) (m : Mode)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    (hypFn T cosh slow name).runM m x = if cosh then ExecFloat.Binary.ofNatBits 0x3f800000 else x := by
  have hz := F32.word_zero hx h0
  rw [hypFn_runM, fastF_off range_ok _ _ (by unfold range; dsimp only; omega),
    fastF_off rangeB_ok _ _ (by unfold rangeB; dsimp only; omega)]
  have hw := F32.bits32_lt x
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  have ht : ∀ w : ℕ, w < 2 ^ 32 → w % 2 ^ 31 = 0 →
      smallArmF cosh m (slow.runM m) (ExecFloat.Binary.ofNatBits w) =
        rndM m (if cosh then smallF true m (ExecFloat.Binary.ofNatBits w)
          else tinyF false m (ExecFloat.Binary.ofNatBits w)) := by
    intro w hw32 hw0
    have ha := F32.word_abs_toNat w hw32
    unfold smallArmF
    dsimp only
    rw [F32.toNatBits_ofNatBits32 w hw32, ha, hw0, ite_eq_left (by decide)]
    unfold tinyT
    cases cosh with
    | false => simp only [Bool.false_eq_true, ite_false]; rw [ha, hw0, ite_eq_left (by decide)]
    | true =>
      simp only [ite_true]
      rw [BitVec.toNat_sub, ha, hw0, ite_eq_right (by decide)]
  rcases hx' with rfl | rfl
  · rw [ht 0 (by norm_num) (by norm_num)]
    cases cosh <;> cases m <;>
      float_decide [extM, rndM, mul64M, fma64M, f64w, wHUp, smallF, tinyF, wH0, wH1, wOneS]
  · rw [ht 0x80000000 (by norm_num) (by norm_num)]
    cases cosh <;> cases m <;>
      float_decide [extM, rndM, mul64M, fma64M, f64w, wHUp, smallF, tinyF, wH0, wH1, wOneS]

/-- **`sinhf`**, in front of a program that keeps the promise in the mode `m`. -/
theorem sinhFn_spec {T : List (BitVec 64)} {near : List (ℕ × ℕ)}
    {hardS hard hardB : List (ℕ × List ℕ)} (h : HypOK false T near hardS hard hardB)
    (hax : Mathri.TMD.HypCell Real.sinh 0x39800000 0x42b2d4fd near) (m : Mode) {slow : Fn1}
    (hs : SinhSpec32RM m (slow.runM m)) (name : String) :
    SinhSpec32RM m ((hypFn T false slow name).runM m) := by
  refine ⟨fun x hx h0 => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · exact hyp_round h hax m hs.1 name hx h0
  · rw [hyp_off _ _ _ _ _ (by decide)]; exact hs.2.1
  · rw [hyp_off _ _ _ _ _ (by decide)]; exact hs.2.2.1
  · rw [hyp_nan _ _ _ _ _ hx]; exact hs.2.2.2.1 x hx
  · exact hyp_zero T false slow name m hx h0

/-- **`coshf`**, in front of a program that keeps the promise in the mode `m`. -/
theorem coshFn_spec {T : List (BitVec 64)} {near : List (ℕ × ℕ)}
    {hardS hard hardB : List (ℕ × List ℕ)} (h : HypOK true T near hardS hard hardB)
    (hax : Mathri.TMD.HypCell Real.cosh 0x39800000 0x42b2d4fd near) (m : Mode) {slow : Fn1}
    (hs : CoshSpec32RM m (slow.runM m)) (name : String) :
    CoshSpec32RM m ((hypFn T true slow name).runM m) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases h0 : F32.val x = 0
    · rw [hyp_zero T true slow name m hx h0, h0, Real.cosh_zero]
      exact one_isRound m
    · exact hyp_round h hax m (fun x hx _ => hs.1 x hx) name hx h0
  · rw [hyp_nan _ _ _ _ _ hx]; exact hs.2.1 x hx
  · rw [hyp_off _ _ _ _ _ (by decide)]; exact hs.2.2.1
  · rw [hyp_off _ _ _ _ _ (by decide)]; exact hs.2.2.2

end Mathri.Sinh.Tab
