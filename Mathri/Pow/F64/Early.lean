/-
The binary64 `pow` where `y` alone decides most of the result: for `|y| < 2^-70` it is `1` within an ulp, and for
`|y| ≥ 2^64` it is beyond the range of binary64, unless `|x| = 1`, whose power is `1`. On inputs of every magnitude
nearly all `y` are such, so one predictable test of `y` in front of a program spares it the whole kernel (`powE`).

* `satE`: the value there, by selects on the words of `x` and `y`, with no rounding, so the same in every mode;
* `early_spec`: it keeps the promise of `_p0` under the gate `Mathri.Pow.F64.Sel.powG`;
* `earlyE`: an expression on `[y, x]` with that test in front, and `b` where the gate fails.
-/
module

public import Mathri.Pow.F64.SelP0Fns
public import Mathri.Pow.F64.Front
public import Mathri.Pow.F64.CR.FastFns
public import Mathri.Promise.Try
import Mathri.Pow.F64.Big
import Mathri.Pow.F64.Far
import Mathri.F64.Scale
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.Real.Exp2
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Pow.F64.Sel

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Fs (P0)

set_option exponentiation.threshold 2000

/-- `2^-70`. -/
def wLo : BitVec 64 := 0x3b90000000000000#64
/-- From `2^-70` to `2^64`. -/
def wWid : BitVec 64 := 0x0860000000000000#64
def wOne : BitVec 64 := 0x3ff0000000000000#64

/-- On `[y, x]`: `2^-70 ≤ |y| < 2^64`. -/
def midG : Exp [.f64, .f64] .bool :=
  .ult (.isub (.and (.bits64 (v# 0)) (.word mask)) (.word wLo)) (.word wWid)

/-- The value for the other `y`. -/
def satE : Exp [.f64, .f64] .f64 :=
  .note (.rem "y is tiny, and the result 1, or so large that the result is 0 or infinite unless |x| = 1") <|
  .let_ "ax" (.and (.bits64 (v# 1)) (.word mask))
  (.note (.rem "the top bit of s: |x| < 1 or y < 0, but not both") <|
  .let_ "s" (.xor (.isub (v# 0) (.word wOne)) (.bits64 (v# 1)))
  (.let_ "far" (.ite (.ult (v# 0) (.word 0x8000000000000000#64)) (.word 0x7ff0000000000000#64) (.word 0#64))
  (.let_ "one" (.ite (.eq (v# 2) (.word wOne)) (.word wOne) (v# 0))
  (.ofBits64 (.ite (.ult (.and (.bits64 (v# 4)) (.word mask)) (.word wLo)) (.word wOne) (v# 0))))))

/-- What `satE` computes. -/
def earlyV (x y : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (if (absW y).toNat < wLo.toNat then wOne else
    if absW x = wOne then wOne else
      if ((absW x - wOne) ^^^ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat < (0x8000000000000000#64).toNat
        then 0x7ff0000000000000#64 else 0#64).toNat

theorem satE_eval (m : Mode) (x y : Binary64) : satE.evalM m P0 (.cons y (.cons x .nil)) = earlyV x y := by
  unfold satE earlyV
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

theorem midG_eval (m : Mode) (x y : Binary64) :
    (midG.evalM m P0 (.cons y (.cons x .nil)) = true) ↔ (absW y - wLo).toNat < wWid.toNat := by
  unfold midG
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

theorem powG_evalM (m : Mode) (x y : Binary64) :
    powG.evalM m P0 (.cons y (.cons x .nil)) = powG.evalP P0 (.cons y (.cons x .nil)) := rfl

private theorem logb_range {a : ℝ} (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ a) (h2 : a < 2 ^ 1024) : |Real.logb 2 a| ≤ 1024 := by
  have hp : 0 < a := lt_of_lt_of_le (two_zpow_pos _) h1
  rw [abs_le]
  constructor
  · refine (Real.le_logb_iff_rpow_le (by norm_num) hp).2 (le_trans ?_ h1)
    rw [← Mathri.Real.two_rpow_int]; exact Mathri.Real.two_rpow_le (by norm_num)
  · refine (Real.logb_le_iff_le_rpow (by norm_num) hp).2 (h2.le.trans (le_of_eq ?_))
    rw [show (1024 : ℝ) = ((1024 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem far_hi {a y : ℝ} (ha : 0 < a) (h : 2 ^ (2048 : ℝ) ≤ a ^ y) : 1024 ≤ y * Real.logb 2 a := by
  rw [pd_rpow ha] at h
  have := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h
  linarith only [this]

private theorem far_lo {a y : ℝ} (ha : 0 < a) (h : a ^ y ≤ 2 ^ (-2048 : ℝ)) : y * Real.logb 2 a ≤ -1076 := by
  rw [pd_rpow ha] at h
  have := (Real.rpow_le_rpow_left_iff (by norm_num : (1 : ℝ) < 2)).1 h
  linarith only [this]

/-- The top bit of `s`. -/
private theorem top_bit {a b : BitVec 64} (ha : a.toNat < 2 ^ 63) :
    ((a - wOne) ^^^ b).toNat < (0x8000000000000000#64).toNat ↔
      (a.toNat < 0x3ff0000000000000 ↔ 2 ^ 63 ≤ b.toNat) := by
  have hm : ∀ c : BitVec 64, c.toNat < 2 ^ 63 ↔ c.msb = false := fun c => by
    rw [BitVec.msb_eq_decide]; simp
  rw [show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl, hm, BitVec.msb_xor]
  have h1 : (a - wOne).msb = decide (a.toNat < 0x3ff0000000000000) := by
    rw [BitVec.msb_eq_decide, BitVec.toNat_sub, show wOne.toNat = 0x3ff0000000000000 from rfl]
    congr 1; apply propext; omega
  rw [h1, BitVec.msb_eq_decide]
  by_cases p : a.toNat < 0x3ff0000000000000 <;> by_cases q : 2 ^ 63 ≤ b.toNat <;> simp [p]

/-- **The value is within an ulp**, and `1` for `|x| = 1` and `y = 0`. -/
theorem early_spec {x y : Binary64} (hg : powG.evalP P0 (.cons y (.cons x .nil)) = true)
    (hm : ¬ (absW y - wLo).toNat < wWid.toNat) {p : ℤ} (hp : 0 ≤ p) :
    Close64 (earlyV x y) (powR (val x) (val y)) p ∧
      (val y = 0 ∨ ExecFloat.Binary.toNatBits x = 0x3ff0000000000000 →
        earlyV x y = ExecFloat.Binary.ofNatBits 0x3ff0000000000000) := by
  obtain ⟨nx, fy, ev⟩ := powG_spec hg
  have ax0 : 0 < |val x| := abs_pos.2 nx.ne
  rw [powR_abs' nx.ne ev, ← Real.logb_abs]
  have hx := (absW x).isLt
  have hax : (absW x).toNat < 2 ^ 63 := by rw [absW_toNat]; omega
  have hy := toNatBits_lt64 y
  have hay : (absW y).toNat < 2 ^ 63 := by rw [absW_toNat]; omega
  rw [BitVec.toNat_sub, show wLo.toNat = 0x3b90000000000000 from rfl,
    show wWid.toNat = 0x0860000000000000 from rfl] at hm
  have one : ∀ X : ℝ, |X| < 1 / 2 ^ 56 →
      Close64 (ExecFloat.Binary.ofNatBits wOne.toNat : Binary64) ((2 : ℝ) ^ X) p := fun X h => Mathri.Pow.F64.one_close hp h
  unfold earlyV
  by_cases c : (absW y).toNat < wLo.toNat
  · rw [ite_eq_left c]
    refine ⟨one _ ?_, fun _ => rfl⟩
    rw [absW_toNat] at c
    have y2 := (word_cmp fy (c := 0x3b90000000000000) (by norm_num)).1 c
    rw [show wordAbs 0x3b90000000000000 = 1 / 2 ^ 70 by unfold wordAbs; norm_num] at y2
    have x2 := (word_cmp nx.fin (c := 0x7ff0000000000000) (by norm_num)).1 (by
      have := (fin_iff_word64 x).1 nx.fin; omega)
    rw [show wordAbs 0x7ff0000000000000 = 2 ^ 1024 by unfold wordAbs; norm_num] at x2
    rw [abs_mul]
    exact (mul_le_mul y2.le (logb_range nx.abs x2) (abs_nonneg _) (by positivity)).trans_lt (by norm_num)
  rw [ite_eq_right c]
  rw [show wLo.toNat = 0x3b90000000000000 from rfl] at c
  by_cases d : absW x = wOne
  · rw [ite_eq_left d]
    refine ⟨one _ ?_, fun _ => rfl⟩
    have w : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by rw [← absW_toNat, d]; rfl
    have v := (word_cmp nx.fin (c := 0x3ff0000000000000) (by norm_num)).2.1 w
    rw [show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num] at v
    rw [v, Real.logb_one, mul_zero, abs_zero]; positivity
  rw [ite_eq_right d]
  have dn : (absW x).toNat ≠ 0x3ff0000000000000 := fun e => d (BitVec.eq_of_toNat_eq e)
  have y1 : 0x43f0000000000000 ≤ ExecFloat.Binary.toNatBits y % 2 ^ 63 := by rw [← absW_toNat]; omega
  have w64 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
  have yb : 2 ^ 64 ≤ |val y| := by
    obtain ⟨-, h1, h2⟩ := word_cmp fy (c := 0x43f0000000000000) (by norm_num)
    rw [w64] at h1 h2
    rcases y1.eq_or_lt with h | h
    · exact (h1 h.symm).ge
    · exact (h2 h).le
  have xw := word_cmp nx.fin (c := 0x3ff0000000000000) (by norm_num)
  rw [show wordAbs 0x3ff0000000000000 = 1 by unfold wordAbs; norm_num, ← absW_toNat] at xw
  have x1 : |val x| ≠ 1 := by
    rcases lt_or_gt_of_ne dn with h | h
    · exact (xw.1 h).ne
    · exact (xw.2.2 h).ne'
  have xl : (absW x).toNat < 0x3ff0000000000000 ↔ |val x| < 1 := by
    refine ⟨xw.1, fun h => ?_⟩
    by_contra k
    exact lt_asymm h (xw.2.2 (by omega))
  have sg := sign_word fy (by omega)
  have yl : 2 ^ 63 ≤ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)).toNat ↔ val y < 0 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hy]
    refine ⟨sg.2, fun h => ?_⟩
    by_contra k
    exact lt_asymm h (sg.1 (not_le.1 k))
  have gr : OnGrid |val x| := by
    have := onGrid_val (abs_fin nx.fin)
    rwa [val_abs nx.fin] at this
  obtain ⟨hi, lo⟩ := pd_big gr ax0 x1 yb
  have t := top_bit (b := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) hax
  rw [xl, yl] at t
  refine ⟨?_, ?_⟩
  · by_cases s : (|val x| < 1 ↔ val y < 0)
    · rw [ite_eq_left (t.2 s)]
      exact high_close p (far_hi ax0 (hi s))
    · rw [ite_eq_right fun h => s (t.1 h)]
      exact low_close hp (far_lo ax0 (lo s))
  · rintro (h | h)
    · rw [h, abs_zero] at yb; norm_num at yb
    · exact absurd (by rw [absW_toNat, h]; rfl) dn

/-- `b` where `satE` does not tell, `e` for the `y` of `midG`. -/
def earlyE (e b : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .ite (.expect midG true) e (.ite powG satE b)

theorem earlyE_eval (m : Mode) (e b : Exp [.f64, .f64] .f64) (x y : Binary64) :
    (earlyE e b).evalM m P0 (.cons y (.cons x .nil)) = e.evalM m P0 (.cons y (.cons x .nil)) ∨
      (earlyE e b).evalM m P0 (.cons y (.cons x .nil)) = b.evalM m P0 (.cons y (.cons x .nil)) ∨
      (powG.evalP P0 (.cons y (.cons x .nil)) = true ∧ ¬ (absW y - wLo).toNat < wWid.toNat ∧
        (earlyE e b).evalM m P0 (.cons y (.cons x .nil)) = earlyV x y) := by
  have h : (earlyE e b).evalM m P0 (.cons y (.cons x .nil)) =
      if midG.evalM m P0 (.cons y (.cons x .nil)) = true then e.evalM m P0 (.cons y (.cons x .nil)) else
        if powG.evalM m P0 (.cons y (.cons x .nil)) = true then satE.evalM m P0 (.cons y (.cons x .nil)) else
          b.evalM m P0 (.cons y (.cons x .nil)) := rfl
  rw [h, satE_eval, powG_evalM]
  split_ifs with h1 h2
  · exact .inl rfl
  · exact .inr (.inr ⟨h2, fun h => h1 ((midG_eval m x y).2 h), rfl⟩)
  · exact .inr (.inl rfl)

/-! ## In front of a certified program -/

/-- The special values of a program that gives the result of one of two programs that have them. -/
theorem powEnds_mix {f g h : Binary64 → Binary64 → Binary64} (hf : PowEnds64 f) (hg : PowEnds64 g)
    (H : ∀ x y, h x y = f x y ∨ h x y = g x y) : PowEnds64 h := by
  dsimp only [PowEnds64, PowEnds, PZero, PInf] at hf hg ⊢
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := hf
  obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hg
  refine ⟨fun x y => ?_, fun y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_, fun x y => ?_⟩
  · rcases H x y with e | e <;> rw [e]
    exacts [f1 x y, g1 x y]
  · rcases H _ y with e | e <;> rw [e]
    exacts [f2 y, g2 y]
  · rcases H x y with e | e <;> rw [e]
    exacts [f3 x y, g3 x y]
  · rcases H x y with e | e <;> rw [e]
    exacts [f4 x y, g4 x y]
  · rcases H x y with e | e <;> rw [e]
    exacts [f5 x y, g5 x y]
  · rcases H x y with e | e <;> rw [e]
    exacts [f6 x y, g6 x y]
  · rcases H x y with e | e <;> rw [e]
    exacts [f7 x y, g7 x y]

/-- The cold call of `slow`. -/
def coldE (name : String) (slow : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .call (ps := [.f64, .f64]) (params := argNames .f64) name .cold slow (.tcons (v# 1) (.tcons (v# 0) .tnil))

/-- `C`, which runs `D` in a cold call under the name `slowName`, with the test of `y` in front. -/
def powE (C D : CertifiedPow) (hD : D.p ≤ C.p) (hp : 0 ≤ C.p) (slowName thm : String) : CertifiedPow where
  fn := ⟨C.fn.name, earlyE C.fn.body (coldE slowName D.fn.body)⟩
  p := C.p
  theorem_ := thm
  sound := by
    set r := Fn2D.run ⟨C.fn.name, earlyE C.fn.body (coldE slowName D.fn.body)⟩ with hr
    have cases : ∀ x y, r x y = C.fn.run x y ∨ r x y = D.fn.run x y ∨
        (powG.evalP P0 (.cons y (.cons x .nil)) = true ∧ ¬ (absW y - wLo).toNat < wWid.toNat ∧
          r x y = earlyV x y) := fun x y => by
      have := earlyE_eval .nearest C.fn.body (coldE slowName D.fn.body) x y
      rw [Exp.evalM_nearest, Exp.evalM_nearest, Exp.evalM_nearest] at this
      exact this
    refine ⟨fun x y hd => ?_, ?_⟩
    · rcases cases x y with e | e | ⟨g, h, e⟩
      · rw [e]; exact C.sound.1 x y hd
      · rw [e]; exact (D.sound.1 x y hd).mono hD
      · rw [e]; exact (early_spec g h hp).1
    · refine PowEnds.patchExact (f := fun x y => if r x y = C.fn.run x y then C.fn.run x y else D.fn.run x y)
        (powEnds_mix C.sound.2 D.sound.2 fun x y => ?_) Fs.nan_fin64 Fs.one_bits64 fun x y => ?_
      · by_cases c : r x y = C.fn.run x y
        · exact .inl (ite_eq_left c)
        · exact .inr (ite_eq_right c)
      · rcases cases x y with e | e | ⟨g, h, e⟩
        · exact .inl (e.trans (ite_eq_left e).symm)
        · left
          by_cases c : r x y = C.fn.run x y
          · exact c.trans (ite_eq_left c).symm
          · exact e.trans (ite_eq_right c).symm
        · obtain ⟨nx, fy, ev⟩ := powG_spec g
          refine .inr ⟨nx.fin, nx.ne, fy, fun q => ?_, fun q => e.trans ((early_spec g h hp).2 q)⟩
          obtain ⟨m, hm⟩ := ev q
          exact ⟨_, hm⟩
  noFail x y := by
    have a : C.fn.body.failsP P0 (.cons y (.cons x .nil)) = false := C.noFail x y
    have b : D.fn.body.failsP P0 (.cons y (.cons x .nil)) = false := D.noFail x y
    change (earlyE C.fn.body (coldE slowName D.fn.body)).failsP P0 (.cons y (.cons x .nil)) = false
    have g1 := Exp.failsP_of_hasFail P0 (.expect midG true) (by rfl) (.cons y (.cons x .nil))
    have g2 := Exp.failsP_of_hasFail P0 powG (by rfl) (.cons y (.cons x .nil))
    have g3 := Exp.failsP_of_hasFail P0 satE (by rfl) (.cons y (.cons x .nil))
    have g4 : (coldE slowName D.fn.body).failsP P0 (.cons y (.cons x .nil)) = false := by
      simp only [coldE, Exp.failsP, Exp.evalP, Env.get, Env.pushT, Bool.false_or]
      exact b
    unfold earlyE
    rw [Exp.failsP, Exp.failsP, g1, g2, g3, g4, a]
    simp

end Mathri.Pow.F64.Sel
