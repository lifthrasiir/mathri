/-
`mathri_log1pexpf_in` and `mathri_logitf_in` in the caller's rounding mode (`Mathri.TryIn`): the ends
cut out of a binary64 value within `2^-42` relatively (`Mathri.Special.Logistic.cut_at`), NaN near a
binary32 and on the arguments left to the round-to-nearest program.

* `log1pexpf`: `log(1 + e^x)` for `|x| < 24` and `-82 < x ≤ -24`; `[x, next x]` from `24` on;
  `[0, 2^-149]` from `-104` down; NaN on `(-104, -82]`, NaN and `±∞`.
* `logitf`: `±log(1 + t)` with `t = (1 - 2x)/x` or `(2x - 1)/(1 - x)` on `(0, 1)`, `[0, 0]` at
  `1/2`; NaN elsewhere.
-/
module

public import Mathri.Special.Logistic.Promise
public import Mathri.Special.Logistic.F32.IN.Log1pM
public import Mathri.Special.Logistic.F32.Fn
public import Mathri.Special.Logistic.F32.Exp
public import Mathri.Promise.TryIn
public import Mathri.Special.F32.CutTry
import Mathri.Special.Logistic.F32.ExpMode
import Mathri.Special.Logistic.F32.Shell
import Mathri.Special.Logistic.Real
import Mathri.F32.InMin
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Special
import Mathri.F32.Dual
import Mathri.F32.Decode
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.Cvt
import Mathri.F64.Err
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic.F32.IN.AnyMode

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (Fin32 nanEnds nanEndsIR nanEndsIR_evalM NaNOr cutTryIR cutF truncF truncIR
  cutTryIR_evalM inf32 ninf32)
open Mathri.FastM (Range)
open Mathri.Special.Logistic

set_option exponentiation.threshold 2000

/-- The half-width of the refused interval, in binary64 ulps. -/
def wT : BitVec 32 := 0x1000#32

/-- The `log` of the entries with FMA (`f`) or without. -/
def logOf (f : Bool) : Fn1D := if f then logFma else logNoFma

theorem logOf_rel (f : Bool) (m : Mode) : LogRel (logOf f) m := by
  cases f
  · exact logNoFma_rel m
  · exact logFma_rel m

/-- The name of its `log(1 + t)`. -/
def l1pName (f : Bool) : String :=
  if f then "logisticf_l1p_any" else "logisticf_l1p_nofma_any"

/-- The ends cut out of `K`, which is within `2^-42·|Y|` of `Y`. -/
theorem cut42 {K : Binary64} {Y : ℝ} (y1 : 1 / 2 ^ 120 ≤ |Y|) (y2 : |Y| ≤ 2 ^ 20) (f : Fin64 K)
    (e : |val K - Y| ≤ 1 / 2 ^ 42 * |Y|) :
    ExecFloat.Binary.isNaN (truncF wT K nanEnds).1 = true ∨
      F32.EnclX (truncF wT K nanEnds).1 (truncF wT K nanEnds).2 Y := by
  have hw : wT.toNat = 2 ^ 12 := by decide
  refine cut_at (T := wT) (ε := 1 / 2 ^ 42) (by omega) (by rw [hw]; norm_num) (by positivity)
    (by rw [hw]; norm_num) (by norm_num) ?_ ?_ f e
  · have t : (2 : ℝ) ^ (-120 : ℤ) = 1 / 2 ^ 120 := by
      rw [zpow_neg, one_div, ← zpow_natCast]; norm_num
    rw [t]; exact y1
  · rw [show (127 : ℤ) = ((127 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact y2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- The magnitude of a word in `R`. -/
theorem mag_bounds {R : Range} {x : Binary32} (h1 : R.lo < R.hi) (h2 : R.hi ≤ 0x7f800000)
    (h : R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) :
    Fin32 x ∧ R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi := by
  have hw := F32.bits32_lt x
  unfold Range.mag at h
  rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw] at h
  simp only [BitVec.toNat_ofNat] at h
  have a : R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have b : ExecFloat.Binary.toNatBits x % 2 ^ 31 < R.hi := by omega
  exact ⟨F32.fin_of_magword (b.trans_le h2), a, b⟩

/-! ## `log1pexp` -/

/-- `|x| < 24`. -/
def posR : Range := { lo := 0, hi := 0x41c00000 }
/-- `24 ≤ |x| < 82`. -/
def negR : Range := { lo := 0x41c00000, hi := 0x42a40000 }

/-- The kernel: `log(1 + t)` of `t = e^x`, in the context `[ux, x]`. -/
def lpKerIR (f : Bool) : Exp [.u32, .f32] .f64 :=
  .call (ps := [.f64]) (l1pName f) .dontCare (l1pMIR (logOf f))
    (.tcons (.call (ps := [.f64]) (expFn f).name .hot (expFn f).body
      (.tcons (.ext (v# 1)) .tnil)) .tnil)

/-- Its model. -/
def lpK (f : Bool) (m : Mode) (x : Binary32) : Binary64 :=
  l1pM m ((logOf f).runM m) ((expFn f).runM m (extM m x))

theorem lpKerIR_evalM (f : Bool) (m : Mode) (ux : BitVec 32) (x : Binary32) :
    (lpKerIR f).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      lpK f m x := by
  unfold lpK
  rw [← l1pMIR_evalM]
  simp only [lpKerIR, Exp.evalM, Env.get, Env.pushT, Fn1D.runM, List.reverseAux]
  rfl

/-- `[w, w + 1]` of the word of `x`. -/
def nextIR2 : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .tcons (.ofBits (v# 0)) (.tcons (.ofBits (.iadd (v# 0) (.word 1#32))) .tnil)

/-- `[0, 2^-149]`. -/
def zeroIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .tcons (.ofBits (.word 0#32)) (.tcons (.ofBits (.word 1#32)) .tnil)

/-- The program of `log1pexp`, in the context `[ux, x]`. -/
def lpIR (f : Bool) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "The ends are cut out of log(1 + e^x); [x, next x] from 24 on, [0, 2^-149] from") <|
  .note (.rem "-104 down. NaN where the round-to-nearest program has to decide.") <|
  cutTryIR posR wT (lpKerIR f)
    (.ite (.ult (v# 0) (.word 0x7f800000#32)) nextIR2
      (cutTryIR negR wT (lpKerIR f)
        (.ite (.ult (.isub (v# 0) (.word 0xc2d00000#32)) (.word 0x3cb00000#32)) zeroIR nanEndsIR)))

def log1pexpfAnyFn (f : Bool) : Fn1I := ⟨"mathri_log1pexpf_in", .let_ "ux" (.bits (v# 0)) (lpIR f)⟩

/-- The word of `x`. -/
def wd (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)

def zeroF (x : Binary32) : Binary32 × Binary32 :=
  if (wd x - 0xc2d00000#32).ult 0x3cb00000#32 then
    (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 1)
  else nanEnds

def midF (f : Bool) (m : Mode) (x : Binary32) : Binary32 × Binary32 :=
  if (wd x).ult 0x7f800000#32 then ((nextIn (wd x)).1, (nextIn (wd x)).2.1)
  else cutF negR wT (lpK f m) zeroF x

def lpF (f : Bool) (m : Mode) (x : Binary32) : Binary32 × Binary32 :=
  cutF posR wT (lpK f m) (midF f m) x

theorem log1pexpfAny_runM (f : Bool) (m : Mode) (x : Binary32) :
    (log1pexpfAnyFn f).runM m x = lpF f m x := by
  have hz : (Exp.ite (.ult (.isub (v# 0) (.word 0xc2d00000#32)) (.word 0x3cb00000#32)) zeroIR
        nanEndsIR : Exp [.u32, .f32] (.tup [.f32, .f32])).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wd x) (.cons x .nil)) =
      ((zeroF x).1, (zeroF x).2, ()) := by
    unfold zeroF
    simp only [Exp.evalM, Env.get, zeroIR, nanEndsIR_evalM]
    unfold BitVec.ult
    split_ifs <;> rfl
  have hn := cutTryIR_evalM m negR wT (lpKerIR_evalM f m) x hz
  have hm : (Exp.ite (.ult (v# 0) (.word 0x7f800000#32)) nextIR2
        (cutTryIR negR wT (lpKerIR f)
          (.ite (.ult (.isub (v# 0) (.word 0xc2d00000#32)) (.word 0x3cb00000#32)) zeroIR
            nanEndsIR)) : Exp [.u32, .f32] (.tup [.f32, .f32])).evalM m
      (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wd x) (.cons x .nil)) =
      ((midF f m x).1, (midF f m x).2, ()) := by
    unfold midF
    simp only [Exp.evalM, Env.get, nextIR2, wd] at hn ⊢
    rw [hn]
    unfold BitVec.ult nextIn
    by_cases hc : (wd x).toNat < (0x7f800000#32).toNat
    · simp only [wd] at hc
      simp only [hc, decide_true, ite_true]
    · simp only [wd] at hc
      simp only [hc, decide_false, Bool.false_eq_true, ite_false]
  have h := cutTryIR_evalM m posR wT (lpKerIR_evalM f m) x hm
  exact Prod.ext (congrArg (fun p => p.1) h) (congrArg (fun p => p.2.1) h)

/-- The kernel is within `2^-42` of `log1pexp`, relatively, for `-82 < x < 24`. -/
theorem lpK_rel (f : Bool) (m : Mode) {x : Binary32} (hx : Fin32 x) (h1 : -82 ≤ F32.val x)
    (h2 : F32.val x ≤ 24) :
    1 / 2 ^ 120 ≤ |log1pexp (F32.val x)| ∧ |log1pexp (F32.val x)| ≤ 2 ^ 20 ∧ Fin64 (lpK f m x) ∧
      |val (lpK f m x) - log1pexp (F32.val x)| ≤ 1 / 2 ^ 42 * |log1pexp (F32.val x)| := by
  obtain ⟨fe, ve⟩ := ext_spec hx
  rw [← extM_eq m hx] at fe ve
  set y := F32.val x with hy
  have ya : |val (extM m x)| ≤ 690 := by
    rw [ve, abs_le]; constructor <;> linarith only [h1, h2]
  obtain ⟨ef, ee⟩ := F32.expFn_relM f m fe ya
  rw [ve] at ee
  set e := (expFn f).runM m (extM m x) with he
  have E0 := Real.exp_pos y
  have l2 := Real.log_two_gt_d9
  have l2' := Real.log_two_lt_d9
  have El : 1 / 2 ^ 119 ≤ Real.exp y := by
    rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 ^ 119 by positivity)]
    refine Real.exp_le_exp.2 ?_
    rw [one_div, Real.log_inv, Real.log_pow]; push_cast; linarith only [l2, h1]
  have Eu : Real.exp y ≤ 2 ^ 40 := by
    rw [← Real.exp_log (show (0 : ℝ) < 2 ^ 40 by positivity)]
    refine Real.exp_le_exp.2 ?_
    rw [Real.log_pow]; push_cast; linarith only [l2, h2]
  obtain ⟨e1, e2⟩ := abs_le.1 ee
  have k := mul_le_mul_of_nonneg_right
    (by norm_num : (15 : ℝ) / 4 / 2 ^ 53 ≤ 1 / 100) E0.le
  have el : Real.exp y / 2 ≤ val e := by linarith only [e1, k, E0]
  have eu : val e ≤ 2 * Real.exp y := by linarith only [e2, k, E0]
  have tl : 1 / 2 ^ 899 ≤ val e := by
    have a : (1 : ℝ) / 2 ^ 899 ≤ 1 / 2 ^ 120 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have b : (1 : ℝ) / 2 ^ 120 = 1 / 2 ^ 119 / 2 := by
      rw [div_div, ← pow_succ]
    linarith only [a, b, El, el]
  have tu : val e ≤ 2 ^ 200 := by
    have a : (2 : ℝ) ^ 41 ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [pow_succ' 2 40] at a
    linarith only [a, Eu, eu]
  obtain ⟨lf, le⟩ := l1pM_rel m (logOf_rel f m) ef tl tu
  have le' := log1p_rel E0.le (by positivity) (by norm_num) ee
  have F0 : 0 ≤ log1pexp y := by
    unfold log1pexp; exact Real.log_nonneg (by linarith only [E0])
  have Fu : log1pexp y ≤ 2 ^ 20 := by
    unfold log1pexp
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + Real.exp y by positivity)
    rcases le_total y 0 with h | h
    · have : Real.exp y ≤ 1 := Real.exp_le_one_iff.2 h
      have t : (1 : ℝ) ≤ 2 ^ 20 := one_le_pow₀ (by norm_num)
      linarith
    · have e1 : 1 ≤ Real.exp y := Real.one_le_exp h
      have : Real.log (1 + Real.exp y) ≤ Real.log (2 * Real.exp y) :=
        Real.log_le_log (by positivity) (by linarith only [e1])
      rw [Real.log_mul (by norm_num) E0.ne', Real.log_exp] at this
      have t : (26 : ℝ) ≤ 2 ^ 20 := by norm_num
      linarith only [this, l2', h2, t]
  have Fl : 1 / 2 ^ 120 ≤ log1pexp y := by
    unfold log1pexp
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < 1 + Real.exp y by positivity)
    refine le_trans ?_ h
    have t : 1 - (1 + Real.exp y)⁻¹ = Real.exp y / (1 + Real.exp y) := by
      field_simp; ring
    rw [t, le_div_iff₀ (by positivity)]
    have b : (1 : ℝ) / 2 ^ 120 = 1 / 2 ^ 119 / 2 := by rw [div_div, ← pow_succ]
    rcases le_total (Real.exp y) 1 with h | h
    · have := mul_le_mul_of_nonneg_left (show 1 + Real.exp y ≤ 2 by linarith only [h])
        (show (0 : ℝ) ≤ 1 / 2 ^ 120 by positivity)
      linarith only [this, b, El]
    · have a : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 :=
        (one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_right₀ (by norm_num) (by norm_num : 1 ≤ 120))).trans (by norm_num)
      have := mul_le_mul_of_nonneg_right a (show (0 : ℝ) ≤ 1 + Real.exp y by positivity)
      linarith only [this, h]
  rw [abs_of_nonneg F0]
  refine ⟨Fl, Fu, lf, ?_⟩
  unfold lpK
  rw [← he]
  unfold log1pexp at F0 ⊢
  set F := Real.log (1 + Real.exp y) with hF
  set G := Real.log (1 + val e) with hG
  have G0 : 0 ≤ G := Real.log_nonneg (by linarith only [el, E0])
  have t := rel_trans (A := F) (v := G) (w := val (l1pM m ((logOf f).runM m) e))
    (d := 101 / 100 * (15 / 4 / 2 ^ 53)) (e := 1 / 2 ^ 44) (by positivity) le' le
  exact t.trans (mul_le_mul_of_nonneg_right (by norm_num) F0)

theorem lp_nanOr (f : Bool) (m : Mode) (x : Binary32) :
    NaNOr DomAll log1pexp x (lpF f m x) := by
  have hw := F32.bits32_lt x
  have w24 : F32.wordAbs32 0x41c00000 = 24 := by norm_num [F32.wordAbs32]
  have w82 : F32.wordAbs32 0x42a40000 = 82 := by norm_num [F32.wordAbs32]
  have w104 : F32.wordAbs32 0x42d00000 = 104 := by norm_num [F32.wordAbs32]
  have wdn : (wd x).toNat = ExecFloat.Binary.toNatBits x := by
    unfold wd; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  unfold lpF cutF
  split_ifs with h
  · obtain ⟨hx, -, b⟩ := mag_bounds (R := posR) (by decide) (by decide) h
    have a := (F32.word_cmp32 hx (c := 0x41c00000) (by norm_num)).1 b
    rw [w24, abs_lt] at a
    obtain ⟨y1, y2, fk, e⟩ := lpK_rel f m hx (by linarith only [a.1]) a.2.le
    exact (cut42 y1 y2 fk e).imp_right fun h => ⟨hx, trivial, h⟩
  unfold midF
  split_ifs with hp
  · rw [BitVec.ult, decide_eq_true_eq, wdn, BitVec.toNat_ofNat] at hp
    have hp' : ExecFloat.Binary.toNatBits x < 0x7f800000 := by omega
    have hx : Fin32 x := F32.fin_of_magword (by omega)
    have hm : 0x41c00000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra hc
      apply h
      unfold Range.mag
      rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw]
      simp only [posR, BitVec.toNat_ofNat]
      omega
    have v0 := (F32.val_word_sign x hx).1 (by omega)
    have h24 : 24 ≤ F32.val x := by
      have c := F32.word_cmp32 hx (c := 0x41c00000) (by norm_num)
      rcases hm.eq_or_lt with h | h
      · have := c.2.1 h.symm; rw [w24, abs_of_nonneg v0] at this; exact this.ge
      · have := c.2.2 h; rw [w24, abs_of_nonneg v0] at this; exact this.le
    exact Or.inr ⟨hx, trivial, next_enclX hx h24⟩
  have hneg : 0x7f800000 ≤ ExecFloat.Binary.toNatBits x := by
    rw [BitVec.ult, decide_eq_true_eq, wdn, BitVec.toNat_ofNat] at hp
    omega
  unfold cutF
  split_ifs with hn
  · obtain ⟨hx, a, b⟩ := mag_bounds (R := negR) (by decide) (by decide) hn
    change 0x41c00000 ≤ _ at a
    change _ < 0x42a40000 at b
    have v0 := (F32.val_word_sign x hx).2.1 (by omega)
    have c := F32.word_cmp32 hx (c := 0x41c00000) (by norm_num)
    have h24 : 24 ≤ |F32.val x| := by
      rcases a.eq_or_lt with h | h
      · have := c.2.1 h.symm; rw [w24] at this; exact this.ge
      · have := c.2.2 h; rw [w24] at this; exact this.le
    have h82 := (F32.word_cmp32 hx (c := 0x42a40000) (by norm_num)).1 b
    rw [w82] at h82
    rw [abs_of_nonpos v0] at h24 h82
    obtain ⟨y1, y2, fk, e⟩ := lpK_rel f m hx (by linarith only [h82])
      (by linarith only [h24])
    exact (cut42 y1 y2 fk e).imp_right fun h => ⟨hx, trivial, h⟩
  unfold zeroF
  split_ifs with hz
  · rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, wdn] at hz
    simp only [BitVec.toNat_ofNat] at hz
    have a : 0xc2d00000 ≤ ExecFloat.Binary.toNatBits x := by omega
    have b : ExecFloat.Binary.toNatBits x < 0xff800000 := by omega
    have hx : Fin32 x := F32.fin_of_magword (by omega)
    have v0 := (F32.val_word_sign x hx).2.1 (by omega)
    have c := F32.word_cmp32 hx (c := 0x42d00000) (by norm_num)
    have h104 : 104 ≤ |F32.val x| := by
      rcases (show 0x42d00000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega).eq_or_lt with
        h | h
      · have := c.2.1 h.symm; rw [w104] at this; exact this.ge
      · have := c.2.2 h; rw [w104] at this; exact this.le
    rw [abs_of_nonpos v0] at h104
    refine Or.inr ⟨hx, trivial, F32.enclX_min_pos ?_ ?_⟩
    · unfold log1pexp
      exact Real.log_pos (by linarith only [Real.exp_pos (F32.val x)])
    · unfold log1pexp
      have h1 := Real.log_le_sub_one_of_pos
        (show 0 < 1 + Real.exp (F32.val x) by positivity)
      have l2 := Real.log_two_lt_d9
      have h2 : Real.exp (F32.val x) < 2 ^ (-149 : ℤ) := by
        rw [← Real.exp_log (show (0 : ℝ) < 2 ^ (-149 : ℤ) by positivity)]
        refine Real.exp_lt_exp.2 ?_
        rw [Real.log_zpow]; push_cast; linarith only [l2, h104]
      linarith only [h1, h2]
  · exact F32.nanOr_nan _ _ x

/-- `log1pexpf_in`, with FMA or without. -/
def log1pexpfTry (f : Bool) : Mathri.TryIn where
  F := Mathri.Special.Logistic.log1pexpfIn
  onRun g := Spec32In DomAll log1pexp Log1pexpEnds32 g
  promise_iff g := by
    show Spec32In DomAll log1pexp Log1pexpEnds32 g.run ↔
      Spec32In DomAll log1pexp Log1pexpEnds32 (g.runM .nearest)
    rw [g.runM_nearest]
  fn := log1pexpfAnyFn f
  anyMode m g hg := by
    show Spec32In DomAll log1pexp Log1pexpEnds32 (fun x =>
      if ExecFloat.Binary.isNaN ((log1pexpfAnyFn f).runM m x).1 then g x
      else (log1pexpfAnyFn f).runM m x)
    have key : ∀ x, ¬ Fin32 x → (if ExecFloat.Binary.isNaN ((log1pexpfAnyFn f).runM m x).1
        then g x else (log1pexpfAnyFn f).runM m x) = g x := fun x hx => by
      rw [log1pexpfAny_runM]
      rcases lp_nanOr f m x with h | h
      · rw [ite_eq_left h]
      · exact absurd h.1 hx
    obtain ⟨g1, g2, g3⟩ := hg
    have ni : ¬ Fin32 (inf32 : Binary32) := by unfold Fin32; decide +kernel
    have nn : ¬ Fin32 (ninf32 : Binary32) := by unfold Fin32; decide +kernel
    have na : ∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ¬ Fin32 x := fun _ h =>
      F32.nan_not_fin h
    refine ⟨fun x hx _ => ?_, ⟨fun x h => ?_, ?_, ?_⟩, ⟨fun x h => ?_, ?_, ?_⟩⟩
    · dsimp only
      rw [log1pexpfAny_runM]
      split_ifs with hn
      · exact g1 x hx trivial
      · rcases lp_nanOr f m x with h | h
        · exact absurd h hn
        · exact h.2.2
    · dsimp only; rw [key x (na x h)]; exact g2.1 x h
    · dsimp only; rw [key _ ni]; exact g2.2.1
    · dsimp only; rw [key _ nn]; exact g2.2.2
    · dsimp only; rw [key x (na x h)]; exact g3.1 x h
    · dsimp only; rw [key _ ni]; exact g3.2.1
    · dsimp only; rw [key _ nn]; exact g3.2.2
  theorem_ := if f then "Mathri.Special.Logistic.F32.IN.AnyMode.log1pexpfTry"
    else "Mathri.Special.Logistic.F32.IN.AnyMode.log1pexpfTryNoFma"

def log1pexpfTryFma : Mathri.TryIn := log1pexpfTry true
def log1pexpfTryNoFma : Mathri.TryIn := log1pexpfTry false

/-! ## `logit` -/

/-- `x` in `(0, 1)`, by its word. -/
def unitR : Range := { lo := 1, hi := 0x3f800000 }

def wTwoL : Nat := 0x4000000000000000
def wNegOneL : Nat := 0xbff0000000000000

/-- `±log(1 + t)` for `y0` in `(0, 1)`, in the context `[y0]`; `1/2` for another `y0` (a masked lane). -/
def ltIR1 (f : Bool) : Exp [.f64] .f64 :=
  .note (.rem "logit(y) = -log(1 + (1 - 2y)/y) below 1/2, log(1 + (2y - 1)/(1 - y)) from there.") <|
  .let_ "y" (.ite (.lt64 (.f64 0) (v# 0)) (v# 0) (.f64 wHalfL))
  (.let_ "n" (.ite (.lt64 (v# 0) (.f64 wHalfL))
      (.sub64 (.f64 wOneL) (.mul64 (.f64 wTwoL) (v# 0)))
      (.sub64 (.mul64 (.f64 wTwoL) (v# 0)) (.f64 wOneL)))
  (.let_ "d" (.ite (.lt64 (v# 1) (.f64 wHalfL)) (v# 1) (.sub64 (.f64 wOneL) (v# 1)))
  (.let_ "l" (.call (ps := [.f64]) (l1pName f) .dontCare (l1pMIR (logOf f))
      (.tcons (.div64 (v# 1) (v# 0)) .tnil))
  (.mul64 (.ite (.lt64 (v# 3) (.f64 wHalfL)) (.f64 wNegOneL) (.f64 wOneL)) (v# 0)))))

/-- Its model. -/
def logitM (m : Mode) (L : Binary64 → Binary64) (y0 : Binary64) : Binary64 :=
  let y := if d64 0 < y0 then y0 else d64 wHalfL
  let n := if y < d64 wHalfL then
      ExecFloat.Binary.sub (d64 wOneL) (ExecFloat.Binary.mul (d64 wTwoL) y m) m
    else ExecFloat.Binary.sub (ExecFloat.Binary.mul (d64 wTwoL) y m) (d64 wOneL) m
  let d := if y < d64 wHalfL then y else ExecFloat.Binary.sub (d64 wOneL) y m
  ExecFloat.Binary.mul (if y < d64 wHalfL then d64 wNegOneL else d64 wOneL)
    (l1pM m L (ExecFloat.Binary.div n d m)) m

theorem logitM_lo (m : Mode) (L : Binary64 → Binary64) {y : Binary64} (c0 : d64 0 < y)
    (c : y < d64 wHalfL) : logitM m L y = ExecFloat.Binary.mul (d64 wNegOneL) (l1pM m L
      (ExecFloat.Binary.div (ExecFloat.Binary.sub (d64 wOneL)
        (ExecFloat.Binary.mul (d64 wTwoL) y m) m) y m)) m := by
  unfold logitM
  simp (config := { zeta := true }) only []
  split_ifs
  rfl

theorem logitM_hi (m : Mode) (L : Binary64 → Binary64) {y : Binary64} (c0 : d64 0 < y)
    (c : ¬ y < d64 wHalfL) : logitM m L y = ExecFloat.Binary.mul (d64 wOneL) (l1pM m L
      (ExecFloat.Binary.div
        (ExecFloat.Binary.sub (ExecFloat.Binary.mul (d64 wTwoL) y m) (d64 wOneL) m)
        (ExecFloat.Binary.sub (d64 wOneL) y m) m)) m := by
  unfold logitM
  simp (config := { zeta := true }) only []
  split_ifs
  rfl

theorem ltIR1_evalM (f : Bool) (m : Mode) (y0 : Binary64) :
    (ltIR1 f).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y0 .nil) =
      logitM m ((logOf f).runM m) y0 := by
  unfold logitM
  simp only [← l1pMIR_evalM]
  simp only [ltIR1, Exp.evalM, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]

/-- The kernel, in the context `[ux, x]`. -/
def ltKerIR (f : Bool) : Exp [.u32, .f32] .f64 :=
  .call (ps := [.f64]) (if f then "logitf_any" else "logitf_nofma_any") .hot (ltIR1 f)
    (.tcons (.ext (v# 1)) .tnil)

def ltK (f : Bool) (m : Mode) (x : Binary32) : Binary64 :=
  logitM m ((logOf f).runM m) (extM m x)

theorem ltKerIR_evalM (f : Bool) (m : Mode) (ux : BitVec 32) (x : Binary32) :
    (ltKerIR f).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      ltK f m x := by
  unfold ltK
  rw [← ltIR1_evalM]
  simp only [ltKerIR, Exp.evalM, Env.get, Env.pushT, List.reverseAux]
  rfl

/-- `[0, 0]`. -/
def halfIR : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .tcons (.ofBits (.word 0#32)) (.tcons (.ofBits (.word 0#32)) .tnil)

/-- The program of `logit`, in the context `[ux, x]`. -/
def logitIR (f : Bool) : Exp [.u32, .f32] (.tup [.f32, .f32]) :=
  .note (.rem "The ends are cut out of logit(x) on (0, 1), [0, 0] at 1/2. NaN where the") <|
  .note (.rem "round-to-nearest program has to decide, and off (0, 1).") <|
  .ite (.ult (v# 0) (.word 0x3f800000#32))
    (.ite (.eq (v# 0) (.word 0x3f000000#32)) halfIR (cutTryIR unitR wT (ltKerIR f) nanEndsIR))
    nanEndsIR

def logitfAnyFn (f : Bool) : Fn1I := ⟨"mathri_logitf_in", .let_ "ux" (.bits (v# 0)) (logitIR f)⟩

def logitF (f : Bool) (m : Mode) (x : Binary32) : Binary32 × Binary32 :=
  if (wd x).toNat < 0x3f800000 then
    if (wd x).toNat = 0x3f000000 then (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0)
    else cutF unitR wT (ltK f m) (fun _ => nanEnds) x
  else nanEnds

theorem logitfAny_runM (f : Bool) (m : Mode) (x : Binary32) :
    (logitfAnyFn f).runM m x = logitF f m x := by
  have h := cutTryIR_evalM m unitR wT (ltKerIR_evalM f m) (els := nanEndsIR)
    (elsF := fun _ => nanEnds) x (nanEndsIR_evalM m _ _)
  have e : (logitIR f).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wd x) (.cons x .nil)) = ((logitF f m x).1, (logitF f m x).2, ()) := by
    have c1 : (0x3f800000#32 : BitVec 32).toNat = 0x3f800000 := by decide
    have c2 : (wd x = 0x3f000000#32) ↔ (wd x).toNat = 0x3f000000 := by
      rw [← BitVec.toNat_inj]; rfl
    unfold logitF
    unfold wd at c2 ⊢
    by_cases h1 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat < 0x3f800000
    · by_cases h2 : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = 0x3f000000
      · have h2' := c2.2 h2
        simp only [logitIR, Exp.evalM, Env.get, c1, h2', decide_true, ite_true,
          halfIR]
        rfl
      · have h2' := mt c2.1 h2
        simp only [logitIR, Exp.evalM, Env.get, c1, h1, h2, h2', decide_true,
          decide_false, ite_true, ite_false, Bool.false_eq_true]
        exact h
    · simp only [logitIR, Exp.evalM, Env.get, c1, h1, decide_false, ite_false,
        Bool.false_eq_true, nanEndsIR_evalM]
  exact Prod.ext (congrArg (fun p => p.1) e) (congrArg (fun p => p.2.1) e)

/-- A quotient of two values each within `2^-51`. -/
theorem quot_rel {N D n d : ℝ} (N0 : 0 < N) (D0 : 0 < D) (hn : |n - N| ≤ 1 / 2 ^ 51 * N)
    (hd : |d - D| ≤ 1 / 2 ^ 51 * D) :
    0 < d ∧ N / D / 2 ≤ n / d ∧ |n / d - N / D| ≤ 1 / 2 ^ 49 * (N / D) := by
  have kD := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 51 ≤ 1 / 2) D0.le
  obtain ⟨d1, -⟩ := abs_le.1 hd
  have dh : D / 2 ≤ d := by linarith only [d1, kD]
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) dh
  have Q0 : 0 < N / D := div_pos N0 D0
  have e : |n / d - N / D| ≤ 1 / 2 ^ 49 * (N / D) := by
    rw [div_sub_div _ _ d0.ne' D0.ne', abs_div, abs_of_pos (mul_pos d0 D0),
      div_le_iff₀ (mul_pos d0 D0)]
    have t : |n * D - d * N| ≤ 1 / 2 ^ 50 * (N * D) := by
      have e : n * D - d * N = (n - N) * D - (d - D) * N := by ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos D0, abs_of_pos N0]
      have a := mul_le_mul_of_nonneg_right hn D0.le
      have b := mul_le_mul_of_nonneg_right hd N0.le
      have c : 1 / 2 ^ 51 * N * D + 1 / 2 ^ 51 * D * N = 1 / 2 ^ 50 * (N * D) := by ring
      linarith only [a, b, c]
    refine t.trans ?_
    have r : 1 / 2 ^ 49 * (N / D) * (d * D) = 1 / 2 ^ 49 * N * d := by
      field_simp
    rw [r]
    have := mul_le_mul_of_nonneg_left dh (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 49 * N)
    have c : 1 / 2 ^ 49 * N * (D / 2) = 1 / 2 ^ 50 * (N * D) := by ring
    linarith only [this, c]
  refine ⟨d0, ?_, e⟩
  obtain ⟨e1, -⟩ := abs_le.1 e
  have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 49 ≤ 1 / 2) Q0.le
  linarith only [e1, k]

/-- The quotient `t` of the two sides: `log(1 + t)` is `log(1 + N/D)` within `2^-43`. -/
theorem l1p_quot (f : Bool) (m : Mode) {n d : Binary64} (fn : Fin64 n) (fd : Fin64 d) {N D : ℝ}
    (N0 : 1 / 2 ^ 60 ≤ N) (N1 : N ≤ 1) (D0 : 1 / 2 ^ 149 ≤ D) (D1 : D ≤ 1)
    (hn : |val n - N| ≤ 1 / 2 ^ 51 * N) (hd : |val d - D| ≤ 1 / 2 ^ 51 * D) :
    1 / 2 ^ 120 ≤ Real.log (1 + N / D) ∧ Real.log (1 + N / D) ≤ 2 ^ 20 ∧
    Fin64 (l1pM m ((logOf f).runM m) (ExecFloat.Binary.div n d m)) ∧
      |val (l1pM m ((logOf f).runM m) (ExecFloat.Binary.div n d m)) - Real.log (1 + N / D)| ≤
        1 / 2 ^ 42 * Real.log (1 + N / D) := by
  have Np : 0 < N := lt_of_lt_of_le (by positivity) N0
  have Dp : 0 < D := lt_of_lt_of_le (by positivity) D0
  obtain ⟨dp, ql, qe⟩ := quot_rel Np Dp hn hd
  set T := N / D with hT
  have Tl : 1 / 2 ^ 60 ≤ T := by
    rw [hT, le_div_iff₀ Dp]
    exact le_trans (mul_le_of_le_one_right (by positivity) D1) N0
  have Tu : T ≤ 2 ^ 149 := by
    rw [hT, div_le_iff₀ Dp]
    have := mul_le_mul_of_nonneg_left D0 (by positivity : (0 : ℝ) ≤ 2 ^ 149)
    rw [mul_one_div_cancel (by positivity)] at this
    exact N1.trans this
  have T0 : 0 ≤ T := le_trans (by positivity) Tl
  set q := val n / val d with hq
  have kT := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 49 ≤ 1) T0
  obtain ⟨q1, q2⟩ := abs_le.1 qe
  have qu : q ≤ 2 * T := by linarith only [q2, kT]
  have ql' : 1 / 2 ^ 61 ≤ q := by
    have e : (1 : ℝ) / 2 ^ 61 = 1 / 2 ^ 60 / 2 := by rw [div_div, ← pow_succ]
    linarith only [ql, Tl, e]
  have q0 : 0 ≤ q := le_trans (by positivity) ql'
  have p150 : 2 * T ≤ 2 ^ 150 := by
    rw [pow_succ' 2 149]; linarith only [Tu]
  have qU : q ≤ 2 ^ 1010 :=
    (qu.trans p150).trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨ft, et⟩ := div_errM m fn fd (by linarith only [dp]) (by rwa [← hq, abs_of_nonneg q0])
  rw [← hq] at et
  have et' := rel_of_errM et (le_trans
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) ql')
  set t := ExecFloat.Binary.div n d m
  obtain ⟨t1, t2⟩ := abs_le.1 et'
  have kq := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 51 ≤ 1 / 2) q0
  have tl : 1 / 2 ^ 899 ≤ val t := by
    have a : (1 : ℝ) / 2 ^ 899 ≤ 1 / 2 ^ 62 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have b : (1 : ℝ) / 2 ^ 62 = 1 / 2 ^ 61 / 2 := by rw [div_div, ← pow_succ]
    linarith only [a, b, t1, kq, ql']
  have tu : val t ≤ 2 ^ 200 := by
    have a : (2 : ℝ) ^ 151 ≤ 2 ^ 200 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    rw [pow_succ' 2 150] at a
    linarith only [t2, kq, qu, p150, q0, a]
  obtain ⟨lf, le⟩ := l1pM_rel m (logOf_rel f m) ft tl tu
  have tT : |val t - T| ≤ 1 / 2 ^ 48 * T := by
    have a := abs_sub_le (val t) q T
    have b := mul_le_mul_of_nonneg_left qu (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 51)
    have c := mul_le_mul_of_nonneg_right
      (by norm_num : (1 : ℝ) / 2 ^ 51 * 2 + 1 / 2 ^ 49 ≤ 1 / 2 ^ 48) T0
    linarith only [a, b, c, et', qe]
  have le' := log1p_rel T0 (by positivity) (by norm_num) tT
  have Fl : 1 / 2 ^ 120 ≤ Real.log (1 + T) := by
    have h2 : Real.log (1 + 1 / 2 ^ 60) ≤ Real.log (1 + T) :=
      Real.log_le_log (by positivity) (by linarith only [Tl])
    have h3 := log1p_ge (a := 1 / 2 ^ 60) (by positivity) (by norm_num)
    have n : (1 : ℝ) / 2 ^ 120 ≤ 1 / 2 ^ 60 / 2 := by
      rw [div_div, ← pow_succ]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact n.trans (h3.trans h2)
  have Fu : Real.log (1 + T) ≤ 2 ^ 20 := by
    have h2 : Real.log (1 + T) ≤ Real.log (2 ^ 150) := by
      refine Real.log_le_log (by linarith only [T0]) ?_
      have a : (1 : ℝ) ≤ 2 ^ 149 := one_le_pow₀ (by norm_num)
      rw [pow_succ' 2 149]; linarith only [a, Tu]
    rw [Real.log_pow] at h2
    have := Real.log_two_lt_d9
    push_cast at h2
    have c : (150 : ℝ) * 0.6931471808 ≤ 2 ^ 20 := by norm_num
    linarith only [h2, this, c]
  have F0 : 0 ≤ Real.log (1 + T) := le_trans (by positivity) Fl
  refine ⟨Fl, Fu, lf, ?_⟩
  have G0 : 0 ≤ Real.log (1 + val t) :=
    Real.log_nonneg (le_add_of_nonneg_right (le_trans (by positivity) tl))
  have r := rel_trans (A := Real.log (1 + T)) (v := Real.log (1 + val t))
    (w := val (l1pM m ((logOf f).runM m) t))
    (d := 101 / 100 * (1 / 2 ^ 48)) (e := 1 / 2 ^ 44) (by positivity) le' le
  exact r.trans (mul_le_mul_of_nonneg_right (by norm_num) F0)

private theorem cst {w : Nat} {q : ℚ} (h : Mathri.F64.decodes w q = true) :
    Fin64 (d64 w) ∧ val (d64 w) = (q : ℝ) := Mathri.F64.of_decodes h

theorem ltK_rel (f : Bool) (m : Mode) {x : Binary32} (hx : Fin32 x) (h0 : 0 < F32.val x)
    (h1 : F32.val x < 1) (hh : F32.val x ≠ 1 / 2) :
    1 / 2 ^ 120 ≤ |logit (F32.val x)| ∧ |logit (F32.val x)| ≤ 2 ^ 20 ∧ Fin64 (ltK f m x) ∧
      |val (ltK f m x) - logit (F32.val x)| ≤ 1 / 2 ^ 42 * |logit (F32.val x)| := by
  obtain ⟨fe, ve⟩ := ext_spec hx
  rw [← extM_eq m hx] at fe ve
  have gap := unit_gap hx h0 hh
  have vmin : 1 / 2 ^ 149 ≤ F32.val x := by
    have := F32.min_le_abs_val hx h0.ne'
    rw [abs_of_pos h0, zpow_neg] at this
    rw [one_div]; exact_mod_cast this
  have gq : 1 / 2 ^ 25 ≤ 1 - F32.val x := by
    by_cases hq : 1 / 2 ≤ F32.val x
    · obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-1) (by
        rw [abs_of_pos h0]; norm_num; linarith only [hq])
      have hn' : F32.val x = (n : ℝ) / 2 ^ 24 := by rw [hn]; norm_num; ring
      have lt : n < 2 ^ 24 := by
        have := h1
        rw [hn', div_lt_one (by positivity)] at this
        exact_mod_cast this
      have le : (n : ℝ) ≤ 2 ^ 24 - 1 := by
        have : n ≤ 2 ^ 24 - 1 := by omega
        exact_mod_cast this
      rw [hn']
      have := div_le_div_of_nonneg_right le (by positivity : (0 : ℝ) ≤ 2 ^ 24)
      have c : (1 : ℝ) / 2 ^ 25 ≤ 1 - (2 ^ 24 - 1) / 2 ^ 24 := by norm_num
      linarith only [this, c]
    · have c : (1 : ℝ) / 2 ^ 25 ≤ 1 / 2 := by norm_num
      linarith only [c, not_le.1 hq]
  set v := F32.val x with hv
  set X := extM m x
  have gridv : OnGrid v := ve ▸ onGrid_val fe
  have g2v : OnGrid (2 * v) := by
    obtain ⟨k, e, hk, h2, h3⟩ := gridv
    exact ⟨k, e + 1, by rw [hk, zpow_add_one₀ (by norm_num)]; ring, h2, by omega⟩
  obtain ⟨z0f, z0v⟩ := cst (w := 0) (q := 0) (by decide +kernel)
  obtain ⟨hf, hv'⟩ := cst (w := wHalfL) (q := 1 / 2) (by decide +kernel)
  obtain ⟨of1, ov⟩ := cst (w := wOneL) (q := 1) (by decide +kernel)
  obtain ⟨tf, tv⟩ := cst (w := wTwoL) (q := 2) (by decide +kernel)
  obtain ⟨nf, nv⟩ := cst (w := wNegOneL) (q := -1) (by decide +kernel)
  push_cast at z0v hv' ov tv nv
  have c0 : d64 0 < X := (Mathri.F64.lt_iff z0f fe).2 (by rw [z0v, ve]; exact h0)
  have two_v : val (d64 wTwoL) * val X = 2 * v := by rw [tv, ve]
  have p1010 : (4 : ℝ) ≤ 2 ^ 1010 :=
    le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨mf, mv⟩ := mulM_spec m tf fe (by
    rw [two_v, two_1023, abs_of_pos (by linarith only [h0])]
    exact (show 2 * v ≤ 4 by linarith only [h1]).trans
      (p1010.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have mx : val (ExecFloat.Binary.mul (d64 wTwoL) X m) = 2 * v := by
    rw [mv, two_v]
    obtain ⟨a, b⟩ := roundAtM_between m g2v g2v (z := 2 * v) le_rfl le_rfl
    exact le_antisymm b a
  set M := ExecFloat.Binary.mul (d64 wTwoL) X m
  -- a difference of `1` and a value within `2`
  have sub_rel : ∀ a b : Binary64, Fin64 a → Fin64 b → 1 / 2 ^ 60 ≤ val a - val b →
      val a - val b ≤ 1 → Fin64 (ExecFloat.Binary.sub a b m) ∧
      |val (ExecFloat.Binary.sub a b m) - (val a - val b)| ≤ 1 / 2 ^ 51 * (val a - val b) := by
    intro a b fa fb l u
    have p : 0 ≤ val a - val b := le_trans (by positivity) l
    obtain ⟨f, e⟩ := sub_errM m fa fb (by
      rw [abs_of_nonneg p]
      exact u.trans (le_trans (by norm_num : (1 : ℝ) ≤ 4) p1010))
    exact ⟨f, rel_of_errM e (le_trans
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
      l)⟩
  have tiny : (1 : ℝ) / 2 ^ 149 ≤ 1 := by
    rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have c149 : (1 : ℝ) / 2 ^ 149 ≤ 1 / 2 ^ 25 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  unfold ltK
  have hlt := Mathri.F64.lt_iff fe hf
  rw [ve, hv'] at hlt
  by_cases hq : v < 1 / 2
  · have c : X < d64 wHalfL := hlt.2 hq
    rw [logitM_lo m _ c0 c]
    rw [abs_of_neg (by linarith only [hq])] at gap
    have Ne : val (d64 wOneL) - val M = 1 - 2 * v := by rw [ov, mx]
    obtain ⟨sf, se⟩ := sub_rel _ _ of1 mf (by rw [Ne]; linarith only [gap])
      (by rw [Ne]; linarith only [h0])
    rw [Ne] at se
    obtain ⟨y1, y2, lf, le⟩ := l1p_quot f m sf fe (N := 1 - 2 * v) (D := v)
      (by linarith only [gap]) (by linarith only [h0]) vmin h1.le se
      (by rw [ve, sub_self, abs_zero]; positivity)
    set l := l1pM m ((logOf f).runM m)
      (ExecFloat.Binary.div (ExecFloat.Binary.sub (d64 wOneL) M m) X m)
    have hy : logit v = -Real.log (1 + (1 - 2 * v) / v) := logit_lo h0 h1
    set F := Real.log (1 + (1 - 2 * v) / v)
    have F0 : 0 ≤ F := le_trans (by positivity) y1
    have pr : val (d64 wNegOneL) * val l = -val l := by rw [nv]; ring
    obtain ⟨pf, pv⟩ := mulM_spec m nf lf (by
      rw [pr, abs_neg, two_1023]
      obtain ⟨a, b⟩ := abs_le.1 le
      have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 42 ≤ 1) F0
      rw [abs_le]
      have big : (2 : ℝ) ^ 21 ≤ 2 ^ 1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      rw [pow_succ' 2 20] at big
      constructor <;> linarith only [a, b, k, y2, F0, big])
    have pv' : val (ExecFloat.Binary.mul (d64 wNegOneL) l m) = -val l := by
      rw [pv, pr]
      have g := onGrid_neg (onGrid_val lf)
      obtain ⟨a, b⟩ := roundAtM_between m g g (z := -val l) le_rfl le_rfl
      exact le_antisymm b a
    rw [hy, abs_neg, abs_of_nonneg F0]
    refine ⟨y1, y2, pf, ?_⟩
    rw [pv', show -val l - -F = -(val l - F) by ring, abs_neg]
    exact le
  · have c : ¬ X < d64 wHalfL := fun c => hq (hlt.1 c)
    have hq' : 1 / 2 ≤ v := not_lt.1 hq
    rw [logitM_hi m _ c0 c]
    rw [abs_of_pos (by
      have := lt_of_le_of_ne hq' (Ne.symm hh)
      linarith only [this])] at gap
    have Ne : val M - val (d64 wOneL) = 2 * v - 1 := by rw [ov, mx]
    obtain ⟨sf, se⟩ := sub_rel _ _ mf of1 (by rw [Ne]; exact gap) (by rw [Ne]; linarith only [h1])
    rw [Ne] at se
    have De : val (d64 wOneL) - val X = 1 - v := by rw [ov, ve]
    obtain ⟨df, de⟩ := sub_rel _ _ of1 fe (by
      rw [De]
      exact le_trans (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_right₀ (by norm_num) (by norm_num))) gq) (by rw [De]; linarith only [h0])
    rw [De] at de
    obtain ⟨y1, y2, lf, le⟩ := l1p_quot f m sf df (N := 2 * v - 1) (D := 1 - v) gap
      (by linarith only [h1]) (c149.trans gq) (by linarith only [h0]) se de
    set l := l1pM m ((logOf f).runM m) (ExecFloat.Binary.div
      (ExecFloat.Binary.sub M (d64 wOneL) m) (ExecFloat.Binary.sub (d64 wOneL) X m) m)
    have hy : logit v = Real.log (1 + (2 * v - 1) / (1 - v)) := logit_hi h1
    set F := Real.log (1 + (2 * v - 1) / (1 - v))
    have F0 : 0 ≤ F := le_trans (by positivity) y1
    have pr : val (d64 wOneL) * val l = val l := by rw [ov, one_mul]
    obtain ⟨pf, pv⟩ := mulM_spec m of1 lf (by
      rw [pr, two_1023]
      obtain ⟨a, b⟩ := abs_le.1 le
      have k := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 42 ≤ 1) F0
      rw [abs_le]
      have big : (2 : ℝ) ^ 21 ≤ 2 ^ 1023 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      rw [pow_succ' 2 20] at big
      constructor <;> linarith only [a, b, k, y2, F0, big])
    have pv' : val (ExecFloat.Binary.mul (d64 wOneL) l m) = val l := by
      rw [pv, pr]
      obtain ⟨a, b⟩ := roundAtM_between m (onGrid_val lf) (onGrid_val lf) (z := val l) le_rfl le_rfl
      exact le_antisymm b a
    rw [hy, abs_of_nonneg F0]
    refine ⟨y1, y2, pf, ?_⟩
    rw [pv']
    exact le

theorem logit_nanOr (f : Bool) (m : Mode) (x : Binary32) :
    NaNOr DomUnit logit x (logitF f m x) := by
  have hw := F32.bits32_lt x
  have w1 : F32.wordAbs32 0x3f800000 = 1 := by norm_num [F32.wordAbs32]
  have wdn : (wd x).toNat = ExecFloat.Binary.toNatBits x := by
    unfold wd; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  unfold logitF
  split_ifs with h1 h2
  · rw [wdn] at h2
    have e : x = ExecFloat.Binary.ofNatBits 0x3f000000 := by
      have hx : Fin32 x := F32.fin_of_magword (by omega)
      refine eq_half hx ?_
      have c := (F32.word_cmp32 hx (c := 0x3f000000) (by norm_num)).2.1 (by omega)
      rw [abs_of_nonneg ((F32.val_word_sign x hx).1 (by omega))] at c
      rw [c]; norm_num [F32.wordAbs32]
    obtain ⟨zf, zv⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
    obtain ⟨hf, hv⟩ := half32_val
    refine Or.inr ⟨e ▸ hf, ?_, ?_⟩
    · rw [e, hv]; exact ⟨by norm_num, by norm_num⟩
    · have z := F32.enclX_self zf
      have zv' : F32.val (ExecFloat.Binary.ofNatBits 0 : Binary32) = 0 := by rw [zv]; simp
      rw [zv'] at z
      rw [e, hv, logit_half]
      exact z
  · unfold cutF
    split_ifs with h
    · obtain ⟨hx, a, b⟩ := mag_bounds (R := unitR) (by decide) (by decide) h
      change 1 ≤ _ at a
      rw [wdn] at h1 h2
      have sgn := F32.val_word_sign x hx
      have v0 : 0 < F32.val x :=
        lt_of_le_of_ne (sgn.1 (by omega)) (Ne.symm (sgn.2.2.1 (by omega)))
      have v1 := (F32.word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 b
      rw [w1, abs_of_pos v0] at v1
      have vh : F32.val x ≠ 1 / 2 := fun c => by
        have := eq_half hx c
        rw [this, F32.bits_lt32 _ (by norm_num)] at h2
        exact h2 rfl
      obtain ⟨y1, y2, fk, e⟩ := ltK_rel f m hx v0 v1 vh
      exact (cut42 y1 y2 fk e).imp_right fun h => ⟨hx, ⟨v0, v1⟩, h⟩
    · exact F32.nanOr_nan _ _ x
  · exact F32.nanOr_nan _ _ x

/-- `logitf_in`, with FMA or without. -/
def logitfTry (f : Bool) : Mathri.TryIn where
  F := Mathri.Special.Logistic.logitfIn
  onRun g := Spec32In DomUnit logit LogitEnds32 g
  promise_iff g := by
    show Spec32In DomUnit logit LogitEnds32 g.run ↔
      Spec32In DomUnit logit LogitEnds32 (g.runM .nearest)
    rw [g.runM_nearest]
  fn := logitfAnyFn f
  anyMode m g hg := by
    show Spec32In DomUnit logit LogitEnds32 (fun x =>
      if ExecFloat.Binary.isNaN ((logitfAnyFn f).runM m x).1 then g x
      else (logitfAnyFn f).runM m x)
    have key : ∀ x, ¬ (Fin32 x ∧ DomUnit (F32.val x)) →
        (if ExecFloat.Binary.isNaN ((logitfAnyFn f).runM m x).1
          then g x else (logitfAnyFn f).runM m x) = g x := fun x hx => by
      rw [logitfAny_runM]
      rcases logit_nanOr f m x with h | h
      · rw [ite_eq_left h]
      · exact absurd ⟨h.1, h.2.1⟩ hx
    have half : (if ExecFloat.Binary.isNaN
          ((logitfAnyFn f).runM m (ExecFloat.Binary.ofNatBits 0x3f000000)).1
        then g (ExecFloat.Binary.ofNatBits 0x3f000000)
        else (logitfAnyFn f).runM m (ExecFloat.Binary.ofNatBits 0x3f000000)) =
        (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0) := by
      have e : logitF f m (ExecFloat.Binary.ofNatBits 0x3f000000) =
          (ExecFloat.Binary.ofNatBits 0, ExecFloat.Binary.ofNatBits 0) := by
        have w : (wd (ExecFloat.Binary.ofNatBits 0x3f000000)).toNat = 0x3f000000 := by
          unfold wd; rw [F32.bits_lt32 _ (by norm_num)]; decide
        unfold logitF
        rw [w, ite_eq_left (by norm_num), ite_eq_left rfl]
      have nz : ExecFloat.Binary.isNaN (ExecFloat.Binary.ofNatBits 0 : Binary32) = false := by
        decide +kernel
      rw [logitfAny_runM, e]
      simp only [nz, Bool.false_eq_true, ite_false]
    obtain ⟨g1, g2, g3⟩ := hg
    have off : ∀ x : Binary32, ¬ (Fin32 x ∧ 0 ≤ F32.val x ∧ F32.val x ≤ 1) →
        ¬ (Fin32 x ∧ DomUnit (F32.val x)) := fun x h c =>
      h ⟨c.1, c.2.1.le, c.2.2.le⟩
    have zero : ∀ x : Binary32, F32.val x = 0 → ¬ (Fin32 x ∧ DomUnit (F32.val x)) :=
      fun x h c => absurd c.2.1 (by rw [h]; exact lt_irrefl 0)
    have one : ¬ (Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) ∧
        DomUnit (F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32))) := fun c => by
      obtain ⟨-, v⟩ := Mathri.F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      exact absurd c.2.2 (by rw [v]; norm_num)
    refine ⟨fun x hx hd => ?_, ⟨fun x h => ?_, fun x hx h => ?_, ?_, ?_⟩,
      ⟨fun x h => ?_, fun x hx h => ?_, ?_, ?_⟩⟩
    · dsimp only
      rw [logitfAny_runM]
      split_ifs with hn
      · exact g1 x hx hd
      · rcases logit_nanOr f m x with h | h
        · exact absurd h hn
        · exact h.2.2
    · dsimp only; rw [key x (off x h)]; exact g2.1 x h
    · dsimp only; rw [key x (zero x h)]; exact g2.2.1 x hx h
    · dsimp only; rw [key _ one]; exact g2.2.2.1
    · dsimp only; rw [half]
    · dsimp only; rw [key x (off x h)]; exact g3.1 x h
    · dsimp only; rw [key x (zero x h)]; exact g3.2.1 x hx h
    · dsimp only; rw [key _ one]; exact g3.2.2.1
    · dsimp only; rw [half]
  theorem_ := if f then "Mathri.Special.Logistic.F32.IN.AnyMode.logitfTry"
    else "Mathri.Special.Logistic.F32.IN.AnyMode.logitfTryNoFma"

def logitfTryFma : Mathri.TryIn := logitfTry true
def logitfTryNoFma : Mathri.TryIn := logitfTry false

end Mathri.Special.Logistic.F32.IN.AnyMode
