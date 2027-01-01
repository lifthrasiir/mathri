/-
The fast paths of the directed roundings of the binary64 `mathri_sinh_cr` and `mathri_cosh_cr` on every
finite `x` from `2^-1020` up in magnitude (`Mathri.AltDir64`):

    2^-26 ≤ |x| < 708           the program `near`, which returns NaN where it cannot decide
    |x| < 2^-26, 711 ≤ |x|      fma(u, v, u) in the mode: u = x (or 1), v = 2^-60 for a tiny x, which rounds
                                as the function does; u = ±MAX, v = 2 for a huge one, which overflows
    otherwise                   NaN, undecided

Tiny and huge arguments share one operation on selected operands: neither is a branch that inputs of every
magnitude make unpredictable.
-/
module

public import Mathri.Sinh.F64.AnyMode.Full
public import Mathri.Sinh.F64.AnyMode.CoshCrSpec
public import Mathri.Sinh.F64.AnyMode.SinhCrSpec
public import Mathri.Exp.F64.Inst
import Mathri.Exp2.F64.AnyMode.NoFma.Ends
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.TinyStep
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD
import Mathri.F64.Sign
import Mathri.F64.SignBit
import Mathri.F64.Word
import Mathri.Real.Sinh
import Mathri.Sinh.F64.IN.Tiny

@[expose] public section

namespace Mathri.Sinh

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The shell -/

/-- `near` on `S ≤ |x| < H`, `val` on `|x| < S` and `B ≤ |x| < ∞`, else NaN. -/
def crFullFn (S H B : ℕ) (val : Exp [.f64] .f64) (near : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite (.expect (rangeE S H) true) near.body
    (.ite (.expect (quickCond S B) true) val (.ofBits64 (.word 0x7ff8000000000000#64)))⟩

theorem crFullFn_cases {S H B : ℕ} {val : Exp [.f64] .f64} {near : Fn1D} {name : String}
    (hS : 2 ^ 52 ≤ S) (hSH : S < H) (hH : H < 2 ^ 63) (hSB : S < B) (hB : B < 0x7ff0000000000000)
    (m : Mode) (x : Binary64) :
    (S ≤ aw x ∧ aw x < H ∧ (crFullFn S H B val near name).runM m x = near.runM m x) ∨
    ((aw x < S ∨ B ≤ aw x) ∧ (crFullFn S H B val near name).runM m x =
      val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) ∨
    (crFullFn S H B val near name).runM m x = altNaN64 := by
  unfold crFullFn Fn1D.runM
  simp only [Exp.evalM]
  by_cases h1 : (rangeE S H).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true
  · obtain ⟨a, b⟩ := (rangeE_iff m _ x hSH hH).1 h1
    exact .inl ⟨a, b, ite_eq_left h1⟩
  by_cases h2 : (quickCond S B).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = true
  · obtain ⟨-, h⟩ := quickCond_spec hS hSB hB h2
    exact .inr (.inl ⟨h.imp And.left And.left, (ite_eq_right h1).trans (ite_eq_left h2)⟩)
  · exact .inr (.inr ((ite_eq_right h1).trans (ite_eq_right h2)))

/-! ## The trivial results -/

/-- `2^-60` for a tiny `x`, `2` for a huge one. -/
def crStep : Exp [.f64] .f64 := .ite (smallE wSinhTinyQ) (.f64 0x3c30000000000000) (.f64 0x4000000000000000)

/-- `fma(u, v, u)`, `u = x` or `±MAX`. -/
def sinhValCr : Exp [.f64] .f64 :=
  .let_ "u" (.ofBits64 (.ite (smallE wSinhTinyQ) (.bits64 (v# 0)) (.or sgE (.word 0x7fefffffffffffff#64))))
    (.fma64 (v# 0) (crStep.rename Var.succ) (v# 0))

/-- `fma(u, v, u)`, `u = 1` or `MAX`. -/
def coshValCr : Exp [.f64] .f64 :=
  .let_ "u" (.ite (smallE wSinhTinyQ) (.f64 0x3ff0000000000000) (.f64 wMaxQ))
    (.fma64 (v# 0) (crStep.rename Var.succ) (v# 0))

/-- `u + 2^-60·u` in the mode `m`. -/
noncomputable def stepUp (m : Mode) (u : Binary64) : Binary64 :=
  ExecFloat.Binary.fma u (ExecFloat.Binary.ofNatBits 0x3c30000000000000) u m

/-- `3·u` in the mode `m`. -/
noncomputable def tripM (m : Mode) (u : Binary64) : Binary64 :=
  ExecFloat.Binary.fma u (ExecFloat.Binary.ofNatBits 0x4000000000000000) u m

/-- **One step off `u`**: a real beyond `u`, off zero, with no grid point up to it, rounds as `u + 2^-60·u`. -/
theorem stepUp_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {u : Binary64} (hu : Fin64 u)
    (h1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val u|) (h2 : |val u| ≤ 2 ^ (900 : ℤ)) {v : ℝ} (hside : 0 < (v - val u) * val u)
    (hgap : ∀ g, OnGrid g → 0 < (g - val u) * val u → |v| < |g|) :
    IsRound m v (stepUp m u) := by
  obtain ⟨fs, vs⟩ : Fin64 (ExecFloat.Binary.ofNatBits 0x3c30000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3c30000000000000 : Binary64) = 1 / 2 ^ 60 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3c30000000000000) (q := 1 / 2 ^ 60) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have hbig : (2 : ℝ) * 2 ^ (900 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) * 2 ^ (900 : ℤ) = 2 ^ (901 : ℤ) by
      rw [show (901 : ℤ) = 900 + 1 by norm_num, zpow_add_one₀ two_ne_zero, mul_comm]]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have a0 : 0 < |val u| := (two_zpow_pos _).trans_le h1
  have h0 : val u ≠ 0 := abs_pos.1 a0
  obtain ⟨fz, vz⟩ := fmaM_val m hu fs hu (by
    rw [vs, show val u * (1 / 2 ^ 60) + val u = val u * (1 + 1 / 2 ^ 60) by ring, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 + 1 / 2 ^ 60)]
    have : |val u| * (1 + 1 / 2 ^ 60) ≤ |val u| * 2 := mul_le_mul_of_nonneg_left (by norm_num) a0.le
    linarith only [this, hbig, h2])
  rw [vs] at vz
  have gu := onGrid_val hu
  have hr : Model.roundAt fmt (val u * (1 / 2 ^ 60) + val u) m = Model.roundAt fmt v m := by
    refine roundAtM_gap hm fun g hg l1 l2 => ?_
    have far : ∀ h : g ≠ val u, |val u| / 2 ^ 53 ≤ |g - val u| := grid_dist gu hg h0
    rcases lt_or_gt_of_ne h0 with hn | hp
    · have hv : v < val u := by nlinarith only [hside, hn]
      have w : val u * (1 / 2 ^ 60) + val u < val u := by linarith only [hn]
      have hgu : g < val u := lt_of_le_of_lt l2 (max_lt w hv)
      have hvg := hgap g hg (mul_pos_of_neg_of_neg (by linarith only [hgu]) hn)
      rw [abs_of_neg (hv.trans hn), abs_of_neg (hgu.trans hn)] at hvg
      have hwg : val u * (1 / 2 ^ 60) + val u ≤ g := (min_le_iff.1 l1).resolve_right (by linarith only [hvg])
      have f := far hgu.ne
      rw [abs_of_neg hn, abs_of_neg (by linarith only [hgu])] at f
      linarith only [f, hwg, hn]
    · have hv : val u < v := by nlinarith only [hside, hp]
      have w : val u < val u * (1 / 2 ^ 60) + val u := by linarith only [hp]
      have hgu : val u < g := lt_of_lt_of_le (lt_min w hv) l1
      have hvg := hgap g hg (mul_pos (by linarith only [hgu]) hp)
      rw [abs_of_pos (hp.trans hv), abs_of_pos (hp.trans hgu)] at hvg
      have hwg : g ≤ val u * (1 / 2 ^ 60) + val u := (le_max_iff.1 l2).resolve_right (by linarith only [hvg])
      have f := far hgu.ne'
      rw [abs_of_pos hp, abs_of_pos (by linarith only [hgu])] at f
      linarith only [f, hwg, hp]
  rw [hr] at vz
  have hmax : |val (stepUp m u)| ≤ maxR := Model.abs_toReal_le_posMaxFinite_of_isFinite _ fz
  have hne : Model.roundAt fmt v m ≠ 0 := by
    intro h
    rcases lt_or_gt_of_ne h0 with hn | hp
    · have := Model.roundAt_mono fmt (show v ≤ val u by nlinarith only [hside, hn]) m
      rw [roundAtM_of_onGrid m gu, h] at this
      linarith only [this, hn]
    · have := Model.roundAt_mono fmt (show val u ≤ v by nlinarith only [hside, hp]) m
      rw [roundAtM_of_onGrid m gu, h] at this
      linarith only [this, hp]
  unfold IsRound
  rw [ite_eq_left (by rw [← vz]; exact hmax)]
  exact ⟨fz, vz, fun h => absurd h hne⟩

private theorem over_eq {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    tripM m (d64 wMaxQ) = Exp2.NoFmaEnds.prod m (Exp2.NoFmaEnds.factor 0x7fe0000000000000#64 0#64)
      (Exp2.NoFmaEnds.factor 0x7fe0000000000000#64 0#64) ∧
    tripM m (d64 wNMaxQ) = Exp2.NoFmaEnds.prod m (Exp2.NoFmaEnds.factor 0x7fe0000000000000#64 0#64 |||
      0x8000000000000000#64) (Exp2.NoFmaEnds.factor 0x7fe0000000000000#64 0#64) := by
  rcases hm with rfl | rfl | rfl <;> decide +kernel

/-! ## The values round the functions -/

private theorem tiny_lt {x : Binary64} (hx : Fin64 x) (h : aw x < wSinhTinyQ) : |val x| < 1 / 2 ^ 26 := by
  have := (word_cmp hx (c := wSinhTinyQ) (by decide)).1 h
  rwa [show wordAbs wSinhTinyQ = 1 / 2 ^ 26 by unfold wordAbs wSinhTinyQ; norm_num] at this

private theorem huge_ge {x : Binary64} (hx : Fin64 x) (h : wOvfQ ≤ aw x) : 711 ≤ |val x| := by
  obtain ⟨-, he, hg⟩ := word_cmp hx (c := wOvfQ) (by decide)
  rw [show wordAbs wOvfQ = 711 by unfold wordAbs wOvfQ; norm_num] at he hg
  rcases h.eq_or_lt with h | h
  · exact (he h.symm).ge
  · exact (hg h).le

private theorem huge_real {t : ℝ} (h : 711 ≤ |t|) : (2 : ℝ) ^ 1024 ≤ Real.cosh t ∧ (2 : ℝ) ^ 1024 ≤ Real.sinh |t| := by
  have he : (2 : ℝ) ^ 1025 + 2 ≤ Real.exp |t| := by
    have hl := Real.log_two_lt_d9
    have h1 : (2 : ℝ) ^ 1025 * (3 / 2) ≤ Real.exp 711 := by
      have e2 : Real.exp 711 = 2 ^ 1025 * Real.exp (711 - (1025 : ℕ) * Real.log 2) := by
        have e : Real.exp ((1025 : ℕ) * Real.log 2) = 2 ^ 1025 := by
          rw [Real.exp_nat_mul, Real.exp_log two_pos]
        rw [← e, ← Real.exp_add]; congr 1; ring
      have := Real.add_one_le_exp (711 - (1025 : ℕ) * Real.log 2)
      rw [e2]
      exact mul_le_mul_of_nonneg_left (by push_cast at this ⊢; linarith only [this, hl]) (by positivity)
    have h2 : (4 : ℝ) ≤ 2 ^ 1025 := le_trans (by norm_num : (4 : ℝ) ≤ 2 ^ 2)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))
    have h3 := Real.exp_le_exp.2 h
    generalize (2 : ℝ) ^ 1025 = K at h1 h2 ⊢
    linarith only [h1, h2, h3]
  have hm : Real.exp (-|t|) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (abs_nonneg _))
  have hp := Real.exp_pos (-|t|)
  have e : (2 : ℝ) ^ 1025 = 2 * 2 ^ 1024 := pow_succ' 2 1024
  rw [e] at he
  rw [← Real.cosh_abs, Real.cosh_eq, Real.sinh_eq]
  generalize (2 : ℝ) ^ 1024 = K at he ⊢
  exact ⟨by linarith only [he, hp], by linarith only [he, hm]⟩

theorem sinhValCr_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (h0 : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x|) (h : aw x < wSinhTinyQ ∨ wOvfQ ≤ aw x) :
    IsRound m (Real.sinh (val x)) (sinhValCr.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) := by
  have hs := smallE_iff m (fun w => ExecFloat.Binary.ofNatBits w) x (S := wSinhTinyQ) (by decide)
  have X0 : 0 < |val x| := (two_zpow_pos _).trans_le h0
  by_cases ht : aw x < wSinhTinyQ
  · have h1 := tiny_lt hx ht
    have e : sinhValCr.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = stepUp m x := by
      have e1 : (oddVal wSinhTinyQ 0x7fefffffffffffff#64).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons x .nil) = x := oddVal_small (by decide) ht
      have e2 : crStep.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
          ExecFloat.Binary.ofNatBits 0x3c30000000000000 := ite_eq_left (hs.2 ht)
      exact congrArg₂ (fun u v : Binary64 => ExecFloat.Binary.fma u v u m) e1 e2
    rw [e]
    -- `sinh` is beyond `x`, by less than `|x|/2^53`
    have a1 := Real.self_lt_sinh_iff.2 X0
    have a2 := (abs_le.1 (sinh_sub_small X0.le h1)).2
    have a3 : Real.sinh |val x| - |val x| < |val x| / 2 ^ 53 := by linarith only [a2, X0]
    refine stepUp_isRound hm hx (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h0)
      (h1.le.trans (le_trans (by norm_num) (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)))) ?_ ?_
    · rcases lt_or_gt_of_ne (abs_pos.1 X0) with hn | hp
      · rw [abs_of_neg hn, Real.sinh_neg] at a1
        exact mul_pos_of_neg_of_neg (by linarith only [a1]) hn
      · rw [abs_of_pos hp] at a1
        exact mul_pos (by linarith only [a1]) hp
    · intro g hg hside
      have f := grid_dist (onGrid_val hx) hg (abs_pos.1 X0) (fun h => by rw [h, sub_self, zero_mul] at hside; exact lt_irrefl _ hside)
      rw [Real.abs_sinh]
      rcases lt_or_gt_of_ne (abs_pos.1 X0) with hn | hp
      · have : g < val x := by nlinarith only [hside, hn]
        rw [abs_of_neg (by linarith only [this] : g - val x < 0), abs_of_neg hn] at f
        rw [abs_of_neg hn] at a3 ⊢
        rw [abs_of_neg (this.trans hn)]
        linarith only [f, a3]
      · have : val x < g := by nlinarith only [hside, hp]
        rw [abs_of_pos (by linarith only [this] : 0 < g - val x), abs_of_pos hp] at f
        rw [abs_of_pos hp] at a3 ⊢
        rw [abs_of_pos (hp.trans this)]
        linarith only [f, a3]
  · have hb := huge_ge hx (h.resolve_left ht)
    have e2 : crStep.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        ExecFloat.Binary.ofNatBits 0x4000000000000000 := ite_eq_right (mt hs.1 ht)
    have e1 := oddVal_big (m := m) (pool := fun w => ExecFloat.Binary.ofNatBits w) (x := x)
      (S := wSinhTinyQ) (w := 0x7fefffffffffffff#64) (by decide) ht
    have e := congrArg₂ (fun u v : Binary64 => ExecFloat.Binary.fma u v u m) e1 e2
    change sinhValCr.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = _ at e
    rw [e]
    obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
    have hv := (huge_real hb).2
    split_ifs with hp
    · rw [abs_of_nonneg (s0 hp)] at hv
      have := Exp2.NoFmaEnds.isRound_over hm 0#64 hv
      rw [← (over_eq hm).1] at this
      exact this
    · rw [abs_of_nonpos (s1 (not_lt.1 hp))] at hv
      have := Exp2.NoFmaEnds.isRound_overNeg hm 0#64 hv
      rw [← (over_eq hm).2, Real.sinh_neg, neg_neg] at this
      exact this

theorem coshValCr_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {x : Binary64} (hx : Fin64 x)
    (h0 : val x ≠ 0) (h : aw x < wSinhTinyQ ∨ wOvfQ ≤ aw x) :
    IsRound m (Real.cosh (val x)) (coshValCr.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)) := by
  have hs := smallE_iff m (fun w => ExecFloat.Binary.ofNatBits w) x (S := wSinhTinyQ) (by decide)
  by_cases ht : aw x < wSinhTinyQ
  · have h1 := tiny_lt hx ht
    have e : coshValCr.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        stepUp m (d64 0x3ff0000000000000) :=
      congrArg₂ (fun u v : Binary64 => ExecFloat.Binary.fma u v u m) (ite_eq_left (hs.2 ht))
        (ite_eq_left (hs.2 ht) : crStep.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
          ExecFloat.Binary.ofNatBits 0x3c30000000000000)
    rw [e]
    obtain ⟨f1, v1⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
      obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      exact ⟨f, by rw [v]; norm_num⟩
    have a1 : 1 < Real.cosh (val x) := Real.one_lt_cosh.2 h0
    have a2 : Real.cosh (val x) < 1 + 1 / 2 ^ 52 := by
      have ht1 : |val x| ≤ 1 := h1.le.trans (by norm_num)
      have ea := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le ht1)).2
      have eb := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (x := -val x) (by rwa [abs_neg]))).2
      have ht2 : val x ^ 2 < 1 / 2 ^ 52 := by
        have := pow_lt_pow_left₀ h1 (abs_nonneg _) two_ne_zero
        rw [sq_abs] at this
        exact this.trans_eq (by norm_num)
      rw [neg_sq] at eb
      rw [Real.cosh_eq]
      linarith only [ea, eb, ht2]
    refine stepUp_isRound hm f1 ?_ ?_ ?_ ?_ <;> rw [v1]
    · rw [abs_one]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    · rw [abs_one]; exact one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num)
    · linarith only [a1]
    · intro g hg hside
      have hg1 : 1 < g := by linarith only [hside]
      obtain ⟨n, hn⟩ := exists_int_of_le hg 0 (by rw [zpow_zero, abs_of_pos (by linarith only [hg1])]; exact hg1.le)
      rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hn
      have hn2 : (2 : ℤ) ^ 52 < n := by
        have : (2 : ℝ) ^ 52 < n := by
          rw [hn, mul_one_div, lt_div_iff₀ (by positivity), one_mul] at hg1
          exact hg1
        exact_mod_cast this
      have hn3 : (2 : ℝ) ^ 52 + 1 ≤ n := by exact_mod_cast (show (2 : ℤ) ^ 52 + 1 ≤ n by omega)
      rw [abs_of_pos (by linarith only [a1]), abs_of_pos (by linarith only [hg1]), hn]
      refine lt_of_lt_of_le a2 ?_
      have := mul_le_mul_of_nonneg_right hn3 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 52)
      refine le_trans (le_of_eq ?_) this
      norm_num
  · have hb := huge_ge hx (h.resolve_left ht)
    have e : coshValCr.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = tripM m (d64 wMaxQ) :=
      congrArg₂ (fun u v : Binary64 => ExecFloat.Binary.fma u v u m) (ite_eq_right (mt hs.1 ht))
        (ite_eq_right (mt hs.1 ht) : crStep.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
          ExecFloat.Binary.ofNatBits 0x4000000000000000)
    rw [e, (over_eq hm).1]
    exact Exp2.NoFmaEnds.isRound_over hm 0#64 (huge_real hb).1

/-! ## The entries -/

private theorem range {x : Binary64} (hx : Fin64 x) (a : wSinhTinyQ ≤ aw x) (b : aw x < 0x4086200000000000) :
    1 / 2 ^ 26 ≤ |val x| ∧ |val x| < 708 := by
  constructor
  · obtain ⟨-, he, hg⟩ := word_cmp hx (c := wSinhTinyQ) (by decide)
    rw [show wordAbs wSinhTinyQ = 1 / 2 ^ 26 by unfold wordAbs wSinhTinyQ; norm_num] at he hg
    rcases a.eq_or_lt with h | h
    · exact (he h.symm).ge
    · exact (hg h).le
  · have := (word_cmp hx (c := 0x4086200000000000) (by norm_num)).1 b
    rwa [show wordAbs 0x4086200000000000 = 708 by unfold wordAbs; norm_num] at this

private theorem lo1020 {x : Binary64} (hx : Fin64 x) (h : ¬ alt64Cond 0x0030000000000000#64 x) :
    (2 : ℝ) ^ (-1020 : ℤ) ≤ |val x| := by
  unfold alt64Cond at h
  rw [word64_abs_toNat, show (0x0030000000000000#64).toNat = 0x0030000000000000 from rfl] at h
  exact (Mathri.Expm1.abs_cmp hx (c := 0x0030000000000000) (by norm_num)
    (show wordAbs 0x0030000000000000 = 2 ^ (-1020 : ℤ) by unfold wordAbs; norm_num)).2 h

/-- A program that rounds `f` in the mode or returns NaN on `2^-26 ≤ |x| < 708`. -/
def CrNear (f : ℝ → ℝ) (g : Fn1D) : Prop :=
  ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → |val x| < 708 →
    g.runM m x = altNaN64 ∨ IsRound m (f (val x)) (g.runM m x)

/-- `mathri_sinh_cr` in the directed modes, `near` in the middle. -/
def sinhCrAll (near : Fn1D) (hn : CrNear Real.sinh near) (name thm : String) : AltDir64 where
  func := "sinh"
  F := .mk Real.sinh
  alt := crFullFn wSinhTinyQ 0x4086200000000000 wOvfQ sinhValCr near name
  lo := 0x0030000000000000#64
  bound := 0x7ff0000000000000#64
  anyMode := fun m hm x hx hl _ => by
    rw [Erased.out_mk]
    rcases crFullFn_cases (S := wSinhTinyQ) (H := 0x4086200000000000) (B := wOvfQ) (val := sinhValCr)
        (near := near) (name := name) (by decide) (by decide) (by decide) (by decide) (by decide) m x with
      ⟨a, b, e⟩ | ⟨h, e⟩ | e <;> rw [e]
    · obtain ⟨r0, r1⟩ := range hx a b
      exact hn m hm x hx r0 r1
    · exact .inr (sinhValCr_spec hm hx (lo1020 hx hl) h)
    · exact .inl rfl
  theorem_ := thm

/-- `mathri_cosh_cr` in the directed modes, `near` in the middle. -/
def coshCrAll (near : Fn1D) (hn : CrNear Real.cosh near) (name thm : String) : AltDir64 where
  func := "cosh"
  F := .mk Real.cosh
  alt := crFullFn wSinhTinyQ 0x4086200000000000 wOvfQ coshValCr near name
  lo := 0x0030000000000000#64
  bound := 0x7ff0000000000000#64
  anyMode := fun m hm x hx hl _ => by
    rw [Erased.out_mk]
    rcases crFullFn_cases (S := wSinhTinyQ) (H := 0x4086200000000000) (B := wOvfQ) (val := coshValCr)
        (near := near) (name := name) (by decide) (by decide) (by decide) (by decide) (by decide) m x with
      ⟨a, b, e⟩ | ⟨h, e⟩ | e <;> rw [e]
    · obtain ⟨r0, r1⟩ := range hx a b
      exact hn m hm x hx r0 r1
    · exact .inr (coshValCr_spec hm hx (abs_pos.1 ((two_zpow_pos _).trans_le (lo1020 hx hl))) h)
    · exact .inl rfl
  theorem_ := thm

namespace F64.AnyMode.FullCr

open Mathri.Sinh.F64.AnyMode

/-- `mathri_sinh_cr`: `Mathri.Sinh.shaCRFn` in the middle. -/
def sinh_cr : AltDir64 := sinhCrAll (shaCRFn Mathri.Exp.F64.Inst.E "mathri_sinh_cr_any")
  (fun m _ x hx h0 h1 => by rw [shaCRFn_runM]; exact shaCR_spec Mathri.Exp.F64.Inst.inst m hx h0 h1)
  "mathri_sinh_cr_any" "Mathri.Sinh.F64.AnyMode.FullCr.sinh_cr"

/-- `mathri_cosh_cr`: `Mathri.Sinh.chaCRFn` in the middle. -/
def cosh_cr : AltDir64 := coshCrAll (chaCRFn Mathri.Exp.F64.Inst.E "mathri_cosh_cr_any")
  (fun m _ x hx h0 h1 => by rw [chaCRFn_runM]; exact chaCR_spec Mathri.Exp.F64.Inst.inst m hx h0 h1)
  "mathri_cosh_cr_any" "Mathri.Sinh.F64.AnyMode.FullCr.cosh_cr"

end F64.AnyMode.FullCr

end Mathri.Sinh
