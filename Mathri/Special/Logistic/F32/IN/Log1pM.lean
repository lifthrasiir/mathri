/-
`log(1 + t)` of a binary64 `t > 0` in every rounding mode (`l1pM`, `l1pMIR`), within `2^-44`
relatively (`l1pM_rel`) from a `log` with `Mathri.Special.Logistic.LogRel`: `t(1 - t/2)` below
`2^-30`, else `log X + T/X` with `X + T ≈ 1 + t`, as the round-to-nearest programs compute it
(`Mathri.Special.Logistic.log1pFn`).
-/
module

public import Mathri.Special.Logistic.F32.IN.LogM
import Mathri.F64.ModeDiv
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.F64.Err
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## `log(1 + t)` -/

/-- `log(1 + t)` in the mode `m`, from `L`. -/
def l1pM (m : Mode) (L : Binary64 → Binary64) (t : Binary64) : Binary64 :=
  let bg := l1pBg t
  let sm := l1pSm t
  let X := ExecFloat.Binary.add bg sm m
  let c := ExecFloat.Binary.div (ExecFloat.Binary.sub sm (ExecFloat.Binary.sub X bg m) m) X m
  let small := ExecFloat.Binary.mul t
    (ExecFloat.Binary.sub (f64w wOneL) (ExecFloat.Binary.mul (f64w wHalfL) t m) m) m
  let s := ExecFloat.Binary.add (L X) c m
  if decide (t < f64w wP30) then small else s

/-- `l1pM`, in the context `[t]`. -/
def l1pMIR (L : Fn1D) : Exp [.f64] .f64 :=
  .note (.rem "log(1 + t) for t > 0: t(1 - t/2) below 2^-30; else log X + T/X, where") <|
  .note (.rem "X + T = 1 + t nearly. The choice is a select.") <|
  .let_ "bg" (.ite (.lt64 (v# 0) (.f64 wOneL)) (.f64 wOneL) (v# 0))
  (.let_ "sm" (.ite (.lt64 (v# 1) (.f64 wOneL)) (v# 1) (.f64 wOneL))
  (.let_ "X" (.add64 (v# 1) (v# 0))
  (.let_ "c" (.div64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) (v# 0))
  (.let_ "small" (.mul64 (v# 4) (.sub64 (.f64 wOneL) (.mul64 (.f64 wHalfL) (v# 4))))
  (.let_ "l" (.call (ps := [.f64]) L.name .hot L.body (.tcons (v# 2) .tnil))
  (.let_ "s" (.add64 (v# 0) (v# 2))
  (.ite (.lt64 (v# 7) (.f64 wP30)) (v# 2) (v# 0))))))))

theorem l1pMIR_evalM (m : Mode) (L : Fn1D) (t : Binary64) :
    (l1pMIR L).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons t .nil) =
      l1pM m (L.runM m) t := by
  simp only [l1pMIR, Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

/-- Below `2^-30`. -/
private theorem l1p_small (m : Mode) (L : Binary64 → Binary64) {t : Binary64} (ht : Fin64 t)
    (h0 : 1 / 2 ^ 899 ≤ val t) (h1 : val t < 1 / 2 ^ 30) :
    Fin64 (l1pM m L t) ∧
      |val (l1pM m L t) - Real.log (1 + val t)| ≤ 1 / 2 ^ 44 * Real.log (1 + val t) := by
  obtain ⟨o1, o2⟩ := one_spec
  obtain ⟨c1, c2⟩ := half_spec
  have t0 : 0 < val t := lt_of_lt_of_le (by positivity) h0
  have o1' : Fin64 (f64w wOneL) := o1
  have o2' : val (f64w wOneL) = 1 := o2
  have c1' : Fin64 (f64w wHalfL) := c1
  have c2' : val (f64w wHalfL) = 1 / 2 := c2
  have t30 : val t ≤ 1 / 2 ^ 30 := h1.le
  have t1 : val t ≤ 1 / 100 := t30.trans (by norm_num)
  obtain ⟨wf, wv⟩ := Mathri.F64.of_decodes (w := wP30) (q := 1 / 2 ^ 30) (by decide +kernel)
  have hlt : t < f64w wP30 := (Mathri.F64.lt_iff ht wf).2 (by
    change val t < val (d64 wP30)
    rw [wv]; push_cast; exact h1)
  unfold l1pM
  simp only [hlt, decide_true, ite_true]
  obtain ⟨fa, ea⟩ := mul_errM m c1' ht (by
    rw [c2', abs_of_pos (by positivity)]
    exact le_trans (by linarith only [t1]) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  rw [c2'] at ea
  have ha0 : 1 / 2 ^ 900 ≤ 1 / 2 * val t := by
    have e : (1 : ℝ) / 2 ^ 900 = 1 / 2 * (1 / 2 ^ 899) := by
      rw [div_mul_div_comm, one_mul, ← pow_succ']
    rw [e]; exact mul_le_mul_of_nonneg_left h0 (by norm_num)
  have ea' := rel_of_errM ea ha0
  set a := ExecFloat.Binary.mul (f64w wHalfL) t m
  have k51 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 51 ≤ 1 / 100) t0.le
  obtain ⟨a1, a2⟩ := abs_le.1 ea'
  have al : 0 ≤ val a := by linarith only [a1, k51, t0]
  have au : val a ≤ 1 / 100 := by linarith only [a2, k51, t1, t0]
  obtain ⟨fs, es⟩ := sub_errM m o1' fa (by
    rw [o2', abs_of_nonneg (by linarith only [au])]
    exact le_trans (by linarith only [al]) (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)))
  rw [o2'] at es
  have es' := rel_of_errM es (le_trans (by
    have : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 1 :=
      one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    exact this.trans (by norm_num)) (show (1 : ℝ) / 2 ≤ 1 - val a by linarith only [au]))
  set s := ExecFloat.Binary.sub (f64w wOneL) a m
  obtain ⟨s1, s2⟩ := abs_le.1 es'
  have k : (1 : ℝ) / 2 ^ 51 * (1 - val a) ≤ 1 / 2 ^ 51 :=
    mul_le_of_le_one_right (by positivity) (by linarith only [al])
  have k2 : (1 : ℝ) / 2 ^ 51 ≤ 1 / 100 := by norm_num
  have sl : 9 / 10 ≤ val s := by linarith only [s1, k, k2, au]
  have su : val s ≤ 11 / 10 := by linarith only [s2, k, k2, al]
  have s0 : 0 ≤ val s := le_trans (by norm_num) sl
  have P0 : 1 / 2 ^ 900 ≤ val t * val s := by
    have e : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 899 * (9 / 10) := by
      rw [show (2 : ℝ) ^ 900 = 2 ^ 899 * 2 from pow_succ 2 899, ← div_div, div_eq_mul_one_div]
      exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    exact e.trans (mul_le_mul h0 sl (by norm_num) t0.le)
  have P1 : 0 ≤ val t * val s := mul_nonneg t0.le s0
  obtain ⟨fp, ep⟩ := mul_errM m ht fs (by
    rw [abs_of_nonneg P1]
    have := mul_le_mul (t1.trans (by norm_num : (1 : ℝ) / 100 ≤ 1)) su s0 zero_le_one
    exact this.trans (le_trans (by norm_num : (1 : ℝ) * (11 / 10) ≤ 2 ^ 1)
      (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have ep' := rel_of_errM ep P0
  refine ⟨fp, ?_⟩
  set p := ExecFloat.Binary.mul t s m
  -- `s` against `1 - t/2`, and `log(1 + t)` against `t - t²/2`
  have g1 : |val s - (1 - val t / 2)| ≤ 1 / 2 ^ 50 := by
    have q := abs_sub_le (val s) (1 - val a) (1 - val t / 2)
    have e : 1 - val a - (1 - val t / 2) = -(val a - 1 / 2 * val t) := by ring
    rw [e, abs_neg] at q
    have r : (1 : ℝ) / 2 ^ 51 * (1 / 2 * val t) ≤ 1 / 2 ^ 51 * 1 :=
      mul_le_mul_of_nonneg_left (by linarith only [t1]) (by positivity)
    have n : (1 : ℝ) / 2 ^ 51 + 1 / 2 ^ 51 * 1 ≤ 1 / 2 ^ 50 := by norm_num
    linarith only [q, es', ea', r, k, n]
  have hl := Real.abs_log_sub_add_sum_range_le (x := -val t) (by
    rw [abs_neg, abs_of_pos t0]; linarith only [t1]) 2
  rw [abs_neg, abs_of_pos t0] at hl
  norm_num [Finset.sum_range_succ] at hl
  have hr : val t ^ 3 / (1 - val t) ≤ val t * (1 / 2 ^ 58) := by
    rw [div_le_iff₀ (by linarith only [t1])]
    have k : val t ^ 2 ≤ 1 / 2 ^ 60 := by
      have := mul_le_mul t30 t30 t0.le (by positivity)
      rw [sq]; exact this.trans (by norm_num)
    have k2 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 58 * (1 - val t) := by
      have : (1 : ℝ) / 2 ≤ 1 - val t := by linarith only [t1]
      exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left this (by positivity))
    have := mul_le_mul_of_nonneg_left (k.trans k2) t0.le
    calc val t ^ 3 = val t * val t ^ 2 := by ring
      _ ≤ val t * (1 / 2 ^ 58 * (1 - val t)) := this
      _ = val t * (1 / 2 ^ 58) * (1 - val t) := by ring
  have hF : |Real.log (1 + val t) - val t * (1 - val t / 2)| ≤ val t * (1 / 2 ^ 58) := by
    refine le_trans (le_of_eq ?_) (hl.trans hr)
    congr 1; ring
  have Fl := log1p_ge t0.le (t1.trans (by norm_num))
  set F := Real.log (1 + val t)
  have g2 : |val t * val s - val t * (1 - val t / 2)| ≤ val t * (1 / 2 ^ 50) := by
    rw [← mul_sub, abs_mul, abs_of_pos t0]; exact mul_le_mul_of_nonneg_left g1 t0.le
  have tsu : val t * val s ≤ val t * (11 / 10) := mul_le_mul_of_nonneg_left su t0.le
  have q := mul_le_mul_of_nonneg_left tsu (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 51)
  have n : val t * (1 / 2 ^ 51 * (11 / 10) + 1 / 2 ^ 50 + 1 / 2 ^ 58) ≤
      val t * (1 / 2 ^ 45) := mul_le_mul_of_nonneg_left (by norm_num) t0.le
  have n2 : val t * (1 / 2 ^ 45) ≤ F * (1 / 2 ^ 44) := by
    have := mul_le_mul_of_nonneg_right Fl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 44)
    refine le_trans (le_of_eq ?_) this
    ring
  obtain ⟨x1, x2⟩ := abs_le.1 ep'
  obtain ⟨y1, y2⟩ := abs_le.1 g2
  obtain ⟨z1, z2⟩ := abs_le.1 hF
  rw [abs_le]
  constructor <;> linarith only [x1, x2, y1, y2, z1, z2, q, n, n2]

/-- From `2^-30` on. -/
private theorem l1p_main (m : Mode) {L : Fn1D} (hL : LogRel L m) {t : Binary64} (ht : Fin64 t)
    (h0 : 1 / 2 ^ 30 ≤ val t) (h1 : val t ≤ 2 ^ 200) :
    Fin64 (l1pM m (L.runM m) t) ∧
      |val (l1pM m (L.runM m) t) - Real.log (1 + val t)| ≤ 1 / 2 ^ 44 * Real.log (1 + val t) := by
  obtain ⟨o1, o2⟩ := one_spec
  have o1' : Fin64 (f64w wOneL) := o1
  have o2' : val (f64w wOneL) = 1 := o2
  have t0 : 0 < val t := lt_of_lt_of_le (by positivity) h0
  have p200 : (1 : ℝ) ≤ 2 ^ 200 := one_le_pow₀ (by norm_num)
  have p201 : (2 : ℝ) ^ 201 = 2 * 2 ^ 200 := pow_succ' 2 200
  have p1010 : (2 : ℝ) ^ 201 ≤ 2 ^ 1010 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨wf, wv⟩ := Mathri.F64.of_decodes (w := wP30) (q := 1 / 2 ^ 30) (by decide +kernel)
  have hge : ¬ t < f64w wP30 := fun h => by
    have := (Mathri.F64.lt_iff ht wf).1 h
    change val t < val (d64 wP30) at this
    rw [wv] at this; push_cast at this; exact absurd h0 (not_le.2 this)
  -- the two addends
  have cmp := Mathri.F64.lt_iff ht o1'
  rw [o2'] at cmp
  have hbs : Fin64 (l1pBg t) ∧ Fin64 (l1pSm t) ∧ val (l1pBg t) + val (l1pSm t) = 1 + val t ∧
      0 ≤ val (l1pSm t) ∧ val (l1pSm t) ≤ val (l1pBg t) ∧ val (l1pBg t) ≤ 2 ^ 200 ∧
      val (l1pSm t) ≤ 1 ∧ 1 ≤ val (l1pBg t) := by
    unfold l1pBg l1pSm
    by_cases hlt : val t < 1
    · simp only [cmp.2 hlt, decide_true, ite_true]
      exact ⟨o1', ht, by rw [o2'], t0.le, by rw [o2']; exact hlt.le, by rw [o2']; exact p200,
        hlt.le, o2'.ge⟩
    · have : ¬ t < f64w wOneL := fun h => hlt (cmp.1 h)
      simp only [this, decide_false, Bool.false_eq_true, ite_false]
      exact ⟨ht, o1', by rw [o2', add_comm], by rw [o2']; norm_num,
        by rw [o2']; exact not_lt.1 hlt, h1, o2'.le, not_lt.1 hlt⟩
  obtain ⟨fb, fsm, hsum, sm0, smle, bgu, sm1, bg1⟩ := hbs
  unfold l1pM
  simp only [hge, decide_false, Bool.false_eq_true, ite_false]
  set bg := l1pBg t
  set sm := l1pSm t
  have z0 : 0 ≤ val bg + val sm := by linarith only [hsum, t0]
  have z1 : val bg + val sm ≤ 2 ^ 201 := by linarith only [smle, bgu, p201]
  obtain ⟨fX, eX⟩ := add_errM m fb fsm (by rw [abs_of_nonneg z0]; exact z1.trans p1010)
  obtain ⟨-, vX⟩ := addM_spec m fb fsm (by
    rw [abs_of_nonneg z0, two_1023]
    exact z1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have g2bg : OnGrid (2 * val bg) := by
    obtain ⟨k, e, hk, h2, h3⟩ := onGrid_val fb
    exact ⟨k, e + 1, by rw [hk, zpow_add_one₀ (by norm_num)]; ring, h2, by omega⟩
  obtain ⟨X1, X2⟩ := roundAtM_between m (z := val bg + val sm) (onGrid_val fb) g2bg
    (by linarith only [sm0]) (by linarith only [smle])
  rw [← vX] at X1 X2
  have g30 : OnGrid (1 + 1 / 2 ^ 30) :=
    ⟨2 ^ 30 + 1, -30, by norm_num, by norm_num, by norm_num⟩
  have g201 : OnGrid (2 ^ 201) := ⟨1, 201, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨X3, X4⟩ := roundAtM_between m (z := val bg + val sm) g30 g201 (by
    have : (1 : ℝ) / 2 ^ 30 ≤ val t := h0
    linarith only [hsum, this]) z1
  rw [← vX] at X3 X4
  rw [abs_of_nonneg z0, hsum] at eX
  set X := ExecFloat.Binary.add bg sm m
  have X0 : 0 < val X := by linarith only [X1, bg1]
  have Xone : 1 ≤ val X := by linarith only [X1, bg1]
  -- `X - bg` is exact
  have gu : OnGrid (val X - val bg) := by
    rw [← sterbenz (onGrid_val fX) (onGrid_val fb) X2 (by linarith only [X1, bg1])]
    exact onGrid_roundAtM .nearest _
  have dX0 : 0 ≤ val X - val bg := by linarith only [X1]
  obtain ⟨fu, vu⟩ := subM_exact m fX fb (by
    rw [abs_of_nonneg dX0, two_1023]
    exact (show val X - val bg ≤ 2 ^ 201 by linarith only [X4, bg1]).trans
      (pow_le_pow_right₀ (by norm_num) (by norm_num))) gu
  set du := ExecFloat.Binary.sub X bg m
  -- `T = 1 + t - X`
  set T := val sm - val du with hT
  have XT : val X + T = 1 + val t := by rw [hT, vu, ← hsum]; ring
  have eX' := rel_of_errM (z := 1 + val t) (by
    rwa [abs_of_nonneg (by linarith only [t0] : (0 : ℝ) ≤ 1 + val t)]) (le_trans (by
      have : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 0 :=
        one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      exact this.trans (by norm_num)) (show (1 : ℝ) ≤ 1 + val t by linarith only [t0]))
  have aT : |T| ≤ 1 / 2 ^ 50 * val X := by
    have e0 : |T| = |val X - (1 + val t)| := by
      rw [abs_sub_comm]; congr 1; linarith only [XT]
    rw [e0]
    refine eX'.trans ?_
    obtain ⟨k1, _⟩ := abs_le.1 eX'
    have q := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 51 ≤ 1 / 2)
      (by linarith only [t0] : (0 : ℝ) ≤ 1 + val t)
    have h2 : 1 + val t ≤ 2 * val X := by linarith only [k1, q]
    have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 51)
    refine this.trans (le_of_eq ?_)
    ring
  have Xu : val X ≤ 2 ^ 201 := X4
  have Tu : |T| ≤ 2 ^ 200 := by
    refine aT.trans ((mul_le_mul_of_nonneg_left Xu (by positivity)).trans ?_)
    rw [p201]
    have := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 50 * 2 ≤ 1)
      (le_trans zero_le_one p200)
    linarith only [this]
  have p1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 101 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨fv, ev⟩ := sub_errM m fsm fu (le_trans Tu
    (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [← hT] at ev
  set v := ExecFloat.Binary.sub sm du m
  set d := T / val X with hd
  have ad : |d| ≤ 1 / 2 ^ 50 := by
    rw [hd, abs_div, abs_of_pos X0, div_le_iff₀ X0]; exact aT
  have vd : |val v / val X - d| ≤ 1 / 2 ^ 100 := by
    rw [hd, ← sub_div, abs_div, abs_of_pos X0, div_le_iff₀ X0]
    refine ev.trans ?_
    have a := div_le_div_of_nonneg_right aT (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    have b : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 101 * val X :=
      p1000.trans (le_mul_of_one_le_right (by positivity) Xone)
    have c := mul_le_mul_of_nonneg_right
      (by norm_num : (1 : ℝ) / 2 ^ 50 / 2 ^ 52 + 1 / 2 ^ 101 ≤ 1 / 2 ^ 100) X0.le
    have e : 1 / 2 ^ 50 * val X / 2 ^ 52 = 1 / 2 ^ 50 / 2 ^ 52 * val X := by ring
    linarith only [a, b, c, e]
  have vX1 : |val v / val X| ≤ 1 / 2 ^ 49 := by
    have := abs_sub_abs_le_abs_sub (val v / val X) d
    have n : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 50 ≤ 1 / 2 ^ 49 := by norm_num
    linarith only [this, vd, ad, n]
  obtain ⟨fc, ec⟩ := div_errM m fv fX X0.ne' (vX1.trans (le_trans (by norm_num)
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))))
  set c := ExecFloat.Binary.div v X m
  have cd : |val c - d| ≤ 1 / 2 ^ 99 := by
    have q := abs_sub_le (val c) (val v / val X) d
    have a := div_le_div_of_nonneg_right vX1 (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    have n : (1 : ℝ) / 2 ^ 49 / 2 ^ 52 + 1 / 2 ^ 101 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 99 := by norm_num
    linarith only [q, ec, vd, a, n, p1000]
  -- `log(1 + t) = log X + log(1 + d)`
  have d1 := (abs_le.1 ad).1
  have hsplit : Real.log (1 + val t) = Real.log (val X) + Real.log (1 + d) := by
    have h1d : 0 < 1 + d := by
      linarith only [d1, show (1 : ℝ) / 2 ^ 50 < 1 by norm_num]
    have e : val X * (1 + d) = 1 + val t := by
      rw [← XT, hd, mul_add, mul_one, mul_div_cancel₀ _ X0.ne']
    rw [← Real.log_mul X0.ne' h1d.ne', e]
  have hld : |Real.log (1 + d) - d| ≤ 1 / 2 ^ 98 := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -d) (by
      rw [abs_neg]; exact ad.trans_lt (by norm_num)) 1
    rw [abs_neg] at h
    norm_num at h
    have e : -d + Real.log (1 + d) = Real.log (1 + d) - d := by ring
    rw [e] at h
    refine h.trans ?_
    have k : d ^ 2 ≤ (1 / 2 ^ 50) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ad 2
    have k2 : (1 : ℝ) / 2 ≤ 1 - |d| := by
      linarith only [ad, show (1 : ℝ) / 2 ^ 50 ≤ 1 / 2 by norm_num]
    rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) k2)]
    have k3 := mul_le_mul_of_nonneg_left k2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 98)
    have k4 : (1 / 2 ^ 50 : ℝ) ^ 2 ≤ 1 / 2 ^ 98 * (1 / 2) := by norm_num
    linarith only [k, k3, k4]
  set F := Real.log (1 + val t) with hF
  have Fl : 1 / 2 ^ 31 ≤ F := log_low (by
    have : (1 : ℝ) / 2 ^ 30 ≤ val t := h0
    linarith only [this])
  have FU : F ≤ 201 := by
    have h2 : F ≤ Real.log (2 ^ 201) :=
      Real.log_le_log (by linarith only [t0]) (by rw [← hsum]; exact z1)
    rw [Real.log_pow] at h2
    have := Real.log_two_lt_d9
    push_cast at h2
    linarith only [h2, this]
  have F0 : 0 ≤ F := le_trans (by positivity) Fl
  obtain ⟨fl, el⟩ := hL X fX X3 Xu
  set G := Real.log (val X) with hG
  have G0 : 0 ≤ G := Real.log_nonneg Xone
  set l := L.runM m X
  have tiny : (1 : ℝ) / 2 ^ 98 + 1 / 2 ^ 99 ≤ F * (1 / 2 ^ 60) := by
    have k := mul_le_mul_of_nonneg_right Fl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
    exact le_trans (by norm_num) k
  obtain ⟨l1, l2⟩ := abs_le.1 hld
  have d2 := (abs_le.1 ad).2
  have GF : G ≤ F * (1 + 1 / 2 ^ 10) := by
    have k : (1 : ℝ) / 2 ^ 50 + 1 / 2 ^ 98 ≤ 1 / 2 ^ 31 * (1 / 2 ^ 10) := by norm_num
    have k2 := mul_le_mul_of_nonneg_right Fl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 10)
    linarith only [hsplit, l1, d1, k, k2]
  have esum : |val l + val c - F| ≤ F * (1 / 2 ^ 45 * (1 + 1 / 2 ^ 10) + 1 / 2 ^ 60) := by
    obtain ⟨c3, c4⟩ := abs_le.1 cd
    obtain ⟨l3, l4⟩ := abs_le.1 el
    have k := mul_le_mul_of_nonneg_left GF (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 45)
    rw [abs_le]
    constructor <;> linarith only [c3, c4, l3, l4, l1, l2, hsplit, tiny, k]
  obtain ⟨s3, s4⟩ := abs_le.1 esum
  have Fm : F * (1 / 2 ^ 45 * (1 + 1 / 2 ^ 10) + 1 / 2 ^ 60) ≤ F * (1 / 2) :=
    mul_le_mul_of_nonneg_left (by norm_num) F0
  have s0 : 0 ≤ val l + val c := by linarith only [s3, Fm, F0]
  have su : val l + val c ≤ 2 * F := by linarith only [s4, Fm, F0]
  obtain ⟨fs, es⟩ := add_errM m fl fc (by
    rw [abs_of_nonneg s0]
    exact (show val l + val c ≤ 2 ^ 10 by
      have : (2 : ℝ) ^ 10 = 1024 := by norm_num
      linarith only [su, FU, this]).trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  rw [abs_of_nonneg s0] at es
  refine ⟨fs, ?_⟩
  have a := div_le_div_of_nonneg_right su (by positivity : (0 : ℝ) ≤ 2 ^ 52)
  have b : (1 : ℝ) / 2 ^ 1000 ≤ F * (1 / 2 ^ 60) := by
    have k := mul_le_mul_of_nonneg_right Fl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
    refine le_trans ?_ k
    rw [div_mul_div_comm, one_mul, ← pow_add]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have n : F * (2 / 2 ^ 52 + 1 / 2 ^ 60 + (1 / 2 ^ 45 * (1 + 1 / 2 ^ 10) + 1 / 2 ^ 60)) ≤
      F * (1 / 2 ^ 44) := mul_le_mul_of_nonneg_left (by norm_num) F0
  have q := abs_sub_le (val (ExecFloat.Binary.add l c m)) (val l + val c) F
  have e : 2 * F / 2 ^ 52 = F * (2 / 2 ^ 52) := by ring
  linarith only [q, es, esum, a, b, n, e]

/-- **`log(1 + t)` within `2^-44`, relatively, in every mode.** -/
theorem l1pM_rel (m : Mode) {L : Fn1D} (hL : LogRel L m) {t : Binary64} (ht : Fin64 t)
    (h0 : 1 / 2 ^ 899 ≤ val t) (h1 : val t ≤ 2 ^ 200) :
    Fin64 (l1pM m (L.runM m) t) ∧
      |val (l1pM m (L.runM m) t) - Real.log (1 + val t)| ≤ 1 / 2 ^ 44 * Real.log (1 + val t) := by
  by_cases h : val t < 1 / 2 ^ 30
  · exact l1p_small m _ ht h0 h
  · exact l1p_main m hL ht (not_lt.1 h) h1

end Mathri.Special.Logistic
