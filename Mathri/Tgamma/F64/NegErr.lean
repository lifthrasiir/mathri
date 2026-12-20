/-
The exponent of the binary64 `tgamma`'s reflection (`Mathri.Tgamma.tgX`): for `-184 < x ≤ -8.5`
not an integer, `Xh + Xl` within `63·2^-60` of `log2 |Γ(x)|`, `|Xl| ≤ 2^-40` (`tgX_spec`). The
terms: the quotient `Q` (`tgQ_spec`, `2^-56` relative: `23.1·2^-60`), its logarithm (`tgLq_spec`,
`3.9·2^-60`), Stirling's series of `log2 Γ(-x)` (`tgStir_spec`, `34·2^-60`), and roundings.
-/
module

public import Mathri.Tgamma.F64.NegFn
public import Mathri.Log2.F64.Spec
import Mathri.Tgamma.F64.NegLog
import Mathri.Tgamma.F64.NegQ
import Mathri.Tgamma.F64.StirErr
import Mathri.Tgamma.F64.DD
import Mathri.F64.Err
import Mathri.Real.Exp2
import Mathri.Pow.F64.Core
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Pow (lt_dec)
open Mathri.Log2 (L64Words L64Inst)

set_option exponentiation.threshold 2000

/-- `Γ(1 + s)·Γ(1 - s) = πs/sin(πs) ≥ 1`. -/
private theorem gg_ge_one_pos {s : ℝ} (h0 : 0 < s) (h1 : s ≤ 1 / 2) :
    1 ≤ _root_.Real.Gamma (1 + s) * _root_.Real.Gamma (1 - s) := by
  have h2 := _root_.Real.Gamma_mul_Gamma_one_sub s
  have h4 : _root_.Real.Gamma (1 + s) = s * _root_.Real.Gamma s := by
    rw [add_comm]; exact _root_.Real.Gamma_add_one h0.ne'
  have hp := _root_.Real.pi_pos
  have hsp : 0 < _root_.Real.sin (_root_.Real.pi * s) :=
    _root_.Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith only [hp, h1])
  have hsl : _root_.Real.sin (_root_.Real.pi * s) < _root_.Real.pi * s :=
    _root_.Real.sin_lt (by positivity)
  rw [h4, mul_assoc, h2, mul_div_assoc', le_div_iff₀ hsp, one_mul]
  linarith only [hsl]

theorem gg_ge_one {t : ℝ} (h0 : t ≠ 0) (h1 : |t| ≤ 1 / 2) :
    1 ≤ _root_.Real.Gamma (1 + t) * _root_.Real.Gamma (1 - t) := by
  rcases lt_or_gt_of_ne h0 with h | h
  · have := gg_ge_one_pos (s := -t) (by linarith only [h]) (by rw [abs_of_neg h] at h1; exact h1)
    rw [show 1 + -t = 1 - t by ring, show 1 - -t = 1 + t by ring, mul_comm] at this
    exact this
  · exact gg_ge_one_pos h (by rw [abs_of_pos h] at h1; exact h1)

/-- `log2 q1 + (q2/q1)/log 2` within `24·2^-60` of `log2 Q`. -/
theorem log_part {q1 q2 Q : ℝ} (hq1 : 0 < q1) (hQ : 0 < Q)
    (hq : |q1 + q2 - Q| ≤ (1 / 2 ^ 56 + 1 / 2 ^ 82) * Q) (hq2 : |q2| ≤ 1 / 2 ^ 47 * q1) :
    |_root_.Real.logb 2 q1 + q2 / q1 / _root_.Real.log 2 - _root_.Real.logb 2 Q| ≤ 24 / 2 ^ 60 := by
  set ρ := q2 / q1 with hρd
  have hρ : |ρ| ≤ 1 / 2 ^ 47 := by
    rw [hρd, abs_div, abs_of_pos hq1, div_le_iff₀ hq1]; exact hq2
  set δ := (q1 + q2 - Q) / Q with hδd
  have hδ : |δ| ≤ 1 / 2 ^ 56 + 1 / 2 ^ 82 := by
    rw [hδd, abs_div, abs_of_pos hQ, div_le_iff₀ hQ]; exact hq
  have hρ' := abs_le.1 hρ
  have hδ' := abs_le.1 hδ
  have e1 : q1 + q2 = q1 * (1 + ρ) := by rw [hρd]; field_simp
  have e2 : q1 + q2 = Q * (1 + δ) := by rw [hδd]; field_simp; ring
  have h1ρ : 0 < 1 + ρ := by linarith only [hρ'.1]
  have h1δ : 0 < 1 + δ := by linarith only [hδ'.1]
  -- log Q = log q1 + log(1 + ρ) - log(1 + δ)
  have hlog : _root_.Real.log Q =
      _root_.Real.log q1 + _root_.Real.log (1 + ρ) - _root_.Real.log (1 + δ) := by
    have := congrArg _root_.Real.log (e1.symm.trans e2)
    rw [_root_.Real.log_mul hq1.ne' h1ρ.ne', _root_.Real.log_mul hQ.ne' h1δ.ne'] at this
    linarith only [this]
  have l1 := log1p_near (δ := ρ) (by linarith only [hρ, abs_nonneg ρ] : |ρ| ≤ 1 / 2)
  have l2 := log1p_near (δ := δ) (by linarith only [hδ, abs_nonneg δ] : |δ| ≤ 1 / 2)
  have hl2 : 6931 / 10000 < _root_.Real.log 2 := by
    have := _root_.Real.log_two_gt_d9; linarith only [this]
  have hl0 : 0 < _root_.Real.log 2 := by linarith only [hl2]
  have e3 : _root_.Real.logb 2 q1 + ρ / _root_.Real.log 2 - _root_.Real.logb 2 Q =
      (ρ - _root_.Real.log (1 + ρ) + _root_.Real.log (1 + δ)) / _root_.Real.log 2 := by
    rw [_root_.Real.logb, _root_.Real.logb, hlog]; field_simp; ring
  rw [e3, abs_div, abs_of_pos hl0, div_le_iff₀ hl0]
  have hρ2 : ρ ^ 2 ≤ 1 / 2 ^ 94 := by
    rw [← sq_abs]; nlinarith only [hρ, abs_nonneg ρ]
  have hδ2 : δ ^ 2 ≤ 1 / 2 ^ 110 := by
    rw [← sq_abs]; nlinarith only [hδ, abs_nonneg δ]
  have hlδ : |_root_.Real.log (1 + δ)| ≤ 1 / 2 ^ 56 + 1 / 2 ^ 81 := by
    have := abs_le_of_sub l2; linarith only [this, hδ, hδ2]
  have h3 := abs_add_le (ρ - _root_.Real.log (1 + ρ)) (_root_.Real.log (1 + δ))
  rw [abs_sub_comm] at l1
  have h4 : 24 / 2 ^ 60 * (6931 / 10000) ≤ 24 / 2 ^ 60 * _root_.Real.log 2 :=
    mul_le_mul_of_nonneg_left hl2.le (by norm_num)
  linarith only [h3, l1, hρ2, hlδ, h4]

/-- A rounded difference: error and size from bounds on the terms. -/
private theorem sub_e {a b : Binary64} {A B : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hA : |val a| ≤ A)
    (hB : |val b| ≤ B) (hAB : A + B ≤ 2 ^ 60) :
    Fin64 (a - b) ∧ |val (a - b) - (val a - val b)| ≤ (A + B) / 2 ^ 53 + 1 / 2 ^ 200 ∧
      |val (a - b)| ≤ (A + B) + (A + B) / 2 ^ 53 + 1 / 2 ^ 200 := by
  obtain ⟨f, e, -⟩ := rn_sub ha hb hA hB (by linarith only [hAB])
  rw [u_val] at e
  have hp : |val a - val b| ≤ A + B := (abs_sub _ _).trans (add_le_add hA hB)
  have hη := η_le
  have e' : |val (a - b) - (val a - val b)| ≤ (A + B) / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [e, this, hη]
  exact ⟨f, e', by have := abs_le_of_sub e'; linarith only [this, hp]⟩

/-- The last sum: `Xh = big + sm` by Fast2Sum, `Xl = (its error) + u`. -/
private theorem tail_part {big sm u : Binary64} (fb : Fin64 big) (fs : Fin64 sm) (fu : Fin64 u)
    (hbs : |val sm| ≤ |val big|) (hb1 : 1 ≤ |val big|) (hb2 : |val big| ≤ 2 ^ 20)
    (hbs2 : |val big + val sm| ≤ 1300) (hu : |val u| ≤ 6700 / 2 ^ 53) :
    Fin64 (big + sm) ∧ Fin64 (((big - (big + sm)) + sm) + u) ∧
      |val (big + sm) + val (((big - (big + sm)) + sm) + u) - (val big + val sm + val u)| ≤
        1 / 2 ^ 80 ∧
      |val (((big - (big + sm)) + sm) + u)| ≤ 1 / 2 ^ 40 := by
  obtain ⟨fX, vX, fe, ve⟩ := tg_f2s fb fs (by linarith only [hb2]) hbs (by linarith only [hb1])
  have he := rerr (val big + val sm)
  rw [← vX] at he
  have hE : |val ((big - (big + sm)) + sm)| ≤ 1301 / 2 ^ 53 := by
    rw [ve, abs_sub_comm]; linarith only [he, hbs2]
  obtain ⟨fXl, eXl, bXl⟩ := add_e fe fu hE hu (by norm_num)
  refine ⟨fX, fXl, ?_, bXl.trans (by norm_num)⟩
  have := abs_le.1 eXl
  rw [abs_le]; constructor <;> linarith only [this.1, this.2, ve]

/-- **The exponent of the reflection**: `Xh + Xl` within `63·2^-60` of `log2 |Γ(x)|`. -/
theorem tgX_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h1 : 17 / 2 ≤ -val x) (h2 : -val x < 184) (hni : ∀ j : ℤ, val x ≠ j) :
    ∃ n : ℤ, Fin64 (tgR x) ∧ val (tgR x) = n ∧ Fin64 (tgTt x) ∧ val (tgTt x) = val x - n ∧
      val x - n ≠ 0 ∧ |val x - n| ≤ 1 / 2 ∧
      Fin64 (tgX nf L x).1 ∧ Fin64 (tgX nf L x).2 ∧ |val (tgX nf L x).2| ≤ 1 / 2 ^ 40 ∧
      val (tgX nf L x).1 ≤ 64 ∧
      |val (tgX nf L x).1 + val (tgX nf L x).2 -
          _root_.Real.logb 2 (|_root_.Real.Gamma (val x)|)| ≤ 63 / 2 ^ 60 := by
  have hη := η_le
  obtain ⟨n, fr, vr, ft, vt, ht0, hn, fq1, fq2, eQ, q2s, q1lo, q1hi⟩ := tgQ_spec nf fx h1 h2 hni
  refine ⟨n, fr, vr, ft, vt, ht0, hn, ?_⟩
  set t := val x - n with htd
  set G := _root_.Real.Gamma (1 + t) * _root_.Real.Gamma (1 - t) with hGd
  set QT := G / (|t| * -val x) with hQTd
  have hG1 : 1 ≤ G := gg_ge_one ht0 hn
  have hy0 : 0 < -val x := by linarith only [h1]
  have htn : 0 < |t| := abs_pos.2 ht0
  have hty : |t| * -val x ≤ 92 := by nlinarith only [hn, h2, htn]
  have hQT : 1 / 92 ≤ QT := by
    rw [hQTd, le_div_iff₀ (by positivity)]; linarith only [hty, hG1]
  -- `|Γ(x)| = Q/Γ(y)`
  have hΓy : 0 < _root_.Real.Gamma (-val x) := _root_.Real.Gamma_pos_of_pos hy0
  have hrefl := gamma_refl (y := -val x) (t := t) (n := n) (by rw [htd]; ring) ht0
    (by linarith only [hn]) hy0
  rw [neg_neg] at hrefl
  rw [← hGd] at hrefl
  have habs : |_root_.Real.Gamma (val x)| = QT / _root_.Real.Gamma (-val x) := by
    rw [hrefl, abs_div, abs_mul ((-1 : ℝ) ^ n) G, abs_mul t,
      abs_of_pos (a := G) (by linarith only [hG1]),
      abs_of_pos (a := -val x * _root_.Real.Gamma (-val x)) (mul_pos hy0 hΓy), abs_zpow, abs_neg,
      abs_one, one_zpow, one_mul, hQTd]
    field_simp
  have hX : _root_.Real.logb 2 (|_root_.Real.Gamma (val x)|) =
      _root_.Real.logb 2 QT - _root_.Real.logb 2 (_root_.Real.Gamma (-val x)) := by
    rw [habs, _root_.Real.logb_div (by linarith only [hQT]) hΓy.ne']
  rw [hX]
  -- the quotient and its logarithm
  set q := tgQ nf x with hqd
  have hq1 : 1 / 94 ≤ val q.1 := by
    have a := abs_le.1 eQ; have b := abs_le.1 q2s
    have : (1 / 92 : ℝ) * (1 - (1 / 2 ^ 56 + 1 / 2 ^ 82)) ≤ QT * (1 - (1 / 2 ^ 56 + 1 / 2 ^ 82)) :=
      mul_le_mul_of_nonneg_right hQT (by norm_num)
    nlinarith only [a.1, b.2, this, q1lo]
  have hq0 : 0 < val q.1 := by linarith only [hq1]
  obtain ⟨fhn, fln, eL, bln, bhn⟩ := tgLq_spec nf hL fq1 q1lo q1hi
  set lq := tgLq nf L q.1 with hlqd
  have hL1 : -7 ≤ _root_.Real.logb 2 (val q.1) := by
    rw [_root_.Real.le_logb_iff_rpow_le (by norm_num) hq0]; norm_num; linarith only [hq1]
  have hL2 : _root_.Real.logb 2 (val q.1) ≤ 53 := by
    rw [_root_.Real.logb_le_iff_le_rpow (by norm_num) hq0]; norm_num; linarith only [q1hi]
  have hLa : |_root_.Real.logb 2 (val q.1)| ≤ 53 := abs_le.2 ⟨by linarith only [hL1], hL2⟩
  have eL' := abs_le.1 eL
  have hLa' := mul_le_mul_of_nonneg_left hLa (show (0 : ℝ) ≤ 37 / 2 ^ 69 by norm_num)
  have hhn : -8 ≤ val lq.1 := by
    have := abs_le.1 bln; linarith only [eL'.1, this.2, hL1, hLa']
  -- Stirling at y = -x
  have fy := neg_fin fx
  have vy := val_neg fx
  obtain ⟨fth, ftl, eS, th1, th2, btl⟩ := tgStir_spec nf hL fy (by rw [vy]; exact h1)
    (by rw [vy]; linarith only [h2])
  rw [vy] at eS
  set st := tgStir nf L (-x) with hstd
  -- the correction c = (q2/q1)·N1h
  obtain ⟨⟨fN1, vN1⟩, ⟨-, vN2⟩, -, -, hN, -⟩ := stir_consts
  have hρ : |val q.2 / val q.1| ≤ 1 / 2 ^ 47 := by
    rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0]; exact q2s
  have fρ : Fin64 (q.2 / q.1) := div_fin fq2 fq1 hq0.ne' (hρ.trans (by norm_num))
  have eρ := rerr (val q.2 / val q.1)
  rw [← div_val fq1 fρ] at eρ
  have bρ : |val (q.2 / q.1)| ≤ 1 / 2 ^ 46 := by
    have := abs_le_of_sub eρ; linarith only [this, hρ]
  have hN1 : |val (f64w wN1h)| ≤ 3 / 2 := by rw [vN1]; norm_num
  obtain ⟨fc, ec, bc⟩ := mul_e fρ fN1 bρ hN1 (by norm_num)
  replace bc : |val (q.2 / q.1 * f64w wN1h)| ≤ 193 / 2 ^ 53 := bc.trans (by norm_num)
  have hl2 : 6931 / 10000 < _root_.Real.log 2 := by
    have := _root_.Real.log_two_gt_d9; linarith only [this]
  have hl0 : 0 < _root_.Real.log 2 := by linarith only [hl2]
  have hc : |val (q.2 / q.1 * f64w wN1h) + val q.2 / val q.1 / _root_.Real.log 2| ≤ 1 / 2 ^ 95 := by
    have hN2 : |val (f64w wN1l)| ≤ 1 / 2 ^ 55 := by rw [vN2]; norm_num
    have hNN : |val (f64w wN1h) + 1 / _root_.Real.log 2| ≤ 1 / 2 ^ 54 := by
      have := abs_add_le (val (f64w wN1h) + val (f64w wN1l) + 1 / _root_.Real.log 2)
        (-val (f64w wN1l))
      rw [show val (f64w wN1h) + val (f64w wN1l) + 1 / _root_.Real.log 2 + -val (f64w wN1l) =
        val (f64w wN1h) + 1 / _root_.Real.log 2 by ring, abs_neg] at this
      linarith only [this, hN, hN2]
    have e : val (q.2 / q.1 * f64w wN1h) + val q.2 / val q.1 / _root_.Real.log 2 =
        (val (q.2 / q.1 * f64w wN1h) - val (q.2 / q.1) * val (f64w wN1h)) +
        (val (q.2 / q.1) - val q.2 / val q.1) * val (f64w wN1h) +
        val q.2 / val q.1 * (val (f64w wN1h) + 1 / _root_.Real.log 2) := by ring
    rw [e]
    have t1 : |(val (q.2 / q.1) - val q.2 / val q.1) * val (f64w wN1h)| ≤
        (1 / 2 ^ 53 * (1 / 2 ^ 47) + 1 / 2 ^ 1000) * (3 / 2) := by
      rw [abs_mul]
      refine mul_le_mul (eρ.trans ?_) hN1 (abs_nonneg _) (by positivity)
      have := mul_le_mul_of_nonneg_left hρ (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
      linarith only [this]
    have t2 : |val q.2 / val q.1 * (val (f64w wN1h) + 1 / _root_.Real.log 2)| ≤
        1 / 2 ^ 47 * (1 / 2 ^ 54) := by
      rw [abs_mul]; exact mul_le_mul hρ hNN (abs_nonneg _) (by norm_num)
    have t3 := abs_add_le ((val (q.2 / q.1 * f64w wN1h) - val (q.2 / q.1) * val (f64w wN1h)) +
        (val (q.2 / q.1) - val q.2 / val q.1) * val (f64w wN1h))
      (val q.2 / val q.1 * (val (f64w wN1h) + 1 / _root_.Real.log 2))
    have t4 := abs_add_le (val (q.2 / q.1 * f64w wN1h) - val (q.2 / q.1) * val (f64w wN1h))
        ((val (q.2 / q.1) - val q.2 / val q.1) * val (f64w wN1h))
    linarith only [t1, t2, t3, t4, ec]
  have hlp := log_part hq0 (by linarith only [hQT]) eQ q2s
  -- u = (ln - c) - tl
  obtain ⟨fu1, eu1, bu1⟩ := sub_e fln fc bln bc (by norm_num)
  replace bu1 : |val (lq.2 - q.2 / q.1 * f64w wN1h)| ≤ 254 / 2 ^ 53 := bu1.trans (by norm_num)
  obtain ⟨fu, eu, bu⟩ := sub_e fu1 ftl bu1 btl (by norm_num)
  replace bu : |val ((lq.2 - q.2 / q.1 * f64w wN1h) - st.2)| ≤ 6700 / 2 ^ 53 :=
    bu.trans (by norm_num)
  have r1 := abs_le.1 eu1
  have r2 := abs_le.1 eu
  have p1 := abs_le.1 eL
  have p2 := abs_le.1 hc
  have p3 := abs_le.1 hlp
  have p4 := abs_le.1 eS
  have bhn' := abs_le.1 bhn
  unfold tgX
  dsimp only
  rw [← hqd, ← hlqd, ← hstd]
  by_cases hcb : val lq.1 < val st.1
  · rw [show decide (lq.1 < st.1) = true from (lt_dec fhn fth).2 hcb]
    simp only [↓reduceIte]
    have vb := val_neg fth
    obtain ⟨fXh, fXl, eX, bXl⟩ := tail_part (neg_fin fth) fhn fu
      (by rw [vb, abs_neg, abs_of_pos (a := val st.1) (by linarith only [th1]), abs_le]
          constructor <;> linarith only [hcb, hhn, th1])
      (by rw [vb, abs_neg, abs_of_pos (a := val st.1) (by linarith only [th1])]
          linarith only [th1])
      (by rw [vb, abs_neg, abs_of_pos (a := val st.1) (by linarith only [th1])]
          linarith only [th2])
      (by rw [vb, abs_le]; constructor <;> linarith only [th1, th2, bhn'.1, bhn'.2]) bu
    have eX' := abs_le.1 eX
    have bXl' := abs_le.1 bXl
    refine ⟨fXh, fXl, bXl, ?_, ?_⟩
    · linarith only [eX'.2, bXl'.1, vb, bhn'.2, th1, bu, abs_le.1 bu]
    · rw [abs_le]; constructor <;>
      linarith only [eX'.1, eX'.2, vb, r1.1, r1.2, r2.1, r2.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2,
        p4.1, p4.2, hLa']
  · rw [show decide (lq.1 < st.1) = false from by
      rw [Bool.eq_false_iff]; intro h; exact hcb ((lt_dec fhn fth).1 h)]
    simp only [Bool.false_eq_true, ↓reduceIte]
    push Not at hcb
    have vb := val_neg fth
    obtain ⟨fXh, fXl, eX, bXl⟩ := tail_part fhn (neg_fin fth) fu
      (by rw [vb, abs_neg, abs_of_pos (a := val st.1) (by linarith only [th1]),
            abs_of_pos (a := val lq.1) (by linarith only [th1, hcb])]
          exact hcb)
      (by rw [abs_of_pos (a := val lq.1) (by linarith only [th1, hcb])]; linarith only [th1, hcb])
      (by linarith only [bhn])
      (by rw [vb, abs_le]; constructor <;> linarith only [th1, th2, bhn'.1, bhn'.2]) bu
    have eX' := abs_le.1 eX
    have bXl' := abs_le.1 bXl
    refine ⟨fXh, fXl, bXl, ?_, ?_⟩
    · linarith only [eX'.2, bXl'.1, vb, bhn'.2, th1, bu, abs_le.1 bu]
    · rw [abs_le]; constructor <;>
      linarith only [eX'.1, eX'.2, vb, r1.1, r1.2, r2.1, r2.2, p1.1, p1.2, p2.1, p2.2, p3.1, p3.2,
        p4.1, p4.2, hLa']

end Mathri.Tgamma
