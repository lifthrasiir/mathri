/-
One step of the series of the logarithmic form, two terms at a time (`stF`), with its error (`st_ok`).
-/
module

public import Mathri.Special.BetaincInv.F64.IrA
import Mathri.Special.BetaincInv.F64.SerCoef
import Mathri.Special.Zeta.F64.Ops
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.Err
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc.F64

/-- A step: `s (1/u + r (1/v + H))` for `u = a + ku`, `v = a + kv`, `r = (kv - b) x cr`, `s = (ku - b) x cs`. -/
noncomputable def stF (f : Bool) (a b x ku kv cr cs H : Binary64) : Binary64 :=
  bnd (a + ku) fun u =>
  bnd (a + kv) fun v =>
  bnd (((kv - b) * x) * cr) fun r =>
  bnd (((ku - b) * x) * cs) fun s =>
  ((ma f ((ma f H v (d64 0x3ff0000000000000)) * r) u v) / (u * v)) * s

/-- The exact step. -/
noncomputable def stR (a b x k Y : ℝ) : ℝ := (k - b) * x / k * (1 / (a + k) + (k + 1 - b) * x / (k + 1) * (1 / (a + k + 1) + Y))

/-- The inner part of a step over `v`. -/
private theorem st_w (f : Bool) {H v r one : Binary64} {Y e R A h iv r' kv : ℝ} (fH : Fin64 H) (fv : Fin64 v) (fr : Fin64 r)
    (fo : Fin64 one) (vo : val one = 1) (v1 : 1 ≤ val v) (v2 : val v ≤ 66) (ev : |1 / val v - iv| ≤ (kv + 1 / 2 ^ 34) / 2 ^ 53) (kv0 : 0 ≤ kv)
    (kv1 : kv ≤ 1 / 2) (hR : |r'| ≤ R) (R1 : R ≤ 1) (er : |val r - r'| ≤ (4 * R + 1 / 2 ^ 32) / 2 ^ 53) (hY : |Y| ≤ h) (h1 : h ≤ 1) (eY : |val H - Y| ≤ e / 2 ^ 53)
    (e0 : 0 ≤ e) (e1 : e ≤ 10) (hA : |iv + Y| ≤ A) (A1 : A ≤ 2) :
    Fin64 (ma f H v one * r) ∧ |val (ma f H v one * r) / val v - (iv + Y) * r'| ≤ (e * R + R * (kv + 102 / 100 * h) + 6 * (A * R) + 1 / 2 ^ 30) / 2 ^ 53 := by
  have R0 := (abs_nonneg _).trans hR
  have A0 := (abs_nonneg _).trans hA
  have h0 := (abs_nonneg _).trans hY
  have n1 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 910 := by norm_num
  have n2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 910 := by norm_num
  have v0 : 0 < val v := by linarith only [v1]
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ 990 ∧ (2 : ℝ) ^ 20 ≤ 2 ^ 1000 := ⟨by norm_num, by norm_num⟩
  have tr := abs_sub_abs_le_abs_sub (val H) Y
  have H2 : |val H| ≤ 2 := by linarith only [tr, hY, h1, eY, e1]
  have H3 : |val H| ≤ h + 1 / 2 ^ 45 := by linarith only [tr, hY, eY, e1]
  -- w / v
  have mm : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have av : |val v| ≤ 66 := by rw [abs_of_pos v0]; exact v2
  obtain ⟨fw, ew⟩ := Zeta.F64.ma_rn f (M := 2 ^ 20) fH fv fo ((mm H2 av).trans (by norm_num)) (by rw [vo]; norm_num) big.1
  rw [vo] at ew
  generalize ma f H v one = w at *
  obtain ⟨W, hW⟩ : ∃ W, W = val w / val v := ⟨_, rfl⟩
  have wW : val w = W * val v := by rw [hW]; field_simp
  have eW : |W - (iv + Y)| ≤ (e + kv + A + 102 / 100 * h + 1 / 2 ^ 32) / 2 ^ 53 := by
    have g : |W - (val H + 1 / val v)| ≤ 1 / 2 ^ 53 * (|val H + 1 / val v| + 101 / 100 * |val H|) + 1 / 2 ^ 910 := by
      have k : W - (val H + 1 / val v) = (val w - (val H * val v + 1)) / val v := by rw [hW]; field_simp
      rw [k, abs_div, abs_of_pos v0, div_le_iff₀ v0]
      have k1 : |val H * val v + 1| = |val H + 1 / val v| * val v := by
        rw [← abs_of_pos v0, ← abs_mul, abs_of_pos v0]; congr 1; field_simp
      rw [k1, abs_mul, abs_of_pos v0] at ew
      have k2 : (1 : ℝ) / 2 ^ 910 ≤ 1 / 2 ^ 910 * val v := le_mul_of_one_le_right (by positivity) v1
      linarith only [ew, k2, n1]
    have d : |val H + 1 / val v - (iv + Y)| ≤ (e + kv + 1 / 2 ^ 34) / 2 ^ 53 := by
      have := abs_add_le (val H - Y) (1 / val v - iv)
      rw [show val H - Y + (1 / val v - iv) = val H + 1 / val v - (iv + Y) by ring] at this
      linarith only [this, eY, ev]
    have t1 := abs_sub_abs_le_abs_sub (val H + 1 / val v) (iv + Y)
    have t2 := abs_sub_le W (val H + 1 / val v) (iv + Y)
    linarith only [g, d, t1, t2, H3, hA, h0, e1, kv1]
  have aW : |W| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub W (iv + Y)
    linarith only [this, eW, hA, A1, h1, e1, kv1]
  have ar : |val r| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val r) r'
    linarith only [this, er, hR, R1]
  -- p / v
  have aw : |val w| ≤ 198 := by rw [wW]; exact (mm aW av).trans (by norm_num)
  obtain ⟨fp, -, ep⟩ := op_mul fw fr ((mm aw ar).trans (le_trans (by norm_num) big.2))
  generalize w * r = p at *
  obtain ⟨P, hP⟩ : ∃ P, P = val p / val v := ⟨_, rfl⟩
  have pP : val p = P * val v := by rw [hP]; field_simp
  have eP0 : |P - W * val r| ≤ 1 / 2 ^ 53 * |W * val r| + 1 / 2 ^ 910 := by
    have k : P - W * val r = (val p - val w * val r) / val v := by rw [hP, wW]; field_simp
    rw [k, abs_div, abs_of_pos v0, div_le_iff₀ v0]
    have k1 : |val w * val r| = |W * val r| * val v := by
      rw [wW, ← abs_of_pos v0, ← abs_mul, abs_of_pos v0]; congr 1; ring
    rw [k1] at ep
    have k2 : (1 : ℝ) / 2 ^ 910 ≤ 1 / 2 ^ 910 * val v := le_mul_of_one_le_right (by positivity) v1
    linarith only [ep, k2, n2]
  have eR0 : 0 ≤ e * R := mul_nonneg e0 R0
  have n3 : (1 : ℝ) / 2 ^ 910 ≤ 1 / 2 ^ 900 := by norm_num
  have eP : |P - (iv + Y) * r'| ≤ ((e + kv + A + 102 / 100 * h + 1 / 2 ^ 32) * R + (4 * R + 1 / 2 ^ 32) * A + 1 * (A * R) + 1 / 2 ^ 34) / 2 ^ 53 :=
    mR hA hR eW er (by linarith only [A1]) (by linarith only [R1]) (by positivity) (by linarith only [e1, kv1, A1, h1]) (by positivity)
      (by linarith only [R1]) (by norm_num) (by norm_num) (by linarith only [eP0, n3])
  have AR : A * R ≤ 2 := by have := mul_le_mul A1 R1 R0 (by norm_num); linarith only [this]
  have AR0 : 0 ≤ A * R := mul_nonneg A0 R0
  refine ⟨fp, ?_⟩
  rw [← hP]
  refine eP.trans ?_
  linarith only [A1, R1]

/-- The step on the rounded parts. -/
private theorem st_core (f : Bool) {H u v r s one : Binary64} {Y e S R A Q h iu iv r' s' ku kv : ℝ} (fH : Fin64 H) (fu : Fin64 u) (fv : Fin64 v) (fr : Fin64 r)
    (fs : Fin64 s) (fo : Fin64 one) (vo : val one = 1) (u1 : 1 ≤ val u) (u2 : val u ≤ 66) (v1 : 1 ≤ val v) (v2 : val v ≤ 66)
    (eu : |1 / val u - iu| ≤ (ku + 1 / 2 ^ 34) / 2 ^ 53) (ev : |1 / val v - iv| ≤ (kv + 1 / 2 ^ 34) / 2 ^ 53) (ku0 : 0 ≤ ku) (ku1 : ku ≤ 1 / 2) (kv0 : 0 ≤ kv)
    (kv1 : kv ≤ 1 / 2) (hR : |r'| ≤ R) (R1 : R ≤ 1) (er : |val r - r'| ≤ (4 * R + 1 / 2 ^ 32) / 2 ^ 53) (hS : |s'| ≤ S) (S1 : S ≤ 1)
    (es : |val s - s'| ≤ (4 * S + 1 / 2 ^ 32) / 2 ^ 53) (hY : |Y| ≤ h) (h1 : h ≤ 1) (eY : |val H - Y| ≤ e / 2 ^ 53)
    (e0 : 0 ≤ e) (e1 : e ≤ 10) (hA : |iv + Y| ≤ A) (A1 : A ≤ 2) (hQ : |iu + r' * (iv + Y)| ≤ Q) (Q1 : Q ≤ 2) :
    Fin64 (((ma f ((ma f H v one) * r) u v) / (u * v)) * s) ∧ |val (((ma f ((ma f H v one) * r) u v) / (u * v)) * s) - s' * (iu + r' * (iv + Y))| ≤
      (S * (e * R + R * (kv + 702 / 100 * A + 102 / 100 * h) + ku + 8 * Q) + 1 / 2 ^ 25) / 2 ^ 53 := by
  have R0 := (abs_nonneg _).trans hR
  have S0 := (abs_nonneg _).trans hS
  have A0 := (abs_nonneg _).trans hA
  have Q0 := (abs_nonneg _).trans hQ
  have h0 := (abs_nonneg _).trans hY
  have n1 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 910 := by norm_num
  have n2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 910 := by norm_num
  have n3 : (1 : ℝ) / 2 ^ 910 ≤ 1 / 2 ^ 900 := by norm_num
  have u0 : 0 < val u := by linarith only [u1]
  have v0 : 0 < val v := by linarith only [v1]
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ 990 ∧ (2 : ℝ) ^ 20 ≤ 2 ^ 1000 := ⟨by norm_num, by norm_num⟩
  have mm : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun h1 h2 => by
    rw [abs_mul]; exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
  have av : |val v| ≤ 66 := by rw [abs_of_pos v0]; exact v2
  have au : |val u| ≤ 66 := by rw [abs_of_pos u0]; exact u2
  have as : |val s| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val s) s'
    linarith only [this, es, hS, S1]
  obtain ⟨fp, eP'⟩ := st_w f fH fv fr fo vo v1 v2 ev kv0 kv1 hR R1 er hY h1 eY e0 e1 hA A1
  generalize ma f H v one * r = p at *
  obtain ⟨P, hP⟩ : ∃ P, P = val p / val v := ⟨_, rfl⟩
  have pP : val p = P * val v := by rw [hP]; field_simp
  rw [← hP] at eP'
  have AR : A * R ≤ 2 := by have := mul_le_mul A1 R1 R0 (by norm_num); linarith only [this]
  have AR0 : 0 ≤ A * R := mul_nonneg A0 R0
  have kR : R * (kv + 102 / 100 * h) ≤ 1 * 2 := mul_le_mul R1 (by linarith only [kv1, h1]) (by positivity) (by norm_num)
  have kR0 : 0 ≤ R * (kv + 102 / 100 * h) := by positivity
  have eR1 : e * R ≤ 10 * 1 := mul_le_mul e1 R1 R0 (by norm_num)
  have cAR : |(iv + Y) * r'| ≤ A * R := mm hA hR
  have aP' : |P| ≤ A * R + 1 / 2 ^ 45 := by
    have := abs_sub_abs_le_abs_sub P ((iv + Y) * r')
    linarith only [this, eP', cAR, kR, eR1, AR]
  have aP : |val p| ≤ 198 := by rw [pP]; exact (mm (aP'.trans (by linarith only [AR]) : |P| ≤ 3) av).trans (by norm_num)
  -- the quotient
  obtain ⟨fM, eM⟩ := Zeta.F64.ma_rn f (M := 2 ^ 20) fp fu fv ((mm aP au).trans (by norm_num)) (av.trans (by norm_num)) big.1
  generalize ma f p u v = M at *
  obtain ⟨fd, -, ed⟩ := op_mul fu fv ((mm au av).trans (le_trans (by norm_num) big.2))
  generalize u * v = d at *
  have uv0 : 0 < val u * val v := mul_pos u0 v0
  have uv1 : 1 ≤ val u * val v := one_le_mul_of_one_le_of_one_le u1 v1
  rw [abs_of_pos uv0] at ed
  have ed' := abs_le.1 ed
  have d0 : 0 < val d := by linarith only [ed'.1, uv1, n2, show (1 : ℝ) / 2 ^ 910 ≤ 1 / 2 by norm_num]
  obtain ⟨T, hT⟩ : ∃ T, T = val M / (val u * val v) := ⟨_, rfl⟩
  have eT0 : |T - (P + 1 / val u)| ≤ 1 / 2 ^ 53 * (|P + 1 / val u| + 101 / 100 * |P|) + 1 / 2 ^ 910 := by
    have k : T - (P + 1 / val u) = (val M - (val p * val u + val v)) / (val u * val v) := by rw [hT, pP]; field_simp
    rw [k, abs_div, abs_of_pos uv0, div_le_iff₀ uv0]
    have k1 : |val p * val u + val v| = |P + 1 / val u| * (val u * val v) := by
      rw [← abs_of_pos uv0, ← abs_mul]; congr 1; rw [pP]; field_simp
    have k3 : |val p * val u| = |P| * (val u * val v) := by
      rw [← abs_of_pos uv0, ← abs_mul]; congr 1; rw [pP]; ring
    rw [k1, k3] at eM
    have k2 : (1 : ℝ) / 2 ^ 910 ≤ 1 / 2 ^ 910 * (val u * val v) := le_mul_of_one_le_right (by positivity) uv1
    linarith only [eM, k2, n1]
  obtain ⟨q', hq⟩ : ∃ q', q' = iu + r' * (iv + Y) := ⟨_, rfl⟩
  rw [← hq] at hQ ⊢
  have eT : |T - q'| ≤ (e * R + R * (kv + 102 / 100 * h) + 702 / 100 * (A * R) + ku + Q + 1 / 2 ^ 29) / 2 ^ 53 := by
    have d1 : |P + 1 / val u - q'| ≤ (e * R + R * (kv + 102 / 100 * h) + 6 * (A * R) + ku + 1 / 2 ^ 30 + 1 / 2 ^ 34) / 2 ^ 53 := by
      have := abs_add_le (P - (iv + Y) * r') (1 / val u - iu)
      rw [show P - (iv + Y) * r' + (1 / val u - iu) = P + 1 / val u - q' by rw [hq]; ring] at this
      linarith only [this, eP', eu]
    have t1 := abs_sub_abs_le_abs_sub (P + 1 / val u) q'
    have t2 := abs_sub_le T (P + 1 / val u) q'
    linarith only [eT0, d1, t1, t2, aP', hQ, kR, eR1, AR, ku1, AR0]
  have aT : |T| ≤ Q + 1 / 2 ^ 45 := by
    have := abs_sub_abs_le_abs_sub T q'
    linarith only [this, eT, hQ, kR, eR1, AR, ku1, Q1]
  have eD : |val M / val d - T| ≤ (Q + 1 / 2 ^ 35) / 2 ^ 53 := by
    have k : val M / val d - T = T * ((val u * val v - val d) / val d) := by rw [hT]; field_simp
    rw [k, abs_mul, abs_div, abs_of_pos d0, abs_sub_comm]
    have g : |val d - val u * val v| / val d ≤ (1 + 1 / 2 ^ 40) / 2 ^ 53 := by
      rw [div_le_iff₀ d0]
      linarith only [ed, ed'.1, uv1, n2, show (1 : ℝ) / 2 ^ 910 ≤ 1 / 2 ^ 200 by norm_num]
    have := mul_le_mul aT g (by positivity) (by positivity)
    refine this.trans ?_
    linarith only [Q1, Q0]
  have aD := abs_sub_abs_le_abs_sub (val M / val d) T
  obtain ⟨fq, eq⟩ : Fin64 (M / d) ∧ |val (M / d) - val M / val d| ≤ 1 / 2 ^ 53 * |val M / val d| + 1 / 2 ^ 1000 := by
    have g := div_fin fM fd d0.ne' ((show |val M / val d| ≤ (2 : ℝ) ^ 1000 from (show _ ≤ (3 : ℝ) by linarith only [aD, eD, aT, Q1]).trans (by norm_num)).trans big900)
    exact ⟨g, by rw [div_val fd g]; exact rerr _⟩
  generalize M / d = q at *
  have eq2 : |val q - q'| ≤ (e * R + R * (kv + 102 / 100 * h) + 702 / 100 * (A * R) + ku + 3 * Q + 1 / 2 ^ 28) / 2 ^ 53 := by
    have t1 := abs_sub_le (val q) (val M / val d) T
    have t2 := abs_sub_le (val q) T q'
    linarith only [t1, t2, eq, eD, aD, aT, eT, Q1, n2, show (1 : ℝ) / 2 ^ 910 ≤ 1 / 2 ^ 200 by norm_num]
  have aq : |val q| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val q) q'
    linarith only [this, eq2, hQ, kR, eR1, AR, ku1, Q1]
  obtain ⟨fz, -, ez⟩ := op_mul fq fs ((mm aq as).trans (le_trans (by norm_num) big.2))
  refine ⟨fz, ?_⟩
  have := mR (Z := val (q * s)) hQ hS eq2 es (by linarith only [Q1]) (by linarith only [S1]) (by positivity) (by linarith only [kR, eR1, AR, ku1, Q1]) (by positivity)
    (by linarith only [S1]) (by norm_num : (0 : ℝ) ≤ 1) (by norm_num) (by linarith only [ez, n2, n3])
  rw [mul_comm s']
  refine this.trans ?_
  have z : 0 ≤ S * Q := mul_nonneg S0 Q0
  linarith only [S1, Q1, S0, Q0]

theorem stF_eq (f : Bool) (a b x ku kv cr cs H : Binary64) : stF f a b x ku kv cr cs H =
    ((ma f ((ma f H (a + kv) (d64 0x3ff0000000000000)) * (((kv - b) * x) * cr)) (a + ku) (a + kv)) / ((a + ku) * (a + kv))) * (((ku - b) * x) * cs) := rfl

/-- **The step** and its error. -/
theorem st_ok (f : Bool) {a b x ku kv cr cs H : Binary64} {Y e S R A Q h : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (fu : Fin64 ku) (fv : Fin64 kv)
    (fr : Fin64 cr) (fs : Fin64 cs) (fH : Fin64 H) (a0 : 0 < val a) (a1 : val a ≤ 1) (b0 : 0 < val b) (b1 : val b ≤ 2 ^ 300) (x0 : 0 < val x)
    (x1 : val x ≤ 1) (k1 : 2 ≤ val ku) (k2 : val ku ≤ 60) (kk : val kv = val ku + 1) (hR : |(val kv - val b) * val x / val kv| ≤ R) (R1 : R ≤ 1)
    (hr : |val cr - 1 / val kv| ≤ 1 / val kv / 2 ^ 53) (hS : |(val ku - val b) * val x / val ku| ≤ S) (S1 : S ≤ 1)
    (hs : |val cs - 1 / val ku| ≤ 1 / val ku / 2 ^ 53) (hY : |Y| ≤ h) (h1 : h ≤ 1) (eY : |val H - Y| ≤ e / 2 ^ 53)
    (e0 : 0 ≤ e) (e1 : e ≤ 10) (hA : |1 / (val a + val kv) + Y| ≤ A) (A1 : A ≤ 2)
    (hQ : |1 / (val a + val ku) + (val kv - val b) * val x / val kv * (1 / (val a + val kv) + Y)| ≤ Q) (Q1 : Q ≤ 2) :
    Fin64 (stF f a b x ku kv cr cs H) ∧ |val (stF f a b x ku kv cr cs H) - stR (val a) (val b) (val x) (val ku) Y| ≤
      (S * (e * R + R * (1 / val kv + 702 / 100 * A + 102 / 100 * h) + 1 / val ku + 8 * Q) + 1 / 2 ^ 25) / 2 ^ 53 := by
  obtain ⟨o1, ov⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨u1, u2, u3, eu⟩ := iv_ok fa fu a0 a1 k1 (by linarith only [k2])
  obtain ⟨v1, v2, v3, ev⟩ := iv_ok fa fv a0 a1 (by linarith only [k1, kk]) (by linarith only [k2, kk])
  have co : ∀ {k c : Binary64} {R : ℝ}, Fin64 k → Fin64 c → 2 ≤ val k → val k ≤ 64 → |(val k - val b) * val x / val k| ≤ R → R ≤ 1 →
      |val c - 1 / val k| ≤ 1 / val k / 2 ^ 53 → Fin64 ((k - b) * x * c) ∧ |val ((k - b) * x * c) - (val k - val b) * val x / val k| ≤ (4 * R + 1 / 2 ^ 32) / 2 ^ 53 :=
    fun {k c R} fk fc l1 l2 h g hc => by
      have k0 : 0 < val k := by linarith only [l1]
      have T : |(val k - val b) * val x| ≤ 64 := by
        rw [abs_div, abs_of_pos k0, div_le_iff₀ k0] at h
        have := mul_le_mul_of_nonneg_right g k0.le
        linarith only [h, this, l2]
      rw [← mul_one_div] at h ⊢
      exact cf_ok fb fx fk fc b0 b1 x0 x1 l1 l2 (by positivity) (one_div_le_one_div_of_le (by norm_num) l1) T h g hc
  obtain ⟨r1, er⟩ := co fv fr (by linarith only [k1, kk]) (by linarith only [k2, kk]) hR R1 hr
  obtain ⟨s1, es⟩ := co fu fs k1 (by linarith only [k2]) hS S1 hs
  rw [stF_eq]
  unfold stR
  rw [show val a + val ku + 1 = val a + val kv by rw [kk]; ring, show val ku + 1 - val b = val kv - val b by rw [kk], ← kk]
  have i1 : 1 / val ku ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) k1
  have i2 : 1 / val kv ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) (by linarith only [k1, kk])
  have i3 : 0 ≤ 1 / val ku := by have : 0 < val ku := by linarith only [k1]
                                 positivity
  have i4 : 0 ≤ 1 / val kv := by have : 0 < val kv := by linarith only [k1, kk]
                                 positivity
  generalize a + ku = u at *
  generalize a + kv = v at *
  generalize ((kv - b) * x) * cr = r at *
  generalize ((ku - b) * x) * cs = s at *
  generalize (val kv - val b) * val x / val kv = r' at *
  generalize (val ku - val b) * val x / val ku = s' at *
  generalize 1 / (val a + val ku) = iu at *
  generalize 1 / (val a + val kv) = iv at *
  generalize 1 / val ku = ku' at *
  generalize 1 / val kv = kv' at *
  exact st_core f fH u1 v1 r1 s1 o1 ov u2 u3 v2 v3 eu ev i3 i1 i4 i2 hR R1 er hS S1 es hY h1 eY e0 e1 hA A1 hQ Q1

/-- **The terms 3 and on of the last step**, `(3 - b) x/6 (1/(a + 3) + H)`. -/
theorem tp_ok (f : Bool) {a b x kv cr H : Binary64} {Y e R A h : ℝ} (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (fv : Fin64 kv)
    (fr : Fin64 cr) (fH : Fin64 H) (a0 : 0 < val a) (a1 : val a ≤ 1) (b0 : 0 < val b) (b1 : val b ≤ 2 ^ 300) (x0 : 0 < val x)
    (x1 : val x ≤ 1) (kk : val kv = 3) (hR : |(3 - val b) * val x / 6| ≤ R) (R1 : R ≤ 1)
    (hr : |val cr - 1 / 6| ≤ 1 / 6 / 2 ^ 53) (hY : |Y| ≤ h) (h1 : h ≤ 1) (eY : |val H - Y| ≤ e / 2 ^ 53)
    (e0 : 0 ≤ e) (e1 : e ≤ 10) (hA : |1 / (val a + 3) + Y| ≤ A) (A1 : A ≤ 2) :
    Fin64 ((ma f H (a + kv) (d64 0x3ff0000000000000) * (((kv - b) * x) * cr)) / (a + kv)) ∧
      |val ((ma f H (a + kv) (d64 0x3ff0000000000000) * (((kv - b) * x) * cr)) / (a + kv)) - (3 - val b) * val x / 6 * (1 / (val a + 3) + Y)| ≤
        (e * R + R * (1 / 3 + 702 / 100 * A + 102 / 100 * h) + 1 / 2 ^ 25) / 2 ^ 53 := by
  obtain ⟨o1, ov⟩ : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨v1, v2, v3, ev⟩ := iv_ok fa fv a0 a1 (by rw [kk]; norm_num) (by rw [kk]; norm_num)
  have T : |(val kv - val b) * val x| ≤ 64 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6), div_le_iff₀ (by norm_num)] at hR
    rw [kk]; linarith only [hR, R1]
  rw [← mul_one_div] at hR ⊢
  obtain ⟨r1, er⟩ := cf_ok (S := R) fb fx fv fr b0 b1 x0 x1 (by rw [kk]; norm_num) (by rw [kk]; norm_num) (by norm_num) (by norm_num) T (by rw [kk]; exact hR) R1 hr
  rw [kk] at er ev
  have R0 := (abs_nonneg _).trans hR
  have A0 := (abs_nonneg _).trans hA
  have h0 := (abs_nonneg _).trans hY
  obtain ⟨fp, eP⟩ := st_w f fH v1 r1 o1 ov v2 v3 ev (by norm_num) (by norm_num) hR R1 er hY h1 eY e0 e1 hA A1
  generalize ma f H (a + kv) (d64 0x3ff0000000000000) * (((kv - b) * x) * cr) = p at *
  generalize a + kv = v at *
  have v0 : 0 < val v := by linarith only [v2]
  have AR : A * R ≤ 2 := by have := mul_le_mul A1 R1 R0 (by norm_num); linarith only [this]
  have AR0 : 0 ≤ A * R := mul_nonneg A0 R0
  have kR : R * (1 / 3 + 102 / 100 * h) ≤ 1 * 2 := mul_le_mul R1 (by linarith only [h1]) (by positivity) (by norm_num)
  have eR1 : e * R ≤ 10 * 1 := mul_le_mul e1 R1 R0 (by norm_num)
  have cAR : |(1 / (val a + 3) + Y) * ((3 - val b) * val x * (1 / 6))| ≤ A * R := by
    rw [abs_mul]; exact mul_le_mul hA hR (abs_nonneg _) A0
  have t := abs_sub_abs_le_abs_sub (val p / val v) ((1 / (val a + 3) + Y) * ((3 - val b) * val x * (1 / 6)))
  have g := div_fin fp v1 v0.ne' ((show |val p / val v| ≤ (2 : ℝ) ^ 1000 from (show _ ≤ (3 : ℝ) by linarith only [t, eP, cAR, AR, kR, eR1]).trans (by norm_num)).trans big900)
  refine ⟨g, ?_⟩
  have e := rerr (val p / val v)
  rw [← div_val v1 g] at e
  have := abs_sub_le (val (p / v)) (val p / val v) ((1 / (val a + 3) + Y) * ((3 - val b) * val x * (1 / 6)))
  rw [mul_comm ((3 - val b) * val x * (1 / 6))]
  linarith only [this, e, eP, t, cAR, AR, kR, eR1, AR0, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 by norm_num]

end Mathri.Special.BetaincInv.F64
