/-
The error of `Mathri.Special.Logistic.lgTabF` in every rounding mode: with `A = e^-a/2`, the sums of `ltM` and
`ltD` are `A` and `1/2 + A` up to `2^-58` (`sums`), the quotient is corrected by what it lacks (`quot`), and the
last rounding is the only one that counts: `lgTab_spec`.
-/
module

public import Mathri.Special.Logistic.F64.P2.TabFn
public import Mathri.Special.Logistic.Real
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Split
import Mathri.Sinh.F64.AnyMode.HypQ

@[expose] public section

namespace Mathri.Special.Logistic

open Mathri.F64 Mathri.Exp2 Mathri.Sinh FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The relative error of a rounding in any mode. -/
local notation "e₅₂" => (1 / 4503599627370496 : ℝ)

private theorem big {a : ℝ} (h : |a| ≤ 1000) : |a| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

private theorem rfma (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 1000) : Fin64 (ExecFloat.Binary.fma a b c m) ∧
      |val (ExecFloat.Binary.fma a b c m) - (val a * val b + val c)| ≤
        e₅₂ * |val a * val b + val c| + 1 / 2 ^ 199 := by
  obtain ⟨f, v⟩ := fmaM_val m ha hb hc (big h)
  exact ⟨f, weakM (by rw [v]; exact roundAtM_err m _)⟩

private theorem radd (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h : |val a + val b| ≤ 1000) :
    Fin64 (ExecFloat.Binary.add a b m) ∧
      |val (ExecFloat.Binary.add a b m) - (val a + val b)| ≤ e₅₂ * |val a + val b| + 1 / 2 ^ 199 := by
  obtain ⟨f, e⟩ := addM_err m ha hb (big h)
  exact ⟨f, weakM e⟩

private theorem consts : (Fin64 (d64 wLgHalf) ∧ val (d64 wLgHalf) = 1 / 2) ∧ (Fin64 (d64 wLgTwo) ∧ val (d64 wLgTwo) = 2) ∧
    (Fin64 (d64 wLgMTwo) ∧ val (d64 wLgMTwo) = -2) ∧ Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  have a := of_decodes (w := wLgHalf) (q := 1 / 2) (by decide +kernel)
  have b := of_decodes (w := wLgTwo) (q := 2) (by decide +kernel)
  have c := of_decodes (w := wLgMTwo) (q := -2) (by decide +kernel)
  have d := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at a b c d
  exact ⟨a, b, c, d⟩

/-! ## The sums -/

/-- `M + ml`. -/
private theorem sumM (m : Mode) {p : Binary64 × Binary64} {A : ℝ} (fp : Fin64 p.1) (fq : Fin64 p.2)
    (p0 : 0 < val p.1) (q1 : |val p.2| ≤ 1357 / 10 ^ 6)
    (hp : |val p.1 * val p.2 + val p.1 - A| ≤ 765 / 100 / 2 ^ 62 * val p.1) (A0 : 1 / 2 ^ 59 ≤ A) (A1 : A ≤ 1 / 2) :
    (Fin64 (ltM m p) ∧ |val (ltM m p) - A| ≤ e₅₂ * (102 / 100) * A) ∧ Fin64 (ltMl m p) ∧
      |val (ltMl m p)| ≤ e₅₂ * (102 / 100) * A ∧ |val (ltM m p) + val (ltMl m p) - A| ≤ 1 / 2 ^ 58 * A := by
  set t := val p.1
  have hq : |t * val p.2| ≤ t * (1357 / 10 ^ 6) := by
    rw [abs_mul, abs_of_pos p0]; exact mul_le_mul_of_nonneg_left q1 p0.le
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  obtain ⟨hp1, hp2⟩ := abs_le.1 hp
  have tA : t ≤ 1002 / 1000 * A := by norm_num at hp1 hp2 ⊢; linarith only [hp1, hp2, hq1, hq2, p0]
  have P0 : 0 < t * val p.2 + t := by linarith only [hq1, p0]
  have P1 : t * val p.2 + t ≤ 101 / 100 * A := by norm_num at hp2 ⊢; linarith only [hp2, tA, p0]
  have Pa := abs_of_pos P0
  obtain ⟨fM, eM⟩ := rfma m fp fq fp (show |t * val p.2 + t| ≤ 1000 by rw [Pa]; linarith only [P1, A1])
  change Fin64 (ltM m p) at fM
  change |val (ltM m p) - (t * val p.2 + t)| ≤ _ at eM
  have eM' : |val (ltM m p) - (t * val p.2 + t)| ≤ e₅₂ * (1011 / 1000) * A := by
    rw [Pa] at eM; norm_num at eM A0 ⊢; linarith only [eM, P1, A0]
  obtain ⟨m1, m2⟩ := abs_le.1 eM'
  have g : OnGrid (val p.1 - val (ltM m p)) := by
    have := sterbenz (onGrid_val fp) (onGrid_val fM) (by linarith only [m1, hq1, p0, tA, A0, hp1])
      (by linarith only [m2, hq2, p0, tA, A0, hp1, P1])
    rw [← this]; exact onGrid_roundAt _
  have hd : val p.1 - val (ltM m p) = -(t * val p.2) - (val (ltM m p) - (t * val p.2 + t)) := by ring
  obtain ⟨fS, vS⟩ := subM_exact m fp fM (big (by
    rw [hd]; refine (abs_sub _ _).trans ?_; rw [abs_neg]; linarith only [hq, eM', tA, A1, p0])) g
  have e1 : t * val p.2 + val (ExecFloat.Binary.sub p.1 (ltM m p) m) = -(val (ltM m p) - (t * val p.2 + t)) := by
    rw [vS]; ring
  obtain ⟨fl, el⟩ := rfma m fp fq fS (by rw [e1, abs_neg]; linarith only [eM', A1])
  change Fin64 (ltMl m p) at fl
  change |val (ltMl m p) - _| ≤ _ at el
  rw [e1, abs_neg] at el
  refine ⟨⟨fM, ?_⟩, fl, ?_, ?_⟩
  · rw [show val (ltM m p) - A = (val (ltM m p) - (t * val p.2 + t)) + (t * val p.2 + t - A) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num at eM' hp A0 ⊢; linarith only [eM', hp, tA, A0]
  · have := abs_le_of_sub el
    rw [abs_neg] at this
    norm_num at this eM' A0 ⊢; linarith only [this, eM', A0]
  · rw [show val (ltM m p) + val (ltMl m p) - A = (val (ltMl m p) - -(val (ltM m p) - (t * val p.2 + t))) +
      (t * val p.2 + t - A) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num at el eM' hp A0 ⊢; linarith only [el, eM', hp, tA, A0]

/-- `D + dl`. -/
private theorem sumD (m : Mode) {p : Binary64 × Binary64} {A : ℝ} (A0 : 0 < A) (A1 : A ≤ 1 / 2)
    (fM : Fin64 (ltM m p)) (eM : |val (ltM m p) - A| ≤ e₅₂ * (102 / 100) * A) (fl : Fin64 (ltMl m p))
    (bl : |val (ltMl m p)| ≤ e₅₂ * (102 / 100) * A) (es : |val (ltM m p) + val (ltMl m p) - A| ≤ 1 / 2 ^ 58 * A) :
    Fin64 (ltD m p) ∧ 1 / 2 ≤ val (ltD m p) ∧ |val (ltD m p) - (1 / 2 + A)| ≤ e₅₂ * (16 / 10) ∧
      Fin64 (ltDl m p) ∧ |val (ltDl m p)| ≤ e₅₂ * (17 / 10) ∧
      |val (ltD m p) + val (ltDl m p) - (1 / 2 + A)| ≤ 1 / 2 ^ 58 := by
  obtain ⟨⟨fh, vh⟩, -⟩ := consts
  obtain ⟨m1, m2⟩ := abs_le.1 eM
  have M0 : 0 ≤ val (ltM m p) := by norm_num at m1; linarith only [m1, A0]
  have bs : |1 / 2 + val (ltM m p)| ≤ 101 / 100 := by
    rw [abs_of_nonneg (by linarith only [M0])]; norm_num at m2; linarith only [m2, A1]
  obtain ⟨fD, vD⟩ := addM_spec m fh fM (big (by rw [vh]; linarith only [bs]))
  have eD := weakM (roundAtM_err m (val (d64 wLgHalf) + val (ltM m p)))
  rw [← vD] at eD
  rw [vh] at eD vD
  change Fin64 (ltD m p) at fD
  change val (ltD m p) = _ at vD
  change |val (ltD m p) - _| ≤ _ at eD
  have eD' : |val (ltD m p) - (1 / 2 + val (ltM m p))| ≤ e₅₂ * (1011 / 1000) := by
    norm_num [-one_div] at eD bs ⊢; linarith only [eD, bs]
  have gh : OnGrid (1 / 2 : ℝ) := by rw [← vh]; exact onGrid_val fh
  have D0 : 1 / 2 ≤ val (ltD m p) := by
    have := Model.roundAt_mono fmt (show (1 / 2 : ℝ) ≤ 1 / 2 + val (ltM m p) by linarith only [M0]) m
    rwa [roundAtM_of_onGrid m gh, ← vD] at this
  obtain ⟨d1, d2⟩ := abs_le.1 eD'
  have bhD : |1 / 2 - val (ltD m p)| ≤ 6 / 10 := by
    rw [abs_le]; constructor <;> norm_num at d2 m2 ⊢ <;> linarith only [d2, m2, D0, A1]
  have g : OnGrid (val (d64 wLgHalf) - val (ltD m p)) := by
    rw [vh]
    refine NoFma.onGrid_isMul (K := -53) (by norm_num) ((NoFma.isMul_half gh (by norm_num)).sub
      (NoFma.isMul_half (onGrid_val fD) (by rw [abs_of_nonneg (by linarith only [D0])]; exact D0))) bhD (by norm_num)
  obtain ⟨f1, v1⟩ := subM_exact m fh fD (big (by rw [vh]; linarith only [bhD])) g
  have e1 : val (ExecFloat.Binary.sub (d64 wLgHalf) (ltD m p) m) + val (ltM m p) =
      -(val (ltD m p) - (1 / 2 + val (ltM m p))) := by rw [v1, vh]; ring
  obtain ⟨f2, e2⟩ := radd m f1 fM (by rw [e1, abs_neg]; linarith only [eD'])
  rw [e1, abs_neg] at e2
  set h2 := ExecFloat.Binary.add (ExecFloat.Binary.sub (d64 wLgHalf) (ltD m p) m) (ltM m p) m
  have b2 : |val h2| ≤ e₅₂ * (1012 / 1000) := by
    have := abs_le_of_sub e2; rw [abs_neg] at this
    norm_num [-one_div] at this eD' ⊢; linarith only [this, eD']
  have b3 : |val h2 + val (ltMl m p)| ≤ e₅₂ * (16 / 10) := by
    refine (abs_add_le _ _).trans ?_
    norm_num at b2 bl ⊢; linarith only [b2, bl, A1]
  obtain ⟨f3, e3⟩ := radd m f2 fl (b3.trans (by norm_num))
  change Fin64 (ltDl m p) at f3
  change |val (ltDl m p) - _| ≤ _ at e3
  refine ⟨fD, D0, ?_, f3, ?_, ?_⟩
  · rw [show val (ltD m p) - (1 / 2 + A) = (val (ltD m p) - (1 / 2 + val (ltM m p))) + (val (ltM m p) - A) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num [-one_div] at eD' eM ⊢; linarith only [eD', eM, A1]
  · have := abs_le_of_sub e3
    norm_num at this b3 ⊢; linarith only [this, b3]
  · rw [show val (ltD m p) + val (ltDl m p) - (1 / 2 + A) = (val (ltDl m p) - (val h2 + val (ltMl m p))) +
      (val h2 - -(val (ltD m p) - (1 / 2 + val (ltM m p)))) + (val (ltM m p) + val (ltMl m p) - A) by ring]
    refine (abs_add_three _ _ _).trans ?_
    norm_num [-one_div] at e3 b3 e2 eD' es ⊢; linarith only [e3, b3, e2, eD', es, A1]

/-! ## The quotient -/

/-- The corrected quotient `V = Z/Δ`, for any `w` near `1/Δ`. -/
private theorem quot (m : Mode) {N Nl D dl : Binary64} {Z Δ : ℝ} (fN : Fin64 N) (fNl : Fin64 Nl) (fD : Fin64 D)
    (fd : Fin64 dl) (Z0 : 1 / 2 ^ 59 ≤ Z) (Z1 : Z ≤ 1 / 2) (Δ0 : 1 / 2 ≤ Δ) (Δ1 : Δ ≤ 1)
    (eN : |val N - Z| ≤ e₅₂ * (102 / 100) * Z) (bNl : |val Nl| ≤ e₅₂ * (102 / 100) * Z)
    (sN : |val N + val Nl - Z| ≤ 1 / 2 ^ 58 * Z) (D0 : 1 / 2 ≤ val D) (eD : |val D - Δ| ≤ e₅₂ * (16 / 10))
    (bd : |val dl| ≤ e₅₂ * (17 / 10)) (sD : |val D + val dl - Δ| ≤ 1 / 2 ^ 58) :
    Fin64 (ExecFloat.Binary.div N D m) ∧ |val (ExecFloat.Binary.div N D m) - Z / Δ| ≤ e₅₂ * 7 * (Z / Δ) ∧
      ∀ w : Binary64, Fin64 w → |val w - 1 / Δ| ≤ 1 / 2 ^ 40 →
        Fin64 (ltE m w (ExecFloat.Binary.div N D m) N Nl D dl) ∧
          |val (ltE m w (ExecFloat.Binary.div N D m) N Nl D dl) - Z / Δ| ≤ 4 / 2 ^ 53 * (Z / Δ) := by
  have Zp : 0 < Z := lt_of_lt_of_le (by positivity) Z0
  have Δp : 0 < Δ := lt_of_lt_of_le (by norm_num) Δ0
  have Dp : 0 < val D := lt_of_lt_of_le (by norm_num) D0
  set V := Z / Δ with hV
  have VZ : V * Δ = Z := div_mul_cancel₀ _ Δp.ne'
  have V0 : Z ≤ V := by rw [hV, le_div_iff₀ Δp]; exact mul_le_of_le_one_right Zp.le Δ1
  have V2 : V ≤ 2 * Z := by
    rw [hV, div_le_iff₀ Δp]; have := mul_le_mul_of_nonneg_left Δ0 Zp.le; linarith only [this]
  have Vp : 0 < V := Zp.trans_le V0
  have aV : |V| = V := abs_of_pos Vp
  -- `N/D` and `q`
  have k1 : |val N / val D - V| ≤ e₅₂ * (53 / 10) * V := by
    have e : val N / val D - V = ((val N - Z) - V * (val D - Δ)) / val D := by
      rw [eq_div_iff Dp.ne', sub_mul, div_mul_cancel₀ _ Dp.ne', mul_sub, VZ]; ring
    rw [e, abs_div, abs_of_pos Dp, div_le_iff₀ Dp]
    have a := abs_sub (val N - Z) (V * (val D - Δ))
    have b : |V * (val D - Δ)| ≤ V * (e₅₂ * (16 / 10)) := by
      rw [abs_mul, aV]; exact mul_le_mul_of_nonneg_left eD Vp.le
    have c := mul_le_mul_of_nonneg_left D0 (by positivity : 0 ≤ e₅₂ * (53 / 10) * V)
    norm_num [-abs_mul] at a b c eN ⊢; linarith only [a, b, c, eN, V0, Vp]
  have bND : |val N / val D| ≤ 1001 / 1000 * V := by
    have := abs_le_of_sub k1; rw [aV] at this; norm_num at this ⊢; linarith only [this, Vp]
  obtain ⟨fq, eq⟩ := divM_err m fN fD Dp.ne' (big (bND.trans (by linarith only [V2, Z1])))
  have eq := weakM eq
  set q := ExecFloat.Binary.div N D m
  have eqV : |val q - V| ≤ e₅₂ * 7 * V := by
    rw [show val q - V = (val q - val N / val D) + (val N / val D - V) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num at eq bND k1 Z0 ⊢; linarith only [eq, bND, k1, Z0, V0]
  have bq : |val q| ≤ 1001 / 1000 * V := by
    have := abs_le_of_sub eqV; rw [aV] at this; norm_num at this ⊢; linarith only [this, Vp]
  refine ⟨fq, eqV, fun w fw hw => ?_⟩
  have vn : val (-q) = -val q := val_neg fq
  have D1 : |val D| ≤ 101 / 100 := by
    have := abs_le_of_sub eD; rw [abs_of_pos Δp] at this; norm_num at this ⊢; linarith only [this, Δ1]
  -- the two parts of the remainder
  have b1 : |val (-q) * val D + val N| ≤ e₅₂ * (21 / 10) * V := by
    have e : val (-q) * val D + val N = -((val q - val N / val D) * val D) := by
      rw [vn, sub_mul, div_mul_cancel₀ _ Dp.ne']; ring
    rw [e, abs_neg]
    have h : |val q - val N / val D| ≤ e₅₂ * (1002 / 1000) * V := by
      norm_num at eq bND Z0 ⊢; linarith only [eq, bND, Z0, V0]
    have := pm h D1
    norm_num [-abs_mul] at this ⊢; linarith only [this, Vp]
  have b2 : |val (-q) * val dl + val Nl| ≤ e₅₂ * (28 / 10) * V := by
    refine (abs_add_le _ _).trans ?_
    have := pm (show |val (-q)| ≤ 1001 / 1000 * V by rw [vn, abs_neg]; exact bq) bd
    norm_num [-abs_mul] at this bNl ⊢; linarith only [this, bNl, V0, Vp]
  have V1 : V ≤ 1 := by linarith only [V2, Z1]
  obtain ⟨f1, e1⟩ := rfma m (neg_fin fq) fD fN (b1.trans (by norm_num; linarith only [V1]))
  obtain ⟨f2, e2⟩ := rfma m (neg_fin fq) fd fNl (b2.trans (by norm_num; linarith only [V1]))
  unfold ltE
  set ρ := ExecFloat.Binary.fma (-q) D N m
  set τ := ExecFloat.Binary.fma (-q) dl Nl m
  have b3 : |val ρ + val τ| ≤ e₅₂ * 5 * V := by
    refine (abs_add_le _ _).trans ?_
    have a := abs_le_of_sub e1
    have b := abs_le_of_sub e2
    norm_num [-abs_mul] at a b b1 b2 Z0 ⊢; linarith only [a, b, b1, b2, V0, Z0]
  obtain ⟨f3, e3⟩ := radd m f1 f2 (b3.trans (by norm_num; linarith only [V1]))
  set L := ExecFloat.Binary.add ρ τ m
  -- what it stands for
  have hR : |Z - val q * Δ| ≤ e₅₂ * 7 * V := by
    rw [show Z - val q * Δ = -((val q - V) * Δ) by rw [sub_mul, VZ]; ring, abs_neg, abs_mul, abs_of_pos Δp]
    exact (mul_le_of_le_one_right (abs_nonneg _) Δ1).trans eqV
  have hL : |val L - (Z - val q * Δ)| ≤ 21 / 10 / 2 ^ 58 * V := by
    have e : val L - (Z - val q * Δ) = ((val L - (val ρ + val τ)) + ((val ρ - (val (-q) * val D + val N)) +
        (val τ - (val (-q) * val dl + val Nl)))) + ((val N + val Nl - Z) - val q * (val D + val dl - Δ)) := by
      rw [vn]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a := abs_add_three (val L - (val ρ + val τ)) (val ρ - (val (-q) * val D + val N))
      (val τ - (val (-q) * val dl + val Nl))
    rw [add_assoc] at a
    have b := abs_sub (val N + val Nl - Z) (val q * (val D + val dl - Δ))
    have c := pm bq sD
    norm_num [-abs_mul] at a b c e1 e2 e3 b1 b2 b3 sN Z0 ⊢
    linarith only [a, b, c, e1, e2, e3, b1, b2, b3, sN, V0, Z0]
  have hi : 1 / Δ ≤ 2 := by rw [div_le_iff₀ Δp]; linarith only [Δ0]
  have bw : |val w| ≤ 21 / 10 := by
    have := abs_le_of_sub hw; rw [abs_of_pos (by positivity : 0 < 1 / Δ)] at this
    norm_num at this hi ⊢; linarith only [this, hi]
  have hz : |val w * val L + val q - V| ≤ e₅₂ * (8 / 100) * V := by
    have e : val w * val L + val q - V = val w * (val L - (Z - val q * Δ)) +
        (Z - val q * Δ) * (val w - 1 / Δ) := by
      have : (Z - val q * Δ) * (1 / Δ) = V - val q := by rw [hV]; field_simp
      rw [mul_sub (Z - val q * Δ), this]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a := pm bw hL
    have b := pm hR hw
    norm_num [-abs_mul] at a b ⊢; linarith only [a, b, Vp]
  have bz : |val w * val L + val q| ≤ 1001 / 1000 * V := by
    have := abs_le_of_sub hz; rw [aV] at this; norm_num [-abs_mul] at this ⊢; linarith only [this, Vp]
  obtain ⟨f4, e4⟩ := rfma m fw f3 fq (bz.trans (by linarith only [V1]))
  refine ⟨f4, ?_⟩
  rw [show ∀ r : ℝ, r - V = (r - (val w * val L + val q)) + (val w * val L + val q - V) from fun r => by ring]
  refine (abs_add_le _ _).trans ?_
  norm_num [-abs_mul] at e4 bz hz Z0 ⊢; linarith only [e4, bz, hz, V0, Z0]

/-- The kernel of a sign: `V = A/(1/2 + A)` or `(1/2)/(1/2 + A)`. -/
private theorem ltQT_spec (m : Mode) (s : Bool) {p : Binary64 × Binary64} {A : ℝ} (fp : Fin64 p.1) (fq : Fin64 p.2)
    (p0 : 0 < val p.1) (q1 : |val p.2| ≤ 1357 / 10 ^ 6)
    (hp : |val p.1 * val p.2 + val p.1 - A| ≤ 765 / 100 / 2 ^ 62 * val p.1) (A0 : 1 / 2 ^ 59 ≤ A) (A1 : A ≤ 1 / 2) :
    Fin64 (ltQT m s p) ∧ |val (ltQT m s p) - (if s then A else 1 / 2) / (1 / 2 + A)| ≤
      4 / 2 ^ 53 * ((if s then A else 1 / 2) / (1 / 2 + A)) := by
  obtain ⟨⟨fh, vh⟩, ⟨f2, v2⟩, ⟨fm, vm⟩, f0, v0⟩ := consts
  have Ap : 0 < A := lt_of_lt_of_le (by positivity) A0
  obtain ⟨⟨fM, eM⟩, fl, bl, es⟩ := sumM m fp fq p0 q1 hp A0 A1
  obtain ⟨fD, D0, eD, fd, bd, sD⟩ := sumD m Ap A1 fM eM fl bl es
  have Δp : 0 < 1 / 2 + A := by linarith only [Ap]
  have V1 : ∀ Z : ℝ, 0 < Z → Z ≤ 1 / 2 → 0 < Z / (1 / 2 + A) ∧ Z / (1 / 2 + A) ≤ 1 := fun Z z0 z1 =>
    ⟨div_pos z0 Δp, by rw [div_le_one Δp]; linarith only [z1, Ap]⟩
  unfold ltQT
  cases s
  · simp only [Bool.false_eq_true, ite_false]
    obtain ⟨fQ, eQ, h⟩ := quot m fh f0 fD fd (Z := 1 / 2) (by norm_num) le_rfl (by linarith only [Ap])
      (by linarith only [A1]) (by rw [vh, sub_self, abs_zero]; positivity) (by rw [v0, abs_zero]; positivity)
      (by rw [vh, v0, add_zero, sub_self, abs_zero]; positivity) D0 eD bd sD
    obtain ⟨v0', v1'⟩ := V1 (1 / 2) (by norm_num) le_rfl
    have bQ := abs_le_of_sub eQ
    rw [abs_of_pos v0'] at bQ
    have b : |val (ExecFloat.Binary.div (d64 wLgHalf) (ltD m p) m) + val (ExecFloat.Binary.div (d64 wLgHalf) (ltD m p) m)|
        ≤ 21 / 10 := by
      refine (abs_add_le _ _).trans ?_
      norm_num at bQ v1' ⊢; linarith only [bQ, v1']
    obtain ⟨fw, ew⟩ := radd m fQ fQ (b.trans (by norm_num))
    refine h _ fw ?_
    rw [show 1 / (1 / 2 + A) = 2 * (1 / 2 / (1 / 2 + A)) by field_simp]
    obtain ⟨a1, a2⟩ := abs_le.1 eQ
    obtain ⟨b1, b2⟩ := abs_le.1 ew
    rw [abs_le]
    constructor <;> norm_num at a1 a2 b1 b2 b v1' ⊢ <;> linarith only [a1, a2, b1, b2, b, v1']
  · simp only [ite_true]
    obtain ⟨fQ, eQ, h⟩ := quot m fM fl fD fd A0 A1 (by linarith only [Ap]) (by linarith only [A1]) eM bl es D0 eD bd sD
    obtain ⟨v0', v1'⟩ := V1 A Ap A1
    have bQ := abs_le_of_sub eQ
    rw [abs_of_pos v0'] at bQ
    have b : |val (ExecFloat.Binary.div (ltM m p) (ltD m p) m) * val (d64 wLgMTwo) + val (d64 wLgTwo)| ≤ 41 / 10 := by
      refine (abs_add_le _ _).trans ?_
      rw [vm, v2, abs_mul]; norm_num at bQ v1' ⊢; linarith only [bQ, v1']
    obtain ⟨fw, ew⟩ := rfma m fQ fm f2 (b.trans (by norm_num))
    refine h _ fw ?_
    rw [show 1 / (1 / 2 + A) = 2 - 2 * (A / (1 / 2 + A)) by field_simp; ring]
    obtain ⟨a1, a2⟩ := abs_le.1 eQ
    rw [vm, v2] at ew b
    obtain ⟨b1, b2⟩ := abs_le.1 ew
    rw [abs_le]
    constructor <;> norm_num at a1 a2 b1 b2 b v1' ⊢ <;> linarith only [a1, a2, b1, b2, b, v1']

/-- **`logistic` on the table**, within `4·2^-53` relatively for `|x| < 40`, in every mode. -/
theorem lgTab_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true) (hs : quickShortOK T = true)
    (m : Mode) {x : Binary64} (hx : Fin64 x) (fa : Fin64 (hyAbs x)) (va : val (hyAbs x) = |val x|) (h : |val x| < 40) :
    Fin64 (lgTabF m T x) ∧ |val (lgTabF m T x) - logistic (val x)| ≤ 4 / 2 ^ 53 * |logistic (val x)| := by
  obtain ⟨-, ⟨f1, f2, p0, -, q1, hp⟩, -⟩ := hyK_spec hT hs m fa (by rw [va]; exact abs_nonneg _)
    (by rw [va]; linarith only [h])
  rw [va] at hp
  have ha := abs_nonneg (val x)
  have eA : Real.exp (-|val x| - Real.log 2) = Real.exp (-|val x|) / 2 := by
    rw [Real.exp_sub, Real.exp_log (by norm_num)]
  rw [eA] at hp
  have A0 : 1 / 2 ^ 59 ≤ Real.exp (-|val x|) / 2 := by
    have := two_pow_le_exp (x := -|val x|) 58 (by norm_num; linarith only [h])
    norm_num at this ⊢; linarith only [this]
  have A1 : Real.exp (-|val x|) / 2 ≤ 1 / 2 := by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 ha); linarith only [this]
  obtain ⟨f, e⟩ := ltQT_spec m (decide (x < d64 0)) f1 f2 p0 q1 hp A0 A1
  have ev : (if decide (x < d64 0) = true then Real.exp (-|val x|) / 2 else 1 / 2) /
      (1 / 2 + Real.exp (-|val x|) / 2) = logistic (val x) := by
    obtain ⟨-, -, -, f0, v0⟩ := consts
    have E := Real.exp_pos (-|val x|)
    by_cases hn : x < d64 0
    · have h0 := (lt_iff hx f0).1 hn
      rw [v0] at h0
      rw [ite_eq_left (decide_eq_true hn), logistic_eq]
      rw [abs_of_neg h0, neg_neg] at E ⊢
      field_simp
    · have h0 := mt (lt_iff hx f0).2 hn
      rw [v0, not_lt] at h0
      rw [ite_eq_right (by simpa using hn)]
      rw [abs_of_nonneg h0] at E ⊢
      unfold logistic; field_simp
  rw [ev] at e
  exact ⟨f, by rw [abs_of_pos (logistic_pos _)]; exact e⟩

end Mathri.Special.Logistic
