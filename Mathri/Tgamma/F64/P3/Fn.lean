/-
The binary64 `tgamma_p3` (docs/tgamma.md), to nearest: on `-1.59 < x < 2.4` away from the poles the
reduction and the table of the quick kernel (`Mathri.Tgamma.F64.Quick`) in plain binary64,

    h = the cell of y at z, from the high parts of its coefficients      Γ(y), y = x, x + 1 or x + 2
    r = h/(d₁·d₂)

within `8·2^-53·|Γ(x)|`, and a slower program elsewhere (`tgP3Fn`, `tgP3_spec`).
-/
module

public import Mathri.Tgamma.F64.QuickIR
public import Mathri.Tgamma.Spec
import Mathri.F64.TwoSum
import Mathri.F64.Word
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 Mathri.Pow Mathri.Lgamma FloatLib.Floats
open Mathri.Erf (dq isFinW decodes_dq)

set_option exponentiation.threshold 2000

/-! ## The model -/

/-- The cell of the row `ws` in plain binary64. -/
def pCell (nf : Bool) (ws : List Nat) (z : Binary64) : Binary64 :=
  pdMA nf z (pdMA nf z (tailD nf z ((ws.drop 4).map fw)) (fw (ws.getD 2 0))) (fw (ws.getD 0 0))

/-- The kernel. -/
def tgP3K (nf : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  pCell nf (row16 T 13 (tgQR x)) (qZ x) / tgQD x

/-- The error of `pCell` against `Γ`. -/
def pErr (ws : List ℕ) (tol : ℚ) : ℚ :=
  let a := qS (1 / 64) (qU ws) / 64 + |dq (ws.getD 2 0)|
  tol + |dq (ws.getD 1 0)| + |dq (ws.getD 3 0)| / 64 +
    (7 * a / 64 + 5 * qW (1 / 64) (qU ws) / 64 / 64 + |dq (ws.getD 0 0)|) / 2 ^ 53 + 1 / 2 ^ 88

/-- A lower bound of `pCell`. -/
def pLo (ws : List ℕ) : ℚ :=
  |dq (ws.getD 0 0)| - (qS (1 / 64) (qU ws) / 64 + |dq (ws.getD 2 0)|) / 60 - 1 / 2 ^ 20

/-- The check of a row. -/
def pRowOK (ws : List ℕ) (tol : ℚ) : Bool :=
  qRowOK ws && decide (qS (1 / 64) (qU ws) ≤ 2 ^ 10) && decide (qW (1 / 64) (qU ws) ≤ 2 ^ 10) &&
    decide (|dq (ws.getD 0 0)| ≤ 2 ^ 4) && decide (|dq (ws.getD 2 0)| ≤ 2 ^ 4) &&
    decide (1 / 4 ≤ pLo ws) && decide (pErr ws tol ≤ 4 / 2 ^ 53 * pLo ws)

/-- The checks of a table. -/
def TgP3OK (T : List (BitVec 64)) : Prop :=
  T.length = 1024 ∧ ∀ i < 64, ∃ (tol : ℚ) (a : CellP),
    qTgOK (row16 T 13 (BitVec.ofNat 32 i)) (qC i) tol a = true ∧
      pRowOK (row16 T 13 (BitVec.ofNat 32 i)) tol = true

/-! ## The cell -/

private theorem big {x : ℝ} (h : x ≤ 2 ^ 60) : x ≤ 2 ^ 900 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem mulz {z y Y : ℝ} (hz : |z| ≤ 1 / 64) (hy : |y| ≤ Y) : |z * y| ≤ Y / 64 := by
  rw [abs_mul, show Y / 64 = 1 / 64 * Y by ring]
  exact mul_le_mul hz hy (abs_nonneg _) (by norm_num)

/-- **The cell**: within `4·2^-53·|h|` of `Γ(c + z)`. -/
theorem pCell_spec (nf : Bool) {ws : List ℕ} {tol : ℚ} (h : pRowOK ws tol = true) {z : Binary64}
    (fz : Fin64 z) (hz : |val z| ≤ 1 / 64) {G : ℝ} (hG : |qPv ws (val z) - G| ≤ tol) :
    Fin64 (pCell nf ws z) ∧ 1 / 4 ≤ |val (pCell nf ws z)| ∧ |val (pCell nf ws z)| ≤ 32 ∧
      |val (pCell nf ws z) - G| ≤ 4 / 2 ^ 53 * |val (pCell nf ws z)| := by
  simp only [pRowOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨hr, bS⟩, bW⟩, b0⟩, b2⟩, blo⟩, berr⟩ := h
  simp only [qRowOK, Bool.and_eq_true, decide_eq_true_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨hfin, hlen⟩, -⟩, -⟩, -⟩, -⟩, bB⟩, -⟩ := hr
  have w0 := val_word_dq hfin 0
  have w1 := val_word_dq hfin 1
  have w2 := val_word_dq hfin 2
  have w3 := val_word_dq hfin 3
  have hd : (ws.drop 4).all isFinW = true :=
    List.all_eq_true.2 fun w hm => List.all_eq_true.1 hfin w (List.mem_of_mem_drop hm)
  have hB : WordsLe (ws.drop 4) ((qU ws).map fun a : ℚ => (a : ℝ)) := words_le _ hd
  have cst : ∀ {p q : ℚ}, p ≤ q → (p : ℝ) ≤ q := fun h => (Rat.cast_le (K := ℝ)).2 h
  have c64 : ((1 / 64 : ℚ) : ℝ) = 1 / 64 := by push_cast; ring
  have eS := cast_qS (1 / 64) (qU ws)
  have eW := cast_qW (1 / 64) (qU ws)
  rw [c64] at eS eW
  obtain ⟨fq, eq⟩ := tailD_spec nf fz hz (by norm_num) hB (by
    have := cst bB
    rw [Rat.cast_list_sum] at this; push_cast at this
    exact this.trans (by norm_num)) (by rw [List.length_drop]; omega)
  have hQ := rv_le hz hB
  rw [eW] at eq
  rw [eS] at hQ
  have bS' := cst bS
  have bW' := cst bW
  have b0' := cst b0
  have b2' := cst b2
  have blo' := cst blo
  have berr' := cst berr
  unfold pLo at blo' berr'
  unfold pErr at berr'
  push_cast at bS' bW' b0' b2' blo' berr'
  unfold qPv at hG
  rw [w0.2, w1.2, w2.2, w3.2] at hG
  set S : ℝ := ((qS (1 / 64) (qU ws) : ℚ) : ℝ)
  set W : ℝ := ((qW (1 / 64) (qU ws) : ℚ) : ℝ)
  set Q := rv (val z) ((ws.drop 4).map fun w => val (fw w))
  set q := tailD nf z ((ws.drop 4).map fw)
  have f0 := w0.1
  have f2 := w2.1
  have v0 := w0.2
  have v2 := w2.2
  set c0 : ℝ := (dq (ws.getD 0 0) : ℝ)
  set c1 : ℝ := (dq (ws.getD 1 0) : ℝ)
  set c2 : ℝ := (dq (ws.getD 2 0) : ℝ)
  set c3 : ℝ := (dq (ws.getD 3 0) : ℝ)
  have S0 : 0 ≤ S := (abs_nonneg _).trans hQ
  have W0 : 0 ≤ W := by
    have h1 : (0 : ℝ) ≤ 1 / 2 ^ 51 * W + 1 / 2 ^ 800 := (abs_nonneg _).trans eq
    by_contra hc
    have hc' := not_le.1 hc
    have e : W = hornW (1 / 64) ((qU ws).map fun a : ℚ => (a : ℝ)) := eW.symm
    have := (hornW_bounds (Z := 1 / 64) (by norm_num) (by norm_num) (words_nonneg hB)).1
    have s0 := hornSum_nonneg (Z := 1 / 64) (by norm_num) (words_nonneg hB)
    rw [← e] at this
    linarith only [this, s0, hc']
  have tiny : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 400 := by norm_num
  have tiny' : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 400 := by norm_num
  -- `q`
  have hq : |val q| ≤ S + 1 / 2 ^ 40 := by
    have := abs_le_of_sub eq
    have n : (1 : ℝ) / 2 ^ 51 * 2 ^ 10 + 1 / 2 ^ 400 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [this, hQ, bW', tiny, n]
  have zq := mulz hz hq
  -- `a`
  obtain ⟨fa, ea⟩ := op_ma nf fz fq f2 (big (by
    have n : ((2 : ℝ) ^ 10 + 1 / 2 ^ 40) / 64 ≤ 2 ^ 60 := by norm_num
    linarith only [zq, bS', n])) (by
      rw [v2]; exact big (b2'.trans (by norm_num)))
  rw [v2] at ea
  set a := pdMA nf z q (fw (ws.getD 2 0))
  have c20 := abs_nonneg c2
  have ea' : |val a - (val z * val q + c2)| ≤ 3 / 2 ^ 53 * (S / 64 + |c2|) + 1 / 2 ^ 90 := by
    have n : (3 : ℝ) / 2 ^ 53 * (1 / 2 ^ 40 / 64) + 1 / 2 ^ 400 ≤ 1 / 2 ^ 90 := by norm_num
    have := mul_le_mul_of_nonneg_left zq (show (0 : ℝ) ≤ 3 / 2 ^ 53 by positivity)
    linarith only [ea, this, tiny', n]
  have ha : |val a| ≤ S / 64 + |c2| + 1 / 2 ^ 40 := by
    have h1 := abs_le_of_sub ea'
    have h2 := abs_add_le (val z * val q) c2
    have n : (3 : ℝ) / 2 ^ 53 * (2 ^ 10 / 64 + 2 ^ 4) + 1 / 2 ^ 90 + 1 / 2 ^ 40 / 64 ≤ 1 / 2 ^ 40 := by
      norm_num
    linarith only [h1, h2, zq, n, bS', b2']
  have za := mulz hz ha
  -- `h`
  obtain ⟨fh, eh⟩ := op_ma' nf fz fa f0 (big (by
    have n : ((2 : ℝ) ^ 10 / 64 + 2 ^ 4 + 1 / 2 ^ 40) / 64 ≤ 2 ^ 60 := by norm_num
    linarith only [za, bS', b2', n])) (by
      rw [v0]; exact big (b0'.trans (by norm_num)))
  rw [v0] at eh
  change Fin64 (pCell nf ws z) at fh
  change |val (pCell nf ws z) - _| ≤ _ at eh
  set H := pCell nf ws z
  have c00 := abs_nonneg c0
  have A0 : 0 ≤ S / 64 + |c2| := by positivity
  have eh' : |val H - (val z * val a + c0)| ≤
      1 / 2 ^ 53 * (|c0| + (S / 64 + |c2|) / 64 * (201 / 100)) + 1 / 2 ^ 90 := by
    have h1 := abs_add_le (val z * val a) c0
    have m1 := mul_le_mul_of_nonneg_left (h1.trans (add_le_add za le_rfl))
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have m2 := mul_le_mul_of_nonneg_left za
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) by positivity)
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 40 / 64) + 1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) * (1 / 2 ^ 40 / 64) +
        1 / 2 ^ 400 ≤ 1 / 2 ^ 90 := by norm_num
    have n2 := mul_nonneg A0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 * (1 / 64) * (1 / 100 - 1 / 2 ^ 50) by
      norm_num)
    linarith only [eh, m1, m2, n, n2, tiny']
  have hlo : |c0| - (S / 64 + |c2|) / 60 - 1 / 2 ^ 20 ≤ |val H| := by
    have h1 := abs_sub_abs_le_abs_sub c0 (val H)
    have h2 := abs_sub_le (val H) (val z * val a + c0) c0
    rw [show val z * val a + c0 - c0 = val z * val a by ring] at h2
    rw [abs_sub_comm] at h1
    have n : (1 : ℝ) / 2 ^ 53 * (2 ^ 4 + (2 ^ 10 / 64 + 2 ^ 4) / 64 * (201 / 100)) + 1 / 2 ^ 90 +
        1 / 2 ^ 40 / 64 ≤ 1 / 2 ^ 20 := by norm_num
    linarith only [h1, h2, eh', za, n, A0, bS', b2', b0']
  have hhi : |val H| ≤ 32 := by
    have h1 := abs_le_of_sub eh'
    have h2 := abs_add_le (val z * val a) c0
    have n : (1 : ℝ) / 2 ^ 53 * (2 ^ 4 + (2 ^ 10 / 64 + 2 ^ 4) / 64 * (201 / 100)) + 1 / 2 ^ 90 +
        ((2 ^ 10 / 64 + 2 ^ 4 + 1 / 2 ^ 40) / 64 + 2 ^ 4) ≤ 32 := by norm_num
    linarith only [h1, h2, za, n, bS', b2', b0']
  refine ⟨fh, blo'.trans hlo, hhi, ?_⟩
  -- the error
  have e : val H - G = (val H - (val z * val a + c0)) + val z * (val a - (val z * val q + c2)) +
      val z * (val z * (val q - Q)) - c1 - val z * c3 +
      (c0 + c1 + val z * (c2 + c3 + val z * Q) - G) := by ring
  have t1 := mulz hz ea'
  have t2 := mulz hz (mulz hz eq)
  have t3 := mulz hz (le_refl |c3|)
  refine le_trans ?_ (berr'.trans (mul_le_mul_of_nonneg_left hlo (by positivity)))
  rw [e]
  have s1 := abs_add_le ((val H - (val z * val a + c0)) + val z * (val a - (val z * val q + c2)) +
      val z * (val z * (val q - Q)) - c1 - val z * c3)
      (c0 + c1 + val z * (c2 + c3 + val z * Q) - G)
  have s2 := abs_sub ((val H - (val z * val a + c0)) + val z * (val a - (val z * val q + c2)) +
      val z * (val z * (val q - Q)) - c1) (val z * c3)
  have s3 := abs_sub ((val H - (val z * val a + c0)) + val z * (val a - (val z * val q + c2)) +
      val z * (val z * (val q - Q))) c1
  have s4 := abs_add_le ((val H - (val z * val a + c0)) + val z * (val a - (val z * val q + c2)))
      (val z * (val z * (val q - Q)))
  have s5 := abs_add_le (val H - (val z * val a + c0)) (val z * (val a - (val z * val q + c2)))
  have n : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 90 / 64 + 1 / 2 ^ 400 / 64 / 64 ≤ 1 / 2 ^ 88 := by norm_num
  linarith only [s1, s2, s3, s4, s5, t1, t2, t3, eh', hG, n, tiny, W0, A0]

/-! ## The kernel -/

private theorem row16_mod' {T : List (BitVec 64)} (hT : T.length = 1024) (x : Binary64) :
    row16 T 13 (tgQR x) = row16 T 13 (BitVec.ofNat 32 (qIx (qJ x))) := row16_mod hT 13 x

/-- **The kernel**: within `8·2^-53·|Γ(x)|`. -/
theorem tgP3K_spec (nf : Bool) {T : List (BitVec 64)} (hT : TgP3OK T) {x : Binary64}
    (h : tgQDom x) :
    Fin64 x ∧ (∀ n : ℕ, val x ≠ -(n : ℝ)) ∧ Fin64 (tgP3K nf T x) ∧
      |val (tgP3K nf T x) - Real.Gamma (val x)| ≤ 8 / 2 ^ 53 * |Real.Gamma (val x)| := by
  obtain ⟨fx, hreg, fz, hz, fD, fDl, hD0, hDu, hDl, p12, hDp, hΓ⟩ := tgQ_red nf h
  have hi : qIx (qJ x) < 64 := Nat.mod_lt _ (by norm_num)
  obtain ⟨tol, a, hfit, hrow⟩ := hT.2 _ hi
  have hfin : (row16 T 13 (BitVec.ofNat 32 (qIx (qJ x)))).all isFinW = true := by
    simp only [pRowOK, qRowOK, Bool.and_eq_true] at hrow
    exact hrow.1.1.1.1.1.1.1.1.1.1.1.1.1
  have hf := qTgOK_spec (qC_gt _) hfit hfin hz
  have hcc : ((qC (qIx (qJ x)) : ℚ) : ℝ) = ((qIx (qJ x) : ℝ) + 13) / 32 := by
    unfold qC; push_cast; ring
  rw [hcc, hΓ] at hf
  obtain ⟨fh, h1, h2, h3⟩ := pCell_spec nf hrow fz hz hf
  have eK : tgP3K nf T x =
      pCell nf (row16 T 13 (BitVec.ofNat 32 (qIx (qJ x)))) (qZ x) / tgQD x := by
    unfold tgP3K; rw [row16_mod' hT.1]
  rw [eK]
  set H := pCell nf (row16 T 13 (BitVec.ofNat 32 (qIx (qJ x)))) (qZ x)
  set D := tgQD x
  set l := val (pdTP nf (qD1 (qJ x) x) (qD2 (qJ x) x) D)
  set G := Real.Gamma (val x)
  have Dp : 0 < |val D| := lt_trans (by positivity) hD0
  have D0 : val D ≠ 0 := abs_pos.1 Dp
  have Tp : 0 < |val D + l| := abs_pos.2 p12
  set U := |val H / val D| with hU
  have U0 : 0 ≤ U := abs_nonneg _
  have eU : U = |val H| / |val D| := abs_div _ _
  have Ul : 1 / 16 ≤ U := by
    rw [eU, le_div_iff₀ Dp]; linarith only [h1, hDu]
  have Uu : U ≤ 2 ^ 65 := by
    rw [eU, div_le_iff₀ Dp]
    have := mul_le_mul_of_nonneg_left hD0.le (show (0 : ℝ) ≤ 2 ^ 65 by positivity)
    norm_num at this ⊢
    linarith only [this, h2]
  have fr : Fin64 (H / D) := div_fin fh fD D0 (by
    rw [← hU]
    refine Uu.trans ?_
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have er := rerr (val H / val D)
  rw [← div_val fD fr, ← hU] at er
  refine ⟨fx, hreg, fr, ?_⟩
  -- `h/D` against `Γ(x)`
  have k1 : |val D| / |val D + l| ≤ 1 + 1 / 2 ^ 40 := by rw [div_le_iff₀ Tp]; exact hDp
  have k0 : 0 ≤ |val D| / |val D + l| := by positivity
  have eG : val H / val D - G =
      (val H - G * (val D + l)) / (val D + l) + val H / val D * (l / (val D + l)) := by
    field_simp; ring
  have m1 : |(val H - G * (val D + l)) / (val D + l)| ≤ 4 / 2 ^ 53 * (U * (1 + 1 / 2 ^ 40)) := by
    rw [abs_div, div_le_iff₀ Tp]
    refine h3.trans ?_
    have e : |val H| = U * |val D| := by rw [eU, div_mul_cancel₀ _ Dp.ne']
    rw [e]
    have := mul_le_mul_of_nonneg_left hDp (show (0 : ℝ) ≤ 4 / 2 ^ 53 * U by positivity)
    linarith only [this]
  have m2 : |val H / val D * (l / (val D + l))| ≤ U * ((1 + 1 / 2 ^ 40) / 2 ^ 52) := by
    rw [abs_mul, ← hU, abs_div]
    refine mul_le_mul_of_nonneg_left ?_ U0
    rw [div_le_iff₀ Tp]
    refine hDl.trans ?_
    have := div_le_div_of_nonneg_right hDp (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
    linarith only [this]
  have m3 : |val H / val D - G| ≤ U * (601 / 100 / 2 ^ 53) := by
    rw [eG]
    refine (abs_add_le _ _).trans ((add_le_add m1 m2).trans ?_)
    have := mul_le_mul_of_nonneg_left (show (4 : ℝ) / 2 ^ 53 * (1 + 1 / 2 ^ 40) +
      (1 + 1 / 2 ^ 40) / 2 ^ 52 ≤ 601 / 100 / 2 ^ 53 by norm_num) U0
    linarith only [this]
  have hr : |val (H / D) - G| ≤ U * (702 / 100 / 2 ^ 53) := by
    have a1 := abs_sub_le (val (H / D)) (val H / val D) G
    have t0 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 16 * (1 / 100 / 2 ^ 53) := by norm_num
    have := mul_le_mul_of_nonneg_right Ul (show (0 : ℝ) ≤ 1 / 100 / 2 ^ 53 by positivity)
    linarith only [a1, er, m3, t0, this]
  have UG : U ≤ |G| * (1 + 1 / 2 ^ 40) := by
    have a1 := abs_sub_abs_le_abs_sub (val H / val D) G
    rw [← hU] at a1
    have a2 : (1 - 601 / 100 / 2 ^ 53) * U ≤ |G| := by linarith only [a1, m3]
    have a3 := mul_le_mul_of_nonneg_right a2 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 40 by positivity)
    have a4 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) ≤ (1 - 601 / 100 / 2 ^ 53) * (1 + 1 / 2 ^ 40) by norm_num) U0
    linarith only [a3, a4]
  refine hr.trans ?_
  have a1 := mul_le_mul_of_nonneg_right UG (show (0 : ℝ) ≤ 702 / 100 / 2 ^ 53 by positivity)
  have a2 := mul_le_mul_of_nonneg_left (show (1 + 1 / 2 ^ 40 : ℝ) * (702 / 100 / 2 ^ 53) ≤
    8 / 2 ^ 53 by norm_num) (abs_nonneg G)
  linarith only [a1, a2]

/-! ## The program -/

/-- `pCell`, on `[r, z]`, `r` the start of the row. -/
def pCellB (nf : Bool) (T : List (BitVec 64)) : Exp [.u32, .f64] .f64 :=
  .note (.rem "The cell of Gamma at z, a polynomial of degree 10 in plain binary64; its row starts at r.") <|
  .let_ "z2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "z4" (.mul64 (v# 0) (v# 0)) <|
  -- [z4, z2, r, z]
  pdMAIR nf (v# 3) (pdMAIR nf (v# 3) (pdMAIR nf
      (pdMAIR nf (rowIR T (v# 2) 12) (v# 0) (pdMAIR nf
        (pdMAIR nf (rowIR T (v# 2) 11) (v# 3) (rowIR T (v# 2) 10)) (v# 1)
        (pdMAIR nf (rowIR T (v# 2) 9) (v# 3) (rowIR T (v# 2) 8)))) (v# 0)
      (pdMAIR nf (pdMAIR nf (rowIR T (v# 2) 7) (v# 3) (rowIR T (v# 2) 6)) (v# 1)
        (pdMAIR nf (rowIR T (v# 2) 5) (v# 3) (rowIR T (v# 2) 4))))
    (rowIR T (v# 2) 2)) (rowIR T (v# 2) 0)

/-- The end of the program, after the reduction `[r, z, D, d₂, x₁, d₁, …]`. -/
def tgP3End (nf : Bool) (T : List (BitVec 64)) : Exp TgDCtx .f64 :=
  .note (.rem "Gamma(x) = cell / D.") <|
  .div64 (.call (ps := [.f64, .u32]) (params := ["z", "r"]) (nm nf "gam64_tg_pcell") .hot (pCellB nf T)
    (.tcons (v# 1) (.tcons (v# 0) .tnil))) (v# 2)

/-- The program in front of `g`, the function `wide`. -/
def tgP3Fn (nf : Bool) (T : List (BitVec 64)) (g : Fn1D) (wide name : String) : Fn1D :=
  ⟨name, qDomIR (tgP3End nf T) fun _ y => wideIR g wide y⟩

theorem tgP3_run (nf : Bool) (T : List (BitVec 64)) (g : Fn1D) (cold name : String)
    (x : Binary64) : (tgP3Fn nf T g cold name).run x =
      if tgQDom x then tgP3K nf T x else g.run x := by
  refine qDomIR_eval (tgP3End nf T) (fun _ y => wideIR g cold y)
    (fun w => ExecFloat.Binary.ofNatBits w) x (tgP3K nf T x) (g.run x)
    (fun Γ y ρ hy => by rw [wideIR_eval, hy]) fun ρ h0 h5 h1 _ _ _ => ?_
  unfold tgP3End
  rw [ev_note, ev_div, ev_var, h1, ev_callC, ev_var, ev_var, h0, h5]
  unfold tgP3K
  congr 1
  generalize qZ x = vz
  generalize tgQR x = i
  have r := fun (k : ℕ) (hk : k < 13) => row16_getD (L := 13) T i hk
  have hd : ((row16 T 13 i).drop 4).map fw = [fw ((row16 T 13 i).getD 4 0),
      fw ((row16 T 13 i).getD 5 0), fw ((row16 T 13 i).getD 6 0), fw ((row16 T 13 i).getD 7 0),
      fw ((row16 T 13 i).getD 8 0), fw ((row16 T 13 i).getD 9 0), fw ((row16 T 13 i).getD 10 0),
      fw ((row16 T 13 i).getD 11 0), fw ((row16 T 13 i).getD 12 0)] := rfl
  unfold pCellB pCell
  rw [hd]
  simp only [rowIR, ev_note, ev_let, ev_mul, ev_var, get0, getS, ev_ofBits, ev_table, ev_iadd, ev_word,
    pdMAIR_eval, tailD, r 0 (by norm_num), r 2 (by norm_num), r 4 (by norm_num),
    r 5 (by norm_num), r 6 (by norm_num), r 7 (by norm_num), r 8 (by norm_num), r 9 (by norm_num),
    r 10 (by norm_num), r 11 (by norm_num), r 12 (by norm_num)]

/-- **`tgamma_p3`**: within `8` ulp of `Γ(x)`, for a `g` that is. -/
theorem tgP3_spec (nf : Bool) {T : List (BitVec 64)} (hT : TgP3OK T) {g : Fn1D}
    (hg : TgammaSpec64 g.run 3) (cold name : String) :
    TgammaSpec64 (tgP3Fn nf T g cold name).run 3 := by
  refine ⟨fun x fx reg => ?_, tg_ends_of hg.2 fun x hx => ?_⟩
  · rw [tgP3_run]
    split_ifs with hd
    swap
    · exact hg.1 x fx reg
    obtain ⟨-, -, fr, hr⟩ := tgP3K_spec nf hT hd
    refine Or.inl ⟨fr, hr.trans ?_⟩
    have h1 := ulp_ge (Real.Gamma (val x))
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at h1
    rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
    linarith only [h1]
  · rw [tgP3_run, ite_eq_right]
    exact fun c => hx ⟨(tgP3K_spec nf hT c).1, (tgP3K_spec nf hT c).2.1⟩

end Mathri.Tgamma
