/-
The row at zero of the first stage of `erf_cr` with FMA (docs/erf.md): `h0 = h1 = 0` and `q` odd, so that
`Mathri.IR.SL` bounds the rounding errors relative to `|z|` (`ρ = |z|`, `2^-30 ≤ |z| ≤ 1/32`), and an
accepted result is `erf z` rounded (`zeroOK_spec`).
-/
module

public import Mathri.Erf.F64.CR.Row.Cell
public import Mathri.Real.Erf
import Mathri.Erf.F32.CR.Estrin.Row0
import Mathri.Erf.F64.CR.Row.Test
import Mathri.IR.SL.Exact

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 Mathri.IR Mathri.Atan FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics (erf)

set_option exponentiation.threshold 2000

def zeroCfg : SL.Cfg := ⟨2 ^ 251, 30⟩
def zeroZ : SL.AV := ⟨2 ^ 256, 2 ^ 256, 0, 1, 112⟩

/-- The row's polynomial over `z`, in `z²`. -/
def zeroPoly (ws : List ℕ) : List ℚ :=
  [dq (ws.getD 0 0) + dq (ws.getD 1 0), dq (ws.getD 3 0), dq (ws.getD 5 0), dq (ws.getD 7 0),
    dq (ws.getD 9 0)]

/-- The check of the row: `E` and `lo` of `F` are relative to `|z|`, `e₁` bounds the error of the
polynomial (`Mathri.Real.erfSmallErr`). -/
def zeroOK (ws : List ℕ) (wc : ℕ) (F : RowF) (N n m : ℕ) (e₁ : ℚ) : Bool :=
  decide (ws.length = 12) && rowFin ws && isFinW (ws.getD 10 0) && isFinW (ws.getD 11 0) &&
    isFinW wc && decide (0 < m) &&
    ([2, 4, 6, 8, 10, 11].all fun i => decide (dq (ws.getD i 0) = 0)) &&
    rowKerOK zeroCfg zeroZ zeroZ ws 1 F.Er F.Lm &&
    decide (erfSmallErr (zeroPoly ws) (1 / 1024) N n m ≤ e₁) &&
    decide ((F.Er : ℚ) / 2 ^ 256 + e₁ ≤ F.E / 2 ^ 100) &&
    decide ((F.lo : ℚ) / 2 ^ 100 + e₁ + pabs (0 :: (zeroPoly ws).tail) (1 / 1024) ≤
      (zeroPoly ws).headD 0) &&
    decide (2 ^ 100 ≤ F.lo) && decide ((F.Lm : ℚ) / 2 ^ 256 ≤ F.lo / 2 ^ 100 / 8) &&
    decide ((F.E : ℚ) / 2 ^ 100 ≤ F.lo / 2 ^ 100 / 2 ^ 40) && decide (1 ≤ dq wc) &&
    decide (dq wc ≤ 2) &&
    decide (2 ^ 54 * (1001 / 1000 * (F.E / 2 ^ 100)) * dq wc < (dq wc - 1) * (F.lo / 2 ^ 100))

private theorem scale {a b c x : ℝ} (h : a ≤ b) (hx : 0 ≤ x) (e : a * x = c) : c ≤ b * x := by
  rw [← e]; exact mul_le_mul_of_nonneg_right h hx

/-- **The row at zero.** -/
theorem zeroOK_spec {ws : List ℕ} {wc N n m : ℕ} {F : RowF} {e₁ : ℚ}
    (h : zeroOK ws wc F N n m e₁ = true) {z : Binary64} (fz : Fin64 z) (hz0 : 1 / 2 ^ 30 ≤ |val z|)
    (hz : |val z| ≤ 1 / 32) (hg : ∃ k : ℤ, val z * 2 ^ 112 = k)
    (hacc : bits64 (ztT (rowKer ws z z).1 (rowKer ws z z).2 (f64w wc)) =
      bits64 (ztY (rowKer ws z z).1 (rowKer ws z z).2)) :
    Fin64 (ztY (rowKer ws z z).1 (rowKer ws z z).2) ∧
      val (ztY (rowKer ws z z).1 (rowKer ws z z).2) = Model.roundAt fmt (erf (val z)) ∧
      val (ztY (rowKer ws z z).1 (rowKer ws z z).2) ≠ 0 ∧
      |val (ztY (rowKer ws z z).1 (rowKer ws z z).2)| ≤ 8 := by
  simp only [zeroOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl, hfin⟩, f0⟩, f1⟩, fc⟩, hm⟩, hev⟩, hk⟩, he1⟩, hE⟩, hlo⟩, hlo1⟩, hL⟩, hE2⟩,
    hc1⟩, hc2⟩, he⟩ := h
  have x0 : 0 < |val z| := lt_of_lt_of_le (by positivity) hz0
  have hzn : val z ≠ 0 := abs_pos.1 x0
  have hS := SL.S_eq
  have ok : zeroCfg.Ok |val z| := by
    refine ⟨abs_nonneg _, hz.trans (by norm_num), ?_, .inr ?_⟩
    · rw [hS]; unfold zeroCfg; push_cast
      have := mul_le_mul_of_nonneg_right hz (show (0 : ℝ) ≤ 2 ^ 256 by positivity)
      exact this.trans (le_of_eq (by norm_num))
    · unfold zeroCfg
      have := mul_le_mul_of_nonneg_right hz0 (show (0 : ℝ) ≤ 2 ^ 30 by positivity)
      exact (le_of_eq (by norm_num)).trans this
  have hZ : zeroZ.Good |val z| z (val z) := by
    refine ⟨fz, ?_, ?_, by simp [zeroZ], fun _ => hg⟩ <;> rw [hS] <;> unfold zeroZ <;> push_cast <;>
      rw [pow_one, mul_comm] <;> norm_num
  obtain ⟨fs, fl, k1, k2⟩ := ker_close ok hl hk hZ hZ
  rw [pow_one] at k1 k2
  have ev : ∀ i ∈ [2, 4, 6, 8, 10, 11], ((dq (ws.getD i 0) : ℚ) : ℝ) = 0 := fun i hi => by
    have := of_decide_eq_true (List.all_eq_true.1 hev i hi); exact_mod_cast this
  have hP : rowP ws (val z) (val z) = val z * pv (zeroPoly ws) (val z ^ 2) := by
    have h1 := rowP_eq hfin (z := val z) (σ := 1)
    rw [one_mul, one_mul] at h1
    rw [h1]; unfold rowPoly zeroPoly
    simp only [pv_cons, pv_nil]
    rw [ev 2 (by simp), ev 4 (by simp), ev 6 (by simp), ev 8 (by simp)]
    push_cast; ring
  rw [wv_dq f0, wv_dq f1, ev 10 (by simp), ev 11 (by simp), hP, zero_add, zero_add] at k1
  have hW : val z ^ 2 ≤ 1 / 1024 := by
    rw [← sq_abs]
    exact (pow_le_pow_left₀ x0.le hz 2).trans (by norm_num)
  have hq := erf_quot (qs := zeroPoly ws) (W := 1 / 1024) (N := N) (n := n) hm hzn (by push_cast; exact hW)
  have he1' := mul_le_mul_of_nonneg_right ((Rat.cast_le (K := ℝ)).2 he1) x0.le
  obtain ⟨fw, vw⟩ := of_decodes (decodes_dq fc)
  have hE' := (Rat.cast_le (K := ℝ)).2 hE
  have hlo' := (Rat.cast_le (K := ℝ)).2 hlo
  have hL' := (Rat.cast_le (K := ℝ)).2 hL
  have hE2' := (Rat.cast_le (K := ℝ)).2 hE2
  have he' := (Rat.cast_lt (K := ℝ)).2 he
  push_cast at hE' hlo' hL' hE2' he'
  set lo := (F.lo : ℝ) / 2 ^ 100
  have hlo1' : 1 ≤ lo := by
    rw [le_div_iff₀ (by positivity), one_mul]; exact_mod_cast hlo1
  -- `lo·|z| ≤ |erf z|`
  have hPv : lo + e₁ ≤ pv (zeroPoly ws) (val z ^ 2) := by
    have h1 := abs_pv_le (r := 1 / 1024) (s := val z ^ 2)
      (by rw [abs_of_nonneg (sq_nonneg _)]; push_cast; exact hW) (0 :: (zeroPoly ws).tail)
    have h2 : pv (zeroPoly ws) (val z ^ 2) =
        (zeroPoly ws).headD 0 + pv (0 :: (zeroPoly ws).tail) (val z ^ 2) := by
      unfold zeroPoly; simp only [List.tail_cons, List.headD_cons, pv_cons]; push_cast; ring
    rw [h2]
    have := (abs_le.1 h1).1
    linarith only [this, hlo']
  have he0 : (0 : ℝ) ≤ e₁ := by
    by_contra hc
    push Not at hc
    have h1 := mul_neg_of_neg_of_pos hc x0
    linarith only [h1, he1', hq, abs_nonneg (val z * pv (zeroPoly ws) (val z ^ 2) - erf (val z))]
  have hlow : lo * |val z| ≤ |erf (val z)| := by
    have h1 := abs_sub_abs_le_abs_sub (val z * pv (zeroPoly ws) (val z ^ 2)) (erf (val z))
    rw [abs_mul, abs_of_nonneg (show 0 ≤ pv (zeroPoly ws) (val z ^ 2) by
      linarith only [hPv, hlo1', he0])] at h1
    have h2 := mul_le_mul_of_nonneg_left hPv x0.le
    linarith only [h1, h2, hq, he1']
  have hf4 : |erf (val z)| ≤ 4 := by
    have h1 := FloatLib.Numerics.erf_lt_one (val z)
    have h2 := FloatLib.Numerics.erf_lt_one (-val z)
    rw [FloatLib.Numerics.erf_neg] at h2
    rw [abs_le]; constructor <;> linarith only [h1, h2]
  have hlop := mul_pos (lt_of_lt_of_le one_pos hlo1') x0
  have fin : ∀ {y r t : ℝ} {b : Binary64}, 0 < t → Fin64 b ∧ val b = r ∧ t / 2 ≤ |val b| ∧ y ≤ 8 →
      Fin64 b ∧ val b = r ∧ val b ≠ 0 ∧ y ≤ 8 := fun hl h => ⟨h.1, h.2.1, fun e => by
    have := h.2.2.1; rw [e, abs_zero] at this; linarith only [this, hl], h.2.2.2⟩
  refine fin hlop (row_test (E := F.E / 2 ^ 100 * |val z|) (lo := lo * |val z|) fs fl fw
    ?_ ?_ hlow hf4 ?_ ?_ (by rw [vw]; exact_mod_cast hc1) (by rw [vw]; exact_mod_cast hc2) ?_ hacc)
  · have h1 := abs_sub_le (val (rowKer ws z z).1 + val (rowKer ws z z).2)
      (val z * pv (zeroPoly ws) (val z ^ 2)) (erf (val z))
    have h2 := mul_le_mul_of_nonneg_right hE' x0.le
    linarith only [h1, h2, k1, hq, he1']
  · have h1 := mul_le_mul_of_nonneg_right hlo1' x0.le
    have h2 : (1 : ℝ) / 2 ^ 180 ≤ 1 / 2 ^ 30 := by norm_num
    linarith only [h1, h2, hz0]
  · have h1 := mul_le_mul_of_nonneg_right hL' x0.le
    linarith only [h1, k2]
  · have h1 := mul_le_mul_of_nonneg_right hE2' x0.le
    linarith only [h1]
  · rw [vw]
    have h1 := mul_lt_mul_of_pos_right he' x0
    linarith only [h1]

end Mathri.Erf
