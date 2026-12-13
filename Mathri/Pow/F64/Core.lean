/-
The core of the binary64 powers keeps `p0`'s promise: `pdMag` on `a = |x|` and `y` (`|y| ≤ 2^64`) is
within one ulp of `a^y = 2^(y·log2 a)`, or `+∞` beyond the largest finite value (`pdMag_spec`).

* `th ≥ 1024 + 2^-41`: `y·log2 a ≥ 1024` (`pd_crude` from `1025` up, `pd_t` below), so `+∞`.
* `th ≤ -1075`: `y·log2 a < -1074` (`pd_crude`), so `+0` is within `2^-1074`.
* otherwise: the kernel is within `55·2^-69` of `2^(th + tl - ie)` (`pdKer_spec`), and `th + tl`
  within `39850·2^-69` of `y·log2 a` (`pd_t`): within `7·2^-57` of `T = 2^(y·log2 a - ie)` together
  (`pd_comp`), less than half an ulp of `T`. Then `Y = RN(th' + fl')` is in `[1/2, 2)` and within
  one ulp of `T`, and `pd_normal`, `pd_top` or `pd_sub` scales it (`pd_main`).
-/
module

public import Mathri.Pow.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Sin Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

variable {nf : Bool}

set_option exponentiation.threshold 2000

/-! ## Words -/

set_option maxRecDepth 100000 in
private theorem w1024p_spec : Fin64 (d64 w1024p) ∧ val (d64 w1024p) = 1024 + 1 / 2 ^ 41 := by
  have := of_decodes (w := w1024p) (q := 1024 + 1 / 2 ^ 41) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 100000 in
theorem wM1075_spec : Fin64 (d64 wM1075) ∧ val (d64 wM1075) = -1075 := by
  have := of_decodes (w := wM1075) (q := -1075) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 100000 in
private theorem wM1020_spec : Fin64 (d64 wM1020) ∧ val (d64 wM1020) = -1020 := by
  have := of_decodes (w := wM1020) (q := -1020) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 100000 in
private theorem w1022_spec : Fin64 (d64 w1022) ∧ val (d64 w1022) = 1022 := by
  have := of_decodes (w := w1022) (q := 1022) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- A comparison with a finite constant, on values. -/
theorem lt_dec {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) :
    decide (a < b) = true ↔ val a < val b := by
  rw [decide_eq_true_iff]; exact lt_iff ha hb

/-! ## Real facts -/

/-- `a^y = 2^(y·log2 a)`. -/
theorem pd_rpow {a y : ℝ} (ha : 0 < a) : a ^ y = (2 : ℝ) ^ (y * Real.logb 2 a) := by
  rw [Real.rpow_def_of_pos ha, Real.rpow_def_of_pos two_pos, Real.logb]
  congr 1
  have : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp

/-- **The two errors together**: the kernel's (`55·2^-69`, relative) and the exponent's. -/
private theorem pd_comp {A S T Xt Xe : ℝ} {ie : ℤ} (hS : S = 2 ^ (Xt - ie)) (hT : T = 2 ^ (Xe - ie))
    (hA : |A - S| ≤ 55 / 2 ^ 69 * S) (hd : |Xt - Xe| ≤ 39850 / 2 ^ 69) :
    |A - T| ≤ 7 / 2 ^ 57 * T := by
  have hT0 : 0 < T := by rw [hT]; exact Mathri.Real.two_rpow_pos _
  set q := (2 : ℝ) ^ (Xt - Xe) with hq
  have hST : S = T * q := by
    rw [hS, hT, hq, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have hL1 : Real.log 2 < 6931472 / 10000000 := by
    have := Real.log_two_lt_d9; linarith only [this]
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdl : |(Xt - Xe) * Real.log 2| ≤ 27622 / 2 ^ 69 - 1 / 2 ^ 100 := by
    rw [abs_mul, abs_of_pos hL0]
    have := mul_le_mul hd hL1.le hL0.le (by norm_num)
    linarith only [this]
  have hq1 : |q - 1| ≤ 27622 / 2 ^ 69 := by
    have h := two_rpow_small (a := Xt - Xe) (hd.trans (by norm_num))
    have hsq : ((Xt - Xe) * Real.log 2) ^ 2 ≤ 1 / 2 ^ 100 := by
      rw [← sq_abs]
      have h1 : |(Xt - Xe) * Real.log 2| ≤ 1 / 2 ^ 50 := hdl.trans (by norm_num)
      have := pow_le_pow_left₀ (abs_nonneg _) h1 2; norm_num at this ⊢; linarith only [this]
    have e : q - 1 = (q - (1 + (Xt - Xe) * Real.log 2)) + (Xt - Xe) * Real.log 2 := by ring
    rw [e]
    have := abs_add_le (q - (1 + (Xt - Xe) * Real.log 2)) ((Xt - Xe) * Real.log 2)
    linarith only [this, h, hsq, hdl]
  have hAT : A - T = (A - S) + T * (q - 1) := by rw [hST]; ring
  rw [hAT]
  have h1 := abs_add_le (A - S) (T * (q - 1))
  have h2 : |T * (q - 1)| ≤ T * (27622 / 2 ^ 69) := by
    rw [abs_mul, abs_of_pos hT0]; exact mul_le_mul_of_nonneg_left hq1 hT0.le
  have h3 : S ≤ T * (1 + 27622 / 2 ^ 69) := by
    rw [hST]; apply mul_le_mul_of_nonneg_left _ hT0.le; have := (abs_le.1 hq1).2; linarith only [this]
  have h4 : 55 / 2 ^ 69 * S ≤ 55 / 2 ^ 69 * (T * (1 + 27622 / 2 ^ 69)) :=
    mul_le_mul_of_nonneg_left h3 (by norm_num)
  linarith only [h1, h2, h4, hA, hT0]

/-- A grid point just below `2`. -/
private theorem onGrid_two_sub : OnGrid ((2 : ℝ) - 1 / 2 ^ 17) := by
  have := onGrid_of_int (2 ^ 18 - 1) (-17) (by norm_num) (by norm_num)
  convert this using 1; norm_num

/-! ## The main path -/

set_option maxRecDepth 100000 in
/-- **The main path**: `Y·2^ie` within one ulp of `2^X`, for `th + tl` within `39850·2^-69` of `X`. -/
theorem pd_main {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {th tl : Binary64}
    (fth : Fin64 th) (ftl : Fin64 tl) (hlo : -1075 < val th) (hhi : val th < 1024 + 1 / 2 ^ 40)
    (htl : |val tl| ≤ 1 / 2 ^ 40) {X : ℝ} (hX : |val th + val tl - X| ≤ 39850 / 2 ^ 69) :
    Close64 (pdScale nf E th tl) ((2 : ℝ) ^ X) 0 := by
  obtain ⟨ie, h1, h2, hsc, fth', ffl', hK, -⟩ := pdKer_spec hE fth hlo (by linarith only [hhi])
    ftl htl
  have hA := pd_comp rfl rfl hK hX
  obtain ⟨hX1, hX2⟩ := abs_le.1 hX
  obtain ⟨ht1, ht2⟩ := abs_le.1 htl
  have hi1 : X - 1 + 1 / 16384 ≤ ie := by linarith only [hX1, ht2, h1]
  have hi2 : ie ≤ X + 1 / 4096 := by linarith only [hX2, ht1, h2]
  obtain ⟨hT1, hT2, hXT⟩ := e64T hi1 hi2
  set T := (2 : ℝ) ^ (X - ie) with hTd
  obtain ⟨fY, vY, hv1, hv2, -, -, hf⟩ := e64Y hT1 hT2 (ε := 7 / 2 ^ 57) (by norm_num) le_rfl fth' ffl' hA
  set A := val (pdEK nf E th).1 + val (pdFl nf E th tl) with hAd
  have hY1 : 1 / 2 ≤ val ((pdEK nf E th).1 + pdFl nf E th tl) := by
    rw [vY]
    have := roundAt_ge_pow' (w := A) (j := -1) (by norm_num) (by
      have : T * (1 - 7 / 2 ^ 57) ≥ 1 / 2 * (1 - 7 / 2 ^ 57) := by
        have := mul_le_mul_of_nonneg_right hT1 (by norm_num : (0 : ℝ) ≤ 1 - 7 / 2 ^ 57); linarith only [this]
      norm_num at this ⊢; linarith only [this, hv1])
    norm_num at this ⊢; exact this
  have hY2 : val ((pdEK nf E th).1 + pdFl nf E th tl) < 2 := by
    rw [vY]
    have hAg : A ≤ 2 - 1 / 2 ^ 17 := by
      have := mul_le_mul_of_nonneg_right hT2 (by norm_num : (0 : ℝ) ≤ 1 + 7 / 2 ^ 57)
      linarith only [this, hv2]
    have := Model.roundAt_mono fmt hAg
    rw [roundAt_of_onGrid onGrid_two_sub] at this
    linarith only [this]
  have hYT1 : 1 ≤ T → 1 ≤ val ((pdEK nf E th).1 + pdFl nf E th tl) := by
    intro hT
    rw [vY]
    have := roundAt_ge_pow' (w := A) (j := 0) (by norm_num) (by
      have : T * (1 - 7 / 2 ^ 57) ≥ 1 * (1 - 7 / 2 ^ 57) := by
        have := mul_le_mul_of_nonneg_right hT (by norm_num : (0 : ℝ) ≤ 1 - 7 / 2 ^ 57); linarith only [this]
      norm_num at this ⊢; linarith only [this, hv1])
    norm_num at this ⊢; exact this
  have hYT : |val ((pdEK nf E th).1 + pdFl nf E th tl) - T| ≤ ulp T := by rw [vY]; exact hf
  rw [hXT]
  obtain ⟨fa, va⟩ := wM1020_spec
  obtain ⟨fb, vb⟩ := w1022_spec
  unfold pdScale pdW pdY
  rw [hsc]
  by_cases c1 : val th < -1020
  · rw [ite_eq_left ((lt_dec fth fa).2 (by rw [va]; exact c1))]
    have hie2 : ie ≤ -1020 := by
      have : (ie : ℝ) < -1019 := by linarith only [h2, c1]
      have : ie < -1019 := by exact_mod_cast this
      omega
    have hie1 : -1075 ≤ ie := by
      have : (-1076 : ℝ) < ie := by linarith only [h1, hlo]
      have : (-1076 : ℤ) < ie := by exact_mod_cast this
      omega
    obtain ⟨f, e⟩ := pd_sub fY hY1 hY2 hT1 (by linarith only [hT2]) hYT hYT1 hie1 hie2
    exact Or.inl ⟨f, by rw [zpow_zero, one_mul]; exact e⟩
  rw [ite_eq_right (fun h => c1 (by have := (lt_dec fth fa).1 h; rwa [va] at this))]
  by_cases c2 : val th < 1022
  · rw [ite_eq_left ((lt_dec fth fb).2 (by rw [vb]; exact c2))]
    have hie1 : -1021 ≤ ie := by
      have : (-1022 : ℝ) < ie := by linarith only [h1, c1]
      have : (-1022 : ℤ) < ie := by exact_mod_cast this
      omega
    have hie2 : ie ≤ 1023 := by
      have : (ie : ℝ) < 1023 := by linarith only [h2, c2]
      have : ie < 1023 := by exact_mod_cast this
      omega
    obtain ⟨f, e⟩ := pd_normal fY hY1 hY2 hT1 hYT hie1 hie2
    exact Or.inl ⟨f, by rw [zpow_zero, one_mul]; exact e⟩
  rw [ite_eq_right (fun h => c2 (by have := (lt_dec fth fb).1 h; rwa [vb] at this))]
  have hie1 : 1022 ≤ ie := by
    have : (1021 : ℝ) < ie := by linarith only [h1, c2]
    have : (1021 : ℤ) < ie := by exact_mod_cast this
    omega
  have hie2 : ie ≤ 1024 := by
    have : (ie : ℝ) < 1025 := by linarith only [h2, hhi]
    have : ie < 1025 := by exact_mod_cast this
    omega
  exact pd_top fY hY1 hY2 hT1 hYT hie1 hie2

set_option maxRecDepth 100000 in
/-- **The core**: within one ulp of `a^y`, or `+∞` beyond the largest finite value. -/
theorem pdMag_spec {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64) :
    Close64 (pdMag nf L E ax y) (val (ofW64 ax) ^ val y) 0 := by
  rw [pd_rpow hpos]
  obtain ⟨fth, hcr⟩ := pd_crude hL hx hpos fy hy
  set X := val y * Real.logb 2 (val (ofW64 ax)) with hXd
  obtain ⟨fc, vc⟩ := w1024p_spec
  obtain ⟨fd, vd⟩ := wM1075_spec
  have hr0 := Mathri.Real.two_rpow_pos X
  unfold pdMag
  by_cases c1 : val (pdTh nf L ax y) < 1024 + 1 / 2 ^ 41
  · rw [ite_eq_left ((lt_dec fth fc).2 (by rw [vc]; exact c1))]
    by_cases c2 : -1075 < val (pdTh nf L ax y)
    · rw [ite_eq_left ((lt_dec fd fth).2 (by rw [vd]; exact c2))]
      obtain ⟨-, ftl, htl, het⟩ := pd_t hL hx hpos fy hy (by rw [abs_le]; constructor <;> linarith only [c1, c2])
      rw [← hXd] at het
      have hXb : |X| ≤ 1077 := by
        have := abs_le_of_sub (show |X - (val (pdTh nf L ax y) + val (pdTl nf L ax y))| ≤
          37 / 2 ^ 69 * |X| + 1 / 2 ^ 90 by rwa [abs_sub_comm])
        have h2 : |val (pdTh nf L ax y) + val (pdTl nf L ax y)| ≤ 1076 := by
          rw [abs_le]; obtain ⟨a, b⟩ := abs_le.1 htl; constructor <;> linarith only [a, b, c1, c2]
        linarith only [this, h2]
      exact pd_main hE fth ftl c2 (by linarith only [c1]) (htl.trans (by norm_num)) (het.trans (by linarith only [hXb]))
    · rw [ite_eq_right (fun h => c2 (by have := (lt_dec fd fth).1 h; rwa [vd] at this))]
      -- `X < -1074`
      have hX : X ≤ -1074 := by
        have h1 : |val (pdTh nf L ax y)| = -val (pdTh nf L ax y) := abs_of_neg (by linarith only [c2])
        rw [h1] at hcr
        have := (abs_le.1 hcr).2
        linarith only [this, c2]
      have h0 : Fin64 (ofW64 0#64) ∧ val (ofW64 0#64) = 0 := zero64_spec
      refine Or.inl ⟨h0.1, ?_⟩
      rw [h0.2, zero_sub, abs_neg, abs_of_pos hr0, zpow_zero, one_mul]
      exact (two_rpow_zpow (k := -1074) (by exact_mod_cast hX)).trans (ulp64_ge_min _)
  · rw [ite_eq_right (fun h => c1 (by have := (lt_dec fth fc).1 h; rwa [vc] at this))]
    push Not at c1
    -- `X ≥ 1024`
    have hX : 1024 ≤ X := by
      by_cases c3 : 1025 ≤ val (pdTh nf L ax y)
      · have h1 : |val (pdTh nf L ax y)| = val (pdTh nf L ax y) := abs_of_pos (by linarith only [c3])
        rw [h1] at hcr
        have := (abs_le.1 hcr).1
        linarith only [this, c3]
      · push Not at c3
        obtain ⟨-, -, htl, het⟩ := pd_t hL hx hpos fy hy (by rw [abs_le]; constructor <;> linarith only [c1, c3])
        rw [← hXd] at het
        have hXb : |X| ≤ 1026 := by
          have := abs_le_of_sub (show |X - (val (pdTh nf L ax y) + val (pdTl nf L ax y))| ≤
            37 / 2 ^ 69 * |X| + 1 / 2 ^ 90 by rwa [abs_sub_comm])
          have h2 : |val (pdTh nf L ax y) + val (pdTl nf L ax y)| ≤ 1025.5 := by
            rw [abs_le]; obtain ⟨a, b⟩ := abs_le.1 htl; constructor <;> linarith only [a, b, c1, c3]
          linarith only [this, h2]
        obtain ⟨a, -⟩ := abs_le.1 htl
        obtain ⟨-, b⟩ := abs_le.1 het
        linarith only [a, b, c1, hXb]
    refine Or.inr ⟨?_, ?_⟩
    · unfold infOf64; rw [ite_eq_right (not_lt.2 hr0.le)]; rfl
    · rw [abs_of_pos hr0, zpow_zero, one_mul, max64_def]
      have := zpow_two_rpow (k := 1024) (by exact_mod_cast hX)
      have hu : 0 ≤ ulp ((2 : ℝ) ^ X) := le_trans (two_zpow_pos _).le (ulp64_ge_min _)
      have h2 : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by norm_cast
      have h3 : (0 : ℝ) < 2 ^ 971 := by positivity
      linarith only [this, hu, h2, h3]

end Mathri.Pow
