/-
`|log |Γ(x)|| ≥ 1/64` outside the zero cells of the binary64 `lgamma` (`Mathri.Lgamma.F64.Data.zc`),
on `(-16, ∞)` and, on the grid of `2^-48`, on `(-17.5, -16)`:

* around two zeros of a convex piece (`(0, ∞)`, `(-n-1, -n)`), from the values at the ends
  `ch ± ρ` of their cells (`pairOk`, FloatLib's enclosures; `pair_spec`);
* on `(-1, 0)` and `(-2, -1)` by hand: `|Γ(x)| ≥ 2` and `≥ 1.28`;
* on `(-17, -16)` and `(-17.5, -17)` (no cells: the zeros there are within an ulp of the poles) from
  three and two grid points.
-/
module

public import Mathri.Lgamma.F64.Convex
public import Mathri.Lgamma.F64.ZCert
import Mathri.Real.GammaShift
import Mathri.Real.GammaBounds

@[expose] public section

namespace Mathri.Lgamma

open Set Finset FloatLib.Numerics
open Mathri.Erf (dq)

/-- The threshold. -/
def zT : ℚ := 1 / 64

/-- The enclosure of `log |Γ(p)|` the checks use. -/
def eL (p : ℚ) : RationalInterval := Enclosure.lgamma p 64

/-- `log |Γ(p)| ≥ T`, `≤ -T`. -/
def geT (p : ℚ) : Bool := decide (zT ≤ (eL p).lo)
def leT (p : ℚ) : Bool := decide ((eL p).hi ≤ -zT)

/-- Two zero cells `a < b` of a convex piece `(lo, hi)`: the ends of their cells inside it, in order,
with `log |Γ|` at least `T` on the outer ends and at most `-T` on the inner ones. -/
def pairOk (a b : ZCert) (lo hi : ℚ) : Bool :=
  decide (lo < dq a.ch - dq a.rw) && decide (dq a.ch - dq a.rw < dq a.ch + dq a.rw) &&
    decide (dq a.ch + dq a.rw ≤ dq b.ch - dq b.rw) &&
    decide (dq b.ch - dq b.rw < dq b.ch + dq b.rw) && decide (dq b.ch + dq b.rw < hi) &&
    geT (dq a.ch - dq a.rw) && leT (dq a.ch + dq a.rw) && leT (dq b.ch - dq b.rw) &&
    geT (dq b.ch + dq b.rw)

private theorem eL_spec {p : ℚ} (hp : ∀ m : ℕ, p ≠ -(m : ℚ)) :
    ((eL p).lo : ℝ) ≤ lgam p ∧ lgam p ≤ (eL p).hi := by
  obtain ⟨h1, h2⟩ := (Enclosure.lgamma_spec hp 64).1
  rw [lgamma_eq_log_abs] at h1 h2
  exact ⟨h1, h2⟩

private theorem geT_spec {p : ℚ} (hp : ∀ m : ℕ, p ≠ -(m : ℚ)) (h : geT p = true) :
    (zT : ℝ) ≤ lgam p := by
  have := (eL_spec hp).1
  have h' : (zT : ℝ) ≤ (eL p).lo := by exact_mod_cast of_decide_eq_true h
  linarith only [this, h']

private theorem leT_spec {p : ℚ} (hp : ∀ m : ℕ, p ≠ -(m : ℚ)) (h : leT p = true) :
    lgam p ≤ -(zT : ℝ) := by
  have := (eL_spec hp).2
  have h' : ((eL p).hi : ℝ) ≤ ((-zT : ℚ) : ℝ) := by exact_mod_cast of_decide_eq_true h
  push_cast at h'
  linarith only [this, h']

/-- **Two zero cells of a convex piece.** -/
theorem pair_spec {a b : ZCert} {lo hi : ℚ} (hok : pairOk a b lo hi = true)
    (hcv : ConvexOn ℝ (Ioo (lo : ℝ) hi) lgam)
    (hpole : ∀ p : ℚ, lo < p → p < hi → ∀ m : ℕ, p ≠ -(m : ℚ)) {x : ℝ} (hx1 : (lo : ℝ) < x)
    (hx2 : x < hi) (ha : (dq a.rw : ℝ) < |x - dq a.ch|) (hb : (dq b.rw : ℝ) < |x - dq b.ch|) :
    (zT : ℝ) ≤ |lgam x| := by
  simp only [pairOk, Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, g1⟩, g2⟩, g3⟩, g4⟩ := hok
  set p1 := dq a.ch - dq a.rw
  set p2 := dq a.ch + dq a.rw
  set p3 := dq b.ch - dq b.rw
  set p4 := dq b.ch + dq b.rw
  have q1 : (lo : ℝ) < p1 := by exact_mod_cast h1
  have q2 : (p1 : ℝ) < p2 := by exact_mod_cast h2
  have q3 : (p2 : ℝ) ≤ p3 := by exact_mod_cast h3
  have q4 : (p3 : ℝ) < p4 := by exact_mod_cast h4
  have q5 : (p4 : ℝ) < hi := by exact_mod_cast h5
  have v1 := geT_spec (hpole p1 h1 (by linarith only [h2, h3, h4, h5])) g1
  have v2 := leT_spec (hpole p2 (by linarith only [h1, h2]) (by linarith only [h3, h4, h5])) g2
  have v3 := leT_spec (hpole p3 (by linarith only [h1, h2, h3]) (by linarith only [h4, h5])) g3
  have v4 := geT_spec (hpole p4 (by linarith only [h1, h2, h3, h4]) h5) g4
  have hT : (0 : ℝ) < zT := by unfold zT; norm_num
  have m1 : (p1 : ℝ) ∈ Ioo (lo : ℝ) hi := ⟨q1, by linarith only [q2, q3, q4, q5]⟩
  have m2 : (p2 : ℝ) ∈ Ioo (lo : ℝ) hi := ⟨by linarith only [q1, q2], by linarith only [q3, q4, q5]⟩
  have m3 : (p3 : ℝ) ∈ Ioo (lo : ℝ) hi := ⟨by linarith only [q1, q2, q3], by linarith only [q4, q5]⟩
  have m4 : (p4 : ℝ) ∈ Ioo (lo : ℝ) hi := ⟨by linarith only [q1, q2, q3, q4], q5⟩
  have mx : x ∈ Ioo (lo : ℝ) hi := ⟨hx1, hx2⟩
  have ea : (p1 : ℝ) = dq a.ch - dq a.rw := by simp [p1]
  have eb : (p2 : ℝ) = dq a.ch + dq a.rw := by simp [p2]
  have ec : (p3 : ℝ) = dq b.ch - dq b.rw := by simp [p3]
  have ed : (p4 : ℝ) = dq b.ch + dq b.rw := by simp [p4]
  rcases lt_or_gt_of_ne (show x - dq a.ch ≠ 0 from fun h => by
      rw [h, abs_zero] at ha; linarith only [ha, q2, ea, eb]) with xa | xa
  · -- left of the first cell
    rw [abs_of_neg xa] at ha
    have := lgam_ge_left hcv mx m2 (by linarith only [ha, ea]) q2 (by linarith only [v1, v2, hT])
    rw [abs_of_nonneg (by linarith only [this, v1, hT])]; linarith only [this, v1]
  · rw [abs_of_pos xa] at ha
    rcases lt_or_gt_of_ne (show x - dq b.ch ≠ 0 from fun h => by
        rw [h, abs_zero] at hb; linarith only [hb, q4, ec, ed]) with xb | xb
    · -- between the cells
      rw [abs_of_neg xb] at hb
      have := lgam_le_seg hcv m2 m3 (show (p2 : ℝ) ≤ x by linarith only [ha, eb])
        (show x ≤ (p3 : ℝ) by linarith only [hb, ec])
      have hm : max (lgam p2) (lgam p3) ≤ -(zT : ℝ) := max_le v2 v3
      rw [abs_of_neg (by linarith only [this, hm, hT] : lgam x < 0)]
      linarith only [this, hm]
    · -- right of the second cell
      rw [abs_of_pos xb] at hb
      have := lgam_ge_right hcv m3 mx q4 (by linarith only [hb, ed]) (by linarith only [v3, v4, hT])
      rw [abs_of_nonneg (by linarith only [this, v4, hT])]; linarith only [this, v4]

/-- `log |Γ(x)| ≥ 1 - P/Γ(x + m)`, `P = ∏ |x + j|`. -/
private theorem lgam_ge_ratio {x : ℝ} {m : ℕ} (hm : 0 < x + m) (hx : ∀ j < m, x + j ≠ 0) :
    1 - (∏ j ∈ range m, |x + j|) / Real.Gamma (x + m) ≤ lgam x := by
  have hG : 0 < Real.Gamma (x + m) := Real.Gamma_pos_of_pos hm
  have hP : 0 < ∏ j ∈ range m, |x + j| :=
    prod_pos fun j hj => abs_pos.2 (hx j (mem_range.1 hj))
  have e : lgam x = -Real.log ((∏ j ∈ range m, |x + j|) / Real.Gamma (x + m)) := by
    unfold lgam
    rw [Mathri.Real.lgam_shift hm hx, Real.log_div hP.ne' hG.ne', Real.log_prod]
    · ring
    · intro j hj; exact (abs_pos.2 (hx j (mem_range.1 hj))).ne'
  rw [e]
  have := Real.log_le_sub_one_of_pos (div_pos hP hG)
  linarith only [this]

/-- **`(-1, 0)`**: `|Γ(x)| ≥ 2`. -/
theorem lgam_neg1 {x : ℝ} (h1 : -1 < x) (h2 : x < 0) : (zT : ℝ) ≤ |lgam x| := by
  have hx : ∀ j : ℕ, j < 2 → x + j ≠ 0 := by
    intro j hj; interval_cases j <;> push_cast <;> intro h <;> linarith only [h, h1, h2]
  have := lgam_ge_ratio (m := 2) (by push_cast; linarith only [h1]) hx
  have hG := Mathri.Real.gamma_ge_half (y := x + 2) (by linarith only [h1])
  simp only [prod_range_succ, prod_range_zero, one_mul, Nat.cast_zero, Nat.cast_one,
    add_zero, Nat.cast_ofNat] at this
  rw [abs_of_neg h2, abs_of_pos (by linarith only [h1])] at this
  have hq : -x * (x + 1) ≤ 1 / 4 := by nlinarith only [sq_nonneg (x + 1 / 2)]
  have hG0 : 0 < Real.Gamma (x + 2) := by linarith only [hG]
  have hr : -x * (x + 1) / Real.Gamma (x + 2) ≤ 1 / 2 := by
    rw [div_le_iff₀ hG0]; linarith only [hq, hG]
  have hz : (zT : ℝ) = 1 / 64 := by unfold zT; norm_num
  rw [hz, abs_of_nonneg (by linarith only [this, hr])]
  linarith only [this, hr]

/-- **`(-2, -1)`**: `|Γ(x)| ≥ 1.28`. -/
theorem lgam_neg2 {x : ℝ} (h1 : -2 < x) (h2 : x < -1) : (zT : ℝ) ≤ |lgam x| := by
  have hx : ∀ j : ℕ, j < 3 → x + j ≠ 0 := by
    intro j hj; interval_cases j <;> push_cast <;> intro h <;> linarith only [h, h1, h2]
  have := lgam_ge_ratio (m := 3) (by push_cast; linarith only [h1]) hx
  have hG := Mathri.Real.gamma_ge_half (y := x + 3) (by linarith only [h1])
  simp only [prod_range_succ, prod_range_zero, one_mul, Nat.cast_zero, Nat.cast_one,
    add_zero, Nat.cast_ofNat] at this
  rw [abs_of_neg (by linarith only [h2] : x < 0), abs_of_neg (by linarith only [h2] : x + 1 < 0),
    abs_of_pos (by linarith only [h1] : 0 < x + 2)] at this
  -- `s = -(x + 1) ∈ (0, 1)`: `s·(1 - s²) ≤ 0.39`
  have hq : -x * -(x + 1) * (x + 2) ≤ 39 / 100 := by
    have hs0 : 0 < -(x + 1) := by linarith only [h2]
    nlinarith only [mul_nonneg (sq_nonneg (-(x + 1) - 577 / 1000))
      (by linarith only [hs0] : (0 : ℝ) ≤ -(x + 1) + 1154 / 1000), hs0, h1]
  have hG0 : 0 < Real.Gamma (x + 3) := by linarith only [hG]
  have hr : -x * -(x + 1) * (x + 2) / Real.Gamma (x + 3) ≤ 78 / 100 := by
    rw [div_le_iff₀ hG0]; linarith only [hq, hG]
  have hz : (zT : ℝ) = 1 / 64 := by unfold zT; norm_num
  rw [hz, abs_of_nonneg (by linarith only [this, hr])]
  linarith only [this, hr]

/-- A default cell. -/
def zDflt : ZCert := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, [], 0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The checks of the cells, in pairs: `1, 2` on `(0, 9)`, then two in each `(-k-3, -k-2)`. -/
def lowOk (zs : List ZCert) : Bool :=
  decide (30 ≤ zs.length) && pairOk (zs.getD 0 zDflt) (zs.getD 1 zDflt) 0 9 &&
    (List.range 14).all fun k =>
      pairOk (zs.getD (2 * k + 2) zDflt) (zs.getD (2 * k + 3) zDflt) (-k - 3) (-k - 2)

private theorem mem_getD {zs : List ZCert} {i : ℕ} (h : i < zs.length) : zs.getD i zDflt ∈ zs := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

/-- **Outside the cells**, on `(-16, 9)`. -/
theorem lower_real {zs : List ZCert} (hok : lowOk zs = true) {x : ℝ} (hx1 : -16 < x) (hx2 : x < 9)
    (hnp : ∀ n : ℕ, x ≠ -n) (hnc : ∀ z ∈ zs, (dq z.rw : ℝ) < |x - dq z.ch|) :
    (zT : ℝ) ≤ |lgam x| := by
  simp only [lowOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨hlen, h0⟩, hk⟩ := hok
  rcases lt_or_ge 0 x with hp | hn
  · refine pair_spec h0 (lgam_convex_pos.subset (fun y hy => by
      simp only [Set.mem_Ioo, Set.mem_Ioi] at hy ⊢; push_cast at hy; exact hy.1)
      (convex_Ioo _ _)) ?_
      (by push_cast; exact hp) (by push_cast; exact hx2) (hnc _ (mem_getD (by omega)))
      (hnc _ (mem_getD (by omega)))
    intro p hp0 _ m e
    have : (0 : ℚ) ≤ m := Nat.cast_nonneg m
    linarith only [hp0, e, this]
  have hn' : x < 0 := lt_of_le_of_ne hn (by simpa using hnp 0)
  rcases lt_or_ge (-1) x with h1 | h1
  · exact lgam_neg1 h1 hn'
  have h1' : x < -1 := lt_of_le_of_ne h1 (by simpa using hnp 1)
  rcases lt_or_ge (-2) x with h2 | h2
  · exact lgam_neg2 h2 h1'
  -- `x ∈ (-n-1, -n)`, `n = ⌊-x⌋ ∈ [2, 15]`
  set n := ⌊-x⌋₊ with hnd
  have hfl := Nat.floor_le (by linarith only [h2] : (0 : ℝ) ≤ -x)
  have hlt := Nat.lt_floor_add_one (-x)
  rw [← hnd] at hfl hlt
  have hne : (n : ℝ) ≠ -x := fun e => hnp n (by linarith only [e])
  have hfl' : (n : ℝ) < -x := lt_of_le_of_ne hfl hne
  have hne2 : x ≠ -2 := by simpa using hnp 2
  have hn2 : 2 ≤ n := by
    have : (1 : ℝ) < n := by linarith only [hlt, lt_of_le_of_ne h2 hne2]
    have : 1 < n := by exact_mod_cast this
    omega
  have hn15 : n ≤ 15 := by
    have : (n : ℝ) < 16 := by linarith only [hfl', hx1]
    have : n < 16 := by exact_mod_cast this
    omega
  have hkk := hk (n - 2) (by omega)
  have ec : ((n - 2 : ℕ) : ℚ) = n - 2 := by push_cast [Nat.cast_sub hn2]; ring
  rw [ec] at hkk
  refine pair_spec hkk ?_ ?_ ?_ ?_ (hnc _ (mem_getD (by omega))) (hnc _ (mem_getD (by omega)))
  · refine (lgam_convex_neg n).subset (fun y hy => ?_) (convex_Ioo _ _)
    simp only [Set.mem_Ioo] at hy ⊢; push_cast at hy; constructor <;> linarith only [hy.1, hy.2]
  · intro p hp1 hp2 m e
    rw [e] at hp1 hp2
    have a1 : (m : ℤ) < n + 1 := by
      have : (m : ℚ) < n + 1 := by linarith only [hp1]
      exact_mod_cast this
    have a2 : (n : ℤ) < m := by
      have : (n : ℚ) < m := by linarith only [hp2]
      exact_mod_cast this
    omega
  · push_cast; linarith only [hlt]
  · push_cast; linarith only [hfl']

/-- The grid points of `(-17.5, -16)` the bound uses. -/
def gq1 : ℚ := -17 + 1 / 2 ^ 48
def gq2 : ℚ := -16 - 14 / 2 ^ 48
def gq3 : ℚ := -16 - 13 / 2 ^ 48
def gr1 : ℚ := -35 / 2
def gr2 : ℚ := -17 - 1 / 2 ^ 48

theorem grid_vals : leT gq1 = true ∧ leT gq2 = true ∧ geT gq3 = true ∧ leT gr1 = true ∧
    leT gr2 = true := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

private theorem nopole {p : ℚ} {n : ℕ} (h1 : -(n : ℚ) - 1 < p) (h2 : p < -n) :
    ∀ m : ℕ, p ≠ -(m : ℚ) := by
  intro m e
  rw [e] at h1 h2
  have a1 : (m : ℤ) < n + 1 := by
    have : (m : ℚ) < n + 1 := by linarith only [h1]
    exact_mod_cast this
  have a2 : (n : ℤ) < m := by
    have : (n : ℚ) < m := by linarith only [h2]
    exact_mod_cast this
  omega

/-- **`(-17.5, -16)`, on the grid of `2^-48`.** -/
theorem lower_grid {x : ℝ} {N : ℤ} (hN : x = N * 2 ^ (-48 : ℤ)) (hx1 : -35 / 2 < x) (hx2 : x < -16)
    (hnp : x ≠ -17) : (zT : ℝ) ≤ |lgam x| := by
  obtain ⟨v1, v2, v3, v4, v5⟩ := grid_vals
  have hz : (zT : ℝ) = 1 / 64 := by unfold zT; norm_num
  have e48 : (2 : ℝ) ^ (-48 : ℤ) = 1 / 2 ^ 48 := by norm_num
  rw [e48] at hN
  have p1 := leT_spec (nopole (n := 16) (by unfold gq1; norm_num) (by unfold gq1; norm_num)) v1
  have p2 := leT_spec (nopole (n := 16) (by unfold gq2; norm_num) (by unfold gq2; norm_num)) v2
  have p3 := geT_spec (nopole (n := 16) (by unfold gq3; norm_num) (by unfold gq3; norm_num)) v3
  have p4 := leT_spec (nopole (n := 17) (by unfold gr1; norm_num) (by unfold gr1; norm_num)) v4
  have p5 := leT_spec (nopole (n := 17) (by unfold gr2; norm_num) (by unfold gr2; norm_num)) v5
  rw [hz] at p1 p2 p3 p4 p5
  have c1 : ((gq1 : ℚ) : ℝ) = -17 + 1 / 2 ^ 48 := by unfold gq1; push_cast; ring
  have c2 : ((gq2 : ℚ) : ℝ) = -16 - 14 / 2 ^ 48 := by unfold gq2; push_cast; ring
  have c3 : ((gq3 : ℚ) : ℝ) = -16 - 13 / 2 ^ 48 := by unfold gq3; push_cast; ring
  have c4 : ((gr1 : ℚ) : ℝ) = -35 / 2 := by unfold gr1; push_cast; ring
  have c5 : ((gr2 : ℚ) : ℝ) = -17 - 1 / 2 ^ 48 := by unfold gr2; push_cast; ring
  rw [hz]
  rcases lt_or_gt_of_ne hnp with h17 | h17
  · -- `(-17.5, -17)`: `x ≤ -17 - 2^-48`
    have hNb : N ≤ -17 * 2 ^ 48 - 1 := by
      have : (N : ℝ) < -17 * 2 ^ 48 := by rw [hN] at h17; linarith only [h17]
      have : N < -17 * 2 ^ 48 := by exact_mod_cast this
      omega
    have hxb : x ≤ -17 - 1 / 2 ^ 48 := by
      rw [hN]; have : (N : ℝ) ≤ -17 * 2 ^ 48 - 1 := by exact_mod_cast hNb
      linarith only [this]
    have hcv := lgam_convex_neg 17
    have m4 : ((gr1 : ℚ) : ℝ) ∈ Set.Ioo (-((17 : ℕ) : ℝ) - 1) (-(17 : ℕ)) := by
      rw [c4]; constructor <;> norm_num
    have m5 : ((gr2 : ℚ) : ℝ) ∈ Set.Ioo (-((17 : ℕ) : ℝ) - 1) (-(17 : ℕ)) := by
      rw [c5]; constructor <;> norm_num
    have := lgam_le_seg (x := x) hcv m4 m5 (by rw [c4]; linarith only [hx1]) (by rw [c5]; exact hxb)
    have hm : max (lgam (gr1 : ℝ)) (lgam (gr2 : ℝ)) ≤ -(1 / 64) := max_le p4 p5
    rw [abs_of_neg (by linarith only [this, hm])]
    linarith only [this, hm]
  · -- `(-17, -16)`: `x ≥ -17 + 2^-48`, and not between `gq2` and `gq3`
    have hNa : -17 * 2 ^ 48 + 1 ≤ N := by
      have : -17 * 2 ^ 48 < (N : ℝ) := by rw [hN] at h17; linarith only [h17]
      have : -17 * 2 ^ 48 < N := by exact_mod_cast this
      omega
    have hxa : -17 + 1 / 2 ^ 48 ≤ x := by
      rw [hN]; have : -17 * 2 ^ 48 + 1 ≤ (N : ℝ) := by exact_mod_cast hNa
      linarith only [this]
    have hcv := lgam_convex_neg 16
    have mm : ∀ y : ℝ, -17 < y → y < -16 → y ∈ Set.Ioo (-((16 : ℕ) : ℝ) - 1) (-(16 : ℕ)) := by
      intro y h1 h2; constructor <;> push_cast <;> linarith only [h1, h2]
    have m1 := mm (gq1 : ℝ) (by rw [c1]; norm_num) (by rw [c1]; norm_num)
    have m2 := mm (gq2 : ℝ) (by rw [c2]; norm_num) (by rw [c2]; norm_num)
    have m3 := mm (gq3 : ℝ) (by rw [c3]; norm_num) (by rw [c3]; norm_num)
    have mx := mm _ (by linarith only [h17]) hx2
    rcases le_or_gt N (-16 * 2 ^ 48 - 14) with hN2 | hN2
    · have hxb : x ≤ -16 - 14 / 2 ^ 48 := by
        rw [hN]; have : (N : ℝ) ≤ -16 * 2 ^ 48 - 14 := by exact_mod_cast hN2
        linarith only [this]
      have := lgam_le_seg (x := x) hcv m1 m2 (by rw [c1]; exact hxa) (by rw [c2]; exact hxb)
      have hm : max (lgam (gq1 : ℝ)) (lgam (gq2 : ℝ)) ≤ -(1 / 64) := max_le p1 p2
      rw [abs_of_neg (by linarith only [this, hm])]
      linarith only [this, hm]
    · have hxb : -16 - 13 / 2 ^ 48 ≤ x := by
        rw [hN]; have : -16 * 2 ^ 48 - 13 ≤ (N : ℝ) := by exact_mod_cast (by omega : -16 * 2 ^ 48 - 13 ≤ N)
        linarith only [this]
      have := lgam_ge_right (b := (gq3 : ℝ)) hcv m2 mx (by rw [c2, c3]; norm_num) (by rw [c3]; exact hxb)
        (by linarith only [p2, p3])
      rw [abs_of_pos (by linarith only [this, p3])]
      linarith only [this, p3]

end Mathri.Lgamma
