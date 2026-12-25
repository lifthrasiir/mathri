/-
The kernel of the rows without compensation, `v = fma(g·h, p, fma(g, t, C))` with
`h = fma(-c, b, a)/fma(c, a, b)` and `p` near `κ·arctan h/h`, for any polynomial `p`
(`kerP_close`): its error against `F = κ·atan2(y, x)` from that of `p`, taken for `|h|` up to `1/32`
(the row of the centre `0`, where `h` is the whole result) and up to `0.0387` (the others, where it is
at most a seventh of it).
-/
module

public import Mathri.Atan2.Row.Arg
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000

/-- `v`, from `h` and `p`. -/
def kerP (h p t C g : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (g * h) p (ExecFloat.Binary.fma g t C)

private theorem η_neg : η ≤ 1 / 2 ^ 1070 := by
  unfold η
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem big {z : ℝ} (h : |z| ≤ 2 ^ 1000) : |z| ≤ 2 ^ (1023 : ℤ) := h.trans (by
  rw [show (2 : ℝ) ^ 1000 = 2 ^ (1000 : ℤ) by norm_cast]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

private theorem fma_err {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ 1000) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧ |val (ExecFloat.Binary.fma a b c) -
      (val a * val b + val c)| ≤ 1 / 2 ^ 53 * |val a * val b + val c| + 1 / 2 ^ 1070 := by
  have hf := fma_fin ha hb hc (big h)
  refine ⟨hf, ?_⟩
  rw [fma_val hf]
  have := roundAt_err (val a * val b + val c)
  rw [u_val] at this
  linarith only [this, η_neg]

/-- A quotient `n/d` of approximations of `N` and `D`. -/
private theorem div_real {N D n d : ℝ} (hD : 1 / 2 ^ 600 ≤ D)
    (hn : |n - N| ≤ 1 / 2 ^ 53 * |N| + 1 / 2 ^ 1070)
    (hd : |d - D| ≤ 1 / 2 ^ 53 * D + 1 / 2 ^ 1070) :
    D / 2 ≤ d ∧ |n / d - N / D| ≤ 2.5 / 2 ^ 53 * |N / D| + 1 / 2 ^ 460 := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hη2 : 1 / 2 ^ 1070 ≤ 1 / 2 ^ 470 * D :=
    le_trans (by norm_num) (mul_le_mul_of_nonneg_left hD (by positivity))
  have hd' : |d - D| ≤ 1.0001 / 2 ^ 53 * D := by
    refine hd.trans ?_
    have : (1 : ℝ) / 2 ^ 470 * D ≤ 0.0001 / 2 ^ 53 * D := mul_le_mul_of_nonneg_right (by norm_num) hD0.le
    linarith only [this, hη2]
  have hd1 : (1 - 1.0001 / 2 ^ 53) * D ≤ d := by linarith only [(abs_le.1 hd').1]
  have hd2 : D / 2 ≤ d := by linarith only [hd1, hD0]
  refine ⟨hd2, ?_⟩
  have hd0 : 0 < d := by linarith only [hd2, hD0]
  have e : n / d - N / D = ((n - N) - N / D * (d - D)) / d := by field_simp; ring
  rw [e, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  set r := |N / D| with hr
  have hr0 : 0 ≤ r := abs_nonneg _
  have hN : |N| = r * D := by rw [hr, abs_div, abs_of_pos hD0]; field_simp
  have h1 : |n - N - N / D * (d - D)| ≤ (1 / 2 ^ 53 * (r * D) + 1 / 2 ^ 470 * D) +
      r * (1.0001 / 2 ^ 53 * D) := by
    refine (abs_sub _ _).trans (add_le_add (hn.trans ?_) ?_)
    · rw [hN]; linarith only [hη2]
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd' hr0
  refine h1.trans ?_
  have hrD : 0 ≤ r * D := mul_nonneg hr0 hD0.le
  have h2 : 2.5 / 2 ^ 53 * (r * ((1 - 1.0001 / 2 ^ 53) * D)) ≤ 2.5 / 2 ^ 53 * (r * d) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd1 hr0) (by positivity)
  have h3 : (1 : ℝ) / 2 ^ 470 * D ≤ 1 / 2 ^ 460 * d := by
    have := mul_le_mul_of_nonneg_left hd2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 460)
    refine le_trans ?_ this
    linarith only [hD0]
  rw [add_mul]
  linarith only [h2, h3, hrD]

variable {κ F H A₀ C₀ : ℝ} {a b c t C g : Binary64}

/-- **The quotient `h`**, within `4·2^-53` of `H`; within `2^-53` in the row of the centre `0`. -/
theorem RowArg.quot (A : RowArg κ F H A₀ C₀ a b c t C g) :
    Fin64 (quotF a b c) ∧ |val (quotF a b c) - H| ≤ 4 / 2 ^ 53 * |H| + 1 / 2 ^ 450 ∧
      (val c = 0 → |val (quotF a b c) - H| ≤ 1 / 2 ^ 53 * |H| + 1 / 2 ^ 450) := by
  obtain ⟨fa, fb, fc, -, -, -, ha0, hab, hb0, hb1, hc0, hc1, -, -, -, -, -, -, eH, -⟩ := A
  have hbp : 0 < val b := lt_of_lt_of_le (by positivity) hb0
  have hcb0 := mul_nonneg hc0 hbp.le
  have hcb1 := mul_le_of_le_one_left hbp.le hc1
  have hca0 := mul_nonneg hc0 ha0
  have hca1 := mul_le_of_le_one_left ha0 hc1
  have bg : (2 : ℝ) ^ 600 * 2 ≤ 2 ^ 1000 := by norm_num
  have e1 : val (-c) * val b + val a = val a - val c * val b := by rw [val_neg fc]; ring
  have hN : |val a - val c * val b| ≤ val b := by
    rw [abs_le]; constructor <;> linarith only [hcb0, hcb1, ha0, hab]
  have hD : |val c * val a + val b| ≤ 2 * val b := by
    rw [abs_le]; constructor <;> linarith only [hca0, hca1, hab, hbp]
  obtain ⟨f1, r1⟩ := fma_err (neg_fin fc) fb fa (by rw [e1]; linarith only [hN, hb1, bg])
  obtain ⟨f2, r2⟩ := fma_err fc fa fb (by linarith only [hD, hb1, bg])
  have v1 := fma_val f1
  have v2 := fma_val f2
  rw [e1] at r1 v1
  have hDp : 1 / 2 ^ 600 ≤ val c * val a + val b := by linarith only [hca0, hb0]
  have hDp0 : 0 < val c * val a + val b := lt_of_lt_of_le (by positivity) hDp
  rw [abs_of_pos hDp0] at r2
  obtain ⟨d0, r3⟩ := div_real hDp r1 r2
  unfold quotF
  generalize ExecFloat.Binary.fma (-c) b a = n at *
  generalize ExecFloat.Binary.fma c a b = d at *
  rw [← eH] at r3
  have hdp : 0 < val d := by linarith only [d0, hDp0]
  have hQ1 : |H| ≤ 1 := by
    rw [eH, abs_div, abs_of_pos hDp0, div_le_one hDp0]; linarith only [hN, hca0]
  have h460 : (1 : ℝ) / 2 ^ 460 ≤ 1 / 4 := by norm_num
  have hq2 : |val n / val d| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val n / val d) H
    linarith only [this, r3, hQ1, h460]
  have f3 := div_fin f1 f2 hdp.ne' (big (hq2.trans (by norm_num)))
  have r4 := roundAt_err (val n / val d)
  rw [← div_val f2 f3, u_val] at r4
  have t3 := η_neg
  have h1 : (1 : ℝ) / 2 ^ 460 * 2 + 1 / 2 ^ 1070 ≤ 1 / 2 ^ 450 := by norm_num
  have hQ0 := abs_nonneg H
  refine ⟨f3, ?_, fun hc => ?_⟩
  · have t := abs_sub_le (val (n / d)) (val n / val d) H
    have t2 := abs_sub_abs_le_abs_sub (val n / val d) H
    linarith only [t, t2, t3, r3, r4, h1, hQ0]
  · rw [hc, zero_mul, sub_zero, roundAt_of_onGrid (onGrid_val fa)] at v1
    rw [hc, zero_mul, zero_add, roundAt_of_onGrid (onGrid_val fb)] at v2
    rw [hc, zero_mul, zero_mul, sub_zero, zero_add] at eH
    rw [v1, v2, ← eH] at r4
    have h0 : (0 : ℝ) < 1 / 2 ^ 460 := by positivity
    linarith only [r4, t3, h1, h0]

/-- `g·h` is `±h`, exactly. -/
theorem sign_mul {g h : Binary64} (fg : Fin64 g) (fh : Fin64 h) (hg : |val g| = 1)
    (hh : |val h| ≤ 1) : Fin64 (g * h) ∧ val (g * h) = val g * val h := by
  have hb : |val g * val h| ≤ 2 ^ 64 := by
    rw [abs_mul, hg, one_mul]; exact hh.trans (by norm_num)
  obtain ⟨f, v⟩ := mul_ok fg fh hb
  refine ⟨f, ?_⟩
  rw [v]
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hg with h1 | h1 <;> rw [h1]
  · rw [one_mul]; exact roundAt_of_onGrid (onGrid_val fh)
  · rw [neg_one_mul]; exact roundAt_of_onGrid (onGrid_neg (onGrid_val fh))

private theorem arctan_lip (x y : ℝ) : |arctan x - arctan y| ≤ |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := arctan) (C := 1) (s := Set.univ) (x := y)
    (y := x) (fun z _ => differentiableAt_arctan z) (fun z _ => by
      rw [_root_.Real.deriv_arctan, norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
      nlinarith only [sq_nonneg z]) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa using this

/-- `σ·h·p` against `σ·κ·arctan H`. -/
private theorem prod_real {κ σ h H p E q : ℝ} (hκ : 0 ≤ κ) (hκ1 : κ ≤ 1) (hσ : |σ| = 1) (hE0 : 0 ≤ E)
    (hE1 : E ≤ 1 / 8) (hq : q ≤ 1 / 2 ^ 50) (hh : |h - H| ≤ q * |H| + 1 / 2 ^ 450)
    (hp : |h * p - κ * arctan h| ≤ E * (κ * |h|)) :
    |σ * h * p - σ * (κ * arctan H)| ≤ (E * (1 + 1 / 2 ^ 50) + q) * (κ * |H|) + 1 / 2 ^ 440 := by
  have h1 : |h| ≤ (1 + q) * |H| + 1 / 2 ^ 450 := by
    have := abs_sub_abs_le_abs_sub h H; linarith only [this, hh]
  have hH := abs_nonneg H
  have h2 : κ * |h| ≤ (1 + 1 / 2 ^ 50) * (κ * |H|) + 1 / 2 ^ 450 := by
    have e1 := mul_le_mul_of_nonneg_left h1 hκ
    have e2 := mul_le_mul_of_nonneg_right hq (mul_nonneg hκ hH)
    have e3 : κ * (1 / 2 ^ 450) ≤ 1 / 2 ^ 450 := mul_le_of_le_one_left (by positivity) hκ1
    linarith only [e1, e2, e3]
  have h3 : |κ * (arctan h - arctan H)| ≤ q * (κ * |H|) + 1 / 2 ^ 450 := by
    rw [abs_mul, abs_of_nonneg hκ]
    have e1 := mul_le_mul_of_nonneg_left ((arctan_lip h H).trans hh) hκ
    have e3 : κ * (1 / 2 ^ 450) ≤ 1 / 2 ^ 450 := mul_le_of_le_one_left (by positivity) hκ1
    linarith only [e1, e3]
  have e : σ * h * p - σ * (κ * arctan H) =
      σ * ((h * p - κ * arctan h) + κ * (arctan h - arctan H)) := by ring
  rw [e, abs_mul, hσ, one_mul]
  refine (abs_add_le _ _).trans ?_
  have h4 := mul_le_mul_of_nonneg_left h2 hE0
  have h5 : E * (1 / 2 ^ 450) ≤ 1 / 2 ^ 450 := mul_le_of_le_one_left (by positivity) (by linarith only [hE1])
  have h6 : (1 : ℝ) / 2 ^ 450 + 1 / 2 ^ 450 ≤ 1 / 2 ^ 440 := by norm_num
  linarith only [hp, h3, h4, h5, h6]

/-- **The kernel** is within `B` of `F`, relatively, when `h·p` is within `E₀` of `κ·arctan h` for
`|h| ≤ 1/32 + 2^-50` and within `E₁` of it for every `h`. -/
theorem kerP_close (A : RowArg κ F H A₀ C₀ a b c t C g) {p : Binary64} (fp : Fin64 p)
    {E₀ E₁ B : ℝ} (h00 : 0 ≤ E₀) (h01 : E₀ ≤ 1 / 8) (h10 : 0 ≤ E₁) (h11 : E₁ ≤ 1 / 8)
    (hp2 : |val p| ≤ 2)
    (hp0 : |val (quotF a b c)| ≤ 1 / 32 + 1 / 2 ^ 50 →
      |val (quotF a b c) * val p - κ * arctan (val (quotF a b c))| ≤ E₀ * (κ * |val (quotF a b c)|))
    (hp1 : |val (quotF a b c) * val p - κ * arctan (val (quotF a b c))| ≤
      E₁ * (κ * |val (quotF a b c)|))
    (hB0 : 1.002 * E₀ + 2.1 / 2 ^ 53 ≤ B) (hB1 : 0.137 * E₁ + 6.8 / 2 ^ 53 ≤ B) :
    Fin64 (kerP (quotF a b c) p t C g) ∧ |val (kerP (quotF a b c) p t C g) - F| ≤ B * |F| := by
  obtain ⟨fh, q1, q0⟩ := A.quot
  have hκ0 : 0 ≤ κ := by linarith only [A.κ0]
  have hh : |val (quotF a b c)| ≤ 1 / 16 := by
    have := abs_sub_abs_le_abs_sub (val (quotF a b c)) H
    have h2 : (4 : ℝ) / 2 ^ 53 * 0.0387 + 1 / 2 ^ 450 ≤ 1 / 2 ^ 40 := by norm_num
    have h3 : (1 : ℝ) / 2 ^ 40 ≤ 1 / 100 := by norm_num
    linarith only [this, q1, A.H0, h2, h3]
  obtain ⟨fgh, vgh⟩ := sign_mul A.fg fh A.g1 (hh.trans (by norm_num))
  have hgh : |val (g * quotF a b c)| ≤ 1 := by
    rw [vgh, abs_mul, A.g1, one_mul]; exact hh.trans (by norm_num)
  have ht1' : |val t| ≤ 1 := by rw [abs_of_nonneg A.t0]; exact A.t1
  obtain ⟨fz, ez, bz⟩ := rn_fma A.fg A.ft A.fC A.g1.le ht1' A.C4 (by norm_num)
  have vz := fma_val fz
  obtain ⟨fv, ev, -⟩ := rn_fma fgh fp fz hgh hp2 bz (by norm_num)
  refine ⟨fv, ?_⟩
  unfold kerP
  rw [vgh, u_val] at ev
  rw [u_val] at ez
  have hη := η_neg
  have hF0 := A.F0
  have hFn := abs_nonneg F
  have eF := A.eF
  have tiny : (1 : ℝ) / 2 ^ 440 + 4 / 2 ^ 1070 ≤ 0.001 / 2 ^ 53 * (1 / 2 ^ 300) := by norm_num
  generalize quotF a b c = h at *
  generalize ExecFloat.Binary.fma g t C = z at *
  generalize ExecFloat.Binary.fma (g * h) p z = v at *
  rcases A.cases with ⟨c0, t0, C0, hH, hκH⟩ | ⟨hκH, hS⟩
  · -- the centre `0`, in the octant of the constant `0`
    have hh0 := q0 c0
    have hz0 : val z = 0 := by
      have hC := A.eC
      rw [C0, abs_zero, mul_zero, sub_zero] at hC
      have hC' : val C = 0 := abs_eq_zero.1 (le_antisymm hC (abs_nonneg _))
      rw [vz, t0, hC', mul_zero, add_zero]; exact roundAt_of_onGrid onGrid_zero
    have hA : A₀ = 0 := by rw [A.eA, c0, arctan_zero]
    have hh1 : |val h| ≤ 1 / 32 + 1 / 2 ^ 50 := by
      have := abs_sub_abs_le_abs_sub (val h) H
      have h2 : (1 : ℝ) / 2 ^ 53 * (1 / 32) + 1 / 2 ^ 450 ≤ 1 / 2 ^ 50 := by norm_num
      linarith only [this, hh0, hH, h2]
    have hm := prod_real hκ0 A.κ1 A.g1 h00 h01 (by norm_num) hh0 (hp0 hh1)
    rw [hz0, add_zero] at ev
    have e1 : F = val g * (κ * arctan H) := by rw [eF, C0, hA]; ring
    rw [← e1] at hm
    have h1 : (E₀ * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 53) * (κ * |H|) ≤
        (E₀ * (1 + 1 / 2 ^ 50) + 1 / 2 ^ 53) * (1.001 * |F|) :=
      mul_le_mul_of_nonneg_left hκH (by positivity)
    have h2 := mul_nonneg h00 hFn
    have h3 := mul_le_mul_of_nonneg_right hB0 hFn
    have h4 := mul_le_mul_of_nonneg_right h01 hFn
    have k1 := abs_sub_le (val v) (val g * val h * val p) F
    have k2 := abs_sub_abs_le_abs_sub (val g * val h * val p) F
    linarith only [k1, k2, ev, hm, h1, h2, h3, h4, hη, tiny, hF0, hFn]
  · have hm := prod_real hκ0 A.κ1 A.g1 h10 h11 (by norm_num) q1 hp1
    have h1 : (E₁ * (1 + 1 / 2 ^ 50) + 4 / 2 ^ 53) * (κ * |H|) ≤
        (E₁ * (1 + 1 / 2 ^ 50) + 4 / 2 ^ 53) * (0.136 * |F|) :=
      mul_le_mul_of_nonneg_left hκH (by positivity)
    have h2 := mul_nonneg h10 hFn
    have h3 := mul_le_mul_of_nonneg_right hB1 hFn
    have h4 := mul_le_mul_of_nonneg_right h11 hFn
    have hC := A.eC
    have ht : |val g * (val t - κ * A₀)| ≤ val t / 2 ^ 52 := by rw [abs_mul, A.g1, one_mul]; exact A.et
    -- `g·t + C` against `F - g·κ·arctan H`
    have hg : |val g * (κ * arctan H)| ≤ κ * |H| := by
      rw [abs_mul, A.g1, one_mul, abs_mul, abs_of_nonneg hκ0]
      exact mul_le_mul_of_nonneg_left (Mathri.Real.abs_arctan_le H) hκ0
    have e1 : val g * val t + val C = F - val g * (κ * arctan H) + val g * (val t - κ * A₀) +
        (val C - C₀) := by rw [eF]; ring
    have d1 : |val g * val t + val C - (F - val g * (κ * arctan H))| ≤ 4.03 / 2 ^ 53 * |F| := by
      rw [e1, show ∀ x y z : ℝ, x + y + z - x = y + z by intros; ring]
      refine (abs_add_le _ _).trans ?_
      linarith only [ht, hC, hS, hFn]
    have d2 : |val g * val t + val C| ≤ 1.15 * |F| := by
      have k1 := abs_sub_abs_le_abs_sub (val g * val t + val C) (F - val g * (κ * arctan H))
      have k2 := abs_sub F (val g * (κ * arctan H))
      linarith only [k1, k2, d1, hg, hκH, hFn]
    have k1 := abs_sub_le (val v) (val g * val h * val p + val z) F
    have k2 := abs_sub_abs_le_abs_sub (val g * val h * val p + val z) F
    have k3 : |val g * val h * val p + val z - F| ≤ |val g * val h * val p - val g * (κ * arctan H)| +
        |val z - (val g * val t + val C)| +
        |val g * val t + val C - (F - val g * (κ * arctan H))| := by
      have e : val g * val h * val p + val z - F = (val g * val h * val p - val g * (κ * arctan H)) +
        (val z - (val g * val t + val C)) + (val g * val t + val C - (F - val g * (κ * arctan H))) := by
        ring
      rw [e]; exact abs_add_three _ _ _
    linarith only [k1, k2, k3, ev, ez, hm, h1, h2, h3, h4, d1, d2, hη, tiny, hF0, hFn]

end Mathri.Atan2.Row
