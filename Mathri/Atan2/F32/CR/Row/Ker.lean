/-
The kernel of `Mathri.Atan2.Row`: `v` is within `90·2^-53` of `F = C₀ + g·κ·(A₀ + arctan h₀)`,
relatively (`ker_spec`). Every error is relative to a term that `|F|` bounds, so one analysis serves
every row and both functions.
-/
module

public import Mathri.Atan2.F32.CR.Row.Fn
import Mathri.F64.Err
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000

/-- `η` and what stays of it after a division by `2^-126` are negligible. -/
private theorem η_neg : η ≤ 1 / 2 ^ 1070 := by
  unfold η
  rw [one_div, ← zpow_natCast, ← zpow_neg]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem fma_err {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ 200) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧ |val (ExecFloat.Binary.fma a b c) -
      (val a * val b + val c)| ≤ u * |val a * val b + val c| + η := by
  have hf := fma_fin ha hb hc (h.trans (by
    rw [show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  exact ⟨hf, by rw [fma_val hf]; exact roundAt_err _⟩

private theorem div_err {n d : Binary64} (fn : Fin64 n) (fd : Fin64 d) (hd : val d ≠ 0)
    (h : |val n / val d| ≤ 2) :
    Fin64 (n / d) ∧ |val (n / d) - val n / val d| ≤ u * |val n / val d| + η := by
  have hf := div_fin fn fd hd (h.trans (by
    rw [show (2 : ℝ) = 2 ^ (1 : ℤ) by norm_num, ← zpow_mul]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  exact ⟨hf, by rw [div_val fd hf]; exact roundAt_err _⟩

/-- A quotient `n/d` of approximations of `N` and `D`. -/
private theorem div_real {N D n d η' : ℝ} (hD : 1 / 2 ^ 126 ≤ D) (hη : η' ≤ 1 / 2 ^ 1070)
    (hn : |n - N| ≤ 1 / 2 ^ 53 * |N| + η') (hd : |d - D| ≤ 1 / 2 ^ 53 * D + η') :
    D / 2 ≤ d ∧ |n / d - N / D| ≤ 2.5 / 2 ^ 53 * |N / D| + 1 / 2 ^ 940 := by
  have hD0 : 0 < D := lt_of_lt_of_le (by positivity) hD
  have hη2 : η' ≤ 1 / 2 ^ 900 * D := by
    refine hη.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hD (by positivity)))
    norm_num
  have hd' : |d - D| ≤ 1.0001 / 2 ^ 53 * D := by
    refine hd.trans ?_
    have : (1 : ℝ) / 2 ^ 900 * D ≤ 0.0001 / 2 ^ 53 * D := mul_le_mul_of_nonneg_right (by norm_num) hD0.le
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
  have h1 : |n - N - N / D * (d - D)| ≤ (1 / 2 ^ 53 * (r * D) + 1 / 2 ^ 1070) + r * (1.0001 / 2 ^ 53 * D) := by
    refine (abs_sub _ _).trans (add_le_add (hn.trans ?_) ?_)
    · rw [hN]; linarith only [hη]
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_left hd' hr0
  refine h1.trans ?_
  have hrD : 0 ≤ r * D := mul_nonneg hr0 hD0.le
  have h2 : 2.5 / 2 ^ 53 * (r * ((1 - 1.0001 / 2 ^ 53) * D)) ≤ 2.5 / 2 ^ 53 * (r * d) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd1 hr0) (by positivity)
  have h3 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 940 * d := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_trans (by linarith only [hD]) hd2 :
      (1 : ℝ) / 2 ^ 126 / 2 ≤ d) (by positivity))
    norm_num
  rw [add_mul]
  linarith only [h2, h3, hrD]

/-- **The quotient `h`.** -/
theorem quot_err {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) (ha0 : 0 ≤ val a)
    (hab : val a ≤ val b) (hb0 : 1 / 2 ^ 126 ≤ val b) (hb1 : val b ≤ 2 ^ 128) (hc0 : 0 ≤ val c)
    (hc1 : val c ≤ 1) :
    Fin64 (quotF a b c) ∧ |val (quotF a b c) - (val a - val c * val b) / (val c * val a + val b)| ≤
      4 / 2 ^ 53 * |(val a - val c * val b) / (val c * val a + val b)| + 1 / 2 ^ 930 := by
  have hbp : 0 < val b := lt_of_lt_of_le (by positivity) hb0
  have hcb0 := mul_nonneg hc0 hbp.le
  have hcb1 := mul_le_of_le_one_left hbp.le hc1
  have hca0 := mul_nonneg hc0 ha0
  have hca1 := mul_le_of_le_one_left ha0 hc1
  have big : (2 : ℝ) ^ 129 ≤ 2 ^ 200 := by norm_num
  have e1 : val (-c) * val b + val a = val a - val c * val b := by rw [val_neg fc]; ring
  have hN : |val a - val c * val b| ≤ val b := by
    rw [abs_le]; constructor <;> linarith only [hcb0, hcb1, ha0, hab]
  have hD : |val c * val a + val b| ≤ 2 * val b := by
    rw [abs_le]; constructor <;> linarith only [hca0, hca1, hab, hbp]
  obtain ⟨f1, r1⟩ := fma_err (neg_fin fc) fb fa (by rw [e1]; linarith only [hN, hb1, big])
  obtain ⟨f2, r2⟩ := fma_err fc fa fb (by linarith only [hD, hb1, big])
  rw [e1, u_val] at r1
  have hDp : 1 / 2 ^ 126 ≤ val c * val a + val b := by linarith only [hca0, hb0]
  have hDp0 : 0 < val c * val a + val b := lt_of_lt_of_le (by positivity) hDp
  rw [u_val, abs_of_pos hDp0] at r2
  obtain ⟨d0, r3⟩ := div_real hDp η_neg r1 r2
  unfold quotF
  generalize ExecFloat.Binary.fma (-c) b a = n at *
  generalize ExecFloat.Binary.fma c a b = d at *
  set Q := (val a - val c * val b) / (val c * val a + val b) with hQ
  have hdp : 0 < val d := by linarith only [d0, hDp0]
  have hQ1 : |Q| ≤ 1 := by
    rw [hQ, abs_div, abs_of_pos hDp0, div_le_one hDp0]; linarith only [hN, hca0]
  have hq2 : |val n / val d| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val n / val d) Q
    have h940 : (1 : ℝ) / 2 ^ 940 ≤ 1 / 4 := by norm_num
    linarith only [this, r3, hQ1, h940]
  obtain ⟨f3, r4⟩ := div_err f1 f2 hdp.ne' hq2
  rw [u_val] at r4
  refine ⟨f3, ?_⟩
  have t := abs_sub_le (val (n / d)) (val n / val d) Q
  have t2 := abs_sub_abs_le_abs_sub (val n / val d) Q
  have t3 := η_neg
  have h1 : (1 : ℝ) / 2 ^ 940 * 2 + 1 / 2 ^ 1070 ≤ 1 / 2 ^ 930 := by norm_num
  have hQ0 := abs_nonneg Q
  linarith only [t, t2, t3, r3, r4, h1, hQ0]

/-- The coefficients of `p`: their size, and that `p(h²)·h` is close to `κ·arctan h`. -/
structure PolyOK (K : Tab) (κ : ℝ) : Prop where
  fin : Fin64 (f64w K.k0) ∧ Fin64 (f64w K.k1) ∧ Fin64 (f64w K.k2) ∧ Fin64 (f64w K.k3)
  pos : 1 / 4 ≤ κ
  le : κ ≤ 1
  k0 : |val (f64w K.k0)| ≤ 1.001 * κ
  k1 : |val (f64w K.k1)| ≤ 0.34 * κ
  k2 : |val (f64w K.k2)| ≤ 0.21 * κ
  k3 : |val (f64w K.k3)| ≤ 0.15 * κ
  close : ∀ s : ℝ, 0 ≤ s → s ≤ 3142 / 2 ^ 21 →
    |val (f64w K.k0) + s * (val (f64w K.k1) + s * (val (f64w K.k2) + s * val (f64w K.k3))) -
      κ * (1 - s / 3 + s ^ 2 / 5 - s ^ 3 / 7 + s ^ 4 / 9 - s ^ 5 / 11 + s ^ 6 / 13 - s ^ 7 / 15)| ≤
      50 / 2 ^ 53 * κ

/-- `p(s)`, exactly. -/
noncomputable def polyR (K : Tab) (s : ℝ) : ℝ :=
  val (f64w K.k0) + s * (val (f64w K.k1) + s * (val (f64w K.k2) + s * val (f64w K.k3)))

/-- The rounding errors of `p`, on real numbers. -/
private theorem poly_real {κ s k0 k1 k2 k3 z zz m n p e : ℝ} (hκ : 1 / 4 ≤ κ) (he0 : 0 ≤ e)
    (he : e ≤ 1 / 2 ^ 1070) (h0 : |k0| ≤ 1.001 * κ) (h1 : |k1| ≤ 0.34 * κ) (h2 : |k2| ≤ 0.21 * κ)
    (h3 : |k3| ≤ 0.15 * κ) (hs0 : 0 ≤ s) (hs1 : s ≤ 0.0016) (hz : |z - s| ≤ 1 / 2 ^ 53 * |s| + e)
    (hzz : |zz - z * z| ≤ 1 / 2 ^ 53 * |z * z| + e) (hm : |m - (z * k3 + k2)| ≤ 1 / 2 ^ 53 * |z * k3 + k2| + e)
    (hn : |n - (z * k1 + k0)| ≤ 1 / 2 ^ 53 * |z * k1 + k0| + e)
    (hp : |p - (zz * m + n)| ≤ 1 / 2 ^ 53 * |zz * m + n| + e) :
    |p - (k0 + s * (k1 + s * (k2 + s * k3)))| ≤ 2.2 / 2 ^ 53 * κ := by
  have he' : e ≤ 0.00001 / 2 ^ 53 * κ :=
    he.trans (le_trans (by norm_num) (mul_le_mul_of_nonneg_left hκ (by positivity)))
  have he2 : e ≤ 0.00001 / 2 ^ 53 := he.trans (by norm_num)
  have hκ0 : 0 < κ := by linarith only [hκ]
  rw [abs_of_nonneg hs0] at hz
  have z1 : |z - s| ≤ 0.002 / 2 ^ 53 := hz.trans (by linarith only [hs1, he2])
  have z2 : |z| ≤ 0.0017 := by
    have := abs_sub_abs_le_abs_sub z s
    rw [abs_of_nonneg hs0] at this; linarith only [this, z1, hs1]
  have zz0 : |z * z| ≤ 0.0017 * 0.0017 := by
    rw [abs_mul]; exact mul_le_mul z2 z2 (abs_nonneg _) (by norm_num)
  have zz1 : |zz - s * s| ≤ 0.0001 / 2 ^ 53 := by
    have e1 : zz - s * s = (zz - z * z) + (z - s) * (z + s) := by ring
    have e2 : |(z - s) * (z + s)| ≤ 0.002 / 2 ^ 53 * 0.0034 := by
      rw [abs_mul]
      refine mul_le_mul z1 ((abs_add_le _ _).trans ?_) (abs_nonneg _) (by positivity)
      rw [abs_of_nonneg hs0]; linarith only [z2, hs1]
    rw [e1]; refine (abs_add_le _ _).trans ?_
    linarith only [hzz, zz0, e2, he2]
  have ss0 : s * s ≤ 0.0016 * 0.0016 := mul_le_mul hs1 hs1 hs0 (by norm_num)
  have zz2 : |zz| ≤ 0.00001 := by
    have := abs_sub_abs_le_abs_sub zz (s * s)
    rw [abs_of_nonneg (mul_nonneg hs0 hs0)] at this; linarith only [this, zz1, ss0]
  have b3 : |z * k3| ≤ 0.0017 * (0.15 * κ) := by
    rw [abs_mul]; exact mul_le_mul z2 h3 (abs_nonneg _) (by norm_num)
  have b1 : |z * k1| ≤ 0.0017 * (0.34 * κ) := by
    rw [abs_mul]; exact mul_le_mul z2 h1 (abs_nonneg _) (by norm_num)
  have m1 : |z * k3 + k2| ≤ 0.22 * κ := (abs_add_le _ _).trans (by linarith only [b3, h2, hκ0])
  have n1 : |z * k1 + k0| ≤ 1.002 * κ := (abs_add_le _ _).trans (by linarith only [b1, h0, hκ0])
  have m2 : |m - (k2 + s * k3)| ≤ 0.23 / 2 ^ 53 * κ := by
    have e1 : m - (k2 + s * k3) = (m - (z * k3 + k2)) + (z - s) * k3 := by ring
    have e2 : |(z - s) * k3| ≤ 0.002 / 2 ^ 53 * (0.15 * κ) := by
      rw [abs_mul]; exact mul_le_mul z1 h3 (abs_nonneg _) (by positivity)
    rw [e1]; refine (abs_add_le _ _).trans ?_
    linarith only [hm, m1, e2, he', hκ0]
  have n2 : |n - (k0 + s * k1)| ≤ 1.003 / 2 ^ 53 * κ := by
    have e1 : n - (k0 + s * k1) = (n - (z * k1 + k0)) + (z - s) * k1 := by ring
    have e2 : |(z - s) * k1| ≤ 0.002 / 2 ^ 53 * (0.34 * κ) := by
      rw [abs_mul]; exact mul_le_mul z1 h1 (abs_nonneg _) (by positivity)
    rw [e1]; refine (abs_add_le _ _).trans ?_
    linarith only [hn, n1, e2, he', hκ0]
  have sk : |s * k3| ≤ 0.0016 * (0.15 * κ) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul hs1 h3 (abs_nonneg _) (by norm_num)
  have m3 : |m| ≤ 0.23 * κ := by
    have := abs_sub_abs_le_abs_sub m (k2 + s * k3)
    have t := abs_add_le k2 (s * k3)
    linarith only [this, m2, t, sk, h2, hκ0]
  have q1 : |zz * m + n - (k0 + s * (k1 + s * (k2 + s * k3)))| ≤ 1.004 / 2 ^ 53 * κ := by
    have e1 : zz * m + n - (k0 + s * (k1 + s * (k2 + s * k3))) =
        (zz - s * s) * m + s * s * (m - (k2 + s * k3)) + (n - (k0 + s * k1)) := by ring
    have e2 : |(zz - s * s) * m| ≤ 0.0001 / 2 ^ 53 * (0.23 * κ) := by
      rw [abs_mul]; exact mul_le_mul zz1 m3 (abs_nonneg _) (by positivity)
    have e3 : |s * s * (m - (k2 + s * k3))| ≤ 0.0016 * 0.0016 * (0.23 / 2 ^ 53 * κ) := by
      rw [abs_mul, abs_of_nonneg (mul_nonneg hs0 hs0)]
      exact mul_le_mul ss0 m2 (abs_nonneg _) (by norm_num)
    rw [e1]; refine (abs_add_le _ _).trans ?_
    have := abs_add_le ((zz - s * s) * m) (s * s * (m - (k2 + s * k3)))
    linarith only [this, e2, e3, n2, hκ0]
  have q2 : |zz * m + n| ≤ 1.01 * κ := by
    have e2 : |zz * m| ≤ 0.00001 * (0.23 * κ) := by
      rw [abs_mul]; exact mul_le_mul zz2 m3 (abs_nonneg _) (by norm_num)
    have e3 := abs_sub_abs_le_abs_sub n (k0 + s * k1)
    have e4 := abs_add_le k0 (s * k1)
    have e5 : |s * k1| ≤ 0.0016 * (0.34 * κ) := by
      rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul hs1 h1 (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ?_
    linarith only [e2, e3, e4, e5, n2, h0, hκ0]
  have e1 := abs_sub_le p (zz * m + n) (k0 + s * (k1 + s * (k2 + s * k3)))
  linarith only [e1, hp, q1, q2, he', hκ0]

private theorem poly_err {K : Tab} {κ : ℝ} (hK : PolyOK K κ) {h : Binary64} (fh : Fin64 h)
    (hh : |val h| ≤ 0.0387 + 1 / 2 ^ 40) :
    Fin64 (polyF K (h * h)) ∧ |val (polyF K (h * h)) - polyR K (val h * val h)| ≤ 2.2 / 2 ^ 53 * κ := by
  obtain ⟨f0, f1, f2, f3⟩ := hK.fin
  have hκ0 : 0 < κ := by linarith only [hK.pos]
  have g0 := hK.k0.trans (by linarith only [hK.le] : _ ≤ (2 : ℝ))
  have g1 := hK.k1.trans (by linarith only [hK.le] : _ ≤ (1 : ℝ))
  have g2 := hK.k2.trans (by linarith only [hK.le] : _ ≤ (1 : ℝ))
  have g3 := hK.k3.trans (by linarith only [hK.le] : _ ≤ (1 : ℝ))
  have hh1 := hh.trans (by norm_num : _ ≤ (1 : ℝ))
  obtain ⟨fs, es, bs⟩ := rn_mul fh fh hh1 hh1 (by norm_num)
  obtain ⟨fz, ez, bz⟩ := rn_mul fs fs bs bs (by norm_num)
  obtain ⟨fm, em, bm⟩ := rn_fma fs f3 f2 bs g3 g2 (by norm_num)
  obtain ⟨fn, en, bn⟩ := rn_fma fs f1 f0 bs g1 g0 (by norm_num)
  obtain ⟨fp, ep, -⟩ := rn_fma fz fm fn bz bm bn (by norm_num)
  rw [u_val] at es ez em en ep
  refine ⟨fp, ?_⟩
  have hη0 : 0 ≤ η := by unfold η; positivity
  have hs : val h * val h ≤ 0.0016 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact poly_real hK.pos hη0 η_neg hK.k0 hK.k1 hK.k2 hK.k3 (mul_self_nonneg _) hs es ez em en ep

private theorem arctan_lip (x y : ℝ) : |arctan x - arctan y| ≤ |x - y| := by
  have := Convex.norm_image_sub_le_of_norm_deriv_le (f := arctan) (C := 1) (s := Set.univ) (x := y)
    (y := x) (fun z _ => differentiableAt_arctan z) (fun z _ => by
      rw [_root_.Real.deriv_arctan, norm_eq_abs, abs_of_pos (by positivity), div_le_one (by positivity)]
      nlinarith only [sq_nonneg z]) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa using this

/-- `h·p(h²)` against `κ·arctan h`. -/
private theorem poly_atan {K : Tab} {κ : ℝ} (hK : PolyOK K κ) {h : ℝ} (hh : |h| ≤ 0.0387 + 1 / 2 ^ 40) :
    |h * polyR K (h * h) - κ * arctan h| ≤ 50.1 / 2 ^ 53 * κ * |h| := by
  have hκ0 : 0 < κ := by linarith only [hK.pos]
  have hsq : h * h ≤ 3142 / 2 ^ 21 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h1 := hK.close (h * h) (mul_self_nonneg h) hsq
  have h2 := Mathri.Real.atan_series_err (h := h) (lt_of_le_of_lt hh (by norm_num)) 8
  have e8 : ∑ i ∈ Finset.range 8, (-1 : ℝ) ^ i * h ^ (2 * i + 1) / (2 * i + 1) =
      h * (1 - h * h / 3 + (h * h) ^ 2 / 5 - (h * h) ^ 3 / 7 + (h * h) ^ 4 / 9 - (h * h) ^ 5 / 11 +
        (h * h) ^ 6 / 13 - (h * h) ^ 7 / 15) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  rw [e8] at h2
  set T := 1 - h * h / 3 + (h * h) ^ 2 / 5 - (h * h) ^ 3 / 7 + (h * h) ^ 4 / 9 - (h * h) ^ 5 / 11 +
        (h * h) ^ 6 / 13 - (h * h) ^ 7 / 15
  have h3 : |h| * (h ^ 2) ^ 8 / (1 - h ^ 2) ≤ 0.1 / 2 ^ 53 * |h| := by
    have p1 : (h ^ 2) ^ 8 ≤ (3142 / 2 ^ 21) ^ 8 := pow_le_pow_left₀ (sq_nonneg h) (by rw [sq]; exact hsq) 8
    rw [div_le_iff₀ (by rw [sq]; linarith only [hsq])]
    have p2 : 0.05 / 2 ^ 53 ≤ 0.1 / 2 ^ 53 * (1 - h ^ 2) := by rw [sq]; linarith only [hsq]
    have p3 : (h ^ 2) ^ 8 ≤ 0.1 / 2 ^ 53 * (1 - h ^ 2) := (p1.trans (by norm_num)).trans p2
    have := mul_le_mul_of_nonneg_left p3 (abs_nonneg h)
    linarith only [this]
  have e : h * polyR K (h * h) - κ * arctan h =
      h * (polyR K (h * h) - κ * T) - κ * (arctan h - h * T) := by ring
  have b1 : |h * (polyR K (h * h) - κ * T)| ≤ |h| * (50 / 2 ^ 53 * κ) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
  have b2 : |κ * (arctan h - h * T)| ≤ κ * (0.1 / 2 ^ 53 * |h|) := by
    rw [abs_mul, abs_of_pos hκ0]; exact mul_le_mul_of_nonneg_left (h2.trans h3) hκ0.le
  rw [e]; refine (abs_sub _ _).trans ?_
  linarith only [b1, b2]

/-- The last steps, on real numbers: `σ·h·p ≈ σ·κ·arctan h₀` with `X = κ·|h₀|`. -/
private theorem main_real {κ σ h H p P aH g' e : ℝ} (hκ : 1 / 4 ≤ κ) (hκ1 : κ ≤ 1) (hσ : |σ| = 1)
    (he0 : 0 ≤ e) (he : e ≤ 1 / 2 ^ 1070)
    (hh : |h - H| ≤ 4 / 2 ^ 53 * |H| + 1 / 2 ^ 930) (hg : |g' - σ * h| ≤ 1 / 2 ^ 53 * |σ * h| + e)
    (hp : |p - P| ≤ 2.2 / 2 ^ 53 * κ) (hP : |P| ≤ 1.01 * κ)
    (hhp : |h * P - κ * arctan h| ≤ 50.1 / 2 ^ 53 * κ * |h|)
    (ha : |arctan h - aH| ≤ |h - H|) :
    |g' * p - σ * (κ * aH)| ≤ 58 / 2 ^ 53 * (κ * |H|) + 1 / 2 ^ 900 := by
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hH0 := abs_nonneg H
  have hX : 0 ≤ κ * |H| := mul_nonneg hκ0.le hH0
  have hh1 : |h| ≤ 1.0001 * |H| + 1 / 2 ^ 930 := by
    have := abs_sub_abs_le_abs_sub h H; linarith only [this, hh, hH0]
  have hκh : κ * |h| ≤ 1.0001 * (κ * |H|) + 1 / 2 ^ 930 := by
    have h1 := mul_le_mul_of_nonneg_left hh1 hκ0.le
    have h2 : κ * (1 / 2 ^ 930) ≤ 1 / 2 ^ 930 := mul_le_of_le_one_left (by positivity) hκ1
    linarith only [h1, h2]
  have hp1 : |p| ≤ 1.02 * κ := by
    have := abs_sub_abs_le_abs_sub p P; linarith only [this, hp, hP, hκ0]
  rw [abs_mul, hσ, one_mul] at hg
  have e1 : g' * p - σ * (κ * aH) = (g' - σ * h) * p + σ * (h * (p - P)) +
      σ * (h * P - κ * arctan h) + σ * (κ * (arctan h - aH)) := by ring
  have b1 : |(g' - σ * h) * p| ≤ 1.02 / 2 ^ 53 * (κ * |h|) + 1 / 2 ^ 920 := by
    rw [abs_mul]
    refine (mul_le_mul hg hp1 (abs_nonneg _) (by positivity)).trans ?_
    have : e * (1.02 * κ) ≤ 1 / 2 ^ 1070 * (1.02 * 1) :=
      mul_le_mul he (by linarith only [hκ1]) (by positivity) (by positivity)
    have h2 : (1 : ℝ) / 2 ^ 1070 * (1.02 * 1) ≤ 1 / 2 ^ 920 := by norm_num
    linarith only [this, h2]
  have b2 : |σ * (h * (p - P))| ≤ 2.2 / 2 ^ 53 * (κ * |h|) := by
    rw [abs_mul, hσ, one_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left hp (abs_nonneg h); linarith only [this]
  have b3 : |σ * (h * P - κ * arctan h)| ≤ 50.1 / 2 ^ 53 * (κ * |h|) := by
    rw [abs_mul, hσ, one_mul]; linarith only [hhp]
  have b4 : |σ * (κ * (arctan h - aH))| ≤ 4 / 2 ^ 53 * (κ * |H|) + 1 / 2 ^ 930 := by
    rw [abs_mul, hσ, one_mul, abs_mul, abs_of_pos hκ0]
    have h1 := mul_le_mul_of_nonneg_left (ha.trans hh) hκ0.le
    have h2 : κ * (1 / 2 ^ 930) ≤ 1 / 2 ^ 930 := mul_le_of_le_one_left (by positivity) hκ1
    linarith only [h1, h2]
  rw [e1]
  have t1 := abs_add_le ((g' - σ * h) * p + σ * (h * (p - P)) + σ * (h * P - κ * arctan h))
    (σ * (κ * (arctan h - aH)))
  have t2 := abs_add_le ((g' - σ * h) * p + σ * (h * (p - P))) (σ * (h * P - κ * arctan h))
  have t3 := abs_add_le ((g' - σ * h) * p) (σ * (h * (p - P)))
  have h9 : (60 : ℝ) / 2 ^ 930 + 1 / 2 ^ 920 ≤ 1 / 2 ^ 900 := by norm_num
  linarith only [t1, t2, t3, b1, b2, b3, b4, hκh, h9, hX]

private theorem sum_real {κ σ t C C₀ A A₀ aH H F y z v e : ℝ} (hσ : |σ| = 1) (he : e ≤ 1 / 2 ^ 1070)
    (hF : F = C₀ + σ * (κ * (A₀ + aH))) (hF1 : κ * A ≤ |F|) (hF2 : |C₀| ≤ 2 * |F|)
    (hF0 : 1 / 2 ^ 40 ≤ |F|) (hκ0 : 0 ≤ κ) (hH : |H| ≤ 1.001 * A) (hA : A₀ ≤ 9 / 4 * A)
    (ht0 : 0 ≤ t) (ht : |t - κ * A₀| ≤ t / 2 ^ 52) (hC : |C - C₀| ≤ 1 / 2 ^ 53 * |C₀|)
    (hy : |y - σ * (κ * aH)| ≤ 58 / 2 ^ 53 * (κ * |H|) + 1 / 2 ^ 900)
    (hz : |z - (σ * t + C)| ≤ 1 / 2 ^ 53 * |σ * t + C| + e)
    (hv : |v - (y + z)| ≤ 1 / 2 ^ 53 * |y + z| + e) : |v - F| ≤ 90 / 2 ^ 53 * |F| := by
  have b1 : κ * |H| ≤ 1.001 * |F| := by
    have := mul_le_mul_of_nonneg_left hH hκ0; linarith only [this, hF1]
  have b2 : κ * A₀ ≤ 9 / 4 * |F| := by
    have := mul_le_mul_of_nonneg_left hA hκ0; linarith only [this, hF1]
  have hF3 := abs_nonneg F
  have b3 : t ≤ 2.26 * |F| := by linarith only [(abs_le.1 ht).2, b2, hF3, ht0]
  have b4 : |C| ≤ 2.001 * |F| := by
    have := abs_sub_abs_le_abs_sub C C₀; linarith only [this, hC, hF2, hF3]
  have b5 : |σ * t + C| ≤ 4.3 * |F| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hσ, one_mul, abs_of_nonneg ht0]; linarith only [b3, b4, hF3]
  have tiny : (1 : ℝ) / 2 ^ 900 + 3 / 2 ^ 1070 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 40) := by norm_num
  have e1 : y + z - F = (y - σ * (κ * aH)) + (z - (σ * t + C)) + σ * (t - κ * A₀) + (C - C₀) := by
    rw [hF]; ring
  have b6 : |σ * (t - κ * A₀)| ≤ t / 2 ^ 52 := by rw [abs_mul, hσ, one_mul]; exact ht
  have b7 : |y + z - F| ≤ 72 / 2 ^ 53 * |F| := by
    rw [e1]
    have t1 := abs_add_le ((y - σ * (κ * aH)) + (z - (σ * t + C)) + σ * (t - κ * A₀)) (C - C₀)
    have t2 := abs_add_le ((y - σ * (κ * aH)) + (z - (σ * t + C))) (σ * (t - κ * A₀))
    have t3 := abs_add_le (y - σ * (κ * aH)) (z - (σ * t + C))
    linarith only [t1, t2, t3, hy, hz, b6, hC, hF2, b1, b3, b5, tiny, he, hF0, hF3]
  have b8 := abs_sub_abs_le_abs_sub (y + z) F
  have t := abs_sub_le v (y + z) F
  linarith only [t, hv, b7, b8, tiny, he, hF0, hF3]

/-- **The kernel.** -/
theorem ker_spec {K : Tab} {κ : ℝ} (hK : PolyOK K κ) {a b c t C g : Binary64} (fa : Fin64 a)
    (fb : Fin64 b) (fc : Fin64 c) (ft : Fin64 t) (fC : Fin64 C) (fg : Fin64 g) (ha0 : 0 ≤ val a)
    (hab : val a ≤ val b) (hb0 : 1 / 2 ^ 126 ≤ val b) (hb1 : val b ≤ 2 ^ 128) (hc0 : 0 ≤ val c)
    (hc1 : val c ≤ 1) (hg : |val g| = 1) {H A A₀ C₀ F : ℝ}
    (eH : H = (val a - val c * val b) / (val c * val a + val b)) (hH : |H| ≤ 0.0387)
    (hF : F = C₀ + val g * (κ * (A₀ + arctan H))) (hF1 : κ * A ≤ |F|) (hF2 : |C₀| ≤ 2 * |F|)
    (hF0 : 1 / 2 ^ 40 ≤ |F|) (hHA : |H| ≤ 1.001 * A) (hA : A₀ ≤ 9 / 4 * A) (ht0 : 0 ≤ val t)
    (ht1 : val t ≤ 1) (ht : |val t - κ * A₀| ≤ val t / 2 ^ 52) (hC4 : |val C| ≤ 4)
    (hC : |val C - C₀| ≤ 1 / 2 ^ 53 * |C₀|) :
    Fin64 (kerF K a b c t C g) ∧ |val (kerF K a b c t C g) - F| ≤ 90 / 2 ^ 53 * |F| := by
  have hκ0 : 0 ≤ κ := by linarith only [hK.pos]
  obtain ⟨fh, eh⟩ := quot_err fa fb fc ha0 hab hb0 hb1 hc0 hc1
  rw [← eH] at eh
  set h := quotF a b c with hhd
  have hh : |val h| ≤ 0.0387 + 1 / 2 ^ 40 := by
    have := abs_sub_abs_le_abs_sub (val h) H
    have h2 : (4 : ℝ) / 2 ^ 53 * 0.0387 + 1 / 2 ^ 930 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [this, eh, hH, h2]
  obtain ⟨fp, ep⟩ := poly_err hK fh hh
  have hη0 : 0 ≤ η := by unfold η; positivity
  have hP := poly_atan hK hh
  have hh1 : |val h| ≤ 1 := hh.trans (by norm_num)
  have ht1' : |val t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  obtain ⟨fg', eg', bg'⟩ := rn_mul fg fh hg.le hh1 (by norm_num)
  obtain ⟨fz, ez, bz⟩ := rn_fma fg ft fC hg.le ht1' hC4 (by norm_num)
  have hPR : |polyR K (val h * val h)| ≤ 1.01 * κ := by
    have hs : val h * val h ≤ 0.0016 := by
      rw [← abs_mul_abs_self]
      exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hs0 := mul_self_nonneg (val h)
    generalize val h * val h = s at hs hs0
    have key : ∀ {x y B : ℝ}, |x| ≤ B * κ → |y| ≤ 1 * κ → |x + s * y| ≤ (B + 0.0016) * κ :=
      fun {x y B} hx hy => by
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_of_nonneg hs0]
        have := mul_le_mul hs hy (abs_nonneg _) (by norm_num); linarith only [hx, this]
    have k2 := key hK.k2 (hK.k3.trans (by linarith only [hκ0]))
    have k1 := key hK.k1 (k2.trans (by linarith only [hκ0]))
    have k0 := key hK.k0 (k1.trans (by linarith only [hκ0]))
    exact k0.trans (by linarith only [hκ0])
  have hp2 : |val (polyF K (h * h))| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (polyF K (h * h))) (polyR K (val h * val h))
    linarith only [this, ep, hPR, hK.le, hκ0]
  obtain ⟨fv, ev, -⟩ := rn_fma fg' fp fz bg' hp2 bz (by norm_num)
  rw [u_val] at eg' ez ev
  refine ⟨fv, ?_⟩
  have hm := main_real hK.pos hK.le hg hη0 η_neg eh eg' ep hPR hP (arctan_lip _ _)
  exact sum_real hg η_neg hF hF1 hF2 hF0 hκ0 hHA hA ht0 ht hC hm ez ev

end Mathri.Atan2.Row
