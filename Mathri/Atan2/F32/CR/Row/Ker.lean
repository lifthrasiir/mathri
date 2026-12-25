/-
The kernel of `Mathri.Atan2.Row`: `v` is within `90·2^-53` of `F = C₀ + g·κ·(A₀ + arctan h₀)`,
relatively (`ker_spec`). Every error is relative to a term that `|F|` bounds, so one analysis serves
every row and both functions.
-/
module

public import Mathri.Atan2.F32.CR.Row.Fn
import Mathri.Atan2.F32.CR.Row.Quot
import Mathri.F64.Err
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real

set_option exponentiation.threshold 2000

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
private theorem poly_real {κ s k0 k1 k2 k3 z zz m n p e : ℝ} (hκ : 1 / 4 ≤ κ)
    (he : e ≤ 1 / 2 ^ 1060) (h0 : |k0| ≤ 1.001 * κ) (h1 : |k1| ≤ 0.34 * κ) (h2 : |k2| ≤ 0.21 * κ)
    (h3 : |k3| ≤ 0.15 * κ) (hs0 : 0 ≤ s) (hs1 : s ≤ 0.0016) (hz : |z - s| ≤ 1 / 2 ^ 53 * |s| + e)
    (hzz : |zz - z * z| ≤ 1 / 2 ^ 53 * |z * z| + e) 
    (hm : |m - (z * k3 + k2)| ≤ 1 / 2 ^ 53 * |z * k3 + k2| + 1.001 / 2 ^ 53 * |z * k3| + e)
    (hn : |n - (z * k1 + k0)| ≤ 1 / 2 ^ 53 * |z * k1 + k0| + 1.001 / 2 ^ 53 * |z * k1| + e)
    (hp : |p - (zz * m + n)| ≤ 1 / 2 ^ 53 * |zz * m + n| + 1.001 / 2 ^ 53 * |zz * m| + e) :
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
    linarith only [hm, m1, e2, he', hκ0, b3]
  have n2 : |n - (k0 + s * k1)| ≤ 1.004 / 2 ^ 53 * κ := by
    have e1 : n - (k0 + s * k1) = (n - (z * k1 + k0)) + (z - s) * k1 := by ring
    have e2 : |(z - s) * k1| ≤ 0.002 / 2 ^ 53 * (0.34 * κ) := by
      rw [abs_mul]; exact mul_le_mul z1 h1 (abs_nonneg _) (by positivity)
    rw [e1]; refine (abs_add_le _ _).trans ?_
    linarith only [hn, n1, e2, he', hκ0, b1]
  have sk : |s * k3| ≤ 0.0016 * (0.15 * κ) := by
    rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul hs1 h3 (abs_nonneg _) (by norm_num)
  have m3 : |m| ≤ 0.23 * κ := by
    have := abs_sub_abs_le_abs_sub m (k2 + s * k3)
    have t := abs_add_le k2 (s * k3)
    linarith only [this, m2, t, sk, h2, hκ0]
  have q1 : |zz * m + n - (k0 + s * (k1 + s * (k2 + s * k3)))| ≤ 1.005 / 2 ^ 53 * κ := by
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
  have q3 : |zz * m| ≤ 0.00001 * (0.23 * κ) := by
    rw [abs_mul]; exact mul_le_mul zz2 m3 (abs_nonneg _) (by norm_num)
  have q2 : |zz * m + n| ≤ 1.01 * κ := by
    have e3 := abs_sub_abs_le_abs_sub n (k0 + s * k1)
    have e4 := abs_add_le k0 (s * k1)
    have e5 : |s * k1| ≤ 0.0016 * (0.34 * κ) := by
      rw [abs_mul, abs_of_nonneg hs0]; exact mul_le_mul hs1 h1 (abs_nonneg _) (by norm_num)
    refine (abs_add_le _ _).trans ?_
    linarith only [q3, e3, e4, e5, n2, h0, hκ0]
  have e1 := abs_sub_le p (zz * m + n) (k0 + s * (k1 + s * (k2 + s * k3)))
  linarith only [e1, hp, q1, q2, q3, he', hκ0]

private theorem poly_err (fm : Bool) {K : Tab} {κ : ℝ} (hK : PolyOK K κ) {h : Binary64} (fh : Fin64 h)
    (hh : |val h| ≤ 0.0387 + 1 / 2 ^ 40) :
    Fin64 (polyF K (h * h) fm) ∧ |val (polyF K (h * h) fm) - polyR K (val h * val h)| ≤ 2.2 / 2 ^ 53 * κ := by
  obtain ⟨f0, f1, f2, f3⟩ := hK.fin
  have hκ0 : 0 < κ := by linarith only [hK.pos]
  have g0 := hK.k0.trans (by linarith only [hK.le] : _ ≤ (2 : ℝ))
  have g1 := hK.k1.trans (by linarith only [hK.le] : _ ≤ (1 : ℝ))
  have g2 := hK.k2.trans (by linarith only [hK.le] : _ ≤ (1 : ℝ))
  have g3 := hK.k3.trans (by linarith only [hK.le] : _ ≤ (1 : ℝ))
  have hh1 := hh.trans (by norm_num : _ ≤ (1 : ℝ))
  obtain ⟨fs, es, bs⟩ := rn_mul fh fh hh1 hh1 (by norm_num)
  obtain ⟨fz, ez, bz⟩ := rn_mul fs fs bs bs (by norm_num)
  obtain ⟨fm', em, bm⟩ := rn_ma fm fs f3 f2 bs g3 g2 (by norm_num)
  obtain ⟨fn, en, bn⟩ := rn_ma fm fs f1 f0 bs g1 g0 (by norm_num)
  obtain ⟨fp, ep, -⟩ := rn_ma fm fz fm' fn bz bm bn (by norm_num)
  rw [u_val] at es ez
  have w : ∀ {x y e : ℝ}, y ≤ x + nof fm * (1.001 / 2 ^ 53 * |e|) + 1 / 2 ^ 1060 →
      y ≤ x + 1.001 / 2 ^ 53 * |e| + 1 / 2 ^ 1060 := fun {x y e} h => by
    have := mul_le_of_le_one_left (by positivity : 0 ≤ 1.001 / 2 ^ 53 * |e|) (nof_01 fm).2
    linarith only [h, this]
  have t : η ≤ 1 / 2 ^ 1060 := η_neg.trans (by norm_num)
  refine ⟨fp, ?_⟩
  have hs : val h * val h ≤ 0.0016 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hh hh (abs_nonneg _) (by norm_num)).trans (by norm_num)
  exact poly_real hK.pos le_rfl hK.k0 hK.k1 hK.k2 hK.k3 (mul_self_nonneg _) hs
    (es.trans (by linarith only [t])) (ez.trans (by linarith only [t])) (w em) (w en) (w ep)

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

/-- The last steps, on real numbers: `σ·h·p ≈ σ·κ·arctan h₀` with `X = κ·|h₀|`, where `h` is off by
`c·2^-53` too, absolutely. -/
private theorem main_real {κ σ h H p P aH c : ℝ} (hκ : 1 / 4 ≤ κ) (hκ1 : κ ≤ 1) (hσ : |σ| = 1)
    (hc0 : 0 ≤ c)
    (hh : |h - H| ≤ 5.2 / 2 ^ 53 * |H| + 1.1 / 2 ^ 53 * c + 1 / 2 ^ 450)
    (hp : |p - P| ≤ 2.2 / 2 ^ 53 * κ) (hP : |P| ≤ 1.01 * κ)
    (hhp : |h * P - κ * arctan h| ≤ 50.1 / 2 ^ 53 * κ * |h|)
    (ha : |arctan h - aH| ≤ |h - H|) :
    |σ * h * p - σ * (κ * aH)| ≤ 58 / 2 ^ 53 * (κ * |H|) + 1.11 / 2 ^ 53 * (κ * c) + 1 / 2 ^ 440 ∧
      |σ * h * p| ≤ 1.03 * (κ * |H|) + 1 / 2 ^ 40 * (κ * c) + 1 / 2 ^ 440 := by
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hH0 := abs_nonneg H
  have hX : 0 ≤ κ * |H| := mul_nonneg hκ0.le hH0
  have hY : 0 ≤ κ * c := mul_nonneg hκ0.le hc0
  have hh1 : |h| ≤ 1.0001 * |H| + 1.1 / 2 ^ 53 * c + 1 / 2 ^ 450 := by
    have := abs_sub_abs_le_abs_sub h H; linarith only [this, hh, hH0]
  have t0 : κ * (1 / 2 ^ 450) ≤ 1 / 2 ^ 450 := mul_le_of_le_one_left (by positivity) hκ1
  have hκh : κ * |h| ≤ 1.0001 * (κ * |H|) + 1.1 / 2 ^ 53 * (κ * c) + 1 / 2 ^ 450 := by
    have h1 := mul_le_mul_of_nonneg_left hh1 hκ0.le
    linarith only [h1, t0]
  have hκh0 : 0 ≤ κ * |h| := mul_nonneg hκ0.le (abs_nonneg _)
  have hp1 : |p| ≤ 1.02 * κ := by
    have := abs_sub_abs_le_abs_sub p P; linarith only [this, hp, hP, hκ0]
  have e1 : σ * h * p - σ * (κ * aH) = σ * (h * (p - P)) +
      σ * (h * P - κ * arctan h) + σ * (κ * (arctan h - aH)) := by ring
  have b2 : |σ * (h * (p - P))| ≤ 2.2 / 2 ^ 53 * (κ * |h|) := by
    rw [abs_mul, hσ, one_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left hp (abs_nonneg h); linarith only [this]
  have b3 : |σ * (h * P - κ * arctan h)| ≤ 50.1 / 2 ^ 53 * (κ * |h|) := by
    rw [abs_mul, hσ, one_mul]; linarith only [hhp]
  have b4 : |σ * (κ * (arctan h - aH))| ≤ 5.2 / 2 ^ 53 * (κ * |H|) + 1.1 / 2 ^ 53 * (κ * c) +
      1 / 2 ^ 450 := by
    rw [abs_mul, hσ, one_mul, abs_mul, abs_of_pos hκ0]
    have h1 := mul_le_mul_of_nonneg_left (ha.trans hh) hκ0.le
    linarith only [h1, t0]
  have h9 : (4 : ℝ) / 2 ^ 450 ≤ 1 / 2 ^ 440 := by norm_num
  constructor
  · rw [e1]
    have t1 := abs_add_le (σ * (h * (p - P)) + σ * (h * P - κ * arctan h)) (σ * (κ * (arctan h - aH)))
    have t2 := abs_add_le (σ * (h * (p - P))) (σ * (h * P - κ * arctan h))
    linarith only [t1, t2, b2, b3, b4, hκh, h9, hX, hY]
  · rw [abs_mul, abs_mul, hσ, one_mul]
    have := mul_le_mul_of_nonneg_left hp1 (abs_nonneg h)
    linarith only [this, hκh, h9, hX, hY]

private theorem sum_real {κ σ t C C₀ A A₀ aH H F q z v e c : ℝ} (hσ : |σ| = 1) (he : e ≤ 1 / 2 ^ 1060)
    (hF : F = C₀ + σ * (κ * (A₀ + aH))) (hF1 : κ * A ≤ |F|) (hF2 : |C₀| ≤ 2 * |F|)
    (hF0 : 1 / 2 ^ 40 ≤ |F|) (hκ0 : 0 ≤ κ) (hH : |H| ≤ 1.001 * A) (hA : A₀ ≤ 9 / 4 * A)
    (hc : c ≤ 2 * A₀)
    (ht0 : 0 ≤ t) (ht : |t - κ * A₀| ≤ t / 2 ^ 52) (hC : |C - C₀| ≤ 1 / 2 ^ 53 * |C₀|)
    (hy : |q - σ * (κ * aH)| ≤ 58 / 2 ^ 53 * (κ * |H|) + 1.11 / 2 ^ 53 * (κ * c) + 1 / 2 ^ 440)
    (hq : |q| ≤ 1.03 * (κ * |H|) + 1 / 2 ^ 40 * (κ * c) + 1 / 2 ^ 440)
    (hz : |z - (σ * t + C)| ≤ 1 / 2 ^ 53 * |σ * t + C| + e)
    (hv : |v - (q + z)| ≤ 1 / 2 ^ 53 * |q + z| + 1.001 / 2 ^ 53 * |q| + e) :
    |v - F| ≤ 90 / 2 ^ 53 * |F| := by
  have b1 : κ * |H| ≤ 1.001 * |F| := by
    have := mul_le_mul_of_nonneg_left hH hκ0; linarith only [this, hF1]
  have b2 : κ * A₀ ≤ 9 / 4 * |F| := by
    have := mul_le_mul_of_nonneg_left hA hκ0; linarith only [this, hF1]
  have b0 : κ * c ≤ 4.5 * |F| := by
    have := mul_le_mul_of_nonneg_left hc hκ0; linarith only [this, b2]
  have hF3 := abs_nonneg F
  have b3 : t ≤ 2.26 * |F| := by linarith only [(abs_le.1 ht).2, b2, hF3, ht0]
  have b4 : |C| ≤ 2.001 * |F| := by
    have := abs_sub_abs_le_abs_sub C C₀; linarith only [this, hC, hF2, hF3]
  have b5 : |σ * t + C| ≤ 4.3 * |F| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hσ, one_mul, abs_of_nonneg ht0]; linarith only [b3, b4, hF3]
  have tiny : (1 : ℝ) / 2 ^ 440 + 3 / 2 ^ 1060 ≤ 0.001 / 2 ^ 53 * (1 / 2 ^ 40) := by norm_num
  have e1 : q + z - F = (q - σ * (κ * aH)) + (z - (σ * t + C)) + σ * (t - κ * A₀) + (C - C₀) := by
    rw [hF]; ring
  have b6 : |σ * (t - κ * A₀)| ≤ t / 2 ^ 52 := by rw [abs_mul, hσ, one_mul]; exact ht
  have b7 : |q + z - F| ≤ 74 / 2 ^ 53 * |F| := by
    rw [e1]
    have t1 := abs_add_le ((q - σ * (κ * aH)) + (z - (σ * t + C)) + σ * (t - κ * A₀)) (C - C₀)
    have t2 := abs_add_le ((q - σ * (κ * aH)) + (z - (σ * t + C))) (σ * (t - κ * A₀))
    have t3 := abs_add_le (q - σ * (κ * aH)) (z - (σ * t + C))
    linarith only [t1, t2, t3, hy, hz, b6, hC, hF2, b0, b1, b3, b5, tiny, he, hF0, hF3]
  have b8 := abs_sub_abs_le_abs_sub (q + z) F
  have t := abs_sub_le v (q + z) F
  linarith only [t, hv, hq, b0, b1, b7, b8, tiny, he, hF0, hF3]

/-- `c ≤ 2·arctan c` on `[0, 1]`. -/
theorem le_arctan {c : ℝ} (h0 : 0 ≤ c) (h1 : c ≤ 1) : c ≤ 2 * arctan c := by
  have h := Mathri.Real.div_one_add_sq_le_arctan h0
  have h2 : c / 2 ≤ c / (1 + c ^ 2) :=
    div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith only [h0, h1])
  linarith only [h, h2]

/-- **The kernel.** -/
theorem ker_spec (fm : Bool) {K : Tab} {κ : ℝ} (hK : PolyOK K κ) {a b c t C g : Binary64} (fa : Fin64 a)
    (fb : Fin64 b) (fc : Fin64 c) (ft : Fin64 t) (fC : Fin64 C) (fg : Fin64 g) (ha0 : 0 ≤ val a)
    (hab : val a ≤ val b) (hb0 : 1 / 2 ^ 126 ≤ val b) (hb1 : val b ≤ 2 ^ 128) (hc0 : 0 ≤ val c)
    (hc1 : val c ≤ 1) (hg : |val g| = 1) {H A A₀ C₀ F : ℝ}
    (eH : H = (val a - val c * val b) / (val c * val a + val b)) (hH : |H| ≤ 0.0387)
    (hF : F = C₀ + val g * (κ * (A₀ + arctan H))) (hF1 : κ * A ≤ |F|) (hF2 : |C₀| ≤ 2 * |F|)
    (hF0 : 1 / 2 ^ 40 ≤ |F|) (hHA : |H| ≤ 1.001 * A) (hA : A₀ ≤ 9 / 4 * A) (ht0 : 0 ≤ val t)
    (ht1 : val t ≤ 1) (ht : |val t - κ * A₀| ≤ val t / 2 ^ 52) (hC4 : |val C| ≤ 4)
    (hC : |val C - C₀| ≤ 1 / 2 ^ 53 * |C₀|) (eA : A₀ = arctan (val c)) :
    Fin64 (kerF K a b c t C g fm) ∧ |val (kerF K a b c t C g fm) - F| ≤ 90 / 2 ^ 53 * |F| := by
  have hκ0 : 0 ≤ κ := by linarith only [hK.pos]
  obtain ⟨n0, n1⟩ := nof_01 fm
  obtain ⟨fh, eh, -⟩ := quot_err fm fa fb fc ha0 hab (le_trans (by norm_num) hb0)
    (hb1.trans (by norm_num)) hc0 hc1 eH
  have eh : |val (quotF a b c fm) - H| ≤ 5.2 / 2 ^ 53 * |H| + 1.1 / 2 ^ 53 * val c + 1 / 2 ^ 450 := by
    have k1 := mul_le_of_le_one_left (abs_nonneg H) n1
    have k2 := mul_le_of_le_one_left hc0 n1
    linarith only [eh, k1, k2]
  set h := quotF a b c fm with hhd
  have hh : |val h| ≤ 0.0387 + 1 / 2 ^ 40 := by
    have := abs_sub_abs_le_abs_sub (val h) H
    have h2 : (5.2 : ℝ) / 2 ^ 53 * 0.0387 + 1.1 / 2 ^ 53 + 1 / 2 ^ 450 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [this, eh, hH, h2, hc1]
  obtain ⟨fp, ep⟩ := poly_err fm hK fh hh
  have hP := poly_atan hK hh
  have hh1 : |val h| ≤ 1 := hh.trans (by norm_num)
  have ht1' : |val t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  obtain ⟨fg', eg'⟩ := sign_mul fg fh hg hh1
  have bg' : |val (g * h)| ≤ 1 := by rw [eg', abs_mul, hg, one_mul]; exact hh1
  have hgt : |val g * val t + val C| ≤ 5 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, hg, one_mul]; linarith only [ht1', hC4]
  obtain ⟨fz, vz⟩ := ma_exact fm fg ft fC (sign_mul fg ft hg ht1') (hgt.trans (by norm_num))
  have t60 : (1 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 1060 := by norm_num
  have ez : |val (ma fm g t C) - (val g * val t + val C)| ≤
      1 / 2 ^ 53 * |val g * val t + val C| + 1 / 2 ^ 1060 := by
    have := roundAt_err (val g * val t + val C)
    rw [← vz, u_val] at this
    linarith only [this, η_neg, t60]
  have bz : |val (ma fm g t C)| ≤ 6 := by
    have := abs_sub_abs_le_abs_sub (val (ma fm g t C)) (val g * val t + val C)
    have t1 : (1 : ℝ) / 2 ^ 1060 ≤ 1 / 4 := by norm_num
    linarith only [this, ez, hgt, t1]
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
  have hp2 : |val (polyF K (h * h) fm)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val (polyF K (h * h) fm)) (polyR K (val h * val h))
    linarith only [this, ep, hPR, hK.le, hκ0]
  obtain ⟨fv, ev, -⟩ := rn_ma fm fg' fp fz bg' hp2 bz (by norm_num)
  have ev' := ev.trans (add_le_add_left (add_le_add_right (mul_le_of_le_one_left
    (by positivity : 0 ≤ 1.001 / 2 ^ 53 * |val (g * h) * val (polyF K (h * h) fm)|) n1) _) _)
  rw [eg'] at ev'
  refine ⟨fv, ?_⟩
  obtain ⟨hm, hq⟩ := main_real hK.pos hK.le hg hc0 eh ep hPR hP (arctan_lip _ _)
  exact sum_real hg le_rfl hF hF1 hF2 hF0 hκ0 hHA hA (eA ▸ le_arctan hc0 hc1) ht0 ht hC hm hq ez ev'

end Mathri.Atan2.Row
