/-
The real functions behind `Mathri.Sinh.Sel`: its polynomials against `sinh` and `cosh` on
`|r| ≤ 0.3468`, the addition formula on `X = n·log 2 + z`, and the sum of the rounding errors.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Exponential

@[expose] public section

namespace Mathri.Sinh.Sel

/-! ## The polynomials -/

private theorem sq_R {r : ℝ} (hr : |r| ≤ 3468 / 10000) : r ^ 2 ≤ 1202703 / 10 ^ 7 := by
  rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg r) hr 2).trans (by norm_num)

private theorem cubic {w : ℝ} (h0 : 0 ≤ w) (h1 : w ≤ 1202703 / 10 ^ 7) :
    |(750594367360723 / 4503599627370496 - 1 / 6) * w + (150719007164479 / 18014398509481984 - 1 / 120) * w ^ 2 -
      w ^ 3 / 5040| ≤ 136 / 10 ^ 10 := by
  have a1 := mul_nonneg h0 (sq_nonneg (w - 8816 / 10 ^ 5))
  have a2 := sq_nonneg (w - 8816 / 10 ^ 5)
  have b1 := mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (w - 2357 / 10 ^ 5))
  have b2 := sq_nonneg (w - 2357 / 10 ^ 5)
  rw [abs_le]
  constructor
  · nlinarith only [b1, b2, h0, h1]
  · nlinarith only [a1, a2, h0, h1]

/-- `e^r` by its Taylor sum of ten terms. -/
private theorem taylor {r : ℝ} (hr : |r| ≤ 3468 / 10000) :
    |Real.sinh r - (r + r ^ 3 / 6 + r ^ 5 / 120 + r ^ 7 / 5040 + r ^ 9 / 362880)| ≤ |r| ^ 10 * (31 / 10 ^ 8) ∧
    |Real.cosh r - (1 + r ^ 2 / 2 + r ^ 4 / 24 + r ^ 6 / 720 + r ^ 8 / 40320)| ≤ |r| ^ 10 * (31 / 10 ^ 8) := by
  have b1 := Real.exp_bound (x := r) (hr.trans (by norm_num)) (n := 10) (by norm_num)
  have b2 := Real.exp_bound (x := -r) (by rw [abs_neg]; exact hr.trans (by norm_num)) (n := 10) (by norm_num)
  rw [abs_neg] at b2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b1 b2
  have h10 : 0 ≤ |r| ^ 10 := by positivity
  obtain ⟨p1, p2⟩ := abs_le.1 b1
  obtain ⟨q1, q2⟩ := abs_le.1 b2
  push_cast at p1 p2 q1 q2
  rw [Real.sinh_eq, Real.cosh_eq]
  constructor <;> rw [abs_le] <;> constructor <;> ring_nf at p1 p2 q1 q2 h10 ⊢ <;>
    linarith only [p1, p2, q1, q2, h10]

/-- **`S`** is within `1.42·10^-8·|r|` of `sinh r`. -/
theorem polS_real {r : ℝ} (hr : |r| ≤ 3468 / 10000) :
    |r + r ^ 3 * (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * r ^ 2) -
      Real.sinh r| ≤ |r| * (142 / 10 ^ 10) := by
  have h2 := sq_R hr
  have c := cubic (sq_nonneg r) h2
  obtain ⟨t, -⟩ := taylor hr
  have h0 := abs_nonneg r
  have hr1 : |r| ≤ 1 := hr.trans (by norm_num)
  have p9 : |r| ^ 9 ≤ (3468 / 10000) ^ 9 := pow_le_pow_left₀ h0 hr 9
  have p8 : |r| ^ 8 ≤ (3468 / 10000) ^ 8 := pow_le_pow_left₀ h0 hr 8
  have e : r + r ^ 3 * (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * r ^ 2) -
      Real.sinh r = r * ((750594367360723 / 4503599627370496 - 1 / 6) * r ^ 2 +
        (150719007164479 / 18014398509481984 - 1 / 120) * (r ^ 2) ^ 2 - (r ^ 2) ^ 3 / 5040) +
      (-(r * r ^ 8 / 362880) - (Real.sinh r - (r + r ^ 3 / 6 + r ^ 5 / 120 + r ^ 7 / 5040 + r ^ 9 / 362880))) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have m1 := mul_le_mul_of_nonneg_left c h0
  have m2 := abs_sub (-(r * r ^ 8 / 362880)) (Real.sinh r - (r + r ^ 3 / 6 + r ^ 5 / 120 + r ^ 7 / 5040 + r ^ 9 / 362880))
  have m3 : |-(r * r ^ 8 / 362880)| = |r| * (|r| ^ 8 / 362880) := by
    rw [abs_neg, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 362880)]; ring
  have m4 := mul_le_mul_of_nonneg_left p8 h0
  have m5 := mul_le_mul_of_nonneg_left p9 h0
  rw [show |r| * |r| ^ 9 = |r| ^ 10 by ring] at m5
  rw [m3] at m2
  norm_num at m1 m2 m4 m5 t ⊢
  linarith only [m1, m2, m4, m5, t, h0]

/-- **`C`** is within `1.2·10^-9` of `cosh r - 1`. -/
theorem polC_real {r : ℝ} (hr : |r| ≤ 3468 / 10000) :
    |r ^ 2 * (1 / 2 + r ^ 2 * (1 / 24 + 200553154834729 / 144115188075855872 * r ^ 2)) - (Real.cosh r - 1)| ≤
      12 / 10 ^ 10 := by
  have h2 := sq_R hr
  obtain ⟨-, t⟩ := taylor hr
  have h0 := abs_nonneg r
  have p10 : |r| ^ 10 ≤ (3468 / 10000) ^ 10 := pow_le_pow_left₀ h0 hr 10
  have hw := sq_nonneg r
  set w := r ^ 2 with hwd
  have e4 : r ^ 4 = w ^ 2 := by rw [hwd]; ring
  have e6 : r ^ 6 = w ^ 3 := by rw [hwd]; ring
  have e8 : r ^ 8 = w ^ 4 := by rw [hwd]; ring
  rw [e4, e6, e8] at t
  have hw2 : w ^ 2 ≤ 14465 / 10 ^ 6 := (pow_le_pow_left₀ hw h2 2).trans (by norm_num)
  have g1 : w * (11 / 100 - w) ≤ 121 / 40000 := by nlinarith only [sq_nonneg (w - 11 / 200)]
  have g2 : -(1236 / 10 ^ 6) ≤ w * (11 / 100 - w) := by nlinarith only [h2, hw]
  have g3 := mul_le_mul_of_nonneg_left g1 (sq_nonneg w)
  have g4 := mul_le_mul_of_nonneg_left g2 (sq_nonneg w)
  have hw3 : w ^ 3 ≤ 1 := pow_le_one₀ hw (h2.trans (by norm_num))
  have hw30 : 0 ≤ w ^ 3 := pow_nonneg hw 3
  obtain ⟨t1, t2⟩ := abs_le.1 t
  rw [abs_le]
  constructor <;> ring_nf at t1 t2 g3 g4 p10 hw2 hw3 hw30 ⊢ <;> linarith only [t1, t2, g3, g4, p10, hw2, hw3, hw30]

/-- The sizes of `sinh` and `cosh` there. -/
theorem small_real {r : ℝ} (hr : |r| ≤ 3468 / 10000) :
    |Real.sinh r| ≤ 3541 / 10000 ∧ 1 ≤ Real.cosh r ∧ Real.cosh r ≤ 107 / 100 := by
  have a := polS_real hr
  have b := polC_real hr
  have h2 := sq_R hr
  have h0 := sq_nonneg r
  refine ⟨?_, Real.one_le_cosh r, ?_⟩
  · have h1 := abs_sub_abs_le_abs_sub (Real.sinh r)
      (r + r ^ 3 * (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * r ^ 2))
    rw [abs_sub_comm] at h1
    have h3 : |r + r ^ 3 * (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * r ^ 2)| ≤
        |r| * (10203 / 10000) := by
      rw [show r + r ^ 3 * (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * r ^ 2) =
        r * (1 + r ^ 2 * (750594367360723 / 4503599627370496 + 150719007164479 / 18014398509481984 * r ^ 2)) by ring, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg r)
      rw [abs_of_nonneg (by positivity)]
      nlinarith only [h2, h0]
    norm_num at a h1 h3 ⊢; linarith only [a, h1, h3, hr]
  · have h1 := (abs_le.1 b).1
    have h3 : r ^ 2 * (1 / 2 + r ^ 2 * (1 / 24 + 200553154834729 / 144115188075855872 * r ^ 2)) ≤ 65 / 1000 := by
      have : 1 / 2 + r ^ 2 * (1 / 24 + 200553154834729 / 144115188075855872 * r ^ 2) ≤ 51 / 100 := by
        nlinarith only [h2, h0]
      have := mul_le_mul_of_nonneg_left this h0
      linarith only [this, h2]
    norm_num at h1 h3 ⊢; linarith only [h1, h3]

/-! ## The powers of two -/

/-- `A = 2^(n-1) + 2^(-n-1)` and `B = 2^(n-1) - 2^(-n-1)`. -/
theorem pow_real (n : ℤ) {A B : ℝ} (hA : A = 2 ^ (n - 1) + 2 ^ (-n - 1)) (hB : B = 2 ^ (n - 1) - 2 ^ (-n - 1)) :
    1 ≤ A ∧ |B| ≤ A ∧ (n = 0 ∧ A = 1 ∧ B = 0 ∨ 6 / 10 * A ≤ |B|) ∧
      ∀ z : ℝ, Real.sinh (n * Real.log 2 + z) = A * Real.sinh z + B * Real.cosh z ∧
        Real.cosh (n * Real.log 2 + z) = A * Real.cosh z + B * Real.sinh z := by
  have hp : (0 : ℝ) < 2 ^ (n - 1) := zpow_pos (by norm_num) _
  have hm : (0 : ℝ) < 2 ^ (-n - 1) := zpow_pos (by norm_num) _
  have hpm : (2 : ℝ) ^ (n - 1) * 2 ^ (-n - 1) = 1 / 4 := by
    rw [← zpow_add₀ (by norm_num), show n - 1 + (-n - 1) = -2 by ring]; norm_num
  have ep : Real.exp (n * Real.log 2) = 2 * 2 ^ (n - 1) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log (by norm_num), Real.rpow_intCast, zpow_sub_one₀ (by norm_num)]; ring
  have em : Real.exp (-(n * Real.log 2)) = 2 * 2 ^ (-n - 1) := by
    rw [show -(n * Real.log 2) = Real.log 2 * ((-n : ℤ) : ℝ) by push_cast; ring, Real.exp_mul,
      Real.exp_log (by norm_num), Real.rpow_intCast, zpow_sub_one₀ (by norm_num)]; ring
  set p : ℝ := 2 ^ (n - 1) with hpd
  set m : ℝ := 2 ^ (-n - 1) with hmd
  refine ⟨?_, ?_, ?_, fun z => ⟨?_, ?_⟩⟩
  · rw [hA]; nlinarith only [sq_nonneg (p - m), hpm, hp, hm]
  · rw [hA, hB, abs_le]; constructor <;> linarith only [hp, hm]
  · rcases lt_trichotomy n 0 with h | h | h
    · right
      have h1 : (1 : ℝ) ≤ m := one_le_zpow₀ (by norm_num) (by omega)
      have h2 : p ≤ m / 4 := by nlinarith only [h1, hpm, hp]
      rw [hA, hB, abs_of_nonpos (by linarith only [h2, h1])]; linarith only [h2]
    · left
      refine ⟨h, ?_, ?_⟩
      · rw [hA, hpd, hmd, h]; norm_num
      · rw [hB, hpd, hmd, h]; norm_num
    · right
      have h1 : (1 : ℝ) ≤ p := one_le_zpow₀ (by norm_num) (by omega)
      have h2 : m ≤ p / 4 := by nlinarith only [h1, hpm, hm]
      rw [hA, hB, abs_of_nonneg (by linarith only [h2, h1])]; linarith only [h2]
  · rw [Real.sinh_eq, Real.sinh_eq, Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add, ep, em, hA, hB]; ring
  · rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq, neg_add, Real.exp_add, Real.exp_add, ep, em, hA, hB]; ring

/-- What a change of the argument from `z` to `r` costs. -/
theorem move_real {A B r z : ℝ} (hB : |B| ≤ A) (hz : |z| ≤ 3467 / 10000) (hd : |r - z| ≤ 1 / 2 ^ 46) :
    |A * Real.sinh r + B * Real.cosh r - (A * Real.sinh z + B * Real.cosh z)| ≤ A / 2 ^ 43 ∧
    |A * Real.cosh r + B * Real.sinh r - (A * Real.cosh z + B * Real.sinh z)| ≤ A / 2 ^ 43 := by
  have hA : 0 ≤ A := (abs_nonneg _).trans hB
  obtain ⟨s1, s2, s3⟩ := small_real (hz.trans (by norm_num))
  have d1 := Real.abs_exp_sub_one_le (x := r - z) (hd.trans (by norm_num))
  have d2 := Real.abs_exp_sub_one_le (x := -(r - z)) (by rw [abs_neg]; exact hd.trans (by norm_num))
  rw [abs_neg] at d2
  have a1 : |Real.sinh (r - z)| ≤ 2 / 2 ^ 46 := by
    rw [Real.sinh_eq, show (Real.exp (r - z) - Real.exp (-(r - z))) / 2 =
      ((Real.exp (r - z) - 1) - (Real.exp (-(r - z)) - 1)) / 2 by ring, abs_div, abs_two]
    have := abs_sub (Real.exp (r - z) - 1) (Real.exp (-(r - z)) - 1)
    linarith only [this, d1, d2, hd]
  have a2 : |Real.cosh (r - z) - 1| ≤ 2 / 2 ^ 46 := by
    rw [Real.cosh_eq, show (Real.exp (r - z) + Real.exp (-(r - z))) / 2 - 1 =
      ((Real.exp (r - z) - 1) + (Real.exp (-(r - z)) - 1)) / 2 by ring, abs_div, abs_two]
    have := abs_add_le (Real.exp (r - z) - 1) (Real.exp (-(r - z)) - 1)
    linarith only [this, d1, d2, hd]
  have es : Real.sinh r = Real.sinh z * Real.cosh (r - z) + Real.cosh z * Real.sinh (r - z) := by
    rw [← Real.sinh_add]; congr 1; ring
  have ec : Real.cosh r = Real.cosh z * Real.cosh (r - z) + Real.sinh z * Real.sinh (r - z) := by
    rw [← Real.cosh_add]; congr 1; ring
  have c0 : |Real.cosh z| ≤ 107 / 100 := by rw [abs_of_nonneg (by linarith only [s2])]; exact s3
  have pm : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun ha hb => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have m1 := pm s1 a2
  have m2 := pm c0 a1
  have m3 := pm c0 a2
  have m4 := pm s1 a1
  have ds : |Real.sinh r - Real.sinh z| ≤ 3 / 2 ^ 46 := by
    rw [es, show Real.sinh z * Real.cosh (r - z) + Real.cosh z * Real.sinh (r - z) - Real.sinh z =
      Real.sinh z * (Real.cosh (r - z) - 1) + Real.cosh z * Real.sinh (r - z) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_mul] at m1 m2 ⊢; linarith only [m1, m2]
  have dc : |Real.cosh r - Real.cosh z| ≤ 3 / 2 ^ 46 := by
    rw [ec, show Real.cosh z * Real.cosh (r - z) + Real.sinh z * Real.sinh (r - z) - Real.cosh z =
      Real.cosh z * (Real.cosh (r - z) - 1) + Real.sinh z * Real.sinh (r - z) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_mul] at m3 m4 ⊢; linarith only [m3, m4]
  have k1 := pm (abs_of_nonneg hA).le ds
  have k2 := pm hB dc
  have k3 := pm (abs_of_nonneg hA).le dc
  have k4 := pm hB ds
  constructor
  · rw [show A * Real.sinh r + B * Real.cosh r - (A * Real.sinh z + B * Real.cosh z) =
      A * (Real.sinh r - Real.sinh z) + B * (Real.cosh r - Real.cosh z) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_mul] at k1 k2 ⊢; linarith only [k1, k2, hA]
  · rw [show A * Real.cosh r + B * Real.sinh r - (A * Real.cosh z + B * Real.sinh z) =
      A * (Real.cosh r - Real.cosh z) + B * (Real.sinh r - Real.sinh z) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_mul] at k3 k4 ⊢; linarith only [k3, k4, hA]

/-- The rounding errors of `A·S + (B·C + B)`, for `A` and `B` below `M` (in `cosh` they change places). -/
theorem comb_real {Af Bf S C t y A B M sh ch es ec : ℝ} (hM : 1 ≤ M) (hA : |A| ≤ M) (hB : |B| ≤ M)
    (ha : |Af - A| ≤ 1 / 9007199254740992 * |A| + 1 / 2 ^ 200) (hb : |Bf - B| ≤ 1 / 9007199254740992 * |B| + 1 / 2 ^ 200)
    (hs : |S - sh| ≤ es) (hc : |C - (ch - 1)| ≤ ec) (hS : |S| ≤ 36 / 100) (hC : |C| ≤ 8 / 100)
    (ht : |t - (Bf * C + Bf)| ≤ 1 / 9007199254740992 * |Bf * C + Bf| + 1 / 2 ^ 200)
    (hy : |y - (Af * S + t)| ≤ 1 / 9007199254740992 * |Af * S + t| + 1 / 2 ^ 200) :
    |y - (A * sh + B * ch)| ≤ |A| * es + |B| * ec + M / 2 ^ 50 := by
  have pm : ∀ {a b A B : ℝ}, |a| ≤ A → |b| ≤ B → |a * b| ≤ A * B := fun ha hb => by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have hC1 : |C + 1| ≤ 108 / 100 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hC])
  have ha' : |Af - A| ≤ M / 2 ^ 52 := by norm_num at ha ⊢; linarith only [ha, hM, hA]
  have hb' : |Bf - B| ≤ M / 2 ^ 52 := by norm_num at hb ⊢; linarith only [hb, hM, hB]
  have hAf : |Af| ≤ 101 / 100 * M := by
    have := abs_sub_abs_le_abs_sub Af A
    norm_num at ha'; linarith only [this, ha', hM, hA]
  have hBf : |Bf| ≤ 101 / 100 * M := by
    have := abs_sub_abs_le_abs_sub Bf B
    norm_num at hb'; linarith only [this, hb', hM, hB]
  have m1 := pm ha' hS
  have m2 := pm (le_refl |A|) hs
  have m3 := pm hb' hC1
  have m4 := pm (le_refl |B|) hc
  have m5 := pm hBf hC1
  have m6 := pm hAf hS
  rw [show Bf * (C + 1) = Bf * C + Bf by ring] at m5
  have ht' : |t| ≤ 11 / 10 * M := by
    have := abs_sub_abs_le_abs_sub t (Bf * C + Bf)
    norm_num [-abs_mul] at ht; linarith only [this, ht, m5, hM]
  have m7 := (abs_add_le (Af * S) t)
  rw [show y - (A * sh + B * ch) = (y - (Af * S + t)) + (t - (Bf * C + Bf)) + ((Af - A) * S + A * (S - sh)) +
    ((Bf - B) * (C + 1) + B * (C - (ch - 1))) by ring]
  have k1 := abs_add_le ((y - (Af * S + t)) + (t - (Bf * C + Bf)) + ((Af - A) * S + A * (S - sh)))
    ((Bf - B) * (C + 1) + B * (C - (ch - 1)))
  have k2 := abs_add_le ((y - (Af * S + t)) + (t - (Bf * C + Bf))) ((Af - A) * S + A * (S - sh))
  have k3 := abs_add_le (y - (Af * S + t)) (t - (Bf * C + Bf))
  have k4 := abs_add_le ((Af - A) * S) (A * (S - sh))
  have k5 := abs_add_le ((Bf - B) * (C + 1)) (B * (C - (ch - 1)))
  norm_num [-abs_mul] at ht hy m1 m3 ⊢
  linarith only [ht, hy, m1, m2, m3, m4, m5, m6, m7, ht', k1, k2, k3, k4, k5, hM]

/-- **`sinh`'s kernel** is within `2^-25` of `sinh X`, relatively, from `2^-12` up. -/
theorem sinh_rel {n : ℤ} {A B X z r y : ℝ} (hA : A = 2 ^ (n - 1) + 2 ^ (-n - 1)) (hB : B = 2 ^ (n - 1) - 2 ^ (-n - 1))
    (hX : X = n * Real.log 2 + z) (hz : |z| ≤ 3467 / 10000) (hd : |r - z| ≤ 1 / 2 ^ 46) (hl : 1 / 4096 ≤ |X|)
    (hy : |y - (A * Real.sinh r + B * Real.cosh r)| ≤ A * (|r| * (143 / 10 ^ 10)) + |B| * (13 / 10 ^ 10) + A / 2 ^ 49) :
    |y - Real.sinh X| ≤ 1 / 2 ^ 25 * |Real.sinh X| := by
  obtain ⟨a1, a2, a3, a4⟩ := pow_real n hA hB
  obtain ⟨m1, -⟩ := move_real (r := r) a2 hz hd
  rw [← (a4 z).1, ← hX] at m1
  have t := abs_add_le (y - (A * Real.sinh r + B * Real.cosh r)) (A * Real.sinh r + B * Real.cosh r - Real.sinh X)
  rw [sub_add_sub_cancel] at t
  have hr : |r| ≤ |z| + 1 / 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub r z; linarith only [this, hd]
  rcases a3 with ⟨h0, hA1, hB0⟩ | h6
  · have hs : |X| ≤ |Real.sinh X| := by rw [Real.abs_sinh]; exact Real.self_le_sinh_iff.2 (abs_nonneg X)
    rw [hX, h0, Int.cast_zero, zero_mul, zero_add] at hl hs
    rw [hA1, hB0, abs_zero] at hy
    rw [hA1, hB0] at m1 t
    simp only [hX, h0, Int.cast_zero, zero_mul, zero_add] at m1 t ⊢
    norm_num at hy m1 hr t ⊢; linarith only [t, hy, m1, hr, hs, hl]
  · obtain ⟨s1, s2, -⟩ := small_real (hz.trans (by norm_num))
    have hS : 2459 / 10000 * A ≤ |Real.sinh X| := by
      have h1 : |Real.sinh X| ≥ |B * Real.cosh z| - |A * Real.sinh z| := by
        rw [hX, (a4 z).1]
        have := abs_sub_abs_le_abs_sub (B * Real.cosh z) (-(A * Real.sinh z))
        rw [abs_neg, sub_neg_eq_add, add_comm (B * Real.cosh z)] at this
        exact this
      rw [abs_mul, abs_mul, abs_of_nonneg (by linarith only [a1] : 0 ≤ A), abs_of_nonneg (by linarith only [s2] : 0 ≤ Real.cosh z)] at h1
      have h2 := mul_le_mul_of_nonneg_left s2 (abs_nonneg B)
      have h3 := mul_le_mul_of_nonneg_left s1 (by linarith only [a1] : 0 ≤ A)
      linarith only [h1, h2, h3, h6]
    have hr' : |r| ≤ 3468 / 10000 := by norm_num at hr ⊢; linarith only [hr, hz]
    have h4 := mul_le_mul_of_nonneg_left hr' (by linarith only [a1] : 0 ≤ A)
    norm_num at hy m1 ⊢; linarith only [t, hy, m1, hS, h4, a2, a1]

/-- **`cosh`'s kernel** is within `2^-25` of `cosh X`, relatively. -/
theorem cosh_rel {n : ℤ} {A B X z r y : ℝ} (hA : A = 2 ^ (n - 1) + 2 ^ (-n - 1)) (hB : B = 2 ^ (n - 1) - 2 ^ (-n - 1))
    (hX : X = n * Real.log 2 + z) (hz : |z| ≤ 3467 / 10000) (hd : |r - z| ≤ 1 / 2 ^ 46)
    (hy : |y - (A * Real.cosh r + B * Real.sinh r)| ≤ A * (14 / 10 ^ 10) + |B| * (|r| * (143 / 10 ^ 10)) + A / 2 ^ 49) :
    |y - Real.cosh X| ≤ 1 / 2 ^ 25 * |Real.cosh X| := by
  obtain ⟨a1, a2, -, a4⟩ := pow_real n hA hB
  obtain ⟨-, m1⟩ := move_real (r := r) a2 hz hd
  rw [← (a4 z).2, ← hX] at m1
  have t := abs_add_le (y - (A * Real.cosh r + B * Real.sinh r)) (A * Real.cosh r + B * Real.sinh r - Real.cosh X)
  rw [sub_add_sub_cancel] at t
  have hr : |r| ≤ |z| + 1 / 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub r z; linarith only [this, hd]
  obtain ⟨s1, s2, -⟩ := small_real (hz.trans (by norm_num))
  have hA0 : 0 ≤ A := by linarith only [a1]
  have hS : 6459 / 10000 * A ≤ |Real.cosh X| := by
    rw [abs_of_pos (Real.cosh_pos X), hX, (a4 z).2]
    have h1 := mul_le_mul_of_nonneg_left s2 hA0
    have h2 : |B * Real.sinh z| ≤ A * (3541 / 10000) := by
      rw [abs_mul]; exact mul_le_mul a2 s1 (abs_nonneg _) hA0
    have h3 := (abs_le.1 h2).1
    linarith only [h1, h3]
  have hr' : |r| ≤ 3468 / 10000 := by norm_num at hr ⊢; linarith only [hr, hz]
  have h4 : |B| * |r| ≤ A * (3468 / 10000) := mul_le_mul a2 hr' (abs_nonneg _) hA0
  norm_num at hy m1 ⊢; linarith only [t, hy, m1, hS, h4, a1]

end Mathri.Sinh.Sel
