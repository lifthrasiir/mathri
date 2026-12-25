/-
The errors of complex arithmetic in binary64, in the modulus: the product `cmF` errs by at most
`5/2·2^-53` of the product of the moduli (`cm_err`), the sum by `2^-53` of its modulus (`cadd_err`).
`Rl w v k`: `w` is within `k·2^-53`, relatively, of `v`.
-/
module

public import Mathri.Complex.Norm
public import Mathri.Complex.Log.F64.Sum5
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Complex.Tgamma

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val)
open Mathri.Complex.Log (rn_err halfSub halfSub_facts)

set_option exponentiation.threshold 2000

/-! ## Moduli -/

theorem norm_le_of_sq {z : ℂ} {B : ℝ} (hB : 0 ≤ B) (h : z.re * z.re + z.im * z.im ≤ B ^ 2) :
    ‖z‖ ≤ B := by
  refine abs_le_of_sq_le_sq' ?_ hB |>.2
  rwa [Complex.sq_norm, Complex.normSq_apply]

/-- Two parts of at most `c` more than `k` times those of `w`. -/
theorem norm_parts {z w : ℂ} {c k : ℝ} (hc : 0 ≤ c) (hk : 0 ≤ k) (h1 : |z.re| ≤ c + k * |w.re|)
    (h2 : |z.im| ≤ c + k * |w.im|) : ‖z‖ ≤ 3 / 2 * c + k * ‖w‖ := by
  have hw := norm_nonneg w
  refine norm_le_of_sq (by positivity) ?_
  have a := mul_self_le_mul_self (abs_nonneg _) h1
  have b := mul_self_le_mul_self (abs_nonneg _) h2
  rw [abs_mul_abs_self] at a b
  have eW := Complex.sq_norm w
  rw [Complex.normSq_apply, ← abs_mul_abs_self w.re, ← abs_mul_abs_self w.im] at eW
  have hs : |w.re| + |w.im| ≤ 3 / 2 * ‖w‖ := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [mul_pow, eW]
    linarith only [sq_nonneg (|w.re| - |w.im|), mul_self_nonneg |w.re|, mul_self_nonneg |w.im|]
  have h3 := mul_le_mul_of_nonneg_left hs (mul_nonneg hc hk)
  have h4 : k ^ 2 * ‖w‖ ^ 2 = k ^ 2 * (|w.re| * |w.re| + |w.im| * |w.im|) := by rw [eW]
  linarith only [a, b, h3, h4, mul_self_nonneg c]

theorem norm_parts' {z : ℂ} {c : ℝ} (h1 : |z.re| ≤ c) (h2 : |z.im| ≤ c) : ‖z‖ ≤ 3 / 2 * c := by
  have := norm_parts (w := 0) (k := 0) ((abs_nonneg _).trans h1) le_rfl (by simpa using h1)
    (by simpa using h2)
  simpa using this

/-- `|a p| + |b q| ≤ |(a, b)|·|(p, q)|`. -/
theorem dot_le (w l : ℂ) : |w.re * l.re| + |w.im * l.im| ≤ ‖w‖ * ‖l‖ ∧
    |w.re * l.im| + |w.im * l.re| ≤ ‖w‖ * ‖l‖ := by
  have key : ∀ a b p q : ℝ, |a * p| + |b * q| ≤ ‖(⟨a, b⟩ : ℂ)‖ * ‖(⟨p, q⟩ : ℂ)‖ := by
    intro a b p q
    have h := Complex.abs_re_le_norm ((⟨|a|, |b|⟩ : ℂ) * ⟨|p|, -|q|⟩)
    rw [norm_mul] at h
    have e : ∀ s t s' t' : ℝ, s' * s' = s * s → t' * t' = t * t → ‖(⟨s', t'⟩ : ℂ)‖ = ‖(⟨s, t⟩ : ℂ)‖ := by
      intro s t s' t' h1 h2
      rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_mk, h1, h2]
    rw [e a b _ _ (abs_mul_abs_self a) (abs_mul_abs_self b),
      e p q _ _ (abs_mul_abs_self p) (by rw [neg_mul_neg, abs_mul_abs_self]), Complex.mul_re] at h
    refine le_trans (le_of_eq ?_) ((le_abs_self _).trans h)
    simp only [abs_mul, mul_neg, sub_neg_eq_add]
  refine ⟨key w.re w.im l.re l.im, ?_⟩
  have := key w.re w.im l.im l.re
  have e : ‖(⟨l.im, l.re⟩ : ℂ)‖ = ‖l‖ := by
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_apply, add_comm]
  rwa [e] at this

/-! ## The operations -/

/-- The product. -/
def cmF (a b : Binary64 × Binary64) : Binary64 × Binary64 :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Both parts are finite. -/
def Fin2 (w : Binary64 × Binary64) : Prop := Fin64 w.1 ∧ Fin64 w.2

private theorem prod1 {A B : Binary64} (fA : Fin64 A) (fB : Fin64 B)
    (h : |val A * val B| ≤ 2 ^ 1000) : Fin64 (A * B) ∧
      |val (A * B) - val A * val B| ≤ 1 / 2 ^ 53 * |val A * val B| + halfSub ∧
      |val (A * B)| ≤ 2 ^ 1001 := by
  have f := F64.mul_fin fA fB (h.trans (by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have r := rn_err (val A * val B)
  rw [← F64.mul_val f] at r
  refine ⟨f, r, ?_⟩
  have := abs_sub_abs_le_abs_sub (val (A * B)) (val A * val B)
  have s : halfSub ≤ 1 := halfSub_facts.2.1.trans (by norm_num)
  have b : (2 : ℝ) ^ 1001 = 2 * 2 ^ 1000 := by rw [pow_succ']
  have b1 : (4 : ℝ) ≤ 2 ^ 1000 := le_trans (by norm_num) (pow_le_pow_right₀ (by norm_num) (by norm_num : 2 ≤ 1000))
  rw [b]
  generalize (2 : ℝ) ^ 1000 = M at h b1 ⊢
  linarith only [this, r, h, s, b1]

private theorem sum1 {X Y x y S : ℝ} {v : ℝ}
    (hX : |X - x| ≤ 1 / 2 ^ 53 * |x| + halfSub) (hY : |Y - y| ≤ 1 / 2 ^ 53 * |y| + halfSub)
    (hS : |x| + |y| ≤ S) (hv : |v - (X + Y)| ≤ 1 / 2 ^ 53 * |X + Y| + halfSub) :
    |v - (x + y)| ≤ (1002 / 1000 * (1 / 2 ^ 53) * S + 4 * halfSub) + 1 / 2 ^ 53 * |x + y| := by
  have c1 := abs_add_le (X - x) (Y - y)
  rw [show X - x + (Y - y) = X + Y - (x + y) by ring] at c1
  have c2 := abs_sub_abs_le_abs_sub (X + Y) (x + y)
  have c4 := abs_sub_le v (X + Y) (x + y)
  have s := halfSub_facts.1
  linarith only [hX, hY, hS, hv, c1, c2, c4, s, abs_nonneg x, abs_nonneg y]

theorem cm_err {a b : Binary64 × Binary64} (fa : Fin2 a) (fb : Fin2 b)
    (h : ‖c64 a‖ * ‖c64 b‖ ≤ 2 ^ 1000) : Fin2 (cmF a b) ∧ ‖c64 (cmF a b) - c64 a * c64 b‖ ≤
      251 / 100 * (1 / 2 ^ 53) * (‖c64 a‖ * ‖c64 b‖) + 6 * halfSub := by
  obtain ⟨k1, k2⟩ := dot_le (c64 a) (c64 b)
  change |val a.1 * val b.1| + |val a.2 * val b.2| ≤ _ at k1
  change |val a.1 * val b.2| + |val a.2 * val b.1| ≤ _ at k2
  have p1 := abs_nonneg (val a.1 * val b.1)
  have p2 := abs_nonneg (val a.2 * val b.2)
  have p3 := abs_nonneg (val a.1 * val b.2)
  have p4 := abs_nonneg (val a.2 * val b.1)
  obtain ⟨f1, e1, b1⟩ := prod1 fa.1 fb.1 ((le_add_of_nonneg_right p2).trans (k1.trans h))
  obtain ⟨f2, e2, b2⟩ := prod1 fa.2 fb.2 ((le_add_of_nonneg_left p1).trans (k1.trans h))
  obtain ⟨f3, e3, b3⟩ := prod1 fa.1 fb.2 ((le_add_of_nonneg_right p4).trans (k2.trans h))
  obtain ⟨f4, e4, b4⟩ := prod1 fa.2 fb.1 ((le_add_of_nonneg_left p3).trans (k2.trans h))
  have big : (2 : ℝ) ^ 1001 + 2 ^ 1001 ≤ 2 ^ (1023 : ℤ) := by
    rw [← two_mul, ← pow_succ', ← zpow_natCast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g1 := F64.sub_fin f1 f2 ((abs_sub _ _).trans ((add_le_add b1 b2).trans big))
  have g2 := F64.add_fin f3 f4 ((abs_add_le _ _).trans ((add_le_add b3 b4).trans big))
  refine ⟨⟨g1, g2⟩, ?_⟩
  have r1 := rn_err (val (a.1 * b.1) - val (a.2 * b.2))
  rw [← F64.sub_val g1] at r1
  have r2 := rn_err (val (a.1 * b.2) + val (a.2 * b.1))
  rw [← F64.add_val g2] at r2
  have hN := norm_nonneg (c64 a * c64 b)
  rw [norm_mul] at hN
  have s := halfSub_facts.1
  have t1 : |-val (a.2 * b.2) - -(val a.2 * val b.2)| ≤
      1 / 2 ^ 53 * |-(val a.2 * val b.2)| + halfSub := by
    rw [abs_neg, neg_sub_neg, abs_sub_comm]; exact e2
  rw [sub_eq_add_neg] at r1
  have m1 := sum1 (S := ‖c64 a‖ * ‖c64 b‖) e1 t1 (by rw [abs_neg]; exact k1) r1
  have m2 := sum1 e3 e4 k2 r2
  have := norm_parts (z := c64 (cmF a b) - c64 a * c64 b) (w := c64 a * c64 b)
    (c := 1002 / 1000 * (1 / 2 ^ 53) * (‖c64 a‖ * ‖c64 b‖) + 4 * halfSub) (k := 1 / 2 ^ 53)
    (by positivity) (by positivity)
    (by rw [Complex.sub_re, Complex.mul_re, sub_eq_add_neg (_ * _)]; exact m1)
    (by rw [Complex.sub_im, Complex.mul_im]; exact m2)
  rw [norm_mul] at this
  linarith only [this, hN]

theorem cadd_err {a b : Binary64 × Binary64} (fa : Fin2 a) (fb : Fin2 b)
    (h : ‖c64 a + c64 b‖ ≤ 2 ^ 1000) : Fin2 (a.1 + b.1, a.2 + b.2) ∧
      ‖c64 (a.1 + b.1, a.2 + b.2) - (c64 a + c64 b)‖ ≤
        1 / 2 ^ 53 * ‖c64 a + c64 b‖ + 2 * halfSub := by
  have big : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g1 := F64.add_fin fa.1 fb.1 ((Complex.abs_re_le_norm (c64 a + c64 b)).trans (h.trans big))
  have g2 := F64.add_fin fa.2 fb.2 ((Complex.abs_im_le_norm (c64 a + c64 b)).trans (h.trans big))
  refine ⟨⟨g1, g2⟩, ?_⟩
  have r1 := rn_err (val a.1 + val b.1)
  rw [← F64.add_val g1] at r1
  have r2 := rn_err (val a.2 + val b.2)
  rw [← F64.add_val g2] at r2
  have s := halfSub_facts.1
  have := norm_parts (z := c64 (a.1 + b.1, a.2 + b.2) - (c64 a + c64 b)) (w := c64 a + c64 b)
    (c := halfSub) (k := 1 / 2 ^ 53) s.le (by positivity) (r1.trans (le_of_eq (add_comm _ _)))
    (r2.trans (le_of_eq (add_comm _ _)))
  linarith only [this, s]

theorem c64_neg {b : Binary64 × Binary64} (fb : Fin2 b) :
    Fin2 (-b.1, -b.2) ∧ c64 (-b.1, -b.2) = -c64 b :=
  ⟨⟨F64.neg_fin fb.1, F64.neg_fin fb.2⟩, Complex.ext (F64.val_neg fb.1) (F64.val_neg fb.2)⟩

theorem csub_err {a b : Binary64 × Binary64} (fa : Fin2 a) (fb : Fin2 b)
    (h : ‖c64 a - c64 b‖ ≤ 2 ^ 1000) : Fin2 (a.1 - b.1, a.2 - b.2) ∧
      ‖c64 (a.1 - b.1, a.2 - b.2) - (c64 a - c64 b)‖ ≤
        1 / 2 ^ 53 * ‖c64 a - c64 b‖ + 2 * halfSub := by
  have big : (2 : ℝ) ^ 1000 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have g1 := F64.sub_fin fa.1 fb.1 ((Complex.abs_re_le_norm (c64 a - c64 b)).trans (h.trans big))
  have g2 := F64.sub_fin fa.2 fb.2 ((Complex.abs_im_le_norm (c64 a - c64 b)).trans (h.trans big))
  refine ⟨⟨g1, g2⟩, ?_⟩
  have r1 := rn_err (val a.1 - val b.1)
  rw [← F64.sub_val g1] at r1
  have r2 := rn_err (val a.2 - val b.2)
  rw [← F64.sub_val g2] at r2
  have s := halfSub_facts.1
  have := norm_parts (z := c64 (a.1 - b.1, a.2 - b.2) - (c64 a - c64 b)) (w := c64 a - c64 b)
    (c := halfSub) (k := 1 / 2 ^ 53) s.le (by positivity) (r1.trans (le_of_eq (add_comm _ _)))
    (r2.trans (le_of_eq (add_comm _ _)))
  linarith only [this, s]

/-! ## Relative errors -/

/-- `w` is within `k·2^-53·|v|` of `v`. -/
def Rl (w : Binary64 × Binary64) (v : ℂ) (k : ℝ) : Prop :=
  Fin2 w ∧ ‖c64 w - v‖ ≤ k * (1 / 2 ^ 53) * ‖v‖

/-- A modulus far from the ends of the range. -/
def Mid (N : ℝ) : Prop := 1 / 2 ^ 900 ≤ N ∧ N ≤ 2 ^ 900

theorem Rl.mono {w : Binary64 × Binary64} {v : ℂ} {j k : ℝ} (h : Rl w v j) (hk : j ≤ k) :
    Rl w v k := ⟨h.1, h.2.trans (by gcongr)⟩

theorem Rl.exact {w : Binary64 × Binary64} (h : Fin2 w) : Rl w (c64 w) 0 := ⟨h, by simp⟩

theorem Rl.norm_le {w : Binary64 × Binary64} {v : ℂ} {k : ℝ} (h : Rl w v k) :
    ‖c64 w‖ ≤ (1 + k * (1 / 2 ^ 53)) * ‖v‖ := by
  have := norm_sub_norm_le (c64 w) v
  linarith only [this, h.2]

theorem mid_tiny {N : ℝ} (h : Mid N) : 0 < N ∧ halfSub ≤ 1 / 2 ^ 70 * N ∧ N ≤ 2 ^ 999 := by
  have h1 : 0 < N := lt_of_lt_of_le (by positivity) h.1
  refine ⟨h1, ?_, h.2.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))⟩
  refine halfSub_facts.2.1.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h.1 (by positivity)))
  rw [one_div_mul_one_div, ← pow_add]
  exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

theorem Rl.mul {a b : Binary64 × Binary64} {v w : ℂ} {j k l : ℝ} (ha : Rl a v j) (hb : Rl b w k)
    (hj : 0 ≤ j) (hk : 0 ≤ k) (hj' : j ≤ 2 ^ 11) (hk' : k ≤ 2 ^ 11) (hN : Mid (‖v‖ * ‖w‖))
    (hl : j + k + 2512 / 1000 ≤ l) : Rl (cmF a b) (v * w) l := by
  refine Rl.mono ?_ hl
  obtain ⟨n0, t, n1⟩ := mid_tiny hN
  have v0 := norm_nonneg v
  have w0 := norm_nonneg w
  have a1 := ha.norm_le
  have b1 := hb.norm_le
  have q1 : j * (1 / 2 ^ 53) ≤ 1 / 2 ^ 42 := by norm_num at hj' ⊢; linarith only [hj']
  have q2 : k * (1 / 2 ^ 53) ≤ 1 / 2 ^ 42 := by norm_num at hk' ⊢; linarith only [hk']
  have p1 := mul_le_mul a1 b1 (norm_nonneg _) (by positivity)
  have q : (1 + j * (1 / 2 ^ 53)) * (1 + k * (1 / 2 ^ 53)) ≤ 1 + 1 / 2 ^ 40 := by
    refine (mul_le_mul (add_le_add_right q1 1) (add_le_add_right q2 1) (by positivity)
      (by positivity)).trans (by norm_num)
  have p2 : ‖c64 a‖ * ‖c64 b‖ ≤ (1 + 1 / 2 ^ 40) * (‖v‖ * ‖w‖) := by
    refine p1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right q n0.le)); ring
  have M : (2 : ℝ) ^ 1000 = 2 * 2 ^ 999 := by rw [← pow_succ']
  obtain ⟨f, e⟩ := cm_err ha.1 hb.1 (by
    rw [M]; generalize (2 : ℝ) ^ 999 = M at n1 ⊢; linarith only [p2, n1, n0])
  refine ⟨f, ?_⟩
  have i : c64 a * c64 b - v * w = c64 a * (c64 b - w) + (c64 a - v) * w := by ring
  have e1 : ‖c64 a * c64 b - v * w‖ ≤ (j + k + 1 / 1000) * (1 / 2 ^ 53) * (‖v‖ * ‖w‖) := by
    rw [i]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have c1 := mul_le_mul a1 hb.2 (norm_nonneg _) (by positivity)
    have c2 := mul_le_mul_of_nonneg_right ha.2 w0
    have c3 : (j * (1 / 2 ^ 53)) * k ≤ 1 / 1000 := by
      refine (mul_le_mul q1 hk' hk (by positivity)).trans (by norm_num)
    have c4 := mul_le_mul_of_nonneg_right c3 (show 0 ≤ 1 / 2 ^ 53 * (‖v‖ * ‖w‖) by positivity)
    linarith only [c1, c2, c4]
  have := norm_sub_le_norm_sub_add_norm_sub (c64 (cmF a b)) (c64 a * c64 b) (v * w)
  rw [norm_mul v w]
  linarith only [this, e, e1, p2, t, n0]

end Mathri.Complex.Tgamma
