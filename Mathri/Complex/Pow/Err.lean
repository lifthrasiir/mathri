/-
The errors of `exp(w·ℓ)` for a `w` and an `ℓ` known to a few `2^-53`: the products and sums of
`w·ℓ` (`dot_near`), the exponential of a perturbed exponent (`exp_near`), and the whole in ulps of the
modulus (`exp_nclose`).
-/
module

public import Mathri.Complex.Norm
import Mathri.Complex.Log.F64.Sum5
import Mathri.F64.Ops
import Mathlib.Analysis.Complex.Exponential

@[expose] public section

namespace Mathri.Complex.Pow

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val)
open Mathri.Complex.Log (rn_err halfSub halfSub_facts)

set_option exponentiation.threshold 2000

/-! ## The modulus -/

/-- `e^T` for a `T` near `t`. -/
private theorem exp_near {t T : ℂ} (h : ‖T - t‖ ≤ 1 / 2 ^ 8) :
    ‖Complex.exp T - Complex.exp t‖ ≤ ‖Complex.exp t‖ * (‖T - t‖ * (1 + 1 / 2 ^ 8)) := by
  have e : Complex.exp T - Complex.exp t = Complex.exp t * (Complex.exp (T - t) - 1) := by
    rw [mul_sub, ← Complex.exp_add, mul_one, add_sub_cancel]
  rw [e, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have h1 := Complex.norm_exp_sub_one_sub_id_le (h.trans (by norm_num))
  have h2 := norm_add_le (Complex.exp (T - t) - 1 - (T - t)) (T - t)
  rw [sub_add_cancel] at h2
  have h3 := mul_le_mul_of_nonneg_left h (norm_nonneg (T - t))
  rw [← pow_two] at h3
  linarith only [h1, h2, h3]

private theorem ulp_zero : F64.ulp 0 ≤ 2 ^ (-1074 : ℤ) := by
  have h4 := F64.halfUlp_le 0
  rw [abs_zero, mul_zero, zero_add] at h4
  have h5 : Model.halfUlpAt F64.fmt 0 = F64.ulp 0 / 2 := by
    unfold Model.halfUlpAt F64.ulp; ring
  have h6 : F64.η = 2 ^ (-1074 : ℤ) / 2 := by
    unfold F64.η
    rw [show (-1075 : ℤ) = -1074 - 1 by norm_num, zpow_sub_one₀ (by norm_num), div_eq_mul_inv]
  rw [h5, h6] at h4
  exact (div_le_div_iff_of_pos_right (by norm_num)).1 h4

/-- The ulp of a part of a value of modulus at most `2N`. -/
private theorem ulp_two {a N : ℝ} (h : |a| ≤ 2 * |N|) : F64.ulp a ≤ 2 * F64.ulp N := by
  obtain ⟨c, hc, h1, h2, -⟩ := F64.ulp_spec N
  rw [h1]
  by_cases ha : a = 0
  · rw [ha]
    refine ulp_zero.trans ((zpow_le_zpow_right₀ (by norm_num) hc).trans ?_)
    have : (0 : ℝ) < 2 ^ c := by positivity
    linarith only [this]
  · refine (F64.ulp_le_of_lt ha (E := c + 54) (by omega) ?_).trans (le_of_eq ?_)
    · refine h.trans_lt ?_
      rw [show c + 54 = 1 + (c + 53) by ring, zpow_add₀ (by norm_num), zpow_one]
      linarith only [h2]
    · rw [show c + 54 - 53 = 1 + c by ring, zpow_add₀ (by norm_num), zpow_one]

private theorem within_of_close {z : Binary64} {r' r D E : ℝ} (h : F64.Close64 z r' 3)
    (hD : |r' - r| ≤ D) (hE : 8 * F64.ulp r' + D ≤ E) : Within64 z r E := by
  have e8 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
  obtain ⟨d1, d2⟩ := abs_le.1 hD
  rcases h with ⟨f, h⟩ | ⟨rfl, h⟩
  · rw [e8] at h
    refine .inl ⟨f, ?_⟩
    have := abs_sub_le (val z) r' r
    linarith only [this, h, hD, hE]
  · rw [e8] at h
    unfold F64.infOf64
    by_cases h0 : r' < 0
    · rw [ite_eq_left h0]
      rw [abs_of_neg h0] at h
      exact .inr (.inr ⟨rfl, by linarith only [h, d1, hE]⟩)
    · rw [ite_eq_right h0]
      rw [abs_of_nonneg (not_lt.1 h0)] at h
      exact .inr (.inl ⟨rfl, by linarith only [h, d2, hE]⟩)

/-- Two parts of at most `m` are a modulus of at most `3/2 m`. -/
private theorem norm_le_parts {z : ℂ} {m : ℝ} (h1 : |z.re| ≤ m) (h2 : |z.im| ≤ m) :
    ‖z‖ ≤ 3 / 2 * m := by
  have hm : 0 ≤ m := (abs_nonneg _).trans h1
  refine abs_le_of_sq_le_sq' ?_ (by linarith only [hm]) |>.2
  rw [Complex.sq_norm, Complex.normSq_apply]
  have a := mul_self_le_mul_self (abs_nonneg _) h1
  have b := mul_self_le_mul_self (abs_nonneg _) h2
  rw [abs_mul_abs_self] at a b
  have := mul_self_nonneg m
  linarith only [a, b, this]

/-- **The result**: the parts of `cexp(T)`, for a `T` within `m` of `t` in each part. -/
theorem exp_nclose {w : Binary64 × Binary64} {t T : ℂ} {κ : ℝ} (h0 : 0 ≤ κ) (hκ : κ ≤ 2 ^ 40)
    (h1 : |T.re - t.re| ≤ 192 / 10 * (1 / 2 ^ 53) * κ + 1 / 2 ^ 70)
    (h2 : |T.im - t.im| ≤ 192 / 10 * (1 / 2 ^ 53) * κ + 1 / 2 ^ 70)
    (hw : CClose64 w (Complex.exp T) 3) : NClose64 w (Complex.exp t) (32 * (1 + κ)) := by
  have hδ := norm_le_parts (z := T - t) h1 h2
  have hδ' : ‖T - t‖ ≤ 1 / 2 ^ 8 := by norm_num at hκ hδ ⊢; linarith only [hκ, hδ]
  have hE := exp_near hδ'
  set N := ‖Complex.exp t‖ with hN
  have hN0 : 0 ≤ N := norm_nonneg _
  have hU : N ≤ 2 ^ 53 * F64.ulp N := by
    obtain ⟨c, -, e, h, -⟩ := F64.ulp_spec N
    rw [abs_of_nonneg hN0, zpow_add₀ (by norm_num)] at h
    rw [e]; norm_num at h ⊢; linarith only [h]
  have hU0 := ulp64_nonneg N
  -- the error of the exponent
  have hD : ‖Complex.exp T - Complex.exp t‖ ≤ (1 + 32 * κ) * F64.ulp N := by
    have a : ‖T - t‖ * (1 + 1 / 2 ^ 8) ≤ (1 + 32 * κ) * (1 / 2 ^ 53) := by
      norm_num at hδ ⊢; linarith only [hδ, h0]
    have b := mul_le_mul hU a (by positivity) (by positivity)
    refine hE.trans (b.trans (le_of_eq ?_))
    ring
  have hN2 : ‖Complex.exp T‖ ≤ 2 * |N| := by
    have a := norm_sub_norm_le (Complex.exp T) (Complex.exp t)
    have b : ‖T - t‖ * (1 + 1 / 2 ^ 8) ≤ 1 := by norm_num at hδ' ⊢; linarith only [hδ']
    have c := mul_le_mul_of_nonneg_left b hN0
    rw [abs_of_nonneg hN0]; linarith only [a, c, hE]
  have hfin : ∀ {r' : ℝ}, |r'| ≤ ‖Complex.exp T‖ →
      8 * F64.ulp r' + (1 + 32 * κ) * F64.ulp N ≤ 32 * (1 + κ) * F64.ulp N := by
    intro r' h
    have := ulp_two (h.trans hN2)
    linarith only [this, hU0]
  exact ⟨within_of_close hw.1 (((Complex.abs_re_le_norm (Complex.exp T - Complex.exp t))).trans hD)
      (hfin (Complex.abs_re_le_norm _)),
    within_of_close hw.2 (((Complex.abs_im_le_norm (Complex.exp T - Complex.exp t))).trans hD)
      (hfin (Complex.abs_im_le_norm _))⟩

/-! ## The products -/

/-- One product. -/
private theorem mul_near {A P : Binary64} {a p η : ℝ} (fA : Fin64 A) (fP : Fin64 P) (hη : 0 ≤ η)
    (hA : |val A - a| ≤ 1 / 2 ^ 53 * |a|) (hP : |val P - p| ≤ 16 * (1 / 2 ^ 53) * |p| + η)
    (h1 : |a * p| ≤ 2 ^ 40) (h2 : |a| * η ≤ 1) :
    Fin64 (A * P) ∧ |val (A * P) - a * p| ≤
      181 / 10 * (1 / 2 ^ 53) * |a * p| + 3 * (|a| * η) + halfSub := by
  have e : val A * val P - a * p = val A * (val P - p) + (val A - a) * p := by ring
  have hA' : |val A| ≤ (1 + 1 / 2 ^ 53) * |a| := by
    have := abs_sub_abs_le_abs_sub (val A) a
    linarith only [this, hA]
  have b1 := mul_le_mul hA' hP (abs_nonneg _) (by positivity)
  have b2 := mul_le_mul_of_nonneg_right hA (abs_nonneg p)
  have b3 := abs_add_le (val A * (val P - p)) ((val A - a) * p)
  rw [← e, abs_mul (val A), abs_mul (val A - a)] at b3
  have p0 := abs_nonneg (a * p)
  have q0 := mul_nonneg (abs_nonneg a) hη
  rw [abs_mul] at p0 h1 ⊢
  have b4 : |val A * val P - a * p| ≤ 1701 / 100 * (1 / 2 ^ 53) * (|a| * |p|) + 2 * (|a| * η) := by
    linarith only [b1, b2, b3, p0, q0]
  have b5 := abs_sub_abs_le_abs_sub (val A * val P) (a * p)
  rw [abs_mul a p] at b5
  have f := F64.mul_fin fA fP (by
    have big : (2 : ℝ) ^ 42 ≤ 2 ^ (1023 : ℤ) := by norm_num
    norm_num at h1 b4 b5 big ⊢; linarith only [h1, b4, b5, h2, big, p0])
  refine ⟨f, ?_⟩
  have r := rn_err (val A * val P)
  rw [← F64.mul_val f] at r
  have := abs_sub_le (val (A * P)) (val A * val P) (a * p)
  linarith only [this, r, b4, b5, p0, q0]

/-- `±a p ± b q` as computed, one sign. -/
private theorem sum_near {X Y : ℝ} {a b p q η v : ℝ} (hη : 0 ≤ η)
    (hX : |X - a * p| ≤ 181 / 10 * (1 / 2 ^ 53) * |a * p| + 3 * (|a| * η) + halfSub)
    (hY : |Y - b * q| ≤ 181 / 10 * (1 / 2 ^ 53) * |b * q| + 3 * (|b| * η) + halfSub)
    (hv : |v - (X + Y)| ≤ 1 / 2 ^ 53 * |X + Y| + halfSub) {κ : ℝ}
    (hκ : |a * p| + |b * q| ≤ κ) (h1 : (|a| + |b|) * η ≤ 1 / 2 ^ 80) :
    |v - (a * p + b * q)| ≤ 192 / 10 * (1 / 2 ^ 53) * κ + 1 / 2 ^ 70 := by
  have e : X + Y - (a * p + b * q) = (X - a * p) + (Y - b * q) := by ring
  have c1 := abs_add_le (X - a * p) (Y - b * q)
  rw [← e] at c1
  have c2 := abs_sub_abs_le_abs_sub (X + Y) (a * p + b * q)
  have c3 := abs_add_le (a * p) (b * q)
  have c4 := abs_sub_le v (X + Y) (a * p + b * q)
  have s := halfSub_facts.2.1
  have s' : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 := by norm_num
  have p0 := abs_nonneg (a * p)
  have q0 := abs_nonneg (b * q)
  have η0 := mul_nonneg (add_nonneg (abs_nonneg a) (abs_nonneg b)) hη
  linarith only [hX, hY, hv, hκ, h1, c1, c2, c3, c4, s, s', p0, q0, η0]

/-- `|a p| + |b q| ≤ |(a, b)|·|(p, q)|`. -/
private theorem dot_le (w l : ℂ) :
    |w.re * l.re| + |w.im * l.im| ≤ ‖w‖ * ‖l‖ ∧ |w.re * l.im| + |w.im * l.re| ≤ ‖w‖ * ‖l‖ := by
  have key : ∀ a b p q A L : ℝ, 0 ≤ A → 0 ≤ L → A ^ 2 = a * a + b * b → L ^ 2 = p * p + q * q →
      |a * p| + |b * q| ≤ A * L := by
    intro a b p q A L hA hL eA eL
    refine abs_le_of_sq_le_sq' ?_ (mul_nonneg hA hL) |>.2
    rw [mul_pow, eA, eL, abs_mul, abs_mul]
    have h := sq_nonneg (|a| * |q| - |b| * |p|)
    have a1 := abs_mul_abs_self a
    have b1 := abs_mul_abs_self b
    have p1 := abs_mul_abs_self p
    have q1 := abs_mul_abs_self q
    rw [← a1, ← b1, ← p1, ← q1]
    linarith only [h]
  have eW := Complex.sq_norm w
  have eL := Complex.sq_norm l
  rw [Complex.normSq_apply] at eW eL
  exact ⟨key _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) eW eL,
    key _ _ _ _ _ _ (norm_nonneg _) (norm_nonneg _) eW (by rw [eL, add_comm])⟩

/-- **`w·ℓ` in binary64**: `A + iB` near `w`, `P + iQ` near `l`. -/
theorem dot_near {A B P Q : Binary64} {w l : ℂ} {η : ℝ} (fA : Fin64 A) (fB : Fin64 B)
    (fP : Fin64 P) (fQ : Fin64 Q) (hη : 0 ≤ η)
    (hA : |val A - w.re| ≤ 1 / 2 ^ 53 * |w.re|) (hB : |val B - w.im| ≤ 1 / 2 ^ 53 * |w.im|)
    (hP : |val P - l.re| ≤ 16 * (1 / 2 ^ 53) * |l.re| + η)
    (hQ : |val Q - l.im| ≤ 16 * (1 / 2 ^ 53) * |l.im| + η)
    (hκ : ‖w‖ * ‖l‖ ≤ 2 ^ 40) (h1 : ‖w‖ * η ≤ 1 / 2 ^ 90) :
    Fin64 (A * P - B * Q) ∧ Fin64 (A * Q + B * P) ∧
      |val (A * P - B * Q) - (w * l).re| ≤ 192 / 10 * (1 / 2 ^ 53) * (‖w‖ * ‖l‖) + 1 / 2 ^ 70 ∧
      |val (A * Q + B * P) - (w * l).im| ≤ 192 / 10 * (1 / 2 ^ 53) * (‖w‖ * ‖l‖) + 1 / 2 ^ 70 := by
  obtain ⟨k1, k2⟩ := dot_le w l
  have wr := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm w) hη
  have wi := mul_le_mul_of_nonneg_right (Complex.abs_im_le_norm w) hη
  have hs : (|w.re| + |w.im|) * η ≤ 1 / 2 ^ 80 := by
    norm_num at h1 ⊢; linarith only [h1, wr, wi]
  have hr : |w.re| * η ≤ 1 := by norm_num at h1; linarith only [h1, wr]
  have hi : |w.im| * η ≤ 1 := by norm_num at h1; linarith only [h1, wi]
  have n1 := abs_nonneg (w.re * l.re)
  have n2 := abs_nonneg (w.im * l.im)
  have n3 := abs_nonneg (w.re * l.im)
  have n4 := abs_nonneg (w.im * l.re)
  obtain ⟨f1, m1⟩ := mul_near fA fP hη hA hP (by linarith only [k1, hκ, n2]) hr
  obtain ⟨f2, m2⟩ := mul_near fB fQ hη hB hQ (by linarith only [k1, hκ, n1]) hi
  obtain ⟨f3, m3⟩ := mul_near fA fQ hη hA hQ (by linarith only [k2, hκ, n4]) hr
  obtain ⟨f4, m4⟩ := mul_near fB fP hη hB hP (by linarith only [k2, hκ, n3]) hi
  have s : halfSub ≤ 1 := halfSub_facts.2.1.trans (by norm_num)
  have bd : ∀ {X v : ℝ} {c : ℝ}, |v| ≤ 2 ^ 40 → c ≤ 1 →
      |X - v| ≤ 181 / 10 * (1 / 2 ^ 53) * |v| + 3 * c + halfSub → |X| ≤ 2 ^ 41 := by
    intro X v c h1 h2 h3
    have := abs_sub_abs_le_abs_sub X v
    norm_num at h1 h3 ⊢; linarith only [this, h1, h2, h3, s]
  have big : (2 : ℝ) ^ 42 ≤ 2 ^ (1023 : ℤ) := by norm_num
  have b1 := bd (by linarith only [k1, hκ, n2]) hr m1
  have b2 := bd (by linarith only [k1, hκ, n1]) hi m2
  have b3 := bd (by linarith only [k2, hκ, n4]) hr m3
  have b4 := bd (by linarith only [k2, hκ, n3]) hi m4
  have a1 := abs_sub (val (A * P)) (val (B * Q))
  have a2 := abs_add_le (val (A * Q)) (val (B * P))
  have g1 := F64.sub_fin f1 f2 (by norm_num at b1 b2 big ⊢; linarith only [a1, b1, b2, big])
  have g2 := F64.add_fin f3 f4 (by norm_num at b3 b4 big ⊢; linarith only [a2, b3, b4, big])
  have r1 := rn_err (val (A * P) - val (B * Q))
  rw [← F64.sub_val g1] at r1
  have r2 := rn_err (val (A * Q) + val (B * P))
  rw [← F64.add_val g2] at r2
  refine ⟨g1, g2, ?_, ?_⟩
  · have m2' : |-val (B * Q) - -w.im * l.im| ≤
        181 / 10 * (1 / 2 ^ 53) * |-w.im * l.im| + 3 * (|-w.im| * η) + halfSub := by
      rw [show -val (B * Q) - -w.im * l.im = -(val (B * Q) - w.im * l.im) by ring, abs_neg, neg_mul,
        abs_neg, abs_neg]; exact m2
    have := sum_near (a := w.re) (b := -w.im) (p := l.re) (q := l.im) (κ := ‖w‖ * ‖l‖) hη m1
      m2'
      (by rwa [← sub_eq_add_neg]) (by rw [neg_mul, abs_neg]; exact k1) (by rw [abs_neg]; exact hs)
    rwa [neg_mul, ← sub_eq_add_neg, ← Complex.mul_re] at this
  · have := sum_near hη m3 m4 r2 k2 hs
    rwa [← Complex.mul_im] at this

end Mathri.Complex.Pow
