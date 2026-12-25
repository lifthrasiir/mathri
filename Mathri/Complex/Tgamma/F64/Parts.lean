/-
The errors of the products of the binary64 `ctgamma`: `w(w + 1)…(w + 11)` (`prod_rl`), `(w + 12)^12`
(`pow12_rl`) and the Bernoulli series at a `v` of modulus 12 or more (`stir_near`).
-/
module

public import Mathri.Complex.Tgamma.F64.Core
public import Mathri.Complex.Tgamma.StirStep
import Mathri.F64.Ops
import Mathri.F64.Exact
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open FloatLib.Floats Formats.BinaryInterchange
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Log (rn_err halfSub halfSub_facts)

set_option exponentiation.threshold 2000

theorem half_small : halfSub ≤ 1 / 2 ^ 1000 ∧ halfSub ≤ 1 / 2 ^ 100 ∧ 0 < halfSub :=
  ⟨halfSub_facts.2.1, halfSub_facts.2.1.trans (by norm_num), halfSub_facts.1⟩

/-! ## The shifts -/

/-- `(u, v)` is `w` with a rounded real part, right of 0. -/
structure Arg (u v : Binary64) (w : ℂ) : Prop where
  fu : Fin64 u
  fv : Fin64 v
  re : |val u - w.re| ≤ 1 / 2 ^ 53 * w.re
  im : val v = w.im
  half : 1 / 2 ≤ w.re

/-- `w + k` as computed. -/
theorem Arg.add {u v : Binary64} {w : ℂ} (h : Arg u v w) (hw : w.re ≤ 2 ^ 50) {k : ℕ} {n : ℝ}
    (hk : Fin64 (d64 k) ∧ val (d64 k) = n) (h0 : 0 ≤ n) (h1 : n ≤ 12) :
    Rl (u + d64 k, v) (w + n) (2001 / 1000) := by
  have h2 := h.half
  have e := h.re
  obtain ⟨a, b⟩ := abs_le.1 e
  have t : (1 : ℝ) / 2 ^ 53 * w.re ≤ 1 / 8 := by norm_num at hw ⊢; linarith only [hw]
  have pos : 0 ≤ val u + val (d64 k) := by rw [hk.2]; linarith only [a, h2, h0, t]
  have le : val u + val (d64 k) ≤ 2 ^ 51 := by
    rw [hk.2]; norm_num at hw ⊢; linarith only [b, hw, h1, t]
  have f := F64.add_fin h.fu hk.1 (by
    rw [abs_of_nonneg pos]; exact le.trans (by norm_num))
  refine ⟨⟨f, h.fv⟩, ?_⟩
  have r := rn_err (val u + val (d64 k))
  rw [← F64.add_val f, abs_of_nonneg pos, hk.2] at r
  have s := half_small.2.1
  have hre : |(c64 (u + d64 k, v) - (w + n)).re| ≤ 2001 / 1000 * (1 / 2 ^ 53) * (w.re + n) := by
    rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re]
    have := abs_sub_le (val (u + d64 k)) (val u + n) (w.re + n)
    rw [add_sub_add_right_eq_sub] at this
    change |val (u + d64 k) - (w.re + n)| ≤ _
    norm_num at this r e s ⊢
    linarith only [this, r, e, s, b, h2, h0]
  have him : (c64 (u + d64 k, v) - (w + n)).im = 0 := by
    rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im, add_zero]
    change val v - w.im = 0
    rw [h.im, sub_self]
  have hn : w.re + n ≤ ‖w + n‖ := by
    have := (le_abs_self _).trans (Complex.abs_re_le_norm (w + n))
    rwa [Complex.add_re, Complex.ofReal_re] at this
  refine (norm_le_of_sq (B := 2001 / 1000 * (1 / 2 ^ 53) * (w.re + n)) (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_left hn (by positivity))
  rw [him, mul_zero, add_zero, ← abs_mul_abs_self, ← pow_two]
  exact pow_le_pow_left₀ (abs_nonneg _) hre 2

theorem Arg.rl {u v : Binary64} {w : ℂ} (h : Arg u v w) : Rl (u, v) w 1 := by
  refine ⟨⟨h.fu, h.fv⟩, ?_⟩
  have hre : |(c64 (u, v) - w).re| ≤ 1 / 2 ^ 53 * w.re := by rw [Complex.sub_re]; exact h.re
  have him : (c64 (u, v) - w).im = 0 := by
    rw [Complex.sub_im]; exact sub_eq_zero.2 h.im
  have hn := (le_abs_self _).trans (Complex.abs_re_le_norm w)
  have h0 := h.half
  rw [one_mul]
  refine (norm_le_of_sq (B := 1 / 2 ^ 53 * w.re) (by positivity) ?_).trans
    (mul_le_mul_of_nonneg_left hn (by positivity))
  rw [him, mul_zero, add_zero, ← abs_mul_abs_self, ← pow_two]
  exact pow_le_pow_left₀ (abs_nonneg _) hre 2

/-! ## The product -/

/-- The word `k` is the integer `n`, at most 11. -/
def IsInt (k : ℕ) (n : ℝ) : Prop := (Fin64 (d64 k) ∧ val (d64 k) = n) ∧ 0 ≤ n ∧ n ≤ 11

theorem pow_mid {a b : ℕ} {N : ℝ} (ha : a ≤ 900) (hb : b ≤ 900) (h1 : 1 / 2 ^ a ≤ N)
    (h2 : N ≤ 2 ^ b) : Mid N :=
  ⟨(one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)).trans h1,
    h2.trans (pow_le_pow_right₀ (by norm_num) hb)⟩

/-- `Π(w + n)`. -/
noncomputable def prodC (w : ℂ) : List ℝ → ℂ → ℂ
  | [], p => p
  | n :: ns, p => prodC w ns (p * (w + n))

theorem prod_near {u v : Binary64} {w : ℂ} (h : Arg u v w) (hw : ‖w‖ ≤ 20) {ks : List ℕ}
    {ns : List ℝ} (hk : List.Forall₂ IsInt ks ns) : ∀ {P : Binary64 × Binary64} {p : ℂ} {e : ℝ} {m : ℕ},
      Rl P p e → 0 ≤ e → e + ks.length * (4513 / 1000) ≤ 1000 → m + ks.length ≤ 100 →
      1 / 2 ^ m ≤ ‖p‖ → ‖p‖ ≤ 2 ^ (6 * m) →
      Rl (prodF u v ks P) (prodC w ns p) (e + ks.length * (4513 / 1000)) := by
  induction hk with
  | nil => intro P p e m hP _ _ _ _ _; exact hP.mono (by simp)
  | @cons k n ks ns hkn _ ih =>
    intro P p e m hP he hel hm h1 h2
    obtain ⟨hk, n0, n1⟩ := hkn
    have hr := (Complex.abs_re_le_norm w).trans hw
    have hF := h.add (le_trans ((le_abs_self _).trans hr) (by norm_num)) hk n0 (by linarith only [n1])
    have lo : 1 / 2 ≤ ‖w + n‖ := by
      have := (le_abs_self _).trans (Complex.abs_re_le_norm (w + n))
      rw [Complex.add_re, Complex.ofReal_re] at this
      linarith only [this, h.half, n0]
    have hi : ‖w + n‖ ≤ 2 ^ 6 := by
      have := norm_add_le w n
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg n0] at this
      norm_num; linarith only [this, hw, n1]
    have a1 : 1 / 2 ^ (m + 1) ≤ ‖p‖ * ‖w + n‖ := by
      refine le_trans (le_of_eq ?_) (mul_le_mul h1 lo (by norm_num) (norm_nonneg _))
      rw [pow_succ, one_div_mul_one_div]
    have a2 : ‖p‖ * ‖w + n‖ ≤ 2 ^ (6 * (m + 1)) := by
      refine (mul_le_mul h2 hi (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)
      rw [← pow_add]; congr 1
    rw [List.length_cons] at hel hm
    push_cast at hel
    have l0 : (0 : ℝ) ≤ ks.length := Nat.cast_nonneg _
    have hM := hP.mul hF he (by norm_num) (by linarith only [hel, l0]) (by norm_num)
      (pow_mid (by omega) (by omega) a1 a2) (l := e + 4513 / 1000) (by linarith only)
    refine (ih hM (by linarith only [he]) (by linarith only [hel]) (m := m + 1) (by omega)
      (by rw [norm_mul]; exact a1) (by rw [norm_mul]; exact a2)).mono (le_of_eq ?_)
    rw [List.length_cons]; push_cast; ring

theorem ints_ok : List.Forall₂ IsInt ints [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] := by
  have key : ∀ (k n : ℕ), n ≤ 11 → ExecFloat.Binary.isFinite (d64 k) = true →
      val (d64 k) = n → IsInt k n := fun k n h1 h2 h3 =>
    ⟨⟨h2, h3⟩, Nat.cast_nonneg n, by exact_mod_cast h1⟩
  have dec : ∀ (k n : ℕ), n ≤ 11 → (Fin64 (d64 k) ∧ val (d64 k) = ((n : ℚ) : ℝ)) → IsInt k n :=
    fun k n h1 h2 => key k n h1 h2.1 (by rw [h2.2]; norm_num)
  unfold ints
  refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ (.cons ?_
    (.cons ?_ (.cons ?_ .nil))))))))))
  · exact_mod_cast dec _ 1 (by norm_num) (F64.of_decodes (by decide +kernel))
  · exact_mod_cast dec _ 2 (by norm_num) (F64.of_decodes (by decide +kernel))
  · exact_mod_cast dec _ 3 (by norm_num) (F64.of_decodes (by decide +kernel))
  · exact_mod_cast dec _ 4 (by norm_num) (F64.of_decodes (by decide +kernel))
  · exact_mod_cast dec _ 5 (by norm_num) (F64.of_decodes (by decide +kernel))
  · exact_mod_cast dec _ 6 (by norm_num) (F64.of_decodes (by decide +kernel))
  · exact_mod_cast dec _ 7 (by norm_num) (F64.of_decodes (by decide +kernel))
  · exact_mod_cast dec _ 8 (by norm_num) (F64.of_decodes (by decide +kernel))
  · exact_mod_cast dec _ 9 (by norm_num) (F64.of_decodes (by decide +kernel))
  · exact_mod_cast dec _ 10 (by norm_num) (F64.of_decodes (by decide +kernel))
  · exact_mod_cast dec _ 11 (by norm_num) (F64.of_decodes (by decide +kernel))

/-- `w(w + 1)…(w + 11)`. -/
noncomputable def prod12 (w : ℂ) : ℂ := prodC w [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11] w

theorem prod_rl {u v : Binary64} {w : ℂ} (h : Arg u v w) (hw : ‖w‖ ≤ 20) :
    Rl (prodF u v ints (u, v)) (prod12 w) (5065 / 100) := by
  have lo : 1 / 2 ^ 1 ≤ ‖w‖ := by
    have := (le_abs_self _).trans (Complex.abs_re_le_norm w)
    rw [pow_one]; linarith only [this, h.half]
  have hl : ints.length = 11 := rfl
  refine (prod_near h hw ints_ok h.rl (by norm_num) (by rw [hl]; norm_num) (m := 1)
    (by rw [hl]; norm_num) lo (hw.trans (by norm_num))).mono ?_
  rw [hl]; norm_num

/-! ## The power -/

theorem pow12_rl {A : Binary64 × Binary64} {a : ℂ} (h : Rl A a (2001 / 1000)) (h1 : 1 ≤ ‖a‖)
    (h2 : ‖a‖ ≤ 2 ^ 5) : Rl (pow12F A) (a ^ 12) (5165 / 100) := by
  have n0 := norm_nonneg a
  have mid : ∀ n : ℕ, n ≤ 12 → Mid (‖a‖ ^ n) := fun n hn =>
    pow_mid (a := 0) (b := 60) (by norm_num) (by norm_num) (by simpa using one_le_pow₀ h1)
      ((pow_le_pow_left₀ n0 h2 n).trans (by rw [← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)))
  have x2 := h.mul h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [← pow_two]; exact mid 2 (by norm_num)) (l := 6514 / 1000) (by norm_num)
  have x3 := x2.mul h (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by rw [norm_mul, ← pow_two, ← pow_succ]; exact mid 3 (by norm_num)) (l := 11027 / 1000) (by norm_num)
  have x6 := x3.mul x3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := mid 6 (by norm_num); rw [norm_mul, norm_mul]; convert this using 1; ring)
    (l := 24566 / 1000) (by norm_num)
  have x12 := x6.mul x6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by have := mid 12 (by norm_num); simp only [norm_mul]; convert this using 1; ring)
    (l := 5165 / 100) (by norm_num)
  have e : a ^ 12 = a * a * a * (a * a * a) * (a * a * a * (a * a * a)) := by ring
  rw [e]; exact x12

/-! ## The inverse -/

/-- `|z|²` as computed. -/
theorem nsq_near {d : Binary64 × Binary64} (f : Fin2 d) (h : Mid (‖c64 d‖ ^ 2)) :
    Fin64 (nsqF d) ∧ |val (nsqF d) - ‖c64 d‖ ^ 2| ≤ 2001 / 1000 * (1 / 2 ^ 53) * ‖c64 d‖ ^ 2 := by
  have e : ‖c64 d‖ ^ 2 = val d.1 * val d.1 + val d.2 * val d.2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; rfl
  obtain ⟨n0, t, n1⟩ := mid_tiny h
  rw [e] at t n0 n1 ⊢
  have p1 := mul_self_nonneg (val d.1)
  have p2 := mul_self_nonneg (val d.2)
  have M : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 24 * 2 ^ 999 := by rw [← pow_add]; norm_cast
  have m1 : (1 : ℝ) ≤ 2 ^ 999 := one_le_pow₀ (by norm_num)
  have f1 := F64.mul_fin f.1 f.1 (by
    rw [M, abs_of_nonneg p1]; generalize (2 : ℝ) ^ 999 = M at n1 m1 ⊢; linarith only [n1, m1, p2])
  have f2 := F64.mul_fin f.2 f.2 (by
    rw [M, abs_of_nonneg p2]; generalize (2 : ℝ) ^ 999 = M at n1 m1 ⊢; linarith only [n1, m1, p1])
  have r1 := rn_err (val d.1 * val d.1)
  rw [← F64.mul_val f1, abs_of_nonneg p1] at r1
  have r2 := rn_err (val d.2 * val d.2)
  rw [← F64.mul_val f2, abs_of_nonneg p2] at r2
  set N := val d.1 * val d.1 + val d.2 * val d.2 with hN
  have hs : |val (d.1 * d.1) + val (d.2 * d.2) - N| ≤ 1 / 2 ^ 53 * N + 2 * halfSub := by
    have := abs_add_le (val (d.1 * d.1) - val d.1 * val d.1) (val (d.2 * d.2) - val d.2 * val d.2)
    rw [show val (d.1 * d.1) - val d.1 * val d.1 + (val (d.2 * d.2) - val d.2 * val d.2) =
      val (d.1 * d.1) + val (d.2 * d.2) - N by rw [hN]; ring] at this
    linarith only [this, r1, r2]
  have ha := abs_sub_abs_le_abs_sub (val (d.1 * d.1) + val (d.2 * d.2)) N
  rw [abs_of_pos n0] at ha
  have f3 := F64.add_fin f1 f2 (by
    rw [M]; generalize (2 : ℝ) ^ 999 = M at n1 m1 ⊢; linarith only [n1, m1, ha, hs, t, n0])
  refine ⟨f3, ?_⟩
  have r3 := rn_err (val (d.1 * d.1) + val (d.2 * d.2))
  rw [← F64.add_val f3] at r3
  have := abs_sub_le (val (d.1 * d.1 + d.2 * d.2)) (val (d.1 * d.1) + val (d.2 * d.2)) N
  change |val (d.1 * d.1 + d.2 * d.2) - N| ≤ _
  linarith only [this, r3, hs, ha, t, n0]

/-- A real over `|z|²`. -/
theorem quo_near {x D : Binary64} {N : ℝ} (fx : Fin64 x) (fD : Fin64 D) (hN : Mid N)
    (hD : |val D - N| ≤ 2001 / 1000 * (1 / 2 ^ 53) * N) (hx : |val x / N| ≤ 2 ^ 1000) :
    Fin64 (x / D) ∧ |val (x / D) - val x / N| ≤ halfSub + 3002 / 1000 * (1 / 2 ^ 53) * |val x / N| := by
  have n0 := (mid_tiny hN).1
  have e : val x / val D - val x / N = val x / N * ((N - val D) / val D) := by
    have D0 : 0 < val D := by
      have a := (abs_le.1 hD).1
      norm_num at a; linarith only [a, n0]
    field_simp
  have D1 : (1 - 1 / 2 ^ 50) * N ≤ val D := by
    have := (abs_le.1 hD).1
    norm_num at this ⊢; linarith only [this, n0]
  have D0 : 0 < val D := lt_of_lt_of_le (mul_pos (by norm_num) n0) D1
  have q : |(N - val D) / val D| ≤ 20011 / 10000 * (1 / 2 ^ 53) := by
    rw [abs_div, abs_of_pos D0, div_le_iff₀ D0, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left D1 (show (0 : ℝ) ≤ 20011 / 10000 * (1 / 2 ^ 53) by positivity)
    norm_num at hD this ⊢; linarith only [hD, this, n0]
  have a0 := abs_nonneg (val x / N)
  have h1 : |val x / val D - val x / N| ≤ 20011 / 10000 * (1 / 2 ^ 53) * |val x / N| := by
    rw [e, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right q a0
  have h2 := abs_sub_abs_le_abs_sub (val x / val D) (val x / N)
  have f := F64.div_fin fx fD D0.ne' (by
    have M : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 23 * 2 ^ 1000 := by rw [← pow_add]; norm_cast
    rw [M]; generalize (2 : ℝ) ^ 1000 = M at hx ⊢; linarith only [h1, h2, hx, a0])
  refine ⟨f, ?_⟩
  have r := rn_err (val x / val D)
  rw [← F64.div_val fD f] at r
  have := abs_sub_le (val (x / D)) (val x / val D) (val x / N)
  linarith only [this, r, h1, h2, a0]

theorem inv_eq (z : ℂ) : z⁻¹ = ⟨z.re / ‖z‖ ^ 2, -(z.im / ‖z‖ ^ 2)⟩ := by
  apply Complex.ext
  · rw [Complex.inv_re, Complex.normSq_eq_norm_sq]
  · rw [Complex.inv_im, Complex.normSq_eq_norm_sq, neg_div]

/-- `1/v` for `v` a little off. -/
theorem inv_rl {x y : Binary64} {v : ℂ} (h : Rl (x, y) v (2001 / 1000)) (h1 : 12 ≤ ‖v‖)
    (h2 : ‖v‖ ≤ 2 ^ 45) : Rl (invF x y) v⁻¹ (505 / 100) := by
  have v0 : v ≠ 0 := by rintro rfl; rw [norm_zero] at h1; linarith only [h1]
  have n0 := norm_nonneg v
  have hn := h.norm_le
  have hn' := norm_sub_norm_le v (c64 (x, y))
  rw [norm_sub_rev] at hn'
  have he := h.2
  set V := c64 (x, y) with hV
  have b1 : (1 - 1 / 2 ^ 50) * ‖v‖ ≤ ‖V‖ := by norm_num at hn' he ⊢; linarith only [hn', he, n0]
  have b2 : ‖V‖ ≤ 2 ^ 46 := by norm_num at hn h2 ⊢; linarith only [hn, h2]
  have b3 : 11 ≤ ‖V‖ := by norm_num at b1; linarith only [b1, h1]
  have V0 : V ≠ 0 := by intro h; rw [h, norm_zero] at b3; linarith only [b3]
  have hN : Mid (‖V‖ ^ 2) := pow_mid (a := 0) (b := 92) (by norm_num) (by norm_num)
    (by simpa using one_le_pow₀ (n := 2) (show 1 ≤ ‖V‖ by linarith only [b3]))
    ((pow_le_pow_left₀ (norm_nonneg _) b2 2).trans (by norm_num))
  obtain ⟨fD, eD⟩ := nsq_near h.1 hN
  have hi := inv_eq V
  have ni : ‖V⁻¹‖ ≤ 1 := by
    rw [norm_inv]; exact inv_le_one_of_one_le₀ (by linarith only [b3])
  have ar : |val x / ‖V‖ ^ 2| ≤ 1 := by
    have := (Complex.abs_re_le_norm V⁻¹).trans ni
    rw [hi] at this; exact this
  have ai : |val y / ‖V‖ ^ 2| ≤ 1 := by
    have := (Complex.abs_im_le_norm V⁻¹).trans ni
    rw [hi, abs_neg] at this; exact this
  have big : (1 : ℝ) ≤ 2 ^ 1000 := one_le_pow₀ (by norm_num)
  obtain ⟨f1, e1⟩ := quo_near h.1.1 fD hN eD (ar.trans big)
  obtain ⟨f2, e2⟩ := quo_near h.1.2 fD hN eD (ai.trans big)
  have s := half_small.2.2
  have E1 : ‖c64 (invF x y) - V⁻¹‖ ≤ 3 / 2 * halfSub + 3002 / 1000 * (1 / 2 ^ 53) * ‖V⁻¹‖ := by
    refine norm_parts s.le (by positivity) ?_ ?_
    · rw [hi]; exact e1
    · rw [hi, abs_neg]
      refine le_trans (le_of_eq ?_) e2
      change |val (-(y / nsqF (x, y))) - -(val y / ‖V‖ ^ 2)| = _
      rw [F64.val_neg f2, neg_sub_neg, abs_sub_comm]
  have i0 : 0 < ‖v⁻¹‖ := norm_pos_iff.2 (inv_ne_zero v0)
  have E2 : ‖V⁻¹ - v⁻¹‖ ≤ 2002 / 1000 * (1 / 2 ^ 53) * ‖v⁻¹‖ := by
    have e : V⁻¹ - v⁻¹ = (v - V) / V * v⁻¹ := by field_simp
    rw [e, norm_mul, norm_div, norm_sub_rev]
    refine mul_le_mul_of_nonneg_right ?_ i0.le
    rw [div_le_iff₀ (by linarith only [b3])]
    have := mul_le_mul_of_nonneg_left b1 (show (0 : ℝ) ≤ 2002 / 1000 * (1 / 2 ^ 53) by positivity)
    norm_num at he this ⊢; linarith only [he, this, n0]
  have t : halfSub ≤ 1 / 2 ^ 60 * ‖v⁻¹‖ := by
    refine half_small.1.trans ?_
    rw [norm_inv]
    have : (1 : ℝ) / 2 ^ 45 ≤ ‖v‖⁻¹ := by
      rw [one_div]; exact inv_anti₀ (by linarith only [h1]) h2
    refine le_trans ?_ (mul_le_mul_of_nonneg_left this (by positivity))
    norm_num
  refine ⟨⟨f1, F64.neg_fin f2⟩, ?_⟩
  have a := norm_sub_le_norm_sub_add_norm_sub (c64 (invF x y)) V⁻¹ v⁻¹
  have b := norm_sub_norm_le V⁻¹ v⁻¹
  generalize ‖v⁻¹‖ = J at *
  generalize ‖V⁻¹‖ = I at *
  linarith only [a, b, E1, E2, t, i0]

/-! ## The Bernoulli series -/

/-- A real constant added. -/
theorem addre_near {m : Binary64 × Binary64} {c : Binary64} (fm : Fin2 m) (fc : Fin64 c)
    (hm : ‖c64 m‖ ≤ 1) (hc : |val c| ≤ 1) : Fin2 (m.1 + c, m.2) ∧
      ‖c64 (m.1 + c, m.2) - (c64 m + (val c : ℂ))‖ ≤ 1 / 2 ^ 53 * ‖c64 m + (val c : ℂ)‖ + 2 * halfSub := by
  have hr := (Complex.abs_re_le_norm (c64 m)).trans hm
  have f := F64.add_fin fm.1 fc ((abs_add_le _ _).trans ((add_le_add hr hc).trans (by norm_num)))
  have r := rn_err (val m.1 + val c)
  rw [← F64.add_val f] at r
  have s := half_small.2.2
  refine ⟨⟨f, fm.2⟩, ?_⟩
  have := norm_parts (z := c64 (m.1 + c, m.2) - (c64 m + (val c : ℂ))) (w := c64 m + (val c : ℂ))
    (c := halfSub) (k := 1 / 2 ^ 53) s.le (by positivity)
    (by rw [Complex.sub_re, Complex.add_re, Complex.ofReal_re, add_comm halfSub]; exact r)
    (by
      rw [Complex.sub_im, Complex.add_im, Complex.ofReal_im, add_zero]
      change |val m.2 - val m.2| ≤ _
      rw [sub_self, abs_zero]; positivity)
  linarith only [this, s]

/-- A coefficient. -/
def IsCoef (k : ℕ) (c : ℝ) : Prop :=
  Fin64 (d64 k) ∧ |val (d64 k) - c| ≤ 1 / 2 ^ 53 * |c| ∧ |c| ≤ 1 / 12

/-- Horner's rule. -/
noncomputable def hornC (r : ℂ) : List ℝ → ℂ → ℂ
  | [], h => h
  | c :: cs, h => hornC r cs (r * h + c)

/-- One step. -/
private theorem horn_step {R H : Binary64 × Binary64} {r h : ℂ} {k : ℕ} {c : ℝ}
    (hR : Fin2 R ∧ ‖c64 R - r‖ ≤ 13 * (1 / 2 ^ 53) * (1 / 144)) (hr : ‖r‖ ≤ 1 / 144)
    (hH : Fin2 H ∧ ‖c64 H - h‖ ≤ 1 / 4 * (1 / 2 ^ 53)) (hh : ‖h‖ ≤ 1 / 10) (hk : IsCoef k c) :
    (Fin2 ((cmF R H).1 + d64 k, (cmF R H).2) ∧
      ‖c64 ((cmF R H).1 + d64 k, (cmF R H).2) - (r * h + c)‖ ≤ 1 / 4 * (1 / 2 ^ 53)) ∧
      ‖r * h + c‖ ≤ 1 / 10 := by
  obtain ⟨fk, ek, ck⟩ := hk
  have s := half_small.2.1
  have r1 := norm_sub_norm_le (c64 R) r
  have h1 := norm_sub_norm_le (c64 H) h
  have r2 : ‖c64 R‖ ≤ 1 / 143 := by norm_num at hR ⊢; linarith only [r1, hR.2, hr]
  have h2 : ‖c64 H‖ ≤ 1001 / 10000 := by norm_num at hH ⊢; linarith only [h1, hH.2, hh]
  have p := mul_le_mul r2 h2 (norm_nonneg _) (by norm_num)
  obtain ⟨fm, em⟩ := cm_err hR.1 hH.1 (p.trans (by norm_num))
  have e : c64 R * c64 H - r * h = c64 R * (c64 H - h) + (c64 R - r) * h := by ring
  have d1 : ‖c64 R * c64 H - r * h‖ ≤ 28 / 10000 * (1 / 2 ^ 53) + 1 / 100 * (1 / 2 ^ 53) := by
    rw [e]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    have a := mul_le_mul r2 hH.2 (norm_nonneg _) (by norm_num)
    have b := mul_le_mul hR.2 hh (norm_nonneg _) (by positivity)
    norm_num at a b ⊢; linarith only [a, b]
  have rh : ‖r * h‖ ≤ 1 / 1440 := by
    rw [norm_mul]; exact (mul_le_mul hr hh (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have d2 := norm_sub_le_norm_sub_add_norm_sub (c64 (cmF R H)) (c64 R * c64 H) (r * h)
  have d3 : ‖c64 (cmF R H) - r * h‖ ≤ 15 / 1000 * (1 / 2 ^ 53) := by
    norm_num at d1 em p s ⊢; linarith only [d1, d2, em, p, s]
  have m1 := norm_sub_norm_le (c64 (cmF R H)) (r * h)
  have m2 : ‖c64 (cmF R H)‖ ≤ 1 / 1000 := by norm_num at d3 ⊢; linarith only [m1, d3, rh]
  have k1 := abs_sub_abs_le_abs_sub (val (d64 k)) c
  have k2 : |val (d64 k)| ≤ 84 / 1000 := by norm_num at ek ck ⊢; linarith only [k1, ek, ck]
  obtain ⟨fs, es⟩ := addre_near fm fk (m2.trans (by norm_num)) (k2.trans (by norm_num))
  have n1 := norm_add_le (c64 (cmF R H)) (val (d64 k) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at n1
  have n2 := norm_add_le (r * h) (c : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs] at n2
  refine ⟨⟨fs, ?_⟩, by linarith only [n2, rh, ck]⟩
  have d4 := norm_sub_le_norm_sub_add_norm_sub (c64 ((cmF R H).1 + d64 k, (cmF R H).2))
    (c64 (cmF R H) + (val (d64 k) : ℂ)) (r * h + c)
  have d5 := norm_add_le (c64 (cmF R H) - r * h) ((val (d64 k) - c : ℝ) : ℂ)
  rw [Complex.norm_real, Real.norm_eq_abs, show c64 (cmF R H) - r * h + ((val (d64 k) - c : ℝ) : ℂ) =
    c64 (cmF R H) + (val (d64 k) : ℂ) - (r * h + c) by push_cast; ring] at d5
  norm_num at es d3 ek ck s ⊢
  linarith only [d4, d5, d3, ek, ck, s, es, n1, m2, k2]

private theorem horn_near {R : Binary64 × Binary64} {r : ℂ}
    (hR : Fin2 R ∧ ‖c64 R - r‖ ≤ 13 * (1 / 2 ^ 53) * (1 / 144)) (hr : ‖r‖ ≤ 1 / 144) {ks : List ℕ}
    {cs : List ℝ} (hk : List.Forall₂ IsCoef ks cs) : ∀ {H : Binary64 × Binary64} {h : ℂ},
      (Fin2 H ∧ ‖c64 H - h‖ ≤ 1 / 4 * (1 / 2 ^ 53)) → ‖h‖ ≤ 1 / 10 →
      (Fin2 (hornF R ks H) ∧ ‖c64 (hornF R ks H) - hornC r cs h‖ ≤ 1 / 4 * (1 / 2 ^ 53)) ∧
        ‖hornC r cs h‖ ≤ 1 / 10 := by
  induction hk with
  | nil => intro H h h1 h2; exact ⟨h1, h2⟩
  | cons hk _ ih =>
    intro H h h1 h2
    obtain ⟨a, b⟩ := horn_step hR hr h1 h2 hk
    exact ih a b

private theorem coef {k : ℕ} {c : ℝ} (q : ℚ) (hd : F64.decodes k q = true)
    (h1 : |(q : ℝ) - c| ≤ 1 / 2 ^ 53 * |c|) (h2 : |c| ≤ 1 / 12) : IsCoef k c := by
  have := F64.of_decodes hd
  exact ⟨this.1, by rw [show val (d64 k) = q from this.2]; exact h1, h2⟩

theorem bern_ok : IsCoef b11 (-691 / 360360) ∧
    List.Forall₂ IsCoef bern [1 / 1188, -1 / 1680, 1 / 1260, -1 / 360, 1 / 12] := by
  refine ⟨coef (-8843032075517053 / 4611686018427387904) (by decide +kernel) ?_ ?_, ?_⟩
  · norm_num [abs_of_pos, abs_of_neg]
  · norm_num [abs_of_pos, abs_of_neg]
  unfold bern
  refine .cons (coef (7763781175803683 / 9223372036854775808) (by decide +kernel) ?_ ?_) <|
    .cons (coef (-1372525600722437 / 2305843009213693952) (by decide +kernel) ?_ ?_) <|
    .cons (coef (3660068268593165 / 4611686018427387904) (by decide +kernel) ?_ ?_) <|
    .cons (coef (-6405119470038039 / 2305843009213693952) (by decide +kernel) ?_ ?_) <|
    .cons (coef (6004799503160661 / 72057594037927936) (by decide +kernel) ?_ ?_) .nil
  all_goals norm_num [abs_of_pos, abs_of_neg]

private theorem stirP_eq {v : ℂ} (h : v ≠ 0) : stirP v =
    v⁻¹ * hornC (v⁻¹ * v⁻¹) [1 / 1188, -1 / 1680, 1 / 1260, -1 / 360, 1 / 12]
      ((-691 / 360360 : ℝ) : ℂ) := by
  unfold stirP
  simp only [hornC]
  push_cast
  field_simp
  ring

/-- **The series**: it is at most 1/100 and known to a tenth of `2^-53`. -/
theorem stir_near {x y : Binary64} {v : ℂ} (h : Rl (x, y) v (2001 / 1000)) (h1 : 12 ≤ ‖v‖)
    (h2 : ‖v‖ ≤ 2 ^ 45) : Fin2 (stirF x y) ∧ ‖c64 (stirF x y) - stirP v‖ ≤ 1 / 10 * (1 / 2 ^ 53) ∧
      ‖stirP v‖ ≤ 1 / 100 := by
  have v0 : v ≠ 0 := by rintro rfl; rw [norm_zero] at h1; linarith only [h1]
  have hi := inv_rl h h1 h2
  have ni : ‖v⁻¹‖ ≤ 1 / 12 := by
    rw [norm_inv, one_div]; exact inv_anti₀ (by norm_num) h1
  have lo : 1 / 2 ^ 45 ≤ ‖v⁻¹‖ := by
    rw [norm_inv, one_div]; exact inv_anti₀ (by linarith only [h1]) h2
  have hM : Mid (‖v⁻¹‖ * ‖v⁻¹‖) := pow_mid (a := 90) (b := 0) (by norm_num) (by norm_num)
    (le_trans (by norm_num) (mul_le_mul lo lo (by positivity) (norm_nonneg _)))
    ((mul_le_mul ni ni (norm_nonneg _) (by norm_num)).trans (by norm_num))
  have hR := hi.mul hi (by norm_num) (by norm_num) (by norm_num) (by norm_num) hM (l := 13) (by norm_num)
  have nR : ‖v⁻¹ * v⁻¹‖ ≤ 1 / 144 := by
    rw [norm_mul]; exact (mul_le_mul ni ni (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hR' : Fin2 (cmF (invF x y) (invF x y)) ∧
      ‖c64 (cmF (invF x y) (invF x y)) - v⁻¹ * v⁻¹‖ ≤ 13 * (1 / 2 ^ 53) * (1 / 144) :=
    ⟨hR.1, hR.2.trans (mul_le_mul_of_nonneg_left nR (by positivity))⟩
  obtain ⟨⟨fb, eb, cb⟩, hb⟩ := bern_ok
  have z0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := F64.zero_of_magword (by decide)
  have hH : Fin2 (d64 b11, d64 0) ∧
      ‖c64 (d64 b11, d64 0) - ((-691 / 360360 : ℝ) : ℂ)‖ ≤ 1 / 4 * (1 / 2 ^ 53) := by
    refine ⟨⟨fb, z0.1⟩, ?_⟩
    rw [show c64 (d64 b11, d64 0) - ((-691 / 360360 : ℝ) : ℂ) =
      ((val (d64 b11) - (-691 / 360360) : ℝ) : ℂ) from Complex.ext (by simp [c64]) (by simp [c64, z0.2]),
      Complex.norm_real, Real.norm_eq_abs]
    have := mul_le_mul_of_nonneg_left cb (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    refine eb.trans (this.trans (by norm_num))
  obtain ⟨⟨fH, eH⟩, nH⟩ := horn_near hR' nR hb hH (by
    rw [Complex.norm_real, Real.norm_eq_abs]; exact cb.trans (by norm_num))
  rw [stirP_eq v0]
  generalize hornC (v⁻¹ * v⁻¹) [1 / 1188, -1 / 1680, 1 / 1260, -1 / 360, 1 / 12]
    ((-691 / 360360 : ℝ) : ℂ) = q at eH nH ⊢
  change Fin2 (cmF (invF x y) (hornF (cmF (invF x y) (invF x y)) bern (d64 b11, d64 0))) ∧
    ‖c64 (cmF (invF x y) (hornF (cmF (invF x y) (invF x y)) bern (d64 b11, d64 0))) - v⁻¹ * q‖ ≤ _ ∧ _
  generalize hornF (cmF (invF x y) (invF x y)) bern (d64 b11, d64 0) = Q at fH eH ⊢
  generalize invF x y = I at hi ⊢
  generalize v⁻¹ = i at hi ni ⊢
  have i1 := hi.norm_le
  have i2 : ‖c64 I‖ ≤ 1 / 11 := by norm_num at i1 ⊢; linarith only [i1, ni]
  have q1 := norm_sub_norm_le (c64 Q) q
  have q2 : ‖c64 Q‖ ≤ 11 / 100 := by norm_num at eH ⊢; linarith only [q1, eH, nH]
  have p := mul_le_mul i2 q2 (norm_nonneg _) (by norm_num)
  obtain ⟨f, e⟩ := cm_err hi.1 fH (p.trans (by norm_num))
  refine ⟨f, ?_, ?_⟩
  · have d : c64 I * c64 Q - i * q = c64 I * (c64 Q - q) + (c64 I - i) * q := by ring
    have d1 : ‖c64 I * c64 Q - i * q‖ ≤ 23 / 1000 * (1 / 2 ^ 53) + 43 / 1000 * (1 / 2 ^ 53) := by
      rw [d]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, norm_mul]
      have a := mul_le_mul i2 eH (norm_nonneg _) (by norm_num)
      have b := mul_le_mul (hi.2.trans (mul_le_mul_of_nonneg_left ni (by positivity))) nH
        (norm_nonneg _) (by positivity)
      norm_num at a b ⊢; linarith only [a, b]
    have := norm_sub_le_norm_sub_add_norm_sub (c64 (cmF I Q)) (c64 I * c64 Q) (i * q)
    have s := half_small.2.1
    norm_num at e p d1 s ⊢
    linarith only [this, e, p, d1, s]
  · rw [norm_mul]; exact (mul_le_mul ni nH (norm_nonneg _) (by norm_num)).trans (by norm_num)

end Mathri.Complex.Tgamma.F64
