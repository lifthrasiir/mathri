/-
`mathri_ctanpi_pe5`: both parts of `tan (π(x + iy))` within 32 ulp (the proof's bound is about 20), on
every pair of binary64 inputs but the poles `x = n + 1/2`, `y = ±0`, which give the infinities of the
real `tanpi`.

It is `tanh (π(y + ix))` (`Mathri.Complex.Tanpi.F64.PE5.Prog`) with its parts exchanged.
-/
module

public import Mathri.Complex.Tanpi.F64.PE5.Prog
public import Mathri.Complex.Pi.F64.PE4.Core
import Mathri.Complex.Tanh.F64.PE4.Core
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Tanpi.F64.PE5

open FloatLib.Floats Mathri.Complex.Pi Mathri.Complex.Sinh Mathri.Complex.Tanh
open Mathri.F64 (Fin64 val d64)

/-! ## The values -/

private theorem nan_word : NaN64 (ExecFloat.Binary.ofNatBits 0x7ff8000000000000 : Binary64) := by
  unfold NaN64; decide

private theorem p_le {m n : ℤ} (h : m ≤ n) : (2 : ℝ) ^ m ≤ 2 ^ n :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem one_spec : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem none_spec : Fin64 (d64 0xbff0000000000000) ∧ val (d64 0xbff0000000000000) = -1 := by
  have := F64.of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
  exact ⟨this.1, this.2.trans (by norm_num)⟩

private theorem close_zero {z : Binary64} {v : ℝ} (hz : Fin64 z) (h : val z = v) :
    F64.Close64 z v 5 :=
  .inl ⟨hz, by rw [h, sub_self, abs_zero]; exact mul_nonneg (by positivity) (ulp64_nonneg _)⟩

/-- `±1` against a value within `2^-53` of it. -/
private theorem close_one {w : Binary64} {o v : ℝ} (hw : Fin64 w ∧ val w = o) (ho : |o| = 1)
    (h : |v - o| ≤ 2 ^ (-53 : ℤ)) : F64.Close64 w v 5 := by
  refine .inl ⟨hw.1, ?_⟩
  rw [hw.2, abs_sub_comm]
  have h1 := F64.ulp_ge v
  have h2 := abs_sub_abs_le_abs_sub o v
  rw [abs_sub_comm o v, ho] at h2
  have h3 : (1 : ℝ) / 2 ≤ |v| := by
    have := h.trans (show (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 by norm_num)
    linarith only [this, h2]
  have h4 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
  have h5 : (2 : ℝ) ^ (-53 : ℤ) * |v| ≤ F64.ulp v := h1
  have h6 : (2 : ℝ) ^ (5 : ℤ) = 32 := by norm_num
  have h7 : (0 : ℝ) < 2 ^ (-53 : ℤ) := by positivity
  rw [h6]
  zlin [h, h4, h5, h7]

private theorem cos_zero_iff (t : ℝ) :
    Real.cos (Real.pi * t) = 0 ↔ ∃ n : ℤ, t = n + 1 / 2 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.1 h
    refine ⟨k, ?_⟩
    have := Real.pi_pos.ne'
    have h2 : Real.pi * t = Real.pi * (k + 1 / 2) := by rw [hk]; ring
    exact mul_left_cancel₀ this h2
  · rintro ⟨n, rfl⟩; exact cos_pi_half n

section
variable {s c : Mathri.Pi.CertifiedPi64} {sh : Mathri.Sinh.CertifiedSinhCR}
  {ch : Mathri.Sinh.CertifiedCoshCR} {x y : Binary64}

private theorem cos_low (hy : Fin64 y) (h : Real.cos (Real.pi * val y) ≠ 0) :
    (2 : ℝ) ^ (-53 : ℤ) ≤ |Real.cos (Real.pi * val y)| :=
  cos_pi_lower (F64.onGrid_val hy) fun n hn => h ((cos_zero_iff _).2 ⟨n, hn⟩)

/-- The value `c` of `cospi` is a zero exactly at the half-integers. -/
private theorem c_zero_iff (hc : IsCos c) (hy : Fin64 y) :
    Fin64 (c.fn.run y) ∧ val (c.fn.run y) = 0 ↔ Real.cos (Real.pi * val y) = 0 := by
  have h := rel_cospi hc.sound hy
  constructor
  · rintro ⟨-, h0⟩; by_contra h1; exact (sign_rel (by rw [uu_eq]; norm_num) h.2 h1).1 h0
  · intro h1; rw [h1] at h; exact ⟨h.1, val_rel_zero h⟩

private theorem s_int (hs : IsSin s) (hy : Fin64 y) {n : ℤ} (hn : val y = n) :
    Fin64 (s.fn.run y) ∧ val (s.fn.run y) = 0 := by
  have h := rel_sinpi hs.sound hy (by
    rw [hn]
    refine (eq_or_ne n 0).imp (fun h => by rw [h, Int.cast_zero]) fun h => ?_
    have h2 : (1 : ℤ) ≤ |n| := Int.one_le_abs h
    have h3 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast h2
    refine le_trans ?_ h3
    rw [← zpow_zero (2 : ℝ)]; exact p_le (by norm_num))
  rw [hn, sin_pi_int] at h
  exact ⟨h.1, val_rel_zero h⟩

/-- `D` off the poles. -/
private theorem den_low (hy : Fin64 y)
    (h : Real.cos (Real.pi * val y) ≠ 0 ∨ (2 : ℝ) ^ (-30 : ℤ) ≤ |val x|) :
    (2 : ℝ) ^ (-200 : ℤ) ≤ den (Real.pi * val x) (Real.pi * val y) := by
  have key : ∀ {a : ℝ}, (2 : ℝ) ^ (-53 : ℤ) ≤ |a| → (2 : ℝ) ^ (-200 : ℤ) ≤ a * a := fun h => by
    have h2 := mul_le_mul h h (by positivity) (abs_nonneg _)
    rw [abs_mul_abs_self, ← zpow_add₀ (by norm_num)] at h2
    exact (p_le (by norm_num)).trans h2
  rw [den_eq]
  rcases h with h | h
  · exact (key (cos_low hy h)).trans (le_add_of_nonneg_left (mul_self_nonneg _))
  · refine (key ((p_le (by norm_num)).trans (h.trans (le_trans ?_ (abs_le_abs_sinh _))))).trans
      (le_add_of_nonneg_right (mul_self_nonneg _))
    rw [abs_mul, abs_of_pos Real.pi_pos]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith only [Real.pi_gt_three])

private theorem one_close (hx : Fin64 x) (h : 20 ≤ |val x|) (Y : ℝ) :
    F64.Close64 (oneF x) (reT (Real.pi * val x) Y) 5 := by
  have hr := re_far Y h
  have hlt : (x < (d64 0 : Binary64)) ↔ val x < 0 := by
    rw [F64.lt_iff hx zero_spec.1, zero_spec.2]
  unfold oneF
  by_cases hn : val x < 0
  · rw [ite_eq_left (decide_eq_true (hlt.2 hn))]
    rw [ite_eq_left hn] at hr
    exact close_one none_spec (by norm_num) hr
  · rw [ite_eq_right (fun h' => hn (hlt.1 (of_decide_eq_true h')))]
    rw [ite_eq_right hn] at hr
    exact close_one one_spec (by norm_num) hr

private theorem oz_im {w : Binary64} (hy : Fin64 y)
    (h : F64.Close64 w (imT (Real.pi * val x) (Real.pi * val y)) 5) :
    F64.Close64 (oz y w) (imT (Real.pi * val x) (Real.pi * val y)) 5 := by
  by_cases h0 : val y = 0
  · rw [oz_t h0]; exact close_zero hy (by rw [h0]; simp [imT])
  · rw [oz_f h0]; exact h

/-- Both parts off the poles. -/
theorem main_close (hs : IsSin s) (hc : IsCos c) (hx : Fin64 x) (hy : Fin64 y)
    (h : ¬ (val x = 0 ∧ ∃ n : ℤ, val y = n + 1 / 2)) :
    CClose64 ((tanhFn s c sh ch).run x y)
      (Complex.tanh ⟨Real.pi * val x, Real.pi * val y⟩) 5 := by
  rw [tanh_parts]
  by_cases h1 : 222 < |val x|
  · rw [run_far hx hy h1]
    exact ⟨one_close hx (by linarith only [h1]) _, oz_im hy (im_far hs.sound hc.sound hy h1.le)⟩
  by_cases h2 : 20 < |val x|
  · rw [run_mid hx hy h2 h1]
    exact ⟨one_close hx h2.le _,
      oz_im hy (im_mid sh.sound ch.sound hs.sound hc.sound hx hy h2.le (not_lt.1 h1))⟩
  have h20 := not_lt.1 h2
  by_cases h3 : |val x| < 2 ^ (-30 : ℤ)
  · by_cases h4 : Real.cos (Real.pi * val y) = 0
    · have h0 : val x ≠ 0 := fun h0 => h ⟨h0, (cos_zero_iff _).1 h4⟩
      have hz := (c_zero_iff hc hy).2 h4
      rw [run_coth hx hy h0 h2 h3 hz]
      refine ⟨re_coth hx h0 h3.le h4, ?_⟩
      have hfs : Fin64 (s.fn.run y) := by
        have := (n2_ok hs.sound hc.sound hy)
        exact s_fin hs hy
      obtain ⟨f, v⟩ := mul_zero' hfs hz.1 hz.2
      exact close_zero f (by rw [v, imT, h4, mul_zero, zero_div])
    · rw [run_tiny hx hy h2 h3 (fun h' => h4 ((c_zero_iff hc hy).1 h'))]
      have hD := den_low (x := x) hy (.inl h4)
      refine ⟨?_, oz_im hy (im_near sh.sound ch.sound hs.sound hc.sound hx hy h20 hD)⟩
      change F64.Close64 (oz x _) _ 5
      by_cases h0 : val x = 0
      · rw [oz_t h0]; exact close_zero hx (by rw [h0]; simp [reT])
      · rw [oz_f h0]; exact re_tiny sh.sound ch.sound hc.sound hx hy h0 h3.le hD
  · rw [run_near hx hy h2 h3]
    have h3 := not_lt.1 h3
    exact ⟨re_near sh.sound ch.sound hc.sound hx hy h20 h3,
      oz_im hy (im_near sh.sound ch.sound hs.sound hc.sound hx hy h20 (den_low hy (.inr h3)))⟩
where
  s_fin (hs : IsSin s) (hy : Fin64 y) : Fin64 (s.fn.run y) := by
    by_cases hi : ∃ n : ℤ, val y = n
    · obtain ⟨n, hn⟩ := hi
      exact (s_int hs hy hn).1
    · exact (hs.sound.1 y hy fun n h => hi ⟨n, h⟩).1

/-! ## The special values -/

private theorem half_ne {y : ℝ} (h0 : y = 0) (n : ℤ) : y ≠ n + 1 / 2 := by
  intro h
  have h1 : (2 * n + 1 : ℝ) = 0 := by linarith only [h, h0]
  have h2 : 2 * n + 1 = 0 := by exact_mod_cast h1
  omega

private theorem sin_half (n : ℤ) :
    Real.sin (Real.pi * (n + 1 / 2)) = if Even n then 1 else -1 := by
  rw [show Real.pi * ((n : ℝ) + 1 / 2) = Real.pi / 2 + n * Real.pi by ring, Real.sin_add_int_mul_pi,
    Real.sin_pi_div_two, mul_one]
  split_ifs with h
  · exact h.neg_one_zpow
  · exact (Int.not_even_iff_odd.1 h).neg_one_zpow

private theorem s_fin (hs : IsSin s) (hy : Fin64 y) : Fin64 (s.fn.run y) := main_close.s_fin hs hy

private theorem fst_zero (hc : IsCos c) (hx : Fin64 x) (h0 : val x = 0) (hy : Fin64 y) :
    ((tanhFn s c sh ch).run x y).1 = x := by
  by_cases h : Real.cos (Real.pi * val y) = 0
  · rw [run_pole hx hy ⟨h0, (c_zero_iff hc hy).2 h⟩]
  · rw [run_tiny hx hy (by rw [h0, abs_zero]; norm_num) (by rw [h0, abs_zero]; positivity)
      (fun h' => h ((c_zero_iff hc hy).1 h'))]
    exact oz_t h0

/-- A zero `v` is returned as it is. -/
private theorem snd_y (hc : IsCos c) (hx : Fin64 x) (hy : Fin64 y) (h0 : val y = 0) :
    ((tanhFn s c sh ch).run x y).2 = y := by
  have h4 : ¬ (Fin64 (c.fn.run y) ∧ val (c.fn.run y) = 0) := fun h' => by
    have := (c_zero_iff hc hy).1 h'
    rw [h0, mul_zero, Real.cos_zero] at this
    exact one_ne_zero this
  by_cases h1 : 222 < |val x|
  · rw [run_far hx hy h1]; exact oz_t h0
  by_cases h2 : 20 < |val x|
  · rw [run_mid hx hy h2 h1]; exact oz_t h0
  by_cases h3 : |val x| < 2 ^ (-30 : ℤ)
  · rw [run_tiny hx hy h2 h3 h4]; exact oz_t h0
  · rw [run_near hx hy h2 h3]; exact oz_t h0

private theorem snd_pole (hs : IsSin s) (hc : IsCos c) (hx : Fin64 x) (h0 : val x = 0)
    (hy : Fin64 y) (n : ℤ) (hn : val y = n + 1 / 2) :
    ((tanhFn s c sh ch).run x y).2 = if Even n then F64.inf64 else F64.ninf64 := by
  rw [run_pole hx hy ⟨h0, (c_zero_iff hc hy).2 ((cos_zero_iff _).2 ⟨n, hn⟩)⟩]
  have hb : (2 : ℝ) ^ (-1023 : ℤ) ≤ |val y| := by
    refine (p_le (show (-1023 : ℤ) ≤ -1 by norm_num)).trans ?_
    have h2 : (1 : ℝ) ≤ |(2 * n + 1 : ℝ)| := by
      have h3 : (1 : ℤ) ≤ |2 * n + 1| := Int.one_le_abs (by omega)
      have h4 : (1 : ℝ) ≤ ((|2 * n + 1| : ℤ) : ℝ) := by exact_mod_cast h3
      rw [Int.cast_abs] at h4; push_cast at h4; exact h4
    rw [hn, show (n : ℝ) + 1 / 2 = (2 * n + 1) * (1 / 2) by ring, abs_mul,
      abs_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
    norm_num; linarith only [h2]
  have h := rel_sinpi hs.sound hy (.inr hb)
  rw [hn, sin_half] at h
  change (if decide (_ < _) = true then _ else _) = _
  simp only [decide_eq_true_iff, F64.lt_iff h.1 zero_spec.1, zero_spec.2]
  by_cases he : Even n
  · rw [ite_eq_left he] at h ⊢
    have := (abs_le.1 h.2).1
    rw [abs_one, uu_eq] at this
    exact ite_eq_right (by linarith only [this])
  · rw [ite_eq_right he] at h ⊢
    have := (abs_le.1 h.2).2
    rw [abs_neg, abs_one, uu_eq] at this
    exact ite_eq_left (by linarith only [this])

/-- A zero numerator. -/
private theorem zero_div' {a D : Binary64} {d k : ℝ} (ha : Fin64 a ∧ val a = 0) (hD : Rel D d k)
    (hd : d ≠ 0) (hk : k ≤ 1 / 100) : Fin64 (a / D) ∧ val (a / D) = 0 := by
  have h : Rel a 0 0 := ⟨ha.1, by rw [ha.2]; simp⟩
  have h1 : (0 + k) / (1 - k) ≤ 1 / 50 := by
    rw [div_le_iff₀ (by linarith only [hk])]; linarith only [hk]
  have := h.div (l := 1) hD hd (by linarith only [hk]) (h1.trans (by norm_num)) (.inl (zero_div _)) (by
    have := mul_le_mul_of_nonneg_left (add_le_add_right h1 1) (show (0 : ℝ) ≤ 2 ^ (-53 : ℤ) by positivity)
    norm_num at this ⊢; linarith only [this, h1])
  rw [zero_div] at this
  exact ⟨this.1, val_rel_zero this⟩

/-- The zeros off the poles. -/
private theorem snd_zero (hs : IsSin s) (hc : IsCos c) (hx : Fin64 x) (hy : Fin64 y) (n : ℤ)
    (h : val y = n ∨ val x ≠ 0 ∧ val y = n + 1 / 2) :
    Fin64 ((tanhFn s c sh ch).run x y).2 ∧ val ((tanhFn s c sh ch).run x y).2 = 0 := by
  by_cases h0 : val y = 0
  · rw [snd_y hc hx hy h0]; exact ⟨hy, h0⟩
  have fc := (rel_cospi hc.sound hy).1
  have hz : Fin64 (s.fn.run y * c.fn.run y) ∧ val (s.fn.run y * c.fn.run y) = 0 := by
    rcases h with h | h
    · have e := (s_int hs hy h).2
      have h1 : val (s.fn.run y) * val (c.fn.run y) = 0 := by rw [e, zero_mul]
      have f := F64.mul_fin (s_fin hs hy) fc (by rw [h1, abs_zero]; positivity)
      exact ⟨f, by rw [F64.mul_exact f (by rw [h1]; exact F64.onGrid_zero), h1]⟩
    · have := (c_zero_iff hc hy).2 ((cos_zero_iff _).2 ⟨n, h.2⟩)
      exact mul_zero' (s_fin hs hy) this.1 this.2
  have hxc : Real.cos (Real.pi * val y) = 0 → val x ≠ 0 := by
    intro h1 h2
    obtain ⟨m, hm⟩ := (cos_zero_iff _).1 h1
    rcases h with h | h
    · rw [h] at hm
      have h3 : (2 * n : ℝ) = 2 * m + 1 := by linarith only [hm]
      have h4 : 2 * n = 2 * m + 1 := by exact_mod_cast h3
      omega
    · exact h.1 h2
  by_cases h1 : 222 < |val x|
  · rw [run_far hx hy h1]
    change Fin64 (oz y _) ∧ val (oz y _) = 0
    rw [oz_f h0]
    have e : val (s.fn.run y * c.fn.run y) * val (d64 1) = 0 := by rw [hz.2, zero_mul]
    have f := F64.mul_fin hz.1 Tanh.F64.PE4.eta_spec.1 (by rw [e, abs_zero]; positivity)
    exact ⟨f, by rw [F64.mul_exact f (by rw [e]; exact F64.onGrid_zero), e]⟩
  by_cases h2 : 20 < |val x|
  · rw [run_mid hx hy h2 h1]
    change Fin64 (oz y _) ∧ val (oz y _) = 0
    rw [oz_f h0]
    have hσ : (2 : ℝ) ^ (-900 : ℤ) ≤ |Real.sinh (Real.pi * val x)| := by
      refine le_trans ?_ (abs_le_abs_sinh _)
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have a1 := mul_le_mul Real.pi_gt_three.le h2.le (by norm_num) Real.pi_pos.le
      refine (p_le (show (-900 : ℤ) ≤ 0 by norm_num)).trans ?_
      rw [zpow_zero]; linarith only [a1]
    have rS := s_rel sh.sound ch.sound hx (not_lt.1 h1) hσ
    have hσ0 := abs_pos.1 (lt_of_lt_of_le (by positivity) hσ)
    have hk : 41 / 10 * uu ≤ 1 / 100 := by rw [uu_eq]; norm_num
    exact zero_div' (zero_div' hz rS hσ0 hk) rS hσ0 hk
  have h20 := not_lt.1 h2
  have hq : (2 : ℝ) ^ (-200 : ℤ) ≤ den (Real.pi * val x) (Real.pi * val y) →
      Fin64 (s.fn.run y * c.fn.run y / dF sh.fn.run ch.fn.run c.fn.run x y) ∧
      val (s.fn.run y * c.fn.run y / dF sh.fn.run ch.fn.run c.fn.run x y) = 0 := fun hD =>
    zero_div' hz (d_ok sh.sound ch.sound hc.sound hx hy h20 hD).1
      (lt_of_lt_of_le (by positivity) hD).ne' (by rw [uu_eq]; norm_num)
  by_cases h3 : |val x| < 2 ^ (-30 : ℤ)
  · by_cases h4 : Real.cos (Real.pi * val y) = 0
    · rw [run_coth hx hy (hxc h4) h2 h3 ((c_zero_iff hc hy).2 h4)]; exact hz
    · rw [run_tiny hx hy h2 h3 (fun h' => h4 ((c_zero_iff hc hy).1 h'))]
      change Fin64 (oz y _) ∧ val (oz y _) = 0
      rw [oz_f h0]; exact hq (den_low hy (.inl h4))
  · rw [run_near hx hy h2 h3]
    change Fin64 (oz y _) ∧ val (oz y _) = 0
    rw [oz_f h0]; exact hq (den_low hy (.inr (not_lt.1 h3)))

/-- The sign of `sin 2πv`, from a `v` scaled away from the subnormals. -/
private theorem inf_sign (hs : IsSin s) (hc : IsCos c) (hy : Fin64 y) :
    Fin64 (s.fn.run (upF y) * c.fn.run y) ∧
      (val (s.fn.run (upF y) * c.fn.run y) < 0 ↔ Real.sin (2 * (Real.pi * val y)) < 0) := by
  obtain ⟨t, q, -, -, q0, q1, r1, t1, t0, e⟩ := sin_factor hs.sound hy
  have r2 := rel_cospi hc.sound hy
  have hc1 := Real.abs_cos_le_one (Real.pi * val y)
  have hq : 0 < q := lt_of_lt_of_le (by norm_num) q0
  have r : Rel (s.fn.run (upF y) * c.fn.run y) (t * Real.cos (Real.pi * val y)) (1 / 2) := by
    refine r1.mul r2 (by rw [uu_eq]; norm_num) (by rw [uu_eq]; norm_num) ?_ (by rw [uu_eq]; norm_num)
    by_cases h1 : t = 0
    · left; rw [h1, zero_mul]
    by_cases h2 : Real.cos (Real.pi * val y) = 0
    · left; rw [h2, mul_zero]
    right
    unfold Nml; rw [abs_mul]
    constructor
    · -- `t` and the cosine are not both small
      by_cases h3 : (2 : ℝ) ^ (-900 : ℤ) ≤ |t|
      · refine le_trans ?_ (mul_le_mul h3 (cos_low hy h2) (by positivity) (abs_nonneg _))
        rw [← zpow_add₀ (by norm_num)]; exact p_le (by norm_num)
      · have h4 : |Real.sin (Real.pi * val y)| ≤ 1 / 2 := by
          rw [← e, abs_mul, abs_of_pos hq]
          have h5 := (not_le.1 h3).le.trans (p_le (show (-900 : ℤ) ≤ -1 by norm_num))
          refine (mul_le_mul h5 q1 hq.le (by positivity)).trans (by norm_num)
        have h5 := Real.sin_sq_add_cos_sq (Real.pi * val y)
        have h6 : 1 / 2 ≤ |Real.cos (Real.pi * val y)| := by
          by_contra h7
          have h8 := not_le.1 h7
          have h9 := mul_self_le_mul_self (abs_nonneg _) h4
          have h10 := mul_self_le_mul_self (abs_nonneg _) h8.le
          rw [abs_mul_abs_self] at h9 h10
          rw [pow_two, pow_two] at h5
          linarith only [h5, h9, h10]
        refine le_trans ?_ (mul_le_mul (t0 h1) h6 (by norm_num) (abs_nonneg _))
        rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
        exact p_le (by norm_num)
    · refine (mul_le_mul t1 hc1 (abs_nonneg _) zero_le_one).trans ?_
      rw [one_mul, ← zpow_zero (2 : ℝ)]; exact p_le (by norm_num)
  refine ⟨r.1, ?_⟩
  have e2 : Real.sin (2 * (Real.pi * val y)) = 2 * q * (t * Real.cos (Real.pi * val y)) := by
    rw [Real.sin_two_mul, ← e]; ring
  rw [e2]
  by_cases h0 : t * Real.cos (Real.pi * val y) = 0
  · rw [h0] at r ⊢
    rw [val_rel_zero r, mul_zero]
  · refine (sign_rel (by norm_num) r.2 h0).2.trans ⟨fun h => mul_neg_of_pos_of_neg (by positivity) h,
      fun h => ?_⟩
    by_contra h1
    exact absurd h (not_lt.2 (mul_nonneg (by positivity) (not_lt.1 h1)))

/-- The special values. -/
private theorem ends (hs : IsSin s) (hc : IsCos c) : TanhEnds64 (tanhFn s c sh ch).run := by
  refine ⟨fun x y hx h0 => ?_, fun x y hy h0 => ?_, fun x y hx h0 hy n hn => snd_pole hs hc hx h0 hy n hn,
    fun x y hx hy n h => snd_zero hs hc hx hy n h, fun x y hx hy => ?_, fun x y hx => ?_,
    fun x y hx => ?_⟩
  · by_cases hy : Fin64 y
    · exact fst_zero hc hx h0 hy
    · rw [run_y hx hy]; exact ite_t ((IR.isZero64E_iff (env x y) (v# 1)).2 ⟨hx, h0⟩)
  · have hz := (IR.isZero64E_iff (env x y) (v# 0)).2 ⟨hy, h0⟩
    rcases IR.class64 x with hx | hx | hx | hx
    · exact snd_y hc hx hy h0
    · rw [run_inf (.inl hx)]; exact ite_t hz
    · rw [run_inf (.inr hx)]; exact ite_t hz
    · rw [run_nan hx]; exact ite_t hz
  · rw [run_y hx hy]
    refine ⟨fun h0 => ?_, IR.nan64E_isNaN (env x y) (v# 0)⟩
    have e : (two (yE.eval (env x y))).1 = ExecFloat.Binary.ofNatBits 0x7ff8000000000000 :=
      ite_f (fun h => h0 ((IR.isZero64E_iff (env x y) (v# 1)).1 h).2)
    rw [e]; exact nan_word
  · rw [run_inf hx]
    refine ⟨?_, fun hy h0 => ?_, fun hy => ?_⟩
    · by_cases hp : x = F64.inf64
      · rw [ite_eq_left hp]; exact ite_t ((IR.isPInf64E_iff (env x y) (v# 1)).2 hp)
      · rw [ite_eq_right hp]; exact ite_f (fun h => hp ((IR.isPInf64E_iff (env x y) (v# 1)).1 h))
    · refine (ite_f (fun h => h0 ((IR.isZero64E_iff (env x y) (v# 0)).1 h).2)).trans
        ((ite_t ((IR.isFin64E_iff (env x y) (v# 0)).2 hy)).trans ?_)
      obtain ⟨f, e⟩ := inf_sign hs hc hy
      have hu : (IR.Exp.mul64 (IR.call1 s.fn upE) (IR.call1 c.fn (v# 0))).eval (env x y) =
          s.fn.run (upF y) * c.fn.run y := by
        rw [← upE_eval (x := x)]; rfl
      exact zeroOf64E_eval _ _ (by rw [hu]; exact f) (by rw [hu]; exact e)
    · exact (ite_f (fun h => hy ((IR.isZero64E_iff (env x y) (v# 0)).1 h).1)).trans
        (ite_f (fun h => hy ((IR.isFin64E_iff (env x y) (v# 0)).1 h)))
  · rw [run_nan hx]
    refine ⟨nan_word, fun h => ?_⟩
    have e : (two (nanXE.eval (env x y))).2 = ExecFloat.Binary.ofNatBits 0x7ff8000000000000 :=
      ite_f (fun h' => h ((IR.isZero64E_iff (env x y) (v# 0)).1 h'))
    rw [e]; exact nan_word

end

variable (s c : Mathri.Pi.CertifiedPi64) (sh : Mathri.Sinh.CertifiedSinhCR)
  (ch : Mathri.Sinh.CertifiedCoshCR)

/-- The program. -/
def fn : IR.Fn2DI := swapFn64 "mathri_ctanpi_pe5" (tanhFn s c sh ch)

/-- **`mathri_ctanpi_pe5`**: each part within 32 ulp, and the special values. -/
theorem fn_spec (hs : IsSin s) (hc : IsCos c) : Spec64 (fn s c sh ch).run 5 := by
  have e : (fn s c sh ch).run = fun x y => ((tanhFn s c sh ch).run y x).swap := by
    funext x y; exact swapFn64_run _ _ x y
  rw [e]
  exact .of_tanh (fun u v hu hv h => main_close hs hc hu hv h) (ends hs hc)

/-- `mathri_ctanpi_pe5`, for a `sinpi` and a `cospi` correctly rounded. -/
def impl (hs : IsSin s) (hc : IsCos c) : CImpl ctanpi :=
  ⟨fn s c sh ch, 5, "Mathri.Complex.Tanpi.F64.PE5.fn_spec", fn_spec s c sh ch hs hc⟩

end Mathri.Complex.Tanpi.F64.PE5
