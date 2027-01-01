/-
`I_x(a, b)` over its slope in `logit x`, up to the mean, as Mills' ratio: `I ≤ dn · 2 / (n + √(n² + c m))` (`mills`), and what follows for the relative error of
the root (`kI8`, `kJ2`, `kJ1`).
-/
module

public import Mathri.Special.BetaincInv.Real
import Mathri.Special.BetaincReg.Cmp
import Mathri.Special.BetaincReg.Loss
import Mathri.Special.BetaincInv.Slope
import Mathri.Special.BetaincReg.F64.SerReal
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv

open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 FloatLib.Numerics Set

variable {a b x : ℝ}

theorem mills {c : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (c0 : 0 < c)
    (H : ∀ t ∈ Ioo 0 x, c * (1 - 2 * t) ≤ (2 - c) * √((a - (a + b) * t) ^ 2 + c * ((a + b) * (t * (1 - t)))) + 2 * (a - (a + b) * t)) :
    betainc a b x ≤ dn a b x * (2 / (a - (a + b) * x + √((a - (a + b) * x) ^ 2 + c * ((a + b) * (x * (1 - x)))))) := by
  have ab : 0 < a + b := by positivity
  have pos : ∀ t ∈ Ioc 0 x, 0 < c * ((a + b) * (t * (1 - t))) := fun t ht =>
    mul_pos c0 (mul_pos ab (mul_pos ht.1 (by linarith only [ht.2, h1])))
  have den : ∀ t ∈ Icc 0 x, 0 < a - (a + b) * t + √((a - (a + b) * t) ^ 2 + c * ((a + b) * (t * (1 - t)))) := fun t ht => by
    rcases ht.1.eq_or_lt with e | e
    · subst e
      have := Real.sqrt_nonneg ((a - (a + b) * 0) ^ 2 + c * ((a + b) * (0 * (1 - 0))))
      linarith only [this, ha]
    · have := Real.sqrt_lt_sqrt (sq_nonneg _) (lt_add_of_pos_right ((a - (a + b) * t) ^ 2) (pos t ⟨e, ht.2⟩))
      rw [Real.sqrt_sq_eq_abs] at this
      linarith only [this, neg_abs_le (a - (a + b) * t)]
  refine le_fac ha hb h0 h1 (C := fun t => 2 / (a - (a + b) * t + √((a - (a + b) * t) ^ 2 + c * ((a + b) * (t * (1 - t))))))
    (C' := fun t => 2 * ((a + b) + (2 * (a - (a + b) * t) * (a + b) - c * ((a + b) * (1 - 2 * t))) / (2 * √((a - (a + b) * t) ^ 2 + c * ((a + b) * (t * (1 - t)))))) /
      (a - (a + b) * t + √((a - (a + b) * t) ^ 2 + c * ((a + b) * (t * (1 - t))))) ^ 2) ?_ (fun t ht => ?_) fun t ht => ?_
  · exact continuousOn_const.div (by fun_prop) fun t ht => (den t ht).ne'
  · have q := pos t ⟨ht.1, ht.2.le⟩
    have D := den t ⟨ht.1.le, ht.2.le⟩
    have R := add_pos_of_nonneg_of_pos (sq_nonneg (a - (a + b) * t)) q
    have d1 : HasDerivAt (fun t => a - (a + b) * t) (-(a + b)) t := by
      simpa using ((hasDerivAt_id t).const_mul (a + b)).const_sub a
    have d2 : HasDerivAt (fun t => c * ((a + b) * (t * (1 - t)))) (c * ((a + b) * (1 - 2 * t))) t := by
      refine (((hasDerivAt_id t).mul ((hasDerivAt_id t).const_sub 1)).const_mul (a + b)).const_mul c |>.congr_deriv ?_
      simp only [id]; ring
    have d3 : HasDerivAt (fun t => √((a - (a + b) * t) ^ 2 + c * ((a + b) * (t * (1 - t))))) ((2 * (a - (a + b) * t) * -(a + b) + c * ((a + b) * (1 - 2 * t))) /
        (2 * √((a - (a + b) * t) ^ 2 + c * ((a + b) * (t * (1 - t)))))) t := by
      refine (((d1.pow 2).add d2).sqrt R.ne').congr_deriv ?_
      norm_num
    refine ((hasDerivAt_const t (2 : ℝ)).div (d1.add d3) D.ne').congr_deriv ?_
    show (0 * (a - (a + b) * t + √((a - (a + b) * t) ^ 2 + c * ((a + b) * (t * (1 - t))))) - 2 * (-(a + b) + _)) / (a - (a + b) * t + √((a - (a + b) * t) ^ 2 +
      c * ((a + b) * (t * (1 - t))))) ^ 2 = _
    ring
  · have q := pos t ⟨ht.1, ht.2.le⟩
    have D := den t ⟨ht.1.le, ht.2.le⟩
    have R := add_pos_of_nonneg_of_pos (sq_nonneg (a - (a + b) * t)) q
    have h := H t ht
    have sq := Real.mul_self_sqrt R.le
    have s0 := Real.sqrt_pos.2 R
    have m0 : 0 < (a + b) * (t * (1 - t)) := mul_pos ab (mul_pos ht.1 (by linarith only [ht.2, h1]))
    generalize √((a - (a + b) * t) ^ 2 + c * ((a + b) * (t * (1 - t)))) = s at *
    obtain ⟨n, hn'⟩ : ∃ n, n = a - (a + b) * t := ⟨_, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, m = (a + b) * (t * (1 - t)) := ⟨_, rfl⟩
    rw [← hn'] at D h sq ⊢
    rw [← hm] at m0 sq
    have s1 := s0.ne'
    have D1 := D.ne'
    have e : t * (1 - t) * (2 * (a + b + (2 * n * (a + b) - c * ((a + b) * (1 - 2 * t))) / (2 * s)) / (n + s) ^ 2) + n * (2 / (n + s)) =
        1 + m * ((2 - c) * s + 2 * n - c * (1 - 2 * t)) / (s * (n + s) ^ 2) := by
      have k : t * (1 - t) * (2 * (a + b + (2 * n * (a + b) - c * ((a + b) * (1 - 2 * t))) / (2 * s)) / (n + s) ^ 2) =
          m * (2 * s + 2 * n - c * (1 - 2 * t)) / (s * (n + s) ^ 2) := by
        rw [hm]; field_simp; ring
      rw [k]
      field_simp
      linear_combination (-s) * sq
    rw [e]
    have : 0 ≤ m * ((2 - c) * s + 2 * n - c * (1 - 2 * t)) / (s * (n + s) ^ 2) :=
      div_nonneg (mul_nonneg m0.le (by linarith only [h])) (by positivity)
    linarith only [this]

/-- A bound for the ratio from one of its denominator. -/
private theorem use {c k : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (c0 : 0 < c) (k0 : 0 < k)
    (H : ∀ t ∈ Ioo 0 x, c * (1 - 2 * t) ≤ (2 - c) * √((a - (a + b) * t) ^ 2 + c * ((a + b) * (t * (1 - t)))) + 2 * (a - (a + b) * t))
    (hk : 2 / k ≤ a - (a + b) * x + √((a - (a + b) * x) ^ 2 + c * ((a + b) * (x * (1 - x))))) : betainc a b x ≤ dn a b x * k := by
  refine (mills ha hb h0 h1 c0 H).trans (mul_le_mul_of_nonneg_left ?_ (dn_pos ha hb h0 h1).le)
  have p : 0 < 2 / k := by positivity
  rw [div_le_iff₀ (p.trans_le hk)]
  have := mul_le_mul_of_nonneg_left hk k0.le
  rwa [mul_div_cancel₀ _ k0.ne'] at this

/-- `I` for `a ≥ 8`, on the left half and up to the mean. -/
theorem kI8 (ha : 8 ≤ a) (hb : 0 < b) (h0 : 0 < x) (h1 : x ≤ 1 / 2) (hn : 0 ≤ a - (a + b) * x) : (1 - x) * betainc a b x ≤ 71 / 100 * dn a b x := by
  have a0 : 0 < a := by linarith only [ha]
  have w0 : 0 < 1 - x := by linarith only [h1]
  have h := use (c := 1) (k := 71 / 100 / (1 - x)) a0 hb h0 (by linarith only [h1]) one_pos (by positivity) (fun t ht => ?_) ?_
  · have := mul_le_mul_of_nonneg_left h w0.le
    rwa [show (1 - x) * (dn a b x * (71 / 100 / (1 - x))) = 71 / 100 * dn a b x by field_simp] at this
  · have q := mul_le_mul_of_nonneg_left ht.2.le (by positivity : 0 ≤ a + b)
    obtain ⟨n, e⟩ : ∃ n, n = a - (a + b) * t := ⟨_, rfl⟩
    have n0 : 0 ≤ n := by rw [e]; linarith only [q, hn]
    have m : (a + b) * (t * (1 - t)) = (a - n) * (1 - t) := by rw [e]; ring
    rw [m, ← e]
    have t0 := ht.1
    have : 1 ≤ √(n ^ 2 + 1 * ((a - n) * (1 - t))) + n := by
      rcases le_or_gt 1 n with c | c
      · linarith only [c, Real.sqrt_nonneg (n ^ 2 + 1 * ((a - n) * (1 - t)))]
      · have : 1 ≤ √(n ^ 2 + 1 * ((a - n) * (1 - t))) := by
          refine Real.one_le_sqrt.2 ?_
          have := mul_le_mul (by linarith only [ha, c] : 7 ≤ a - n) (by linarith only [ht.2, h1] : 1 / 2 ≤ 1 - t) (by norm_num) (by linarith only [ha, c])
          linarith only [this, sq_nonneg n]
        linarith only [this, n0]
    linarith only [this, n0, t0]
  · obtain ⟨n, e⟩ : ∃ n, n = a - (a + b) * x := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w, w = 1 - x := ⟨_, rfl⟩
    have m : (a + b) * (x * (1 - x)) = (a - n) * w := by rw [e, hw]; ring
    rw [m, ← e, ← hw]
    rw [← e] at hn
    rw [← hw] at w0
    have w1 : w ≤ 1 := by rw [hw]; linarith only [h0]
    rw [show 2 / (71 / 100 / w) = 200 / 71 * w by field_simp; norm_num]
    rcases le_or_gt (200 / 71 * w) n with c | c
    · linarith only [c, Real.sqrt_nonneg (n ^ 2 + 1 * ((a - n) * w))]
    · refine sub_le_iff_le_add'.1 (Real.le_sqrt_of_sq_le ?_)
      have p1 := mul_le_mul_of_nonneg_right ha w0.le
      have p2 := mul_nonneg hn w0.le
      have p3 := mul_le_mul_of_nonneg_left w1 w0.le
      linarith only [p1, p2, p3, w0]

/-- `1 - I` for `2 ≤ a ≤ b`, from the mean on. -/
theorem kJ2 (ha : 2 ≤ a) (hab : a ≤ b) (h0 : 0 < x) (h1 : x < 1) (hn : a ≤ (a + b) * x) : (1 - x) * (1 - betainc a b x) ≤ √(2 * (1 - x) / a) * dn a b x := by
  have a0 : 0 < a := by linarith only [ha]
  have b0 : 0 < b := by linarith only [a0, hab]
  have w0 : 0 < 1 - x := by linarith only [h1]
  have co := betainc_add_betainc a0 b0 h0.le h1.le
  have r0 : 0 < √(2 * (1 - x) / a) := Real.sqrt_pos.2 (by positivity)
  have hn' : 0 ≤ b - (b + a) * (1 - x) := by linarith only [hn]
  have h := use (a := b) (b := a) (x := 1 - x) (c := 2) (k := √(2 * (1 - x) / a) / (1 - x)) b0 a0 w0 (by linarith only [h0]) two_pos (by positivity) (fun t ht => ?_) ?_
  · have := mul_le_mul_of_nonneg_left h w0.le
    rw [dn_symm, show betainc b a (1 - x) = 1 - betainc a b x by linarith only [co]] at this
    rwa [show (1 - x) * (dn a b x * (√(2 * (1 - x) / a) / (1 - x))) = √(2 * (1 - x) / a) * dn a b x by field_simp] at this
  · -- `n - 1 + 2 t` falls in `t`, and is at least 0 at the mean
    have q := mul_le_mul_of_nonneg_left ht.2.le (by linarith only [ha, hab] : 0 ≤ b + a - 2)
    have q2 : 0 ≤ (b - (b + a) * (1 - x)) * (b + a - 2) := mul_nonneg hn' (by linarith only [ha, hab])
    have : 0 ≤ (b + a) * (b - (b + a) * t - 1 + 2 * t) := by
      have q3 := mul_le_mul_of_nonneg_left q (by positivity : 0 ≤ b + a)
      linarith only [q2, q3, hab]
    have := nonneg_of_mul_nonneg_right this (by positivity)
    linarith only [this]
  · obtain ⟨n, e⟩ : ∃ n, n = b - (b + a) * (1 - x) := ⟨_, rfl⟩
    rw [← e] at hn' ⊢
    have m : a * (1 - x) ≤ (b + a) * ((1 - x) * (1 - (1 - x))) := by
      have := mul_nonneg hn' w0.le
      rw [e] at this
      linarith only [this]
    refine le_trans ?_ (le_add_of_nonneg_left hn')
    refine le_trans (Real.le_sqrt_of_sq_le (y := 2 * (a * (1 - x))) (le_of_eq ?_)) (Real.sqrt_le_sqrt (by linarith only [m, sq_nonneg n]))
    rw [div_pow, div_pow, Real.sq_sqrt (by positivity)]
    field_simp

/-- `1 - I` for `2 ≤ a ≤ 8` and any `b`, from about the mean on. -/
theorem kJ2' (ha : 2 ≤ a) (a8 : a ≤ 8) (b0 : 0 < b) (h0 : 0 < x) (h1 : x ≤ 1 / 2) (hn : a * (1 - 1 / 2 ^ 28) ≤ (a + b) * x) :
    (1 - x) * (1 - betainc a b x) ≤ 102 / 100 * dn a b x := by
  have a0 : 0 < a := by linarith only [ha]
  have w0 : 0 < 1 - x := by linarith only [h1]
  have co := betainc_add_betainc a0 b0 h0.le (by linarith only [h1] : x ≤ 1)
  have abx := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ a + b)
  have ab4 : 39 / 10 ≤ a + b := by linarith only [abx, hn, ha]
  have h := use (a := b) (b := a) (x := 1 - x) (c := 195 / 100) (k := 102 / 100 / (1 - x)) b0 a0 w0 (by linarith only [h0]) (by norm_num) (by positivity) (fun t ht => ?_) ?_
  · have := mul_le_mul_of_nonneg_left h w0.le
    rw [dn_symm, show betainc b a (1 - x) = 1 - betainc a b x by linarith only [co]] at this
    rwa [show (1 - x) * (dn a b x * (102 / 100 / (1 - x))) = 102 / 100 * dn a b x by field_simp] at this
  · obtain ⟨u, hu⟩ : ∃ u, u = 1 - x - t := ⟨_, rfl⟩
    have u0 : 0 < u := by rw [hu]; linarith only [ht.2]
    have e : b - (b + a) * t = (a + b) * x - a + (a + b) * u := by rw [hu]; ring
    have k := mul_le_mul_of_nonneg_right ab4 u0.le
    have s := Real.sqrt_nonneg ((b - (b + a) * t) ^ 2 + 195 / 100 * ((b + a) * (t * (1 - t))))
    rcases le_or_gt (1 / 2 ^ 27) u with c | c
    · have k2 := mul_le_mul_of_nonneg_left c (by positivity : 0 ≤ a + b)
      linarith only [e, k, k2, s, hn, hu, h1, b0, a0]
    · have t4 : 49 / 100 ≤ t := by linarith only [hu, c, h1]
      have m : 49 / 100 * ((a + b) * x) ≤ (b + a) * (t * (1 - t)) := by
        have := mul_le_mul t4 (by linarith only [hu, u0] : x ≤ 1 - t) h0.le (by linarith only [t4])
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ b + a)
        linarith only [this]
      have s1 : 1 ≤ √((b - (b + a) * t) ^ 2 + 195 / 100 * ((b + a) * (t * (1 - t)))) :=
        Real.one_le_sqrt.2 (by linarith only [m, hn, ha, sq_nonneg (b - (b + a) * t)])
      linarith only [e, k, s1, hn, hu, h1, a8, mul_pos (by positivity : 0 < a + b) u0]
  · obtain ⟨n, e⟩ : ∃ n, n = b - (b + a) * (1 - x) := ⟨_, rfl⟩
    rw [← e]
    have n0 : -(1 / 2 ^ 25) ≤ n := by rw [e]; linarith only [hn, a8]
    have m : a * (1 - 1 / 2 ^ 28) * (1 - x) ≤ (b + a) * ((1 - x) * (1 - (1 - x))) := by
      have := mul_le_mul_of_nonneg_right hn w0.le
      linarith only [this]
    have s : 197 / 100 * (1 - x) ≤ √(n ^ 2 + 195 / 100 * ((b + a) * ((1 - x) * (1 - (1 - x))))) := by
      refine Real.le_sqrt_of_sq_le ?_
      have p1 := mul_le_mul_of_nonneg_right ha w0.le
      have p2 := mul_nonneg h0.le w0.le
      linarith only [m, p1, p2, w0, sq_nonneg n]
    rw [show 2 / (102 / 100 / (1 - x)) = 200 / 102 * (1 - x) by field_simp; norm_num]
    linarith only [s, n0, h1]

/-- `1 - I` for `a ≤ 2`, from about the mean on; for `a < 1` from about `1/(a + b)` on. -/
theorem kJ1 (a0 : 0 < a) (ha : a ≤ 2) (hb : 0 < b) (h0 : 0 < x) (h1 : x ≤ 1 / 2) (hn : a * (1 - 1 / 2 ^ 28) ≤ (a + b) * x) (hn' : 1 - 1 / 2 ^ 28 ≤ (a + b) * x) :
    (1 - x) * (1 - betainc a b x) ≤ 102 / 100 * dn a b x := by
  have w0 : 0 < 1 - x := by linarith only [h1]
  have x1 : x < 1 := by linarith only [h1]
  have co := betainc_add_betainc a0 hb h0.le x1.le
  have D := dn_pos a0 hb h0 x1
  have bx : 0 < b * x := mul_pos hb h0
  have e1 : 1 - (1 - x) = x := by ring
  rcases le_or_gt a 1 with c | c
  · have h := frA hb a0 c w0 (by linarith only [h0])
    rw [dn_symm, e1, show betainc b a (1 - x) = 1 - betainc a b x by linarith only [co]] at h
    refine (mul_le_mul_of_nonneg_left h w0.le).trans ?_
    rw [mul_left_comm, mul_one_div, mul_comm (102 / 100)]
    refine mul_le_mul_of_nonneg_left ((div_le_iff₀ bx).2 ?_) D.le
    have := mul_le_mul_of_nonneg_right c h0.le
    linarith only [this, hn', h1]
  · have h := frB hb c.le ha w0 (by linarith only [h0])
    rw [dn_symm, e1, show betainc b a (1 - x) = 1 - betainc a b x by linarith only [co]] at h
    refine (mul_le_mul_of_nonneg_left h w0.le).trans ?_
    rw [mul_left_comm, mul_comm (102 / 100)]
    refine mul_le_mul_of_nonneg_left ?_ D.le
    -- `r = (1 + 1/1000) ρ` with `ρ a ≤ 1`
    obtain ⟨r, hr⟩ : ∃ r, (1 - x) / (b * x) = 1001 / 1000 * r := ⟨1000 / 1001 * ((1 - x) / (b * x)), by ring⟩
    have r0 : 0 < r := by
      have : 0 < 1001 / 1000 * r := by rw [← hr]; positivity
      linarith only [this]
    have r1 : r * a ≤ 1 := by
      have : (1 - x) / (b * x) * a ≤ 1001 / 1000 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ bx]
        have := mul_le_mul_of_nonneg_left h1 a0.le
        linarith only [hn, this, a0]
      rw [hr] at this; linarith only [this]
    have e : (1 - x) * (1 / (b * x) + (a - 1) / (b * (b + 1)) * ((1 - x) / x ^ 2)) = (1 - x) / (b * x) + (a - 1) * ((1 - x) / (b * x)) ^ 2 * (b / (b + 1)) := by
      field_simp
    rw [e, hr]
    have b1 : b / (b + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith only)
    have q := mul_le_mul_of_nonneg_left b1 (mul_nonneg (by linarith only [c] : 0 ≤ a - 1) (sq_nonneg (1001 / 1000 * r)))
    -- `r + (a - 1) r² ≤ 1` for `r ≤ 1/a`
    have r2 : r ≤ 1 := by
      have := mul_le_mul_of_nonneg_left c.le r0.le
      linarith only [this, r1]
    have u := mul_nonneg r0.le (sub_nonneg.2 r1)
    have v := mul_nonneg r0.le (sub_nonneg.2 r2)
    have k : (a - 1) * r ^ 2 ≤ 1 - r := by linarith only [u, v, r2, sq_nonneg (1 - r)]
    linarith only [q, k, r2, r0]

/-! ## Two parameters below 8 -/

/-- `a + 1` for `a` in the front of the series. -/
private theorem srT_succ (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) : srT b (a + 1) x = srT b a x * (((a + b) * x) / (a + 1)) := by
  have g1 := (Real.Gamma_pos_of_pos ha).ne'
  have g2 := (Real.Gamma_pos_of_pos hb).ne'
  have g3 := (Real.Gamma_pos_of_pos (by positivity : 0 < a + b)).ne'
  have ab : a + b ≠ 0 := by positivity
  rw [srT, srT, dn, dn, ProbabilityTheory.beta, ProbabilityTheory.beta, Real.rpow_add h0, Real.rpow_one, Real.Gamma_add_one ha.ne', show a + 1 + b = a + b + 1 by ring,
    Real.Gamma_add_one ab]
  field_simp

private theorem step_q {q : ℝ} (ha : 0 < a) (hb : 0 < b) (h0 : 0 < x) (h1 : x < 1) (hq : ((a + b) * x) / (a + 1) ≤ q) : srT b (a + 1) x ≤ srT b a x * q := by
  rw [srT_succ ha hb h0]; exact mul_le_mul_of_nonneg_left hq (srT_pos hb ha h0 h1).le

/-- **Two parameters below 8, up to about the mean**: the errors of the kernel's eight terms and of the rest. -/
theorem kIb (ha : 1 ≤ a) (a8 : a ≤ 8) (hb : 0 < b) (h0 : 0 < x) (h1 : x ≤ 1 / 2) (hn : (a + b) * x ≤ a * (1 + 1 / 2 ^ 28)) :
    121 / 100 * betainc a b x + 57 / 10 * betainc (a + 8) b x ≤ 69 / 10 * dn a b x := by
  have a0 : 0 < a := by linarith only [ha]
  have x1 : x < 1 := by linarith only [h1]
  obtain ⟨q, hq⟩ : ∃ q, q = a * (1 + 1 / 2 ^ 28) / (a + 1) := ⟨_, rfl⟩
  have q0 : 0 < q := by rw [hq]; positivity
  have eq : q * (a + 1) = a * (1 + 1 / 2 ^ 28) := by rw [hq]; field_simp
  have q1 : q < 1 := by rw [hq, div_lt_one (by positivity)]; linarith only [a8]
  -- the ratios, also for `a + i`
  have rat : ∀ i j : ℝ, 0 ≤ i → 0 ≤ j → (a + i + b + j) * x / (a + i + 1 + j) ≤ q := fun i j i0 j0 => by
    rw [div_le_iff₀ (by positivity)]
    have k := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ i + j)
    have q2 : 1 / 2 ≤ q := by rw [hq, le_div_iff₀ (by positivity)]; linarith only [ha]
    have k2 := mul_le_mul_of_nonneg_right q2 (by positivity : 0 ≤ i + j)
    linarith only [k, k2, eq, hn]
  have S : ∀ i : ℝ, 0 ≤ i → srS b (a + i) x 0 ≤ 1 / (1 - q) := fun i i0 => srS_le hb (by positivity) h0 x1 q1 fun j _ => by
    have := rat i j i0 j.cast_nonneg
    unfold srr
    rwa [show b + (a + i) + (j : ℝ) = a + i + b + j by ring]
  have T0 := srT_pos hb a0 h0 x1
  have st : ∀ n : ℕ, srT b (a + n) x ≤ srT b a x * q ^ n := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      have r := rat n 0 n.cast_nonneg le_rfl
      rw [add_zero, add_zero] at r
      have := step_q (a := a + n) (by positivity) hb h0 x1 r
      rw [Nat.cast_succ, ← add_assoc, pow_succ, ← mul_assoc]
      exact this.trans (mul_le_mul_of_nonneg_right ih q0.le)
  have T8 := st 8
  rw [Nat.cast_ofNat] at T8
  have i1 : betainc a b x = srT b a x * srS b a x 0 := inc_eq hb a0 h0 x1
  have i8 : betainc (a + 8) b x = srT b (a + 8) x * srS b (a + 8) x 0 := inc_eq hb (by positivity) h0 x1
  have S0 := S 0 le_rfl
  rw [add_zero] at S0
  have S8 := S 8 (by norm_num)
  have Q0 : 0 < 1 / (1 - q) := one_div_pos.2 (by linarith only [q1])
  have j1 := mul_le_mul_of_nonneg_left S0 T0.le
  have j8 := mul_le_mul T8 S8 (by linarith only [srS_one hb (by positivity : 0 < a + 8) h0 x1 0]) (by positivity)
  rw [← i1] at j1
  rw [← i8] at j8
  -- `1/(1-q) ≤ 1.001 (a+1)`
  have Q1 : 1 / (1 - q) ≤ 1001 / 1000 * (a + 1) := by
    rw [div_le_iff₀ (by linarith only [q1])]; linarith only [eq, a8, ha]
  have ed : srT b a x * a = dn a b x := by rw [srT, div_mul_cancel₀ _ a0.ne']
  have key : (121 / 100 + 57 / 10 * q ^ 8) * (1001 / 1000 * (a + 1)) ≤ 69 / 10 * a := by
    rcases le_or_gt a 2 with c | c
    · have q2 : q ≤ 67 / 100 := by rw [hq, div_le_iff₀ (by positivity)]; linarith only [c]
      have q8 := pow_le_pow_left₀ q0.le q2 8
      have := mul_le_mul_of_nonneg_right (by linarith only [q8, (by norm_num : (67 / 100 : ℝ) ^ 8 ≤ 5 / 100)] : 121 / 100 + 57 / 10 * q ^ 8 ≤ 15 / 10) (by positivity : 0 ≤ 1001 / 1000 * (a + 1))
      linarith only [this, ha]
    · have q2 : q ≤ 89 / 100 := by rw [hq, div_le_iff₀ (by positivity)]; linarith only [a8]
      have q8 := pow_le_pow_left₀ q0.le q2 8
      have := mul_le_mul_of_nonneg_right (by linarith only [q8, (by norm_num : (89 / 100 : ℝ) ^ 8 ≤ 40 / 100)] : 121 / 100 + 57 / 10 * q ^ 8 ≤ 35 / 10) (by positivity : 0 ≤ 1001 / 1000 * (a + 1))
      linarith only [this, c]
  have k1 := mul_le_mul_of_nonneg_left Q1 (by positivity : 0 ≤ srT b a x * (121 / 100 + 57 / 10 * q ^ 8))
  have k2 := mul_le_mul_of_nonneg_left key T0.le
  rw [← ed]
  linarith only [j1, j8, k1, k2]

end Mathri.Special.BetaincInv
