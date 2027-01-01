/-
The series path of the kernel: `D·S_0` as `(v.1 + v.2)·2^K` within `6.31` units of `2^-53` of `I_z(B, A)` and of `1 - I_z(B, A)` (`kerP_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.KerF
public import Mathri.Special.BetaincReg.F64.Head
import Mathri.Special.BetaincReg.F64.Lim
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem s300_one (t : Bool) : 1 ≤ s300 t := by unfold s300; split_ifs; exacts [one_le_pow₀ (by norm_num), le_rfl]

/-- **`I` with a scaled `y` in the series**: `W = I_(cz)/c^B`. -/
theorem inc_scaled {A B z : ℝ} (t : Bool) (hA : 1 ≤ A) (hB : 0 < B) (B8 : B ≤ 8) (h0 : 0 < z) (h1 : z < 1) (ht : t = true → A * (z * s300 t) ≤ 1 / 2 ^ 290) :
    |betainc B A (z * s300 t) / s300 t ^ B - betainc B A z| ≤ 1 / 2 ^ 285 * betainc B A z := by
  cases t
  · have : s300 false = 1 := by simp [s300]
    have A0 : 0 < A := by linarith only [hA]
    rw [this, Real.one_rpow, mul_one, div_one, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (betainc_nonneg hB A0 h0.le h1.le)
  · rw [mul_comm z]
    exact inc_tiny hA hB B8 h0 (s300_one _) (by rw [mul_comm _ z]; exact ht rfl)

/-- **The slope with a scaled `y`.** -/
theorem dn_scaled {A B z s : ℝ} (hA : 0 < A) (hB : 0 < B) (h0 : 0 < z) (s1 : 1 ≤ s) (h1 : z * s < 1) : dn B A (z * s) / s ^ B ≤ dn B A z := by
  have s0 : 0 < s := by linarith only [s1]
  have p := Real.rpow_pos_of_pos s0 B
  have zs : z ≤ z * s := le_mul_of_one_le_right h0.le s1
  have g := ProbabilityTheory.beta_pos hB hA
  unfold dn
  rw [Real.mul_rpow h0.le s0.le, div_right_comm, show z ^ B * s ^ B * (1 - z * s) ^ A / s ^ B = z ^ B * (1 - z * s) ^ A by field_simp]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (Real.rpow_pos_of_pos h0 _).le) g.le
  exact Real.rpow_le_rpow (by linarith only [h1]) (by linarith only [zs]) hA.le

theorem kerP_spec (b t : Bool) {A z : ℝ} {ap yp D : Pair} {B : Binary64} {c : ℕ} {G : ℝ} {K : ℤ} (hc : c < 8) (cB : c ≤ val B) (Bc : val B < c + 1)
    (ha : Dw 0 ap A) (na : Nm ap)
    (hA : 8 ≤ A) (hA' : A ≤ 2 ^ 835) (fB : Fin64 B) (h1 : 1 ≤ val B) (z0 : 0 < z) (z1 : z < 1) (hy : 1 / 2 ^ 888 ≤ z * s300 t)
      (hyp : Dw (2 ^ 10) yp (z * s300 t)) (ny : Nm yp)
    (h : 2 * (A + (val B - 1) / 2) * (z * s300 t) ≤ val B * (1 + 1 / 2 ^ 40) * (2 - z * s300 t)) (ht : t = true → A * (z * s300 t) ≤ 1 / 2 ^ 290)
    (hD : Da ((ggRho c + 40) / 1000 / 2 ^ 53 * G) D G) (G0 : 1 / 2 ^ 19 ≤ G) (G1 : G ≤ 2 ^ 5)
    (hG : G * 2 ^ K = (1 - z * s300 t) ^ A * z ^ val B * Real.Gamma (A + val B) / (Real.Gamma A * Real.Gamma (1 + val B))) :
    Fin64 (pMul b D (seF b ap B yp)).1 ∧ Fin64 (pMul b D (seF b ap B yp)).2 ∧ Nm (pMul b D (seF b ap B yp)) ∧ Hb K (val (pMul b D (seF b ap B yp)).1) ∧
      |(val (pMul b D (seF b ap B yp)).1 + val (pMul b D (seF b ap B yp)).2) * 2 ^ K - betainc (val B) A z| ≤ 631 / 100 / 2 ^ 53 * betainc (val B) A z ∧
      |(val (pMul b D (seF b ap B yp)).1 + val (pMul b D (seF b ap B yp)).2) * 2 ^ K - betainc (val B) A z| ≤ 631 / 100 / 2 ^ 53 * (1 - betainc (val B) A z) ∧
        1 / 2 ^ 40 ≤ 1 - betainc (val B) A z ∧
      |(val (pMul b D (seF b ap B yp)).1 + val (pMul b D (seF b ap B yp)).2) * 2 ^ K - betainc (val B) A z| ≤ 401 / 100 / 2 ^ 53 * dn (val B) A z ∧
        betainc (val B) A z ≤ 14 * dn (val B) A z := by
  have A0 : 0 < A := by linarith only [hA]
  have Bp : 0 < val B := by linarith only [h1]
  have c0 := s300_pos t
  have c1 := s300_one t
  have cb := Real.rpow_pos_of_pos c0 (val B)
  have c8 : (c : ℝ) + 1 ≤ 8 := by exact_mod_cast hc
  obtain ⟨κ, k0, k1, d, n, s13, k6, k4, hk⟩ := seJ_spec b hc cB Bc ha na hA hA' fB h1 hy hyp ny h hD G0 G1
  have eT : G * (2 ^ K * s300 t ^ val B) = srT A (val B) (z * s300 t) := by
    rw [← mul_assoc, hG, srT_eq A0 Bp, Real.mul_rpow z0.le c0.le]; ring
  obtain ⟨i1, i2⟩ := hk _ eT
  have near := inc_scaled t (by linarith only [hA] : 1 ≤ A) Bp (by linarith only [Bc, c8]) z0 z1 ht
  have K0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  have eW : G * srS A (val B) (z * s300 t) 0 * 2 ^ K = betainc (val B) A (z * s300 t) / s300 t ^ val B := by
    rw [← i1]; field_simp
  have e1 : |(val (pMul b D (seF b ap B yp)).1 + val (pMul b D (seF b ap B yp)).2) * 2 ^ K - betainc (val B) A (z * s300 t) / s300 t ^ val B| ≤
      κ / 2 ^ 53 * (betainc (val B) A (z * s300 t) / s300 t ^ val B) := by
    rw [← eW, ← sub_mul, abs_mul, abs_of_pos K0]
    have := mul_le_mul_of_nonneg_right d.err K0.le
    linarith only [this]
  have I0 := betainc_nonneg (a := val B) (b := A) Bp A0 z0.le z1.le
  have fin := (abs_add_le _ _).trans (add_le_add e1 near)
  rw [sub_add_sub_cancel] at fin
  have near' := (abs_le.1 near).2
  have m1 : κ / 2 ^ 53 * (betainc (val B) A (z * s300 t) / s300 t ^ val B) ≤ κ / 2 ^ 53 * ((1 + 1 / 2 ^ 285) * betainc (val B) A z) :=
    mul_le_mul_of_nonneg_left (by linarith only [near']) (by positivity)
  have m2 := mul_le_mul_of_nonneg_right k1 I0
  have q : (1 : ℝ) / 2 ^ 285 ≤ 1 / 2 ^ 70 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have m3 := mul_le_mul_of_nonneg_right q I0
  have kI := mul_nonneg k0 I0
  have m4 := mul_le_mul_of_nonneg_right q kI
  -- against the slope
  have pd := dn_scaled A0 Bp z0 c1 (by
    cases t
    · have : s300 false = 1 := by simp [s300]
      rw [this, mul_one]; exact z1
    · have := mul_le_mul_of_nonneg_right hA (mul_pos z0 c0).le
      linarith only [this, ht rfl, mul_pos z0 c0, (by norm_num : (1 : ℝ) / 2 ^ 290 ≤ 1)])
  have y01 : 0 < z * s300 t := mul_pos z0 c0
  have pd0 := dn_pos (a := val B) (b := A) Bp A0 z0 z1
  have eS : betainc (val B) A (z * s300 t) / s300 t ^ val B = srS A (val B) (z * s300 t) 0 * (dn (val B) A (z * s300 t) / s300 t ^ val B) / val B := by
    rw [← i1, mul_right_comm, eT, srT]; ring
  have S0 : 0 ≤ srS A (val B) (z * s300 t) 0 := by
    unfold srS
    exact tsum_nonneg fun i => Finset.prod_nonneg fun j _ => (srr_pos A0 Bp y01 _).le
  have g4 : κ * (betainc (val B) A (z * s300 t) / s300 t ^ val B) ≤ 4 * dn (val B) A z := by
    rw [eS]
    have e : κ * (srS A (val B) (z * s300 t) 0 * (dn (val B) A (z * s300 t) / s300 t ^ val B) / val B) =
      κ * srS A (val B) (z * s300 t) 0 / val B * (dn (val B) A (z * s300 t) / s300 t ^ val B) := by ring
    rw [e]
    have h1 : κ * srS A (val B) (z * s300 t) 0 / val B ≤ 4 := (div_le_iff₀ Bp).2 k4
    exact (mul_le_mul_of_nonneg_left pd (div_nonneg (mul_nonneg k0 S0) Bp.le)).trans (mul_le_mul_of_nonneg_right h1 pd0.le)
  have g14 : betainc (val B) A z ≤ 14 * dn (val B) A z := by
    have h1 : srS A (val B) (z * s300 t) 0 / val B ≤ 13 := (div_le_iff₀ Bp).2 (by linarith only [s13, h1])
    have h2 := (mul_le_mul_of_nonneg_left pd (div_nonneg S0 Bp.le)).trans (mul_le_mul_of_nonneg_right h1 pd0.le)
    have e : srS A (val B) (z * s300 t) 0 / val B * (dn (val B) A (z * s300 t) / s300 t ^ val B) = betainc (val B) A (z * s300 t) / s300 t ^ val B := by rw [eS]; ring
    rw [e] at h2
    linarith only [h2, (abs_le.1 near).1, m3, I0, (by norm_num : (1 : ℝ) / 2 ^ 70 ≤ 1 / 100), mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 70 ≤ 1 / 100) I0]
  refine ⟨d.fh, d.fl, n, ?_, ?_, (fun q : _ ∧ _ => ⟨q.1, q.2, by
    linarith only [fin, g4, g14, m3, pd0, mul_le_mul_of_nonneg_right (by norm_num : (14 : ℝ) / 2 ^ 70 ≤ 1 / 1000 / 2 ^ 53) pd0.le], g14⟩) ?_⟩
  · have p0 : 0 < z * s300 t := mul_pos z0 c0
    have pz : z * s300 t < 1 := by
      by_contra k
      have k1 := mul_le_mul_of_nonneg_right (by linarith only [hA, h1] : 8 ≤ A + (val B - 1) / 2) p0.le
      have k2 := mul_le_mul_of_nonneg_left (by linarith only [not_lt.1 k] : 2 - z * s300 t ≤ 1) (by positivity : 0 ≤ val B * (1 + 1 / 2 ^ 40))
      linarith only [k1, k2, h, not_lt.1 k, Bc, c8]
    have o := srS_one A0 Bp p0 pz 0
    have S0 : 0 < G * srS A (val B) (z * s300 t) 0 := mul_pos (lt_of_lt_of_le (by positivity) G0) (by linarith only [o])
    have S1 : G * srS A (val B) (z * s300 t) 0 ≤ 2 ^ 5 * 13 := mul_le_mul G1 s13 (by linarith only [o]) (by positivity)
    have S2 : 1 / 2 ^ 19 * 1 ≤ G * srS A (val B) (z * s300 t) 0 := mul_le_mul G0 o zero_le_one ((by positivity : (0 : ℝ) ≤ 1 / 2 ^ 19).trans G0)
    refine d.hb ?_ (by rw [abs_of_pos S0]; exact le_trans (by norm_num) S2) (by rw [abs_of_pos S0]; exact S1.trans (by norm_num)) K
    rw [abs_of_pos S0]; exact mul_le_mul_of_nonneg_right (by linarith only [k1]) S0.le
  · linarith only [fin, m1, m2, m3, m4, I0]
  · cases t
    · have s1 : s300 false = 1 := by simp [s300]
      rw [s1, Real.one_rpow, div_one, mul_one] at e1
      rw [s1, mul_one] at i2
      have I1 := betainc_le_one (a := val B) (b := A) Bp A0 z0.le z1.le
      have low := mul_le_mul_of_nonneg_right k6 I0
      exact ⟨by linarith only [e1, i2, I1], by linarith only [i2, low, (by norm_num : (1 : ℝ) / 2 ^ 40 ≤ 1 / 1000)]⟩
    · have s1 : s300 true = 2 ^ 300 := by simp [s300]
      have b1 : 2 ^ 300 ≤ s300 true ^ val B := by
        have := Real.rpow_le_rpow_of_exponent_le c1 h1
        rwa [Real.rpow_one, s1] at this
      have p0 : 0 < z * s300 true := mul_pos z0 c0
      have p1 : z * s300 true ≤ 1 := by
        have := mul_le_mul_of_nonneg_right hA p0.le
        linarith only [this, ht rfl, p0, (by norm_num : (1 : ℝ) / 2 ^ 290 ≤ 1)]
      have I1 := betainc_le_one (a := val B) (b := A) Bp A0 p0.le p1
      have q0 : betainc (val B) A (z * s300 true) / s300 true ^ val B ≤ 1 / 2 ^ 300 := by
        rw [div_le_div_iff₀ cb (by positivity)]
        have := mul_le_mul_of_nonneg_right I1 (by positivity : (0 : ℝ) ≤ 2 ^ 300)
        linarith only [this, b1]
      have near2 := (abs_le.1 near).1
      have q1 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 70 := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
      have low : 1 / 2 ^ 40 ≤ 1 - betainc (val B) A z := by linarith only [q0, near2, q1, q, I0, m3, (by norm_num : (1 : ℝ) / 2 ^ 70 + 1 / 2 ^ 40 ≤ 1 / 4)]
      exact ⟨by linarith only [fin, m1, m2, m3, m4, I0, q0, near2, q1], low⟩

end Mathri.Special.BetaincReg.F64
