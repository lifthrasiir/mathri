/-
The errors of the two polynomials of the FMA-free `mathri_tanf_p0` (`Mathri.Tan.nfSinM`,
`nfCosM`), in any rounding mode: `nfSin_spec` (within `14·2^-31` relative of `sin(π·y/128)`) and
`nfCos_spec` (within `2^-30` relative of `cos(π·y/128)`), from what an instance proves
(`Mathri.Tan.NFInst`).
-/
module

public import Mathri.Tan.F32.P0.NoFma.Kernel

@[expose] public section

namespace Mathri.Tan

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Kernel

set_option exponentiation.threshold 2000

/-! ## The polynomials -/

/-- `z = y·y` and `z2 = z·z`, against `S = y²` and `S²`. -/
private theorem nf_zz (m : Mode) {y : Binary64} (hy : Fin64 y) (hyB : |val y| ≤ nfB) :
    Fin64 (ExecFloat.Binary.mul y y m) ∧
      |val (ExecFloat.Binary.mul y y m) - val y ^ 2| ≤ nfEz (val y ^ 2) ∧
      Fin64 (ExecFloat.Binary.mul (ExecFloat.Binary.mul y y m) (ExecFloat.Binary.mul y y m) m) ∧
      |val (ExecFloat.Binary.mul (ExecFloat.Binary.mul y y m) (ExecFloat.Binary.mul y y m) m) -
        (val y ^ 2) ^ 2| ≤ nfEz2 (val y ^ 2) := by
  set S := val y ^ 2 with hS
  have hS0 : 0 ≤ S := sq_nonneg _
  have hSB : S ≤ 1100 := by
    rw [hS, ← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) hyB 2
    unfold nfB at this; nlinarith
  have hyy : val y * val y = S := by rw [hS]; ring
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 40 = 2 ^ (40 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fz, ez⟩ := mulM_err m hy hy (by rw [hyy, abs_of_nonneg hS0]; linarith)
  rw [hyy, abs_of_nonneg hS0] at ez
  have ez' : |val (ExecFloat.Binary.mul y y m) - S| ≤ nfEz S := by unfold nfEz; exact ez
  generalize ExecFloat.Binary.mul y y m = z at fz ez ez' ⊢
  have u0 : (0 : ℝ) ≤ u := by positivity
  have η0 : (0 : ℝ) ≤ η := by positivity
  have hE0 : 0 ≤ nfEz S := by unfold nfEz; positivity
  have hE1 : nfEz S ≤ 1 := by
    unfold nfEz
    have hu : 2 * u = 1 / 4503599627370496 := by unfold u; norm_num
    have : (η : ℝ) ≤ 1 / 4 := by rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl]; norm_num
    rw [hu]
    linarith only [this, hSB]
  have hza : |val z| ≤ S + nfEz S := by
    have := abs_sub_abs_le_abs_sub (val z) S; rw [abs_of_nonneg hS0] at this; linarith
  have hzz : |val z * val z| ≤ (S + nfEz S) ^ 2 := by
    rw [abs_mul, sq]; exact mul_le_mul hza hza (abs_nonneg _) (by positivity)
  obtain ⟨fz2, ez2⟩ := mulM_err m fz fz (hzz.trans (by nlinarith))
  refine ⟨fz, ez', fz2, ?_⟩
  have hd : |val z * val z - S ^ 2| ≤ (2 * S + nfEz S) * nfEz S := by
    have e : val z * val z - S ^ 2 = (val z - S) * (val z + S) := by ring
    rw [e, abs_mul]
    have : |val z + S| ≤ 2 * S + nfEz S := by
      have := abs_add_le (val z) S; rw [abs_of_nonneg hS0] at this; linarith
    rw [mul_comm]
    exact mul_le_mul this ez' (abs_nonneg _) (by positivity)
  have h2 : 2 * u * |val z * val z| ≤ 2 * u * (S + nfEz S) ^ 2 :=
    mul_le_mul_of_nonneg_left hzz (by positivity)
  have := abs_sub_le (val (ExecFloat.Binary.mul z z m)) (val z * val z) (S ^ 2)
  unfold nfEz2
  linarith

/-- The last product and the approximation, on real numbers. -/
private theorem sin_real {yv p s Q E Tq R rs k L sv : ℝ}
    (es : |s - yv * p| ≤ 2 * u * |yv * p| + 2 * η) (ep : |p - Q| ≤ E)
    (hr : E + 2 * u * (|Q| + E) ≤ rs)
    (ha : |Q - Tq| + R + rs ≤ 14 / 2 ^ 31 * k * L)
    (htay : |sv - yv * Tq| ≤ |yv| * R) (hlow : |yv| * (k * L) ≤ |sv|) :
    |s - sv| ≤ 14 / 2 ^ 31 * |sv| + 2 * η := by
  have ya := abs_nonneg yv
  have u0 : (0 : ℝ) ≤ u := by positivity
  have hpa : |p| ≤ |Q| + E := by have := abs_sub_abs_le_abs_sub p Q; linarith only [this, ep]
  have h1 : |s - yv * Q| ≤ |yv| * rs + 2 * η := by
    have hb : |yv * p - yv * Q| ≤ |yv| * E := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left ep ya
    have hc : 2 * u * |yv * p| ≤ |yv| * (2 * u * (|Q| + E)) := by
      rw [abs_mul, show 2 * u * (|yv| * |p|) = |yv| * (2 * u * |p|) by ring]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpa (by positivity)) ya
    have hd : |yv| * E + |yv| * (2 * u * (|Q| + E)) ≤ |yv| * rs := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith only [hr]) ya
    have := abs_sub_le s (yv * p) (yv * Q)
    linarith only [this, es, hb, hc, hd]
  have h2 : |yv * Q - sv| ≤ |yv| * (|Q - Tq| + R) := by
    have e : yv * Q - sv = yv * (Q - Tq) - (sv - yv * Tq) := by ring
    rw [e]
    have := abs_sub (yv * (Q - Tq)) (sv - yv * Tq)
    rw [abs_mul] at this
    rw [mul_add]; linarith only [this, htay]
  have h3 : |yv| * rs + |yv| * (|Q - Tq| + R) ≤ |yv| * (14 / 2 ^ 31 * k * L) := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left (by linarith only [ha]) ya
  have h4 : |yv| * (14 / 2 ^ 31 * k * L) ≤ 14 / 2 ^ 31 * |sv| := by
    have := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ 14 / 2 ^ 31 by norm_num)
    linarith only [this]
  calc |s - sv| ≤ |s - yv * Q| + |yv * Q - sv| := abs_sub_le s (yv * Q) sv
    _ ≤ (|yv| * rs + 2 * η) + |yv| * (|Q - Tq| + R) := add_le_add h1 h2
    _ ≤ |yv| * (14 / 2 ^ 31 * k * L) + 2 * η := by linarith only [h3]
    _ ≤ 14 / 2 ^ 31 * |sv| + 2 * η := by linarith only [h4]

/-- `|y·p|` stays far from overflow. -/
private theorem sin_small {yv p Q E : ℝ} (hy : |yv| ≤ 33) (ep : |p - Q| ≤ E) (hQ : |Q| ≤ 2 ^ 60)
    (hE : E ≤ 1) : |yv * p| ≤ 2 ^ (1023 : ℤ) := by
  have hpa : |p| ≤ 2 ^ 60 + 1 := by
    have := abs_sub_abs_le_abs_sub p Q; linarith only [this, ep, hQ, hE]
  rw [abs_mul]
  have : |yv| * |p| ≤ 33 * (2 ^ 60 + 1) := mul_le_mul hy hpa (abs_nonneg _) (by norm_num)
  have h2 : (33 : ℝ) * (2 ^ 60 + 1) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_num]; norm_num
  linarith only [this, h2]

/-- `π·y/128` is below `1` in magnitude, and `π/128 > 0`. -/
private theorem k_facts {yv : ℝ} (hyB : |yv| ≤ nfB) :
    0 < Real.pi / 128 ∧ (Real.pi / 128 * yv) ^ 2 ≤ 1 ∧ |yv| ≤ 33 := by
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_d2
  unfold nfB at hyB
  have hy33 : |yv| ≤ 33 := by linarith only [hyB]
  have hk1 : Real.pi / 128 ≤ 1 / 40 := by linarith only [hp4]
  have hk0 : 0 < Real.pi / 128 := by positivity
  have hka : |Real.pi / 128 * yv| ≤ 1 / 40 * 33 := by
    rw [abs_mul, abs_of_pos hk0]; exact mul_le_mul hk1 hy33 (abs_nonneg _) (by norm_num)
  refine ⟨hk0, ?_, hy33⟩
  rw [← sq_abs]; nlinarith [abs_nonneg (Real.pi / 128 * yv)]

/-- `E ≤ 1` from the instance's bounds. -/
private theorem sin_E1 {E Q A R rs L : ℝ} (hk : Real.pi / 128 * L ≤ 1 / 40) (hE0 : 0 ≤ E)
    (hr : E + 2 * u * (|Q| + E) ≤ rs) (ha : A + R + rs ≤ 14 / 2 ^ 31 * (Real.pi / 128) * L)
    (hA : 0 ≤ A) (hR : 0 ≤ R) : E ≤ 1 := by
  have : 0 ≤ 2 * u * (|Q| + E) := by positivity
  have : 14 / 2 ^ 31 * (Real.pi / 128) * L ≤ 1 := by
    rw [mul_assoc]; linarith only [hk]
  linarith only [hr, ha, hA, hR, this, ‹0 ≤ 2 * u * (|Q| + E)›]

/-- **The sine polynomial** in the mode `m`: within `14·2^-31·|sin(π·y/128)| + 2η`. -/
theorem nfSin_spec (m : Mode) {P : NFPoly} (hI : NFInst P) {y : Binary64} (hy : Fin64 y)
    (hyB : |val y| ≤ nfB) :
    Fin64 (nfSinM m P y (ExecFloat.Binary.mul y y m)
        (ExecFloat.Binary.mul (ExecFloat.Binary.mul y y m) (ExecFloat.Binary.mul y y m) m)) ∧
      |val (nfSinM m P y (ExecFloat.Binary.mul y y m)
          (ExecFloat.Binary.mul (ExecFloat.Binary.mul y y m) (ExecFloat.Binary.mul y y m) m)) -
        Real.sin (Real.pi / 128 * val y)| ≤
        14 / 2 ^ 31 * |Real.sin (Real.pi / 128 * val y)| + 2 * η := by
  obtain ⟨fz, ez, fz2, ez2⟩ := nf_zz m hy hyB
  obtain ⟨hk0, hkv, hy33⟩ := k_facts hyB
  have hS0 : 0 ≤ val y ^ 2 := sq_nonneg _
  have hSB : val y ^ 2 ∈ Set.Icc (0 : ℝ) (nfB ^ 2) :=
    ⟨hS0, by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyB 2⟩
  obtain ⟨fp, ep⟩ := splitM_spec m hS0 fz fz2 ez ez2 _ _ _ _ hI.fse hI.fses hI.fso hI.fsos
    (hI.safeS _ hSB)
  have hQ := (hI.safeS _ hSB).2.2.2
  have hr := hI.rndS _ hSB
  have ha := hI.apxS _ hSB
  have htay := nf_sin_tay (Real.pi / 128) (val y) hk0.le
  have hlow : |val y| * (Real.pi / 128 * (1 - (Real.pi / 128) ^ 2 * val y ^ 2 / 6)) ≤
      |Real.sin (Real.pi / 128 * val y)| := by
    have := nf_sin_lower hkv
    rw [abs_mul, abs_of_pos hk0, mul_pow] at this
    linarith only [this]
  have hkL : Real.pi / 128 * (1 - (Real.pi / 128) ^ 2 * val y ^ 2 / 6) ≤ 1 / 40 := by
    have := Real.pi_lt_d2
    have : 0 ≤ (Real.pi / 128) ^ 2 * val y ^ 2 / 6 := by positivity
    nlinarith
  have hR0 : 0 ≤ remS (Real.pi / 128) (val y ^ 2) := by unfold remS; positivity
  have hEn : 0 ≤ hornE ((val y ^ 2) ^ 2) (nfEz2 (val y ^ 2)) (val (d64 P.se))
        ((P.ses.map d64).map val) +
      splitD (val y ^ 2) (nfEz (val y ^ 2)) (nfEz2 (val y ^ 2)) (val (d64 P.so))
        ((P.sos.map d64).map val) := by
    have hz2 : 0 ≤ nfEz2 (val y ^ 2) := by unfold nfEz2 nfEz; positivity
    have := hornE_nonneg ((val y ^ 2) ^ 2) _ hz2 (val (d64 P.se)) ((P.ses.map d64).map val)
    have := hornE_nonneg ((val y ^ 2) ^ 2) _ hz2 (val (d64 P.so)) ((P.sos.map d64).map val)
    have : (0 : ℝ) ≤ u := by positivity
    have : (0 : ℝ) ≤ η := by positivity
    have : 0 ≤ nfEz (val y ^ 2) := by unfold nfEz; positivity
    unfold splitD; positivity
  unfold nfSinM
  generalize splitM m _ _ _ _ _ _ = p at fp ep
  generalize splitR (val y ^ 2) _ _ _ _ = Q at ep hr ha hQ
  generalize splitE (val y ^ 2) _ _ _ _ _ _ = E at ep hr ha
  have hE0 : 0 ≤ E := (abs_nonneg _).trans ep
  have hE1 := sin_E1 hkL hE0 hr ha (abs_nonneg _) hR0
  have hQ' : |Q| ≤ 2 ^ 60 := by linarith only [hQ, hEn]
  obtain ⟨fs, es⟩ := mulM_err m hy fp (sin_small hy33 ep hQ' hE1)
  exact ⟨fs, sin_real es ep hr ha htay hlow⟩

/-- **The cosine polynomial** in the mode `m`: within `2^-30·|cos(π·y/128)|`. -/
theorem nfCos_spec (m : Mode) {P : NFPoly} (hI : NFInst P) {y : Binary64} (hy : Fin64 y)
    (hyB : |val y| ≤ nfB) :
    Fin64 (nfCosM m P (ExecFloat.Binary.mul y y m)
        (ExecFloat.Binary.mul (ExecFloat.Binary.mul y y m) (ExecFloat.Binary.mul y y m) m)) ∧
      |val (nfCosM m P (ExecFloat.Binary.mul y y m)
          (ExecFloat.Binary.mul (ExecFloat.Binary.mul y y m) (ExecFloat.Binary.mul y y m) m)) -
        Real.cos (Real.pi / 128 * val y)| ≤ 1 / 2 ^ 30 * |Real.cos (Real.pi / 128 * val y)| := by
  obtain ⟨fz, ez, fz2, ez2⟩ := nf_zz m hy hyB
  have hS0 : 0 ≤ val y ^ 2 := sq_nonneg _
  have hSB : val y ^ 2 ∈ Set.Icc (0 : ℝ) (nfB ^ 2) :=
    ⟨hS0, by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hyB 2⟩
  obtain ⟨fc, ec⟩ := splitM_spec m hS0 fz fz2 ez ez2 _ _ _ _ hI.fce hI.fces hI.fco hI.fcos
    (hI.safeC _ hSB)
  have hr := hI.rndC _ hSB
  have ha := hI.apxC _ hSB
  have h1 := nf_cos_tay (Real.pi / 128) (val y)
  have hlow : 1 - (Real.pi / 128) ^ 2 * val y ^ 2 / 2 ≤ |Real.cos (Real.pi / 128 * val y)| := by
    have := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 128 * val y)
    rw [mul_pow] at this
    exact this.trans (le_abs_self _)
  unfold nfCosM
  refine ⟨fc, ?_⟩
  generalize splitM m _ _ _ _ _ _ = c at fc ec
  generalize splitR (val y ^ 2) _ _ _ _ = Q at ec ha
  generalize splitE (val y ^ 2) _ _ _ _ _ _ = E at ec hr
  have h2 := abs_sub_le (val c) Q (Real.cos (Real.pi / 128 * val y))
  have h3 := abs_sub_le Q (tayC (Real.pi / 128) (val y ^ 2)) (Real.cos (Real.pi / 128 * val y))
  rw [abs_sub_comm (tayC _ _)] at h3
  have h4 := mul_le_mul_of_nonneg_left hlow (show (0 : ℝ) ≤ 1 / 2 ^ 30 by norm_num)
  linarith only [h1, h2, h3, h4, ec, hr, ha]

end Mathri.Tan
