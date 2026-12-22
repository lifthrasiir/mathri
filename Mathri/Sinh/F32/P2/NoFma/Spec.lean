module

public import Mathri.Sinh.F32.P2.NoFma.Bound
public import Mathri.Sinh.F32.P2.NoFma.Red
public import Mathri.Sinh.F32.P2.Spec
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

/-!
`mathri_coshf_p2` without FMA, as a Lean model (`coshNF`): within `4` ulp of `cosh x` on
`|x| < 87` (`coshKerN_spec`), and around a faithful `slow` everywhere (`shFull_coshN`).
-/

namespace Mathri.Sinh

open Mathri.F32 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The model -/

/-- The kernel path of `cosh` without FMA. -/
def coshKerN (x : Binary32) : Binary32 :=
  let a := ExecFloat.Binary.abs x
  let t := a * cIL2E + Mathri.Pi.c15
  let m := shM t
  (one32 + shTn (k32 wE2) (k32 wE3) (k32 wE4) (k32 wE5) (k32 wE6) (shRn a t) (m * m)) * shHi t 0#32

/-- The whole `cosh`: the kernel path below `87`, `slow` otherwise. -/
def coshFullN (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (axW x).toNat < wThr87.toNat then coshKerN x else slow x

/-! ## The errors -/

theorem exp_dN {d : ℝ} (hd : |d| ≤ 1 / 2 ^ 26 + 1 / 2 ^ 35) : |Real.exp d - 1| ≤ shDelN := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := d) (hd.trans (by norm_num))
  have hd2 : d ^ 2 ≤ (1 / 2 ^ 26 + 1 / 2 ^ 35) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have e : Real.exp d - 1 = (Real.exp d - 1 - d) + d := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  unfold shDelN
  have : (1 / 2 ^ 26 + 1 / 2 ^ 35 : ℝ) + (1 / 2 ^ 26 + 1 / 2 ^ 35) ^ 2 ≤
      1 / 2 ^ 26 + 1 / 2 ^ 34 := by norm_num
  linarith only [h, hd2, hd, this]

/-- `e^x` moved by the reduction's error. -/
theorem exp_moveN {R ρ : ℝ} (h : |R - ρ| ≤ 1 / 2 ^ 26 + 1 / 2 ^ 35) :
    |Real.exp R - Real.exp ρ| ≤ Real.exp R * shDelN := by
  have e : Real.exp R - Real.exp ρ = Real.exp R * -(Real.exp (ρ - R) - 1) := by
    rw [Real.exp_sub]; field_simp; ring
  rw [e, abs_mul, abs_neg, abs_of_pos (Real.exp_pos R)]
  exact mul_le_mul_of_nonneg_left (exp_dN (by rw [abs_sub_comm]; exact h)) (Real.exp_pos R).le

/-- **The kernel against `e^ρ + w·e^-ρ`**, from the certificate. -/
theorem shn_core {Tc R W ρ wt : ℝ} (hc : ShCertN R W)
    (hT : |Tc - shTT qE2 qE3 qE4 qE5 qE6 R W| ≤
      shKEn qE2 qE3 qE4 qE5 qE6 R W (u * |1 + W| + η) (u * |1 - W| + η))
    (hR : |R| ≤ 1733 / 5000) (hρ : |R - ρ| ≤ 1 / 2 ^ 26 + 1 / 2 ^ 35)
    (hw : |W - wt| ≤ 1 / 2 ^ 149) (hρb : |ρ| ≤ 1 / 2) :
    |1 + Tc - (Real.exp ρ + wt * Real.exp (-ρ))| ≤
      shC * (Real.exp ρ + wt * Real.exp (-ρ)) := by
  unfold ShCertN at hc
  set A := Real.exp R + |W| * Real.exp (-R) with hA
  -- the polynomial against the Taylor polynomials
  have hres : 1 + shTT qE2 qE3 qE4 qE5 qE6 R W - (eP10 R + W * eP10 (-R)) = shRes R W := by
    simp only [shTT, shRes, eP10]; ring
  -- the Taylor polynomials against the exponentials
  have hR1 : |R| ≤ 1 := hR.trans (by norm_num)
  have t1 := exp_t10 hR1
  have t2 := exp_t10 (x := -R) (by rw [abs_neg]; exact hR1)
  rw [abs_neg] at t2
  have hR10 : |R| ^ 10 / 1814400 ≤ 1 / 2 ^ 36 := by
    have : |R| ^ 10 ≤ (1733 / 5000) ^ 10 := pow_le_pow_left₀ (abs_nonneg _) hR 10
    have h2 : ((1733 : ℝ) / 5000) ^ 10 / 1814400 ≤ 1 / 2 ^ 36 := by norm_num
    linarith only [this, h2]
  have hTay : |eP10 R + W * eP10 (-R) - (Real.exp R + W * Real.exp (-R))| ≤ (1 + |W|) / 2 ^ 36 := by
    have e : eP10 R + W * eP10 (-R) - (Real.exp R + W * Real.exp (-R)) =
        -(Real.exp R - eP10 R) - W * (Real.exp (-R) - eP10 (-R)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul]
    have k := mul_le_mul_of_nonneg_left (t2.trans hR10) (abs_nonneg W)
    have : (1 + |W|) / 2 ^ 36 = 1 / 2 ^ 36 + |W| * (1 / 2 ^ 36) := by ring
    rw [this]
    linarith only [t1, hR10, k]
  -- the reduction's error
  have hρ' : |-R - -ρ| ≤ 1 / 2 ^ 26 + 1 / 2 ^ 35 := by
    rw [show -R - -ρ = -(R - ρ) by ring, abs_neg]; exact hρ
  have m1 := exp_moveN hρ
  have m2 := exp_moveN hρ'
  have hen : Real.exp (-ρ) ≤ 2 := by
    have : Real.exp (-ρ) ≤ Real.exp (1 / 2) := Real.exp_le_exp.2 (by
      have := neg_abs_le ρ; linarith only [this, hρb])
    have h2 : Real.exp (1 / 2) ≤ 2 := by
      have := Real.exp_bound' (x := 1 / 2) (by norm_num) (by norm_num) (n := 2) (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at this
      norm_num at this
      linarith only [this]
    linarith only [this, h2]
  have hmove : |(Real.exp R + W * Real.exp (-R)) - (Real.exp ρ + wt * Real.exp (-ρ))| ≤
      A * shDelN + 1 / 2 ^ 148 := by
    have e : (Real.exp R + W * Real.exp (-R)) - (Real.exp ρ + wt * Real.exp (-ρ)) =
        (Real.exp R - Real.exp ρ) + W * (Real.exp (-R) - Real.exp (-ρ)) +
          (W - wt) * Real.exp (-ρ) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul]
      have := mul_le_mul_of_nonneg_left m2 (abs_nonneg W)
      have e2 : A * shDelN = Real.exp R * shDelN + |W| * (Real.exp (-R) * shDelN) := by
        rw [hA]; ring
      linarith only [m1, this, e2]
    · rw [abs_mul, abs_of_pos (Real.exp_pos _)]
      have := mul_le_mul hw hen (Real.exp_pos _).le (by norm_num)
      linarith only [this]
  -- together
  set G := Real.exp ρ + wt * Real.exp (-ρ)
  have hsplit : 1 + Tc - G = (Tc - shTT qE2 qE3 qE4 qE5 qE6 R W) +
      (1 + shTT qE2 qE3 qE4 qE5 qE6 R W - (eP10 R + W * eP10 (-R))) +
      (eP10 R + W * eP10 (-R) - (Real.exp R + W * Real.exp (-R))) +
      ((Real.exp R + W * Real.exp (-R)) - G) := by ring
  have hlow : Real.exp R + W * Real.exp (-R) - A * shDelN - 1 / 2 ^ 148 ≤ G := by
    have := (abs_le.1 hmove).2; linarith only [this]
  have hC : (0 : ℝ) ≤ shC := by unfold shC; norm_num
  have k := mul_le_mul_of_nonneg_left hlow hC
  rw [hsplit, hres]
  clear_value G A
  calc _ ≤ |Tc - shTT qE2 qE3 qE4 qE5 qE6 R W| + |shRes R W| +
        |eP10 R + W * eP10 (-R) - (Real.exp R + W * Real.exp (-R))| +
        |(Real.exp R + W * Real.exp (-R)) - G| := by
        refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
          (add_le_add ((abs_add_le _ _)) le_rfl)) le_rfl)
    _ ≤ _ := by
        have s1 := add_le_add (add_le_add (add_le_add hT (le_refl |shRes R W|)) hTay) hmove
        refine (s1.trans (le_of_eq ?_)).trans (hc.trans k)
        ring

/-! ## The last rounding -/

/-- A product by `2^k`, `k ≥ -1`, of a value of magnitude at least `1/8` is exact. -/
theorem mul_pow2_val {z h : Binary32} (hz : Fin32 z) (hh : Fin32 h) {k : ℤ} (hk : -1 ≤ k)
    (hv : val h = 2 ^ k) (hz8 : 1 / 8 ≤ |val z|) (hb : |val z| * 2 ^ k ≤ 2 ^ (127 : ℤ)) :
    Fin32 (z * h) ∧ val (z * h) = val z * 2 ^ k := by
  have hr : |val z * val h| ≤ 2 ^ (127 : ℤ) := by
    rw [hv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ k)]; exact hb
  have hf := mul_fin hz hh hr
  refine ⟨hf, ?_⟩
  rw [mul_val hf, hv, roundAt_of_onGrid]
  obtain ⟨m, e, hx, hm, -⟩ := onGrid_val hz
  have he : -148 ≤ e := by
    by_contra hc
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-149 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |(m : ℝ)| ≤ 2 ^ 24 := by
      have : |m| ≤ 2 ^ 24 := hm.le
      exact_mod_cast this
    have h3 : |val z| ≤ 2 ^ 24 * 2 ^ (-149 : ℤ) := by
      rw [hx, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
      exact mul_le_mul h2 h1 (by positivity) (by positivity)
    have h4 : (2 : ℝ) ^ 24 * 2 ^ (-149 : ℤ) < 1 / 8 := by norm_num
    exact absurd (hz8.trans (h3.trans_lt h4).le) (by
      intro hc
      exact absurd (hz8.trans_lt (h3.trans_lt h4)) (lt_irrefl _))
  refine ⟨m, e + k, ?_, hm, by omega⟩
  rw [hx, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; ring

/-- **The last rounding**: `(1 + T)·h` with `h = P = 2^k`, `1 + T` within `shC` of `G` relative,
is within `4` ulp of `P·G`. -/
theorem shn_final {T h : Binary32} {k : ℤ} {G : ℝ} (hT : Fin32 T) (hh : Fin32 h) (hk : -1 ≤ k)
    (hhv : val h = 2 ^ k) (hG0 : 1 / 4 ≤ G) (hG3 : G ≤ 3) (hPG1 : 2 ^ k * G ≤ 2 ^ (126 : ℤ))
    (hc : |1 + val T - G| ≤ shC * G) :
    Fin32 ((one32 + T) * h) ∧
      |val ((one32 + T) * h) - 2 ^ k * G| ≤ 2 ^ (2 : ℤ) * ulp (2 ^ k * G) := by
  obtain ⟨f1, v1⟩ := one32_dec
  have hC : shC = 299 / 100 / 2 ^ 24 := rfl
  set P : ℝ := 2 ^ k with hP
  have hP0' : 0 < P := by positivity
  have hP0 : 1 / 2 ≤ P := by
    have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) hk
    norm_num at this ⊢; exact this
  have hG : 0 < G := by linarith only [hG0]
  have hc' := abs_le.1 hc
  have hCG : shC * G ≤ 1 / 2 ^ 20 * G :=
    mul_le_mul_of_nonneg_right (by rw [hC]; norm_num) hG.le
  have h1T : 1 / 5 ≤ 1 + val T := by linarith only [hc'.1, hCG, hG0]
  have h1T4 : 1 + val T ≤ 4 := by linarith only [hc'.2, hCG, hG3]
  have h1Ta : |1 + val T| = 1 + val T := abs_of_nonneg (by linarith only [h1T])
  have hu : u = 1 / 2 ^ 24 := by rw [u_eq]; norm_num
  have hη : η ≤ 1 / 2 ^ 100 := by rw [η_eq]; norm_num
  have hadd : |val one32 + val T| ≤ 2 ^ (127 : ℤ) := by
    rw [v1, h1Ta]; exact h1T4.trans (by norm_num)
  have fz := add_fin f1 hT hadd
  set z := one32 + T with hz
  have hzr : |val z - (1 + val T)| ≤ u * (1 + val T) + η := by
    have := round_err (1 + val T)
    rw [h1Ta] at this
    rw [hz, add_val fz, v1]; exact this
  have hzr' := abs_le.1 hzr
  have huz : u * (1 + val T) ≤ 1 / 2 ^ 22 := by
    rw [hu]; exact (mul_le_mul_of_nonneg_left h1T4 (by norm_num)).trans (by norm_num)
  have h22 : (1 : ℝ) / 2 ^ 22 + 1 / 2 ^ 100 ≤ 1 / 20 := by norm_num
  have hδ : u * (1 + val T) + η ≤ 1 / 20 := (add_le_add huz hη).trans h22
  have hz0 : 1 / 8 ≤ val z := by
    generalize u * (1 + val T) + η = δ at hzr' hδ
    linarith only [hzr'.1, hδ, h1T]
  have hz5 : val z ≤ 5 := by
    generalize u * (1 + val T) + η = δ at hzr' hδ
    linarith only [hzr'.2, hδ, h1T4]
  have hza : |val z| = val z := abs_of_nonneg (by linarith only [hz0])
  have hPle : P ≤ 2 ^ (124 : ℤ) * 32 := by
    have := mul_le_mul_of_nonneg_left hG0 hP0'.le
    have e : (2 : ℝ) ^ (126 : ℤ) * 4 ≤ 2 ^ (124 : ℤ) * 32 := by norm_num
    linarith only [this, hPG1, e]
  have hPz : val z * P ≤ 2 ^ (127 : ℤ) := by
    -- through `P·G`
    have h1 : val z ≤ 2 * G := by
      have h2 : u * (1 + val T) ≤ 1 / 2 ^ 20 * G := by
        have : 1 + val T ≤ 2 * G := by
          have h3 : shC * G ≤ G := by
            have := mul_le_mul_of_nonneg_right (show shC ≤ 1 by rw [hC]; norm_num) hG.le
            rwa [one_mul] at this
          linarith only [hc'.2, h3]
        rw [hu]
        have := mul_le_mul_of_nonneg_left this (show (0 : ℝ) ≤ 1 / 2 ^ 24 by norm_num)
        linarith only [this, hG]
      have a1 : val z - (1 + val T) ≤ 1 / 2 ^ 20 * G + 1 / 2 ^ 100 :=
        hzr'.2.trans (add_le_add h2 hη)
      have a2 : 1 + val T ≤ G + 1 / 2 ^ 20 * G := by linarith [hc'.2, hCG]
      have a3 : 1 / 2 ^ 20 * G + 1 / 2 ^ 100 + 1 / 2 ^ 20 * G ≤ G := by
        have e : (1 : ℝ) / 2 ^ 100 ≤ 1 / 8 := by norm_num
        have f : 1 / 2 ^ 20 * G ≤ 1 / 4 * G :=
          mul_le_mul_of_nonneg_right (by norm_num) hG.le
        linarith [e, f, hG0]
      linarith [a1, a2, a3]
    have h4 := mul_le_mul_of_nonneg_right h1 hP0'.le
    have e : (2 : ℝ) ^ (126 : ℤ) * 2 = 2 ^ (127 : ℤ) := by norm_num
    linarith only [h4, hPG1, e]
  obtain ⟨hf, hv⟩ := mul_pow2_val fz hh hk hhv (by rw [hza]; exact hz0)
    (by rw [hza]; exact hPz)
  refine ⟨hf, ?_⟩
  have hPG : 1 / 8 ≤ P * G := by nlinarith only [hP0, hG0]
  have hulp := ulp_ge (P * G)
  rw [abs_of_pos (mul_pos hP0' hG)] at hulp
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  rw [e24] at hulp
  have e2 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
  rw [e2, hv, ← hP, show val z * P - P * G = P * (val z - G) by ring, abs_mul, abs_of_pos hP0']
  have hzG : |val z - G| ≤ u * ((1 + shC) * G) + 1 / 2 ^ 100 + shC * G := by
    have h1 : |val z - G| ≤ |val z - (1 + val T)| + |1 + val T - G| := abs_sub_le _ _ _
    have h2 : u * (1 + val T) ≤ u * ((1 + shC) * G) :=
      mul_le_mul_of_nonneg_left (by linarith only [hc'.2]) (by rw [hu]; norm_num)
    exact h1.trans (add_le_add (hzr.trans (add_le_add h2 hη)) hc)
  have h3 := mul_le_mul_of_nonneg_left hzG hP0'.le
  have h4 : P * (u * ((1 + shC) * G) + 1 / 2 ^ 100 + shC * G) ≤ 4 * (1 / 2 ^ 24 * (P * G)) := by
    have e : P * (u * ((1 + shC) * G) + 1 / 2 ^ 100 + shC * G) =
        (u * (1 + shC) + shC) * (P * G) + 1 / 2 ^ 100 * P := by ring
    have h5 : P ≤ 8 * (P * G) := by
      have := mul_le_mul_of_nonneg_left hG0 hP0'.le
      linarith only [this, mul_pos hP0' hG]
    have h6 : u * (1 + shC) + shC ≤ 3999 / 1000 / 2 ^ 24 := by rw [hu, hC]; norm_num
    have h7 := mul_le_mul_of_nonneg_right h6 (mul_pos hP0' hG).le
    rw [e]
    linarith only [h5, h7, hPG]
  linarith only [h3, h4, hulp]

/-! ## The kernel path on `|x| < 87` -/

theorem coshNCerts : ∀ (n : ℤ) (R W : ℝ), 0 ≤ n → n ≤ 126 → |R| ≤ 1733 / 5000 →
    |W - 2 ^ (-(2 * n))| ≤ 1 / 2 ^ 149 → (n ≤ 74 → W = 2 ^ (-(2 * n))) → ShCertN R W := by
  intro n R W h0 _ hR hw hx
  have hR' : R ∈ Set.Icc (-1733 / 5000 : ℝ) (1733 / 5000) := by
    have := abs_le.1 hR; exact ⟨by linarith only [this.1], this.2⟩
  rcases (show n = 0 ∨ n = 1 ∨ (2 ≤ n ∧ n ≤ 11) ∨ 12 ≤ n by omega) with h | h | h | h
  · subst h; rw [hx (by norm_num)]; norm_num; exact certN0 R hR'
  · subst h; rw [hx (by norm_num)]; norm_num; exact certN1 R hR'
  · obtain ⟨l, r⟩ := wt_mid h.1 h.2
    rw [hx (by omega)]; exact certN2 R hR' _ ⟨l, r⟩
  · obtain ⟨l, r⟩ := wt_small h
    have := abs_le.1 hw
    exact certN3 R hR' W ⟨by linarith only [this.1, l], by
      have : (1 : ℝ) / 2 ^ 24 + 1 / 2 ^ 149 ≤ 1 / 2 ^ 23 := by norm_num
      linarith only [this, ‹_ ∧ _›.2, r]⟩

/-- **The kernel path without FMA** within `4` ulp on `|x| < 87`. -/
theorem coshKerN_spec {x : Binary32} (hx : Fin32 x) (h : |val x| < 87) :
    Fin32 (coshKerN x) ∧
      |val (coshKerN x) - Real.cosh (val x)| ≤ 2 ^ (2 : ℤ) * ulp (Real.cosh (val x)) := by
  rw [← Real.cosh_abs (val x)]
  set A := |val x| with hAd
  set a := ExecFloat.Binary.abs x with had
  have ha : Fin32 a := abs_fin hx
  have hav : val a = A := val_abs hx
  have hA0 : 0 ≤ A := abs_nonneg _
  have hker : coshKerN x =
      (one32 + shTn (k32 wE2) (k32 wE3) (k32 wE4) (k32 wE5) (k32 wE6)
        (shRn a (a * cIL2E + Mathri.Pi.c15)) (shM (a * cIL2E + Mathri.Pi.c15) *
          shM (a * cIL2E + Mathri.Pi.c15))) * shHi (a * cIL2E + Mathri.Pi.c15) 0#32 := rfl
  rw [hker]
  clear hker
  obtain ⟨c15f, c15v⟩ := Mathri.Pi.c15_dec
  push_cast at c15v
  obtain ⟨cIf, cIv⟩ := cIL2E_dec'
  have hAI : A * (12102203 / 8388608) ≤ 87 * (12102203 / 8388608) :=
    mul_le_mul_of_nonneg_right h.le (by norm_num)
  have hAI0 : 0 ≤ A * (12102203 / 8388608) := by positivity
  have hmb : |val a * val cIL2E| ≤ 128 := by
    rw [hav, cIv, abs_of_nonneg hAI0]; exact hAI.trans (by norm_num)
  set y := a * cIL2E with hy
  have hyf : Fin32 y := mul_fin ha cIf (hmb.trans (by norm_num))
  have hyv : val y = Model.roundAt fmt (val a * (12102203 / 8388608)) := by
    rw [hy, mul_val hyf, cIv]
  have hyb : |val y| ≤ 130 := by
    have h1 := round_err (val a * (12102203 / 8388608))
    rw [← hyv, hav] at h1
    have h2 := abs_sub_abs_le_abs_sub (val y) (A * (12102203 / 8388608))
    rw [abs_of_nonneg hAI0] at h1 h2
    have hu : u = 1 / 2 ^ 24 := by rw [u_eq]; norm_num
    have hη : η ≤ 1 / 2 ^ 100 := by rw [η_eq]; norm_num
    rw [hu] at h1
    have h3 : (1 : ℝ) / 2 ^ 24 * (87 * (12102203 / 8388608)) + 1 / 2 ^ 100 ≤ 1 := by norm_num
    have h4 := mul_le_mul_of_nonneg_left hAI (show (0 : ℝ) ≤ 1 / 2 ^ 24 by norm_num)
    have h5 : (87 : ℝ) * (12102203 / 8388608) ≤ 129 := by norm_num
    linarith only [h1, h2, h3, h4, h5, hη, hAI]
  set t := y + Mathri.Pi.c15 with htd
  have htf : Fin32 t := add_fin hyf c15f (by
    rw [c15v]
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 12582912 by norm_num)]
    exact (add_le_add hyb le_rfl).trans (by norm_num))
  have htv : val t = Model.roundAt fmt (val y + 12582912) := by rw [htd, add_val htf, c15v]
  obtain ⟨n, hn0, hn126, htn, hrf, hrerr, hrb⟩ := shRedN ha (by rw [hav]; exact hA0)
    (by rw [hav]; exact h) hyf hyv htf htv
  rw [hav] at hrerr
  set R := val (shRn a t) with hRd
  set ρ := A - n * Real.log 2 with hρd
  obtain ⟨hif, hiv⟩ := shHi_spec htf htn hn0 hn126 false
  simp only [Bool.false_eq_true, ite_false, one_mul] at hif hiv
  obtain ⟨hmf, hmv⟩ := shM_spec htf htn hn0 hn126
  obtain ⟨hwf, hmme, hmmx⟩ := mm_spec hmf hmv hn0 hn126
  set m := shM t with hmd
  set w := m * m with hwd
  set wt : ℝ := 2 ^ (-(2 * n)) with hwtd
  have hz1 : (2 : ℝ) ^ (-(2 * n)) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by omega)
  have hz0 : (0 : ℝ) < 2 ^ (-(2 * n)) := by positivity
  have hwtb : |wt| ≤ 1 := by rw [hwtd, abs_of_pos hz0]; exact hz1
  have hW1 : |val w| ≤ 1 := by
    by_cases h74 : n ≤ 74
    · rw [hmmx h74]; exact hwtb
    · have hz : (2 : ℝ) ^ (-(2 * n)) ≤ 1 / 2 := by
        have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num)
          (show -(2 * n) ≤ (-1 : ℤ) by omega)
        norm_num at this ⊢; exact this
      have : |wt| ≤ 1 / 2 := by rw [hwtd, abs_of_pos hz0]; exact hz
      have k := abs_sub_abs_le_abs_sub (val w) wt
      have h149 : (1 : ℝ) / 2 ^ 149 ≤ 1 / 2 := by norm_num
      linarith only [k, hmme, this, h149]
  obtain ⟨hcP, hcM⟩ := cPM_spec hwf hW1
  have hu : u = 1 / 2 ^ 24 := by rw [u_eq]; norm_num
  have hη : η ≤ 1 / 2 ^ 100 := by rw [η_eq]; norm_num
  have hW1' := abs_le.1 hW1
  have hcPb : u * |1 + val w| + η ≤ 1 / 2 ^ 20 := by
    have : |1 + val w| ≤ 2 := abs_le.2 ⟨by linarith only [hW1'.1], by linarith only [hW1'.2]⟩
    rw [hu]; nlinarith only [this, hη]
  have hcMb : u * |1 - val w| + η ≤ 1 / 2 ^ 20 := by
    have : |1 - val w| ≤ 2 := abs_le.2 ⟨by linarith only [hW1'.2], by linarith only [hW1'.1]⟩
    rw [hu]; nlinarith only [this, hη]
  have hT := shTn_spec dE2 dE3 dE4 dE5 dE6 (by norm_num [abs_le]) (by norm_num [abs_le])
    (by norm_num [abs_le]) (by norm_num [abs_le]) (by norm_num [abs_le]) hrf
    (hrb.trans (by norm_num)) hwf hW1 hcP hcM hcPb hcMb (by positivity) (by positivity)
  have hc := coshNCerts n R (val w) hn0 hn126 hrb hmme hmmx
  have h35 : (1733 / 5000 : ℝ) + (1 / 2 ^ 26 + 1 / 2 ^ 35) ≤ 7 / 20 := by norm_num
  have hρb : |ρ| ≤ 7 / 20 := by
    have := abs_sub_abs_le_abs_sub ρ R
    rw [abs_sub_comm ρ R] at this
    linarith only [this, hrb, hrerr, h35]
  have hcore := shn_core hc hT.2 hrb hrerr hmme (hρb.trans (by norm_num))
  set G := Real.exp ρ + wt * Real.exp (-ρ) with hGd
  have hρ' := abs_le.1 hρb
  have he1 := exp_le_035 hρ'.2
  have he2 := exp_le_035 (x := -ρ) (by linarith only [hρ'.1])
  have he3 := exp_ge_half (x := ρ) (by linarith only [hρ'.1])
  have he4 := Real.exp_pos (-ρ)
  have hG0 : 1 / 4 ≤ G := by
    have := mul_pos hz0 he4; rw [hGd, hwtd]; linarith only [this, he3]
  have hwe : wt * Real.exp (-ρ) ≤ Real.exp (-ρ) := by
    have := mul_le_mul_of_nonneg_right hz1 he4.le
    rwa [one_mul] at this
  have hG3 : G ≤ 3 := by rw [hGd]; linarith only [hwe, he1, he2]
  have hPG : 2 ^ (n - 1) * G ≤ 2 ^ (126 : ℤ) := by
    by_cases hn1 : n = 0
    · have : (2 : ℝ) ^ (n - 1) = 1 / 2 := by rw [hn1]; norm_num
      rw [this]
      have : (3 : ℝ) / 2 ≤ 2 ^ (126 : ℤ) := by norm_num
      linarith only [this, hG3]
    · have hz : wt ≤ 1 / 4 := by
        have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num)
          (show -(2 * n) ≤ (-2 : ℤ) by omega)
        rw [hwtd]; norm_num at this ⊢; exact this
      have hGb : G ≤ 2 := by
        rw [hGd]
        have := mul_le_mul_of_nonneg_right hz he4.le
        linarith only [this, he1, he2]
      have hP : (2 : ℝ) ^ (n - 1) ≤ 2 ^ (125 : ℤ) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have := mul_le_mul hP hGb (by linarith only [hG0]) (by positivity)
      have e : (2 : ℝ) ^ (125 : ℤ) * 2 = 2 ^ (126 : ℤ) := by norm_num
      linarith only [this, e]
  have hfinal := shn_final hT.1 hif (by omega) hiv hG0 hG3 hPG hcore
  have hF : Real.cosh A = 2 ^ (n - 1) * G := by rw [hGd, hwtd]; exact (hyp_split A n).1
  rw [hF]
  exact hfinal

/-! ## The promise -/

/-- **`coshf_p2`** without FMA within `4` ulp, around a faithful `slow`. -/
theorem shFull_coshN {slow : Binary32 → Binary32} (hs : CoshSpec32 slow 0) :
    CoshSpec32 (coshFullN slow) 2 := by
  obtain ⟨hs1, ho, hnan, hi, hni⟩ := hs
  refine ⟨fun x hx hl => ?_, fun x hx h => ?_, fun x h => ?_, ?_, ?_⟩
  · unfold coshFullN
    by_cases hc : (axW x).toNat < wThr87.toNat
    · rw [ite_eq_left hc]
      exact coshKerN_spec hx (below87 hc).2
    · rw [ite_eq_right hc]
      obtain ⟨f, e⟩ := hs1 x hx hl
      exact ⟨f, close02 e⟩
  · have hc : ¬ (axW x).toNat < wThr87.toNat := fun hc => by
      have := cosh_lt_87 (below87 hc).2
      have : (2 : ℝ) ^ 126 ≤ 2 ^ 128 := by norm_num
      linarith
    unfold coshFullN; rw [ite_eq_right hc]; exact ho x hx h
  · have hc : ¬ (axW x).toNat < wThr87.toNat := fun hc => nan_not_fin h (below87 hc).1
    unfold coshFullN; rw [ite_eq_right hc]; exact hnan x h
  · unfold coshFullN; rw [ite_eq_right (by decide)]; exact hi
  · unfold coshFullN; rw [ite_eq_right (by decide)]; exact hni

end Mathri.Sinh
