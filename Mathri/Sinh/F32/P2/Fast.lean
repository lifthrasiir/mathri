/-
The fast path of the binary32 `sinhf_p2` and `coshf_p2` off the polynomial, on `|x| < 87`: with
`a = |x|`, `t`, `r` from the reduction (`Mathri.Sinh.shRed`), `hi = ±2^(n-1)`, `m = 2^-n`,
`w = ±m·m` (`+` for `cosh`, `-` for `sinh`):

    result = fma(T, hi, hi)        -- hi·(1 + T),  1 + T ≈ e^r + w·e^-r

since `cosh a = 2^(n-1)·(e^ρ + 2^-2n·e^-ρ)` and `sinh a = 2^(n-1)·(e^ρ - 2^-2n·e^-ρ)` with
`ρ = a - n·log 2`. The certificates (`Mathri.Sinh.certC0` …) bound `1 + T` within
`c = 2.99·2^-24` of `e^ρ ± 2^-2n·e^-ρ` relative (`sh_core`), and the last rounding adds at most
`2^-24` relative: within `4` ulp (`shKer_spec`).
-/
module

public import Mathri.Sinh.F32.P2.Bound
public import Mathri.Sinh.F32.P2.Red
public import Mathri.Sinh.F32.P2.Taylor
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 Mathri.Exp FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## From the certificate to `1 + T` -/

/-- `e^d` within `shDel` of `1` on the reduction's error. -/
theorem exp_d {d : ℝ} (hd : |d| ≤ 1 / 2 ^ 26 + 126 / 2 ^ 53) : |Real.exp d - 1| ≤ shDel := by
  have h := Real.abs_exp_sub_one_sub_id_le (x := d) (hd.trans (by norm_num))
  have hd2 : d ^ 2 ≤ (1 / 2 ^ 26 + 126 / 2 ^ 53) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have e : Real.exp d - 1 = (Real.exp d - 1 - d) + d := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  unfold shDel
  have : (1 / 2 ^ 26 + 126 / 2 ^ 53 : ℝ) + (1 / 2 ^ 26 + 126 / 2 ^ 53) ^ 2 ≤
      1 / 2 ^ 26 + 1 / 2 ^ 45 := by norm_num
  linarith only [h, hd2, hd, this]

/-- `e^x` moved by the reduction's error. -/
theorem exp_move {R ρ : ℝ} (h : |R - ρ| ≤ 1 / 2 ^ 26 + 126 / 2 ^ 53) :
    |Real.exp R - Real.exp ρ| ≤ Real.exp R * shDel := by
  have e : Real.exp R - Real.exp ρ = Real.exp R * -(Real.exp (ρ - R) - 1) := by
    rw [Real.exp_sub]; field_simp; ring
  rw [e, abs_mul, abs_neg, abs_of_pos (Real.exp_pos R)]
  exact mul_le_mul_of_nonneg_left (exp_d (by rw [abs_sub_comm]; exact h)) (Real.exp_pos R).le

/-- **The kernel against `e^ρ + w·e^-ρ`**, from the certificate. -/
theorem sh_core {Tc R W ρ wt : ℝ} (hc : ShCert R W)
    (hT : |Tc - shTT qE2 qE3 qE4 qE5 qE6 R W| ≤
      shKE qE2 qE3 qE4 qE5 qE6 R W (u * |1 + W| + η) (u * |1 - W| + η))
    (hR : |R| ≤ 1733 / 5000) (hρ : |R - ρ| ≤ 1 / 2 ^ 26 + 126 / 2 ^ 53)
    (hw : |W - wt| ≤ 1 / 2 ^ 149) (hρb : |ρ| ≤ 1 / 2) :
    |1 + Tc - (Real.exp ρ + wt * Real.exp (-ρ))| ≤
      shC * (Real.exp ρ + wt * Real.exp (-ρ)) := by
  unfold ShCert at hc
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
  have hρ' : |-R - -ρ| ≤ 1 / 2 ^ 26 + 126 / 2 ^ 53 := by
    rw [show -R - -ρ = -(R - ρ) by ring, abs_neg]; exact hρ
  have m1 := exp_move hρ
  have m2 := exp_move hρ'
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
      A * shDel + 1 / 2 ^ 148 := by
    have e : (Real.exp R + W * Real.exp (-R)) - (Real.exp ρ + wt * Real.exp (-ρ)) =
        (Real.exp R - Real.exp ρ) + W * (Real.exp (-R) - Real.exp (-ρ)) +
          (W - wt) * Real.exp (-ρ) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul]
      have := mul_le_mul_of_nonneg_left m2 (abs_nonneg W)
      have e2 : A * shDel = Real.exp R * shDel + |W| * (Real.exp (-R) * shDel) := by rw [hA]; ring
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
  have hlow : Real.exp R + W * Real.exp (-R) - A * shDel - 1 / 2 ^ 148 ≤ G := by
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

/-- **The last rounding**: `fma(T, h, h)` with `h = ±P`, `1 + T` within `shC` of `G` relative, is
within `4` ulp of `±P·G`. -/
theorem sh_final {T h : Binary32} {P G σ : ℝ} (hT : Fin32 T) (hh : Fin32 h)
    (hσ : σ = 1 ∨ σ = -1) (hhv : val h = σ * P) (hP0 : 1 / 2 ≤ P)
    (hG0 : 1 / 4 ≤ G) (hPG1 : P * G ≤ 2 ^ (126 : ℤ)) (hc : |1 + val T - G| ≤ shC * G) :
    Fin32 (ExecFloat.Binary.fma T h h) ∧
      |val (ExecFloat.Binary.fma T h h) - σ * P * G| ≤ 2 ^ (2 : ℤ) * ulp (σ * P * G) := by
  have hC : shC = 299 / 100 / 2 ^ 24 := rfl
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hP0' : 0 < P := by linarith only [hP0]
  have hy : val T * val h + val h = σ * P * (1 + val T) := by rw [hhv]; ring
  have hyv : |σ * P * (1 + val T) - σ * P * G| ≤ shC * (P * G) := by
    rw [show σ * P * (1 + val T) - σ * P * G = σ * P * (1 + val T - G) by ring, abs_mul, abs_mul,
      hσa, abs_of_pos hP0', one_mul]
    have := mul_le_mul_of_nonneg_left hc hP0'.le
    linarith only [this]
  have hvabs : |σ * P * G| = P * G := by
    rw [abs_mul, abs_mul, hσa, abs_of_pos hP0', abs_of_pos (by linarith only [hG0]), one_mul]
  have hPG : 1 / 8 ≤ P * G := by nlinarith only [hP0, hG0]
  have hyb : |σ * P * (1 + val T)| ≤ (1 + shC) * (P * G) := by
    have := abs_sub_abs_le_abs_sub (σ * P * (1 + val T)) (σ * P * G)
    rw [hvabs] at this; linarith only [this, hyv]
  have hfin : Fin32 (ExecFloat.Binary.fma T h h) := by
    refine fma_fin hT hh hh ?_
    rw [hy]
    refine hyb.trans ?_
    have h2 : (2 : ℝ) ^ (126 : ℤ) * (1 + 1) = 2 ^ (127 : ℤ) := by norm_num
    have h3 : 1 + shC ≤ 1 + 1 := by rw [hC]; norm_num
    have h4 := mul_le_mul h3 hPG1 (by linarith only [hPG]) (by norm_num)
    linarith only [h4, h2]
  refine ⟨hfin, ?_⟩
  have herr := fma_err hfin
  rw [hy] at herr
  have hulp := ulp_ge (σ * P * G)
  rw [hvabs] at hulp
  have hη : η ≤ 1 / 2 ^ 100 * (P * G) := by
    rw [η_eq]; nlinarith only [hPG]
  have hu : u = 1 / 2 ^ 24 := by rw [u_eq]; norm_num
  have e24 : (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 := by norm_num
  rw [e24] at hulp
  have e2 : (2 : ℝ) ^ (2 : ℤ) = 4 := by norm_num
  rw [e2]
  have k1 : u * |σ * P * (1 + val T)| ≤ u * ((1 + shC) * (P * G)) :=
    mul_le_mul_of_nonneg_left hyb (by rw [hu]; norm_num)
  calc |val (ExecFloat.Binary.fma T h h) - σ * P * G|
      ≤ |val (ExecFloat.Binary.fma T h h) - σ * P * (1 + val T)| +
          |σ * P * (1 + val T) - σ * P * G| := abs_sub_le _ _ _
    _ ≤ u * ((1 + shC) * (P * G)) + 1 / 2 ^ 100 * (P * G) + shC * (P * G) := by
        have := add_le_add (herr.trans (add_le_add k1 hη)) hyv
        linarith only [this]
    _ ≤ 4 * (1 / 2 ^ 24 * (P * G)) := by
        rw [hu, hC]; nlinarith only [hPG]
    _ ≤ 4 * ulp (σ * P * G) := by linarith only [hulp]

end Mathri.Sinh
