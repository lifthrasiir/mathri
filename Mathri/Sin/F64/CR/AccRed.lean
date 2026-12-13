/-
The reduction of the accurate path of the correctly rounded binary64 `sin`, on natural numbers.

For `|x| = m·2^(e-1075)` (`m < 2^53`, `996 ≤ e ≤ 2046`), the window `W = ⌊B/2^s⌋ mod 2^288` of
`B = ⌊2^1258/π⌋`, `s = 2046 - e`, and `G = (m·W + 2^279) mod 2^288` give

    |x|·128/π = K + φ,   K ≡ G/2^280 (mod 256),   φ = (G mod 2^280 - 2^279)/2^280 + ε,
    0 ≤ ε ≤ 2^-227,

and `f = |G mod 2^280 - 2^279| / 2^56` (truncated) is `|φ|` in 224-bit fixed point, within `2^-223`.
The same window serves every exponent, from `2^-27` to the largest binade.
-/
module

public import Mathri.Sin.F64.PHR
public import Mathri.Sin.F64.CR.AccTableData

@[expose] public section

namespace Mathri.Sin

set_option exponentiation.threshold 2000

open Mathri.Sin.F64.CR.AccTableData

/-- The reduction by the constant `Bn` (`⌊2^1258/π⌋` for `sin`): the index `j = G/2^280 < 256`,
whether `φ < 0` (up to `ε`), and `|φ|·2^224`. -/
def c64RedB (Bn e m : ℕ) : ℕ × Bool × ℕ :=
  let G := (m * (Bn / 2 ^ (2046 - e) % 2 ^ 288) + 2 ^ 279) % 2 ^ 288
  let Gm := G % 2 ^ 280
  (G / 2 ^ 280, decide (Gm < 2 ^ 279), (if Gm < 2 ^ 279 then 2 ^ 279 - Gm else Gm - 2 ^ 279) / 2 ^ 56)

/-- The reduction of `sin`. -/
def c64Red (e m : ℕ) : ℕ × Bool × ℕ := c64RedB c64Bn e m

/-- The integer identity behind the reduction (`d1_ident` with a 288-bit window). -/
private theorem c64_ident (m Bn s : ℕ) :
    ∃ K : ℕ, K % 256 = ((m * (Bn / 2 ^ s % 2 ^ 288) + 2 ^ 279) % 2 ^ 288) / 2 ^ 280 ∧
      m * Bn + 2 ^ s * 2 ^ 279 = K * (2 ^ s * 2 ^ 280) +
        ((m * (Bn / 2 ^ s % 2 ^ 288) + 2 ^ 279) % 2 ^ 288) % 2 ^ 280 * 2 ^ s + m * (Bn % 2 ^ s) := by
  have h1 := Nat.div_add_mod Bn (2 ^ s)
  have h2 := Nat.div_add_mod (Bn / 2 ^ s) (2 ^ 288)
  have h3 := Nat.div_add_mod (m * (Bn / 2 ^ s % 2 ^ 288) + 2 ^ 279) (2 ^ 288)
  have h4 := Nat.div_add_mod ((m * (Bn / 2 ^ s % 2 ^ 288) + 2 ^ 279) % 2 ^ 288) (2 ^ 280)
  have hG := Nat.mod_lt (m * (Bn / 2 ^ s % 2 ^ 288) + 2 ^ 279) (show 2 ^ 288 > 0 by positivity)
  generalize (m * (Bn / 2 ^ s % 2 ^ 288) + 2 ^ 279) % 2 ^ 288 = G at h3 h4 hG ⊢
  generalize (m * (Bn / 2 ^ s % 2 ^ 288) + 2 ^ 279) / 2 ^ 288 = q2 at h3
  generalize Bn / 2 ^ s % 2 ^ 288 = W at h2 h3 ⊢
  generalize Bn / 2 ^ s / 2 ^ 288 = q1 at h2
  generalize Bn / 2 ^ s = Wf at h1 h2
  generalize Bn % 2 ^ s = R at h1 ⊢
  generalize G / 2 ^ 280 = k at h4 ⊢
  generalize G % 2 ^ 280 = L at h4 ⊢
  have e : (2 : ℕ) ^ 288 = 256 * 2 ^ 280 := by norm_num
  rw [e] at hG h2 h3
  have hk : k < 256 := by
    have : k * 2 ^ 280 < 256 * 2 ^ 280 := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right this
  refine ⟨k + 256 * (q2 + m * q1), by omega, ?_⟩
  zify at h1 h2 h3 h4 ⊢
  linear_combination -(m : ℤ) * h1 - (m : ℤ) * 2 ^ s * h2 - 2 ^ s * h3 - 2 ^ s * h4

/-- The fixed-point magnitude `f`, from `Gm = G mod 2^280`: within `2^-224` of `|Gm - 2^279|/2^280`. -/
theorem c64_mag (Gm : ℕ) (hGm : Gm < 2 ^ 280) :
    let f : ℕ := (if Gm < 2 ^ 279 then 2 ^ 279 - Gm else Gm - 2 ^ 279) / 2 ^ 56
    f ≤ 2 ^ 223 ∧
      |(if Gm < 2 ^ 279 then -(f : ℝ) else f) / 2 ^ 224 - ((Gm : ℝ) - 2 ^ 279) / 2 ^ 280| ≤ 1 / 2 ^ 224 := by
  intro f
  -- `a = |Gm - 2^279|` as a natural number
  obtain ⟨a, ha, hsg⟩ : ∃ a : ℕ, a = (if Gm < 2 ^ 279 then 2 ^ 279 - Gm else Gm - 2 ^ 279) ∧
      ((Gm : ℝ) - 2 ^ 279 = if Gm < 2 ^ 279 then -(a : ℝ) else a) := by
    refine ⟨_, rfl, ?_⟩
    split_ifs with h
    · rw [Nat.cast_sub h.le]; push_cast; ring
    · rw [Nat.cast_sub (not_lt.1 h)]; push_cast; ring
  have hf : f = a / 2 ^ 56 := by rw [ha]
  have ha1 : a ≤ 2 ^ 279 := by rw [ha]; split_ifs <;> omega
  have hd := Nat.div_add_mod a (2 ^ 56)
  have hr := Nat.mod_lt a (show 2 ^ 56 > 0 by positivity)
  rw [← hf] at hd
  refine ⟨?_, ?_⟩
  · rw [hf]; exact (Nat.div_le_div_right ha1).trans (by norm_num)
  · have hdr : (a : ℝ) = 2 ^ 56 * f + (a % 2 ^ 56 : ℕ) := by exact_mod_cast hd.symm
    have hr' : ((a % 2 ^ 56 : ℕ) : ℝ) < 2 ^ 56 := by exact_mod_cast hr
    have hr0 : (0 : ℝ) ≤ ((a % 2 ^ 56 : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hsg]
    have key : |(f : ℝ) / 2 ^ 224 - (a : ℝ) / 2 ^ 280| ≤ 1 / 2 ^ 224 := by
      rw [hdr, show (f : ℝ) / 2 ^ 224 - (2 ^ 56 * f + ((a % 2 ^ 56 : ℕ) : ℝ)) / 2 ^ 280 =
        -(((a % 2 ^ 56 : ℕ) : ℝ) / 2 ^ 280) by ring, abs_neg, abs_of_nonneg (by positivity)]
      calc ((a % 2 ^ 56 : ℕ) : ℝ) / 2 ^ 280 ≤ 2 ^ 56 / 2 ^ 280 :=
            div_le_div_of_nonneg_right hr'.le (by positivity)
        _ = 1 / 2 ^ 224 := by norm_num
    split_ifs
    · rw [show -(f : ℝ) / 2 ^ 224 - -(a : ℝ) / 2 ^ 280 = -((f : ℝ) / 2 ^ 224 - (a : ℝ) / 2 ^ 280) by ring,
        abs_neg]
      exact key
    · exact key

set_option maxRecDepth 20000 in
/-- **The reduction on real numbers.** For `X = |x|` with `X·128·2^s·2^280 = m·2^1258`
(`s = 2046 - e`, i.e. `X = m·2^(e-1075)`), `m < 2^53`: `X·128/π = K + φ` with `K ≡ j (mod 256)`,
`|φ| ≤ 1/2 + 2^-227`, and the signed fixed-point `±f/2^224` within `2^-223` of `φ`. -/
theorem c64Red_spec {X : ℝ} {e m : ℕ} (hm : m < 2 ^ 53)
    (hX : X * 128 * 2 ^ (2046 - e) * 2 ^ 280 = m * 2 ^ 1258) :
    let R := c64Red e m
    R.1 < 256 ∧ R.2.2 ≤ 2 ^ 223 ∧
    ∃ K : ℤ, K % 256 = R.1 ∧ ∃ φ : ℝ, X * (128 / Real.pi) = K + φ ∧ |φ| ≤ 1 / 2 + 1 / 2 ^ 227 ∧
      |(if R.2.1 then -(R.2.2 : ℝ) else R.2.2) / 2 ^ 224 - φ| ≤ 1 / 2 ^ 223 := by
  intro R
  obtain ⟨K, hK, hid⟩ := c64_ident m c64Bn (2046 - e)
  set G := (m * (c64Bn / 2 ^ (2046 - e) % 2 ^ 288) + 2 ^ 279) % 2 ^ 288 with hG
  have hGlt : G < 2 ^ 288 := Nat.mod_lt _ (by positivity)
  have hGm : G % 2 ^ 280 < 2 ^ 280 := Nat.mod_lt _ (by positivity)
  have hR1 : R.1 = G / 2 ^ 280 := rfl
  have hR2 : R.2.1 = decide (G % 2 ^ 280 < 2 ^ 279) := rfl
  have hR3 : R.2.2 = (if G % 2 ^ 280 < 2 ^ 279 then 2 ^ 279 - G % 2 ^ 280 else G % 2 ^ 280 - 2 ^ 279) / 2 ^ 56 := rfl
  obtain ⟨hf1, hf2⟩ := c64_mag (G % 2 ^ 280) hGm
  have hB := c64BnOK_spec c64Bn_ok
  have hid' : (m : ℝ) * c64Bn + 2 ^ (2046 - e) * (2 ^ 280 / 2) =
      K * (2 ^ (2046 - e) * 2 ^ 280) + ((G % 2 ^ 280 : ℕ) : ℝ) * 2 ^ (2046 - e) +
        m * ((c64Bn % 2 ^ (2046 - e) : ℕ) : ℝ) := by
    rw [show (2 : ℝ) ^ 280 / 2 = 2 ^ 279 by norm_num]; exact_mod_cast hid
  obtain ⟨ε, hε0, hε1, hred⟩ := d1PH_red (T := 2 ^ 1258) (A := 2 ^ 280) (by positivity) hX hB.1 hB.2 hid'
    (Nat.mod_lt _ (by positivity)) hm
  refine ⟨?_, by rw [hR3]; exact hf1, K, ?_, ((G % 2 ^ 280 : ℕ) - 2 ^ 279) / 2 ^ 280 + ε, ?_, ?_, ?_⟩
  · rw [hR1]
    have : G / 2 ^ 280 < 2 ^ 8 := Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact hGlt)
    simpa using this
  · rw [hR1]; push_cast; exact_mod_cast congrArg (fun n : ℕ => (n : ℤ)) hK
  · have : (((G % 2 ^ 280 : ℕ) : ℝ) - 2 ^ 279) / 2 ^ 280 = ((G % 2 ^ 280 : ℕ) : ℝ) / 2 ^ 280 - 1 / 2 := by
      ring
    rw [this]; push_cast; linarith
  · have hGm' : ((G % 2 ^ 280 : ℕ) : ℝ) < 2 ^ 280 := by exact_mod_cast hGm
    have hGm0 : (0 : ℝ) ≤ ((G % 2 ^ 280 : ℕ) : ℝ) := Nat.cast_nonneg _
    have h1 : |(((G % 2 ^ 280 : ℕ) : ℝ) - 2 ^ 279) / 2 ^ 280| ≤ 1 / 2 := by
      have h280 : (0 : ℝ) < 2 ^ 280 := by positivity
      have hh : (1 : ℝ) / 2 * 2 ^ 280 = 2 ^ 279 := by norm_num
      rw [abs_div, abs_of_pos h280, div_le_iff₀ h280, abs_le, hh]
      constructor <;> linarith
    have h2 : ε ≤ 1 / 2 ^ 227 := by
      refine hε1.trans (le_of_eq ?_); norm_num
    calc _ ≤ |(((G % 2 ^ 280 : ℕ) : ℝ) - 2 ^ 279) / 2 ^ 280| + |ε| := abs_add_le _ _
      _ ≤ _ := by rw [abs_of_nonneg hε0]; linarith
  · rw [hR2, hR3]
    simp only [decide_eq_true_eq]
    have h2 : ε ≤ 1 / 2 ^ 227 := by
      refine hε1.trans (le_of_eq ?_); norm_num
    set v := (if G % 2 ^ 280 < 2 ^ 279 then -(((if G % 2 ^ 280 < 2 ^ 279 then 2 ^ 279 - G % 2 ^ 280 else
      G % 2 ^ 280 - 2 ^ 279) / 2 ^ 56 : ℕ) : ℝ) else (((if G % 2 ^ 280 < 2 ^ 279 then 2 ^ 279 - G % 2 ^ 280 else
      G % 2 ^ 280 - 2 ^ 279) / 2 ^ 56 : ℕ) : ℝ)) / 2 ^ 224
    have e : v - ((((G % 2 ^ 280 : ℕ) : ℝ) - 2 ^ 279) / 2 ^ 280 + ε) =
        (v - (((G % 2 ^ 280 : ℕ) : ℝ) - 2 ^ 279) / 2 ^ 280) - ε := by ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg hε0]
    have : (1 : ℝ) / 2 ^ 224 + 1 / 2 ^ 227 ≤ 1 / 2 ^ 223 := by norm_num
    linarith

end Mathri.Sin
