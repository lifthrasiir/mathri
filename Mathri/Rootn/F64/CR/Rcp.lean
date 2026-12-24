/-
The reciprocal of the accurate path of `rootn_cr` (and of `compoundn_cr`'s `T/X`): for a word
`D ∈ [2^62, 2^64)`, `V ≈ 2^333/D` in 9 limbs, by three Newton steps from the binary64
`q0 = RN(2^64/RN(D))`:

    V₀ = q0·2^269                                       (exact: q0's significand, shifted)
    Vᵢ₊₁ = Vᵢ + ⌊Vᵢ·(2^333 - D·Vᵢ)/2^333⌋               (2^333 ≥ D·Vᵢ)
    Vᵢ₊₁ = Vᵢ - ⌊Vᵢ·(D·Vᵢ - 2^333)/2^333⌋               (otherwise)

With `ρ = 1 - D·V/2^333`, a step gives `ρ' = ρ² + θ`, `0 ≤ θ ≤ D/2^333`; `|ρ₀| ≤ 2^-51`, so
`|ρ₃| ≤ 2^-205` and `V₃` is within `2` units of `2^333/D` (`rcp_spec`). Measured: within
`[-1, 0]`.
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Rootn

set_option exponentiation.threshold 2000

/-- `V₀ = q0·2^269` from the word `qw` of the binary64 `q0 ∈ [1, 4]`. -/
def rcp0 (qw : ℕ) : ℕ := (2 ^ 52 + qw % 2 ^ 52) * 2 ^ (217 + (qw / 2 ^ 52 - 1023))

/-- One Newton step towards `2^333/D`. -/
def rcpStep (D V : ℕ) : ℕ :=
  if D * V ≤ 2 ^ 333 then V + V * (2 ^ 333 - D * V) / 2 ^ 333
  else V - V * (D * V - 2 ^ 333) / 2 ^ 333

/-- **The reciprocal**: `V ≈ 2^333/D` from `D` and the word `qw` of `q0`. -/
def rcp (D qw : ℕ) : ℕ := rcpStep D (rcpStep D (rcpStep D (rcp0 qw)))

/-- What `q0` must be: within `2^-51` of `2^64/D` relatively, in `[1, 4]` (true of
`RN(2^64/RN(D))`: two roundings), as its word. -/
def RcpQ0 (D qw : ℕ) : Prop :=
  1023 ≤ qw / 2 ^ 52 ∧ qw / 2 ^ 52 ≤ 1025 ∧
    |((2 ^ 52 + qw % 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((qw / 2 ^ 52 : ℕ) : ℤ) / 2 ^
        (1075 : ℤ) * D / 2 ^ 64 - 1| ≤
      1 / 2 ^ 51

/-- **One Newton step**: `1 - D·V'/2^333` is within `D/2^333` of the square of
`1 - D·V/2^333`. -/
theorem rcpStep_err {D V : ℕ} (h : |1 - (D : ℝ) * V / 2 ^ 333| ≤ 1) :
    |(1 - (D : ℝ) * rcpStep D V / 2 ^ 333) - (1 - (D : ℝ) * V / 2 ^ 333) ^ 2| ≤
      (D : ℝ) / 2 ^ 333 := by
  set P : ℝ := 2 ^ 333 with hP
  have hP0 : (0 : ℝ) < P := by positivity
  have hPn : ((2 ^ 333 : ℕ) : ℝ) = P := by rw [hP, Nat.cast_pow, Nat.cast_ofNat]
  set ρ : ℝ := 1 - (D : ℝ) * V / P with hρ
  have hρ1 := abs_le.1 h
  have hDρ : (D : ℝ) * V = (1 - ρ) * P := by rw [hρ]; field_simp; ring
  have hD0 : (0 : ℝ) ≤ D := by positivity
  -- the floor of `V·a/2^333`
  have floor : ∀ a : ℕ, ∃ θ : ℝ, 0 ≤ θ ∧ θ < 1 ∧
      ((V * a / 2 ^ 333 : ℕ) : ℝ) = (V : ℝ) * a / P - θ := by
    intro a
    have h1 := Nat.div_add_mod (V * a) (2 ^ 333)
    have h2 := Nat.mod_lt (V * a) (show 0 < 2 ^ 333 by positivity)
    have h1' : P * ((V * a / 2 ^ 333 : ℕ) : ℝ) + ((V * a % 2 ^ 333 : ℕ) : ℝ) = (V : ℝ) * a := by
      rw [← hPn]; exact_mod_cast h1
    have h2' : ((V * a % 2 ^ 333 : ℕ) : ℝ) < P := by rw [← hPn]; exact_mod_cast h2
    refine ⟨((V * a % 2 ^ 333 : ℕ) : ℝ) / P, by positivity, (div_lt_one hP0).2 h2', ?_⟩
    rw [eq_sub_iff_add_eq, eq_div_iff hP0.ne', ← h1']
    field_simp
  unfold rcpStep
  split_ifs with hc
  · obtain ⟨θ, hθ0, hθ1, hf⟩ := floor (2 ^ 333 - D * V)
    have ha : ((2 ^ 333 - D * V : ℕ) : ℝ) = ρ * P := by
      rw [Nat.cast_sub hc, hPn, Nat.cast_mul, hDρ]; ring
    have e : 1 - (D : ℝ) * ((V + V * (2 ^ 333 - D * V) / 2 ^ 333 : ℕ) : ℝ) / P - ρ ^ 2 =
        θ * D / P := by
      have e1 : (D : ℝ) * ((V : ℝ) + ((V : ℝ) * (ρ * P) / P - θ)) =
          (D : ℝ) * V * (1 + ρ) - D * θ := by field_simp; ring
      rw [Nat.cast_add, hf, ha, e1, hDρ]; field_simp; ring
    rw [e, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hD0 hθ1.le) hP0.le
  · obtain ⟨θ, hθ0, hθ1, hf⟩ := floor (D * V - 2 ^ 333)
    have hc' : 2 ^ 333 ≤ D * V := (Nat.lt_of_not_le hc).le
    have ha : ((D * V - 2 ^ 333 : ℕ) : ℝ) = -ρ * P := by
      rw [Nat.cast_sub hc', hPn, Nat.cast_mul, hDρ]; ring
    have hle : V * (D * V - 2 ^ 333) / 2 ^ 333 ≤ V := by
      have h2 : ((D * V - 2 ^ 333 : ℕ) : ℝ) ≤ P := by
        rw [ha]; exact mul_le_of_le_one_left hP0.le (by linarith only [hρ1.1])
      have h3 : D * V - 2 ^ 333 ≤ 2 ^ 333 := by rw [← hPn] at h2; exact_mod_cast h2
      exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm (2 ^ 333)]; exact Nat.mul_le_mul_left _ h3)
    have e : 1 - (D : ℝ) * ((V - V * (D * V - 2 ^ 333) / 2 ^ 333 : ℕ) : ℝ) / P - ρ ^ 2 =
        -(θ * D / P) := by
      have e1 : (D : ℝ) * ((V : ℝ) - ((V : ℝ) * (-ρ * P) / P - θ)) =
          (D : ℝ) * V * (1 + ρ) + D * θ := by field_simp; ring
      rw [Nat.cast_sub hle, hf, ha, e1, hDρ]; field_simp; ring
    rw [e, abs_neg, abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left hD0 hθ1.le) hP0.le

private theorem rcpStep_sq {D V : ℕ} {ε : ℝ} (hD : D < 2 ^ 64) (hε : ε ≤ 1)
    (h : |1 - (D : ℝ) * V / 2 ^ 333| ≤ ε) :
    |1 - (D : ℝ) * rcpStep D V / 2 ^ 333| ≤ ε ^ 2 + 1 / 2 ^ 269 := by
  have h1 := rcpStep_err (h.trans hε)
  have hD' : (D : ℝ) ≤ 2 ^ 64 := by exact_mod_cast hD.le
  have h2 : (D : ℝ) / 2 ^ 333 ≤ 1 / 2 ^ 269 := by
    have e : (1 : ℝ) / 2 ^ 269 = 2 ^ 64 / 2 ^ 333 := by norm_num
    rw [e]; exact div_le_div_of_nonneg_right hD' (by positivity)
  have h3 : (1 - (D : ℝ) * V / 2 ^ 333) ^ 2 ≤ ε ^ 2 :=
    sq_le_sq' (abs_le.1 h).1 (abs_le.1 h).2
  have h4 := abs_le.1 (h1.trans h2)
  have h5 := sq_nonneg (1 - (D : ℝ) * V / 2 ^ 333)
  have h6 := sq_nonneg ε
  rw [abs_le]; constructor <;> linarith only [h3, h4.1, h4.2, h5, h6]

/-- A step keeps `|1 - D·V/2^333| ≤ 2^-51`. -/
theorem rcpStep_bound {D V : ℕ} (hD : D < 2 ^ 64)
    (h : |1 - (D : ℝ) * V / 2 ^ 333| ≤ 1 / 2 ^ 51) :
    |1 - (D : ℝ) * rcpStep D V / 2 ^ 333| ≤ 1 / 2 ^ 51 :=
  (rcpStep_sq hD (by norm_num) h).trans (by norm_num)

/-- `V₀` is within `2^-51` of `2^333/D`, relatively. -/
theorem rcp0_bound {D qw : ℕ} (hq : RcpQ0 D qw) :
    |1 - (D : ℝ) * rcp0 qw / 2 ^ 333| ≤ 1 / 2 ^ 51 := by
  obtain ⟨he1, -, h⟩ := hq
  obtain ⟨k, hk⟩ : ∃ k, qw / 2 ^ 52 = 1023 + k := ⟨qw / 2 ^ 52 - 1023, by omega⟩
  have e : (D : ℝ) * rcp0 qw / 2 ^ 333 =
      ((2 ^ 52 + qw % 2 ^ 52 : ℕ) : ℝ) * 2 ^ ((qw / 2 ^ 52 : ℕ) : ℤ) / 2 ^ (1075 : ℤ) * D /
        2 ^ 64 := by
    unfold rcp0
    rw [hk, show 217 + (1023 + k - 1023) = 217 + k by omega, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, zpow_natCast, show (1075 : ℤ) = ((1075 : ℕ) : ℤ) by norm_num, zpow_natCast,
      pow_add 2 217, pow_add 2 1023]
    generalize ((2 ^ 52 + qw % 2 ^ 52 : ℕ) : ℝ) = M
    have c : (2 : ℝ) ^ 217 / 2 ^ 333 = 2 ^ 1023 / 2 ^ 1075 / 2 ^ 64 := by
      rw [div_div, ← pow_add, div_eq_div_iff (by positivity) (by positivity), ← pow_add,
        ← pow_add]
    calc (D : ℝ) * (M * (2 ^ 217 * 2 ^ k)) / 2 ^ 333
        = D * M * 2 ^ k * (2 ^ 217 / 2 ^ 333) := by ring
      _ = D * M * 2 ^ k * (2 ^ 1023 / 2 ^ 1075 / 2 ^ 64) := by rw [c]
      _ = M * (2 ^ 1023 * 2 ^ k) / 2 ^ 1075 * D / 2 ^ 64 := by ring
  rw [e, abs_sub_comm]; exact h

/-- **The reciprocal's error**: `V` within `2` of `2^333/D`, and `V < 2^272`. -/
theorem rcp_spec {D qw : ℕ} (hD1 : 2 ^ 62 ≤ D) (hD2 : D < 2 ^ 64) (hq : RcpQ0 D qw) :
    |(rcp D qw : ℝ) - 2 ^ 333 / D| ≤ 2 ∧ rcp D qw < 2 ^ 272 := by
  have hD1' : (2 : ℝ) ^ 62 ≤ D := by exact_mod_cast hD1
  have hD0 : (0 : ℝ) < D := lt_of_lt_of_le (by positivity) hD1'
  have h0 := rcp0_bound hq
  have h1 := rcpStep_sq hD2 (by norm_num) h0
  have h1' : |1 - (D : ℝ) * rcpStep D (rcp0 qw) / 2 ^ 333| ≤ 1 / 2 ^ 101 :=
    h1.trans (by norm_num)
  have h2 := rcpStep_sq hD2 (by norm_num) h1'
  have h2' : |1 - (D : ℝ) * rcpStep D (rcpStep D (rcp0 qw)) / 2 ^ 333| ≤ 1 / 2 ^ 201 :=
    h2.trans (by norm_num)
  have h3 := rcpStep_err (h2'.trans (by norm_num))
  change |(1 - (D : ℝ) * rcp D qw / 2 ^ 333) - _| ≤ _ at h3
  set ρ := 1 - (D : ℝ) * rcpStep D (rcpStep D (rcp0 qw)) / 2 ^ 333 with hρ
  have hsq : ρ ^ 2 ≤ (1 / 2 ^ 201) ^ 2 := sq_le_sq' (abs_le.1 h2').1 (abs_le.1 h2').2
  have hV : |(rcp D qw : ℝ) - 2 ^ 333 / D| ≤ 2 := by
    have e : (rcp D qw : ℝ) - 2 ^ 333 / D =
        -((2 : ℝ) ^ 333 / D * (1 - (D : ℝ) * rcp D qw / 2 ^ 333)) := by field_simp; ring
    have hA : |1 - (D : ℝ) * rcp D qw / 2 ^ 333| ≤ ((1 : ℝ) / 2 ^ 201) ^ 2 + (D : ℝ) / 2 ^ 333 := by
      have h4 := abs_le.1 h3
      have h5 := sq_nonneg ρ
      have h6 : (0 : ℝ) ≤ D / 2 ^ 333 := by positivity
      rw [abs_le]; constructor <;> linarith only [h4.1, h4.2, h5, h6, hsq]
    have hB : (2 : ℝ) ^ 333 / D ≤ 2 ^ 271 := by
      rw [div_le_iff₀ hD0]
      have : (2 : ℝ) ^ 333 = 2 ^ 271 * 2 ^ 62 := by rw [← pow_add]
      rw [this]; exact mul_le_mul_of_nonneg_left hD1' (by positivity)
    have hB0 : (0 : ℝ) ≤ 2 ^ 333 / D := by positivity
    rw [e, abs_neg, abs_mul, abs_of_nonneg hB0]
    refine (mul_le_mul_of_nonneg_left hA hB0).trans ?_
    have e2 : (2 : ℝ) ^ 333 / D * (D / 2 ^ 333) = 1 := by field_simp
    have e3 : (2 : ℝ) ^ 271 * (1 / 2 ^ 201) ^ 2 ≤ 1 := by norm_num
    have h7 := mul_le_mul_of_nonneg_right hB (sq_nonneg ((1 : ℝ) / 2 ^ 201))
    rw [mul_add, e2]; linarith only [h7, e3]
  refine ⟨hV, ?_⟩
  have h4 := (abs_le.1 hV).2
  have hB : (2 : ℝ) ^ 333 / D ≤ 2 ^ 271 := by
    rw [div_le_iff₀ hD0]
    have : (2 : ℝ) ^ 333 = 2 ^ 271 * 2 ^ 62 := by rw [← pow_add]
    rw [this]; exact mul_le_mul_of_nonneg_left hD1' (by positivity)
  have : (rcp D qw : ℝ) < 2 ^ 272 := by
    have e : (2 : ℝ) ^ 272 = 2 ^ 271 + 2 ^ 271 := by rw [pow_succ]; ring
    have e2 : (2 : ℝ) < 2 ^ 271 :=
      lt_of_lt_of_le (by norm_num : (2 : ℝ) < 2 ^ 2) (pow_le_pow_right₀ (by norm_num) (by norm_num))
    linarith only [h4, hB, e, e2]
  exact_mod_cast this

end Mathri.Rootn
