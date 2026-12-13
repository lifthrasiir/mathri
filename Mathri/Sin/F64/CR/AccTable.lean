/-
The constants of the accurate path of the correctly rounded binary64 `sin`, and what the kernel
checks about them (`Mathri.Sin.F64.CR.AccTableData` holds the numbers and runs the checks).

The accurate path computes in fixed point with 224 fractional bits: a constant `c` stands for
`c / 2^224`.

* `c64EntryOK j t`: `t / 2^224` is within `2·2^-224` of `sin(jπ/128)`;
* `c64CoefOK n c`: `c / 2^224` is within `2^-225` of `1/n!`;
* `c64BnOK B`: `B = ⌊2^1258/π⌋`; `c64PiOK P`: `P = ⌊2^224·π/128⌋`.
-/
module

public import Mathri.Real.PiBounds
public import FloatLib.Numerics.Enclosure.Trigonometric.SinCosProof

@[expose] public section

namespace Mathri.Sin

open FloatLib.Numerics.Enclosure Mathri.Real

-- The linter recurses through the large numerals of these statements.
set_option linter.constructorNameAsVariable false

/-- The scale of the fixed-point format. -/
private abbrev c64S : ℕ := 2 ^ 224

/-- `t / 2^224` is within `2^-223` of `sin(jπ/128)`: Taylor at `jπ_lo/128` (`π_lo` within `2^-268`
below π), with FloatLib's remainder bound. The comparison is scaled by `2^224`. -/
def c64EntryOK (j t : ℕ) : Bool :=
  let y : ℚ := Rat.ofInt (Int.ofNat j) * piLo270 / 128
  let K : ℚ := (2 : ℚ) ^ (224 : ℕ)
  decide (|Rat.ofInt (Int.ofNat t) - K * sinTaylor y 64| +
    K * (trigRadius y 64 + Rat.ofInt (Int.ofNat j) * (piHi270 - piLo270) / 128) ≤ 2)

theorem c64EntryOK_spec {j t : ℕ} (h : c64EntryOK j t = true) :
    |(t : ℝ) / 2 ^ 224 - Real.sin (j * Real.pi / 128)| ≤ 2 / 2 ^ 224 := by
  simp only [c64EntryOK, decide_eq_true_eq] at h
  have hc : ∀ n : ℕ, ((Rat.ofInt (Int.ofNat n) : ℚ) : ℝ) = n := fun n => by
    rw [Rat.ofInt_eq_cast]; push_cast; rfl
  generalize hy : Rat.ofInt (Int.ofNat j) * piLo270 / 128 = y at h
  have hT := abs_sin_sub_sinTaylor_le y 64
  have hR := (Rat.cast_le (K := ℝ)).2 h
  push_cast [hc] at hR
  have hyr : (y : ℝ) = j * piLo270 / 128 := by rw [← hy]; push_cast [hc]; ring
  have hpl := piLo270_lt
  have hph := lt_piHi270
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  -- `|sin(jπ/128) - sin y| ≤ j(π - π_lo)/128 ≤ j(π_hi - π_lo)/128`
  have hsy : |Real.sin (j * Real.pi / 128) - Real.sin y| ≤ j * ((piHi270 : ℝ) - piLo270) / 128 := by
    refine (Real.abs_sin_sub_sin_le _ _).trans ?_
    rw [hyr, show (j : ℝ) * Real.pi / 128 - j * piLo270 / 128 = j * (Real.pi - piLo270) / 128 by ring,
      abs_of_nonneg (div_nonneg (mul_nonneg hj (by linarith)) (by norm_num))]
    gcongr
  have h2 : |(sinTaylor y 64 : ℝ) - Real.sin y| ≤ trigRadius y 64 := (abs_sub_comm _ _).trans_le hT
  have h3 : |Real.sin y - Real.sin (j * Real.pi / 128)| ≤ j * ((piHi270 : ℝ) - piLo270) / 128 :=
    (abs_sub_comm _ _).trans_le hsy
  have hK : (0 : ℝ) < 2 ^ 224 := by positivity
  generalize (2 : ℝ) ^ 224 = K at hR hK ⊢
  set S : ℝ := (sinTaylor y 64 : ℝ)
  have hA : |(t : ℝ) / K - S| = |(t : ℝ) - K * S| / K := by
    rw [show (t : ℝ) / K - S = ((t : ℝ) - K * S) / K by field_simp, abs_div, abs_of_pos hK]
  have hsum : |(t : ℝ) - K * S| / K + trigRadius y 64 + j * ((piHi270 : ℝ) - piLo270) / 128 ≤ 2 / K := by
    rw [div_add' _ _ _ hK.ne', div_add' _ _ _ hK.ne', div_le_div_iff_of_pos_right hK]
    linarith
  have e : (t : ℝ) / K - Real.sin (j * Real.pi / 128) =
      ((t : ℝ) / K - S) + (S - Real.sin y) + (Real.sin y - Real.sin (j * Real.pi / 128)) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  rw [hA]
  linarith

/-- `c / 2^224` is within `2^-225` of `1/n!`, as `2·|c·n! - 2^224| ≤ n!`. -/
def c64CoefOK (n c : ℕ) : Bool :=
  decide (2 * |(c : ℤ) * (n.factorial : ℤ) - 2 ^ 224| ≤ (n.factorial : ℤ))

theorem c64CoefOK_spec {n c : ℕ} (h : c64CoefOK n c = true) :
    |(c : ℝ) / 2 ^ 224 - 1 / n.factorial| ≤ 1 / 2 ^ 225 := by
  simp only [c64CoefOK, decide_eq_true_eq] at h
  have h' : 2 * |(c : ℝ) * (n.factorial : ℝ) - 2 ^ 224| ≤ (n.factorial : ℝ) := by exact_mod_cast h
  have hf : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hK : (0 : ℝ) < 2 ^ 224 := by positivity
  rw [show (1 : ℝ) / 2 ^ 225 = 1 / (2 * 2 ^ 224) by norm_num]
  generalize (2 : ℝ) ^ 224 = K at h' hK ⊢
  generalize (n.factorial : ℝ) = N at h' hf ⊢
  rw [show (c : ℝ) / K - 1 / N = ((c : ℝ) * N - K) / (K * N) by field_simp, abs_div,
    abs_of_pos (mul_pos hK hf), div_le_div_iff₀ (mul_pos hK hf) (by positivity)]
  nlinarith

set_option maxRecDepth 100000 in
/-- `B = ⌊2^1258/π⌋`, checked against `π_lo, π_hi` to `2^-1298`. -/
def c64BnOK (B : ℕ) : Bool :=
  decide ((B : ℚ) * piHi1300 ≤ 2 ^ 1258) && decide ((2 : ℚ) ^ 1258 < (B + 1) * piLo1300)

set_option maxRecDepth 100000 in
theorem c64BnOK_spec {B : ℕ} (h : c64BnOK B = true) :
    (B : ℝ) ≤ 2 ^ 1258 / Real.pi ∧ 2 ^ 1258 / Real.pi < B + 1 := by
  simp only [c64BnOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c1, c2⟩ := h
  have h1 := piLo1300_lt
  have h2 := lt_piHi1300
  have hp := Real.pi_pos
  have c1' : (B : ℝ) * piHi1300 ≤ 2 ^ 1258 := by exact_mod_cast c1
  have c2' : (2 : ℝ) ^ 1258 < (B + 1) * piLo1300 := by exact_mod_cast c2
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  generalize (2 : ℝ) ^ 1258 = T at c1' c2' ⊢
  constructor
  · rw [le_div_iff₀ hp]; nlinarith
  · rw [div_lt_iff₀ hp]; nlinarith

set_option maxRecDepth 100000 in
/-- `P = ⌊2^224·π/128⌋`. -/
def c64PiOK (P : ℕ) : Bool :=
  decide ((P : ℚ) * 128 ≤ 2 ^ 224 * piLo1300) && decide (2 ^ 224 * piHi1300 < ((P : ℚ) + 1) * 128)

set_option maxRecDepth 100000 in
theorem c64PiOK_spec {P : ℕ} (h : c64PiOK P = true) :
    (P : ℝ) / 2 ^ 224 ≤ Real.pi / 128 ∧ Real.pi / 128 < (P + 1) / 2 ^ 224 := by
  simp only [c64PiOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨c1, c2⟩ := h
  have h1 := piLo1300_lt
  have h2 := lt_piHi1300
  have c1' : (P : ℝ) * 128 ≤ 2 ^ 224 * piLo1300 := by exact_mod_cast c1
  have c2' : 2 ^ 224 * (piHi1300 : ℝ) < (P + 1) * 128 := by exact_mod_cast c2
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith

end Mathri.Sin
