/-
The table and the polynomial of the binary64 `exp2_p1` (`Mathri.Exp2.F64.P1.Fn`), as decidable
checks and their real-valued consequences.

* `p1TabOK T`: 256 entries `h = T[j]` with `1 ≤ h ≤ 1.995`, `(h·(1 ∓ 2^-53))^256` around `2^j`
  and `T[0] = 1`, so `h` is within `h·2^-53` of `2^(j/256)` (`p1Tab_spec`).
* `p1PolyOK c1 c2 c3 c4`: the coefficients against Taylor's over `|z| ≤ 2^-9` and `L` in the
  enclosure of `log 2`, with the Taylor terms of degree 5 and above; then
  `z·(c1 + c2·z + c3·z² + c4·z³)` is within `45·2^-60` of `2^z - 1` (`p1Approx`). The degree-5
  term `(z·log 2)^5/120 ≤ 2^-54.55` dominates.
-/
module

public import Mathri.Exp2.F64.Table

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 5000

/-! ## The table -/

/-- The checks of the table of `2^(j/256)`, `j < 256`. -/
def p1TabOK (T : List (BitVec 64)) : Bool :=
  T.length == 256 && (List.range 256).all fun j =>
    match ExecFloat.Binary.toRat? (tabW T j) with
    | some h => decide (1 ≤ h) && decide (h ≤ 1995 / 1000) && (j != 0 || h == 1) &&
        decide ((h * (1 - 1 / 2 ^ 53)) ^ 256 ≤ 2 ^ j) &&
        decide ((2 : ℚ) ^ j ≤ (h * (1 + 1 / 2 ^ 53)) ^ 256)
    | none => false

set_option maxRecDepth 10000 in
theorem p1Tab_spec {T : List (BitVec 64)} (h : p1TabOK T = true) :
    T.length = 256 ∧ ∀ j < 256,
      Fin64 (tabW T j) ∧ 1 ≤ val (tabW T j) ∧ val (tabW T j) ≤ 1995 / 1000 ∧
      (j = 0 → val (tabW T j) = 1) ∧
      |val (tabW T j) - (2 : ℝ) ^ ((j : ℝ) / 256)| ≤ val (tabW T j) / 2 ^ 53 := by
  unfold p1TabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hT, h⟩ := h
  refine ⟨hT, fun j hj => ?_⟩
  have hj' := h j hj
  generalize hv : ExecFloat.Binary.toRat? (tabW T j) = o at hj'
  cases o with
  | none => exact absurd hj' (by simp)
  | some a =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hj'
    obtain ⟨⟨⟨⟨h1, h2⟩, h0⟩, h4⟩, h5⟩ := hj'
    have hf : Fin64 (tabW T j) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (tabW T j)) hv
    have hval : val (tabW T j) = a := ExecFloat.Binary.toReal_of_toRat?_eq_some hv
    rw [hval]
    have h1' : (1 : ℝ) ≤ a := by exact_mod_cast h1
    have h2' : (a : ℝ) ≤ 1995 / 1000 := by
      have := (Rat.cast_le (K := ℝ)).2 h2; push_cast at this; exact this
    have h4' : ((a : ℝ) * (1 - 1 / 2 ^ 53)) ^ 256 ≤ 2 ^ j := by
      have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
    have h5' : (2 : ℝ) ^ j ≤ ((a : ℝ) * (1 + 1 / 2 ^ 53)) ^ 256 := by
      have := (Rat.cast_le (K := ℝ)).2 h5; push_cast at this; exact this
    obtain ⟨l, r⟩ := Mathri.Real.two_rpow_div_mem (j := j) (N := 256) (by norm_num)
      (by positivity) h4' h5'
    push_cast at l r
    refine ⟨hf, h1', h2', fun hj0 => ?_, ?_⟩
    · rcases h0 with h0 | h0
      · exact absurd hj0 h0
      · rw [h0]; norm_num
    · rw [abs_le]; constructor <;> linarith only [l, r]

/-! ## The polynomial -/

/-- The bound on `|z·log 2|` for `|z| ≤ 2^-9`. -/
def p1Tb : ℚ := Mathri.Real.ln2Hi / 512

/-- The polynomial's coefficients against Taylor's over `|z| ≤ 2^-9`, with the Taylor terms of
degree 5 (`t^5/120`) and above (`exp_taylor5`'s remainder), to `45·2^-60`. -/
def p1PolyOK (c1 c2 c3 c4 : ℚ) : Bool :=
  decide (1 / 512 * e64D c1 1 1 + (1 / 512) ^ 2 * e64D c2 2 2 + (1 / 512) ^ 3 * e64D c3 3 6 +
    (1 / 512) ^ 4 * e64D c4 4 24 + p1Tb ^ 5 / 120 + p1Tb ^ 6 * (7 / 4320) ≤ 45 / 2 ^ 60)

private theorem p1Term {z : ℝ} (hz : |z| ≤ 1 / 512) (c : ℚ) (i k : ℕ) (hk : 0 < k) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |z ^ i * ((c : ℝ) - L ^ i / k)| ≤ (1 / 512) ^ i * (e64D c i k : ℝ) := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hz i) (e64D_spec c i k hk hL) (abs_nonneg _)
    (by positivity)

/-- **The approximation**: `z·(c1 + c2·z + c3·z² + c4·z³)` against `2^z - 1`. -/
theorem p1Approx {c1 c2 c3 c4 : ℚ} (h : p1PolyOK c1 c2 c3 c4 = true) {z : ℝ}
    (hz : |z| ≤ 1 / 512) :
    |z * ((c1 : ℝ) + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - ((2 : ℝ) ^ z - 1)| ≤ 45 / 2 ^ 60 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hL := (⟨h1, h2⟩ : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi)
  unfold p1PolyOK at h
  have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
  push_cast at h'
  set t := z * L with ht
  have hta : |t| ≤ (p1Tb : ℝ) := by
    rw [ht, abs_mul, abs_of_pos hL0]
    unfold p1Tb; push_cast
    calc |z| * L ≤ 1 / 512 * (Mathri.Real.ln2Hi : ℝ) := mul_le_mul hz h2 hL0.le (by norm_num)
      _ = (Mathri.Real.ln2Hi : ℝ) / 512 := by ring
  have htb : (p1Tb : ℝ) ≤ 1 := by unfold p1Tb Mathri.Real.ln2Hi; norm_num
  have hT := Mathri.Real.exp_taylor5 (t := t) (hta.trans htb)
  have hT6 : |t| ^ 6 * (7 / 4320) ≤ (p1Tb : ℝ) ^ 6 * (7 / 4320) := by
    have := pow_le_pow_left₀ (abs_nonneg _) hta 6; linarith only [this]
  have hT5 : |t ^ 5 / 120| ≤ (p1Tb : ℝ) ^ 5 / 120 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
    have := pow_le_pow_left₀ (abs_nonneg _) hta 5; linarith only [this]
  have t1 := p1Term hz c1 1 1 (by norm_num) hL
  have t2 := p1Term hz c2 2 2 (by norm_num) hL
  have t3 := p1Term hz c3 3 6 (by norm_num) hL
  have t4 := p1Term hz c4 4 24 (by norm_num) hL
  simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat] at t1 t2 t3 t4
  rw [Mathri.Real.two_rpow_eq]
  have e : z * ((c1 : ℝ) + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - (Real.exp (z * L) - 1) =
      z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) + z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) +
        z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24) - t ^ 5 / 120 -
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)) := by
    rw [ht]; ring
  rw [e]
  have a1 := abs_sub (z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) +
    z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) + z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24) - t ^ 5 / 120)
    (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120))
  have a2 := abs_sub (z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) +
    z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) + z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24)) (t ^ 5 / 120)
  have a3 := abs_add_le (z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) +
    z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6)) (z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24))
  have a4 := abs_add_le (z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2))
    (z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6))
  have a5 := abs_add_le (z * ((c1 : ℝ) - L)) (z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2))
  linarith only [a1, a2, a3, a4, a5, t1, t2, t3, t4, hT, hT5, hT6, h']

end Mathri.Exp2
