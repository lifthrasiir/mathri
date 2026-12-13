/-
The double-double tables and the polynomial of the binary64 `exp2` kernel (`Mathri.Exp2.e64Ker`),
as decidable checks and their real-valued consequences.

* `e64TabOK H L N hb`: each of the 64 entries `h + l` (`H[j] + L[j]`) has `1 ≤ h ≤ hb`,
  `|l| ≤ h·2^-53`, and `((h + l)·(1 ∓ 2^-100))^N` around `2^j`, so `h + l` is within
  `(h + l)·2^-100` of `2^(j/N)` (`e64Tab_spec`). `N = 64` for `T0`, `4096` for `T1`.
* `e64PolyOK c1 c2 c3 c4`: the coefficients against Taylor's, `Σ |z|^i·|cᵢ - Lⁱ/i!| ≤ 7·2^-71`
  over `|z| ≤ 2^-13` and `L` in the enclosure of `log 2`; with the exponential's remainder,
  `z·(c1 + c2·z + c3·z² + c4·z³)` is within `2^-68` of `2^z - 1` (`e64Approx`).
-/
module

public import Mathri.Exp2.F64.Fn
public import Mathri.F64.Ops
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 5000

/-! ## The tables -/

/-- The value of a table word, as a binary64. -/
abbrev tabW (T : List (BitVec 64)) (j : ℕ) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD j 0).toNat

/-- The checks of a double-double table of `2^(j/N)`, `j < 64`. -/
def e64TabOK (H L : List (BitVec 64)) (N : ℕ) (hb : ℚ) : Bool :=
  H.length == 64 && L.length == 64 && (List.range 64).all fun j =>
    match ExecFloat.Binary.toRat? (tabW H j), ExecFloat.Binary.toRat? (tabW L j) with
    | some h, some l => decide (1 ≤ h) && decide (h ≤ hb) && decide (|l| ≤ h / 2 ^ 53) &&
        decide (((h + l) * (1 - 1 / 2 ^ 100)) ^ N ≤ 2 ^ j) &&
        decide ((2 : ℚ) ^ j ≤ ((h + l) * (1 + 1 / 2 ^ 100)) ^ N)
    | _, _ => false

set_option maxRecDepth 10000 in
theorem e64Tab_spec {H L : List (BitVec 64)} {N : ℕ} {hb : ℚ} (hN : 0 < N)
    (h : e64TabOK H L N hb = true) :
    H.length = 64 ∧ L.length = 64 ∧ ∀ j < 64,
      Fin64 (tabW H j) ∧ Fin64 (tabW L j) ∧ 1 ≤ val (tabW H j) ∧ val (tabW H j) ≤ hb ∧
      |val (tabW L j)| ≤ val (tabW H j) / 2 ^ 53 ∧
      |val (tabW H j) + val (tabW L j) - (2 : ℝ) ^ ((j : ℝ) / N)| ≤
        (val (tabW H j) + val (tabW L j)) / 2 ^ 100 := by
  unfold e64TabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hH, hL⟩, h⟩ := h
  refine ⟨hH, hL, fun j hj => ?_⟩
  have hj' := h j hj
  generalize hv : ExecFloat.Binary.toRat? (tabW H j) = o at hj'
  generalize hw : ExecFloat.Binary.toRat? (tabW L j) = o' at hj'
  cases o with
  | none => exact absurd hj' (by simp)
  | some a =>
  cases o' with
  | none => exact absurd hj' (by simp)
  | some b =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hj'
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hj'
    have hf : Fin64 (tabW H j) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (tabW H j)) hv
    have hf' : Fin64 (tabW L j) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (tabW L j)) hw
    have hval : val (tabW H j) = a := ExecFloat.Binary.toReal_of_toRat?_eq_some hv
    have hval' : val (tabW L j) = b := ExecFloat.Binary.toReal_of_toRat?_eq_some hw
    rw [hval, hval']
    have h1' : (1 : ℝ) ≤ a := by exact_mod_cast h1
    have h2' : (a : ℝ) ≤ hb := by exact_mod_cast h2
    have h3' : |(b : ℝ)| ≤ a / 2 ^ 53 := by
      have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
    have h4' : (((a : ℝ) + b) * (1 - 1 / 2 ^ 100)) ^ N ≤ 2 ^ j := by
      have := (Rat.cast_le (K := ℝ)).2 h4; push_cast at this; exact this
    have h5' : (2 : ℝ) ^ j ≤ (((a : ℝ) + b) * (1 + 1 / 2 ^ 100)) ^ N := by
      have := (Rat.cast_le (K := ℝ)).2 h5; push_cast at this; exact this
    have hb0 : (0 : ℝ) ≤ a + b := by
      have := neg_abs_le (b : ℝ)
      linarith only [this, h3', h1']
    obtain ⟨l, r⟩ := Mathri.Real.two_rpow_div_mem (j := j) (N := N) hN (by positivity) h4' h5'
    refine ⟨hf, hf', h1', h2', h3', ?_⟩
    rw [abs_le]; constructor <;> linarith only [l, r]

/-! ## The polynomial

`L = log 2` enters the coefficient errors `cᵢ - Lⁱ/i!` monotonically, so they are bounded by their
values at the two ends of `[ln2Lo, ln2Hi]`: a rational check. -/

/-- The larger error of `c` against `Lⁱ/k` at the ends of the enclosure of `log 2`. -/
def e64D (c : ℚ) (i k : ℕ) : ℚ :=
  max |c - Mathri.Real.ln2Lo ^ i / k| |c - Mathri.Real.ln2Hi ^ i / k|

/-- The polynomial's coefficients against Taylor's, to `7·2^-71` over `|z| ≤ 2^-13`. -/
def e64PolyOK (c1 c2 c3 c4 : ℚ) : Bool :=
  decide (1 / 8192 * e64D c1 1 1 + (1 / 8192) ^ 2 * e64D c2 2 2 + (1 / 8192) ^ 3 * e64D c3 3 6 +
    (1 / 8192) ^ 4 * e64D c4 4 24 ≤ 7 / 2 ^ 71)

theorem e64D_spec (c : ℚ) (i k : ℕ) (hk : 0 < k) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |(c : ℝ) - L ^ i / k| ≤ (e64D c i k : ℝ) := by
  have h0 : (0 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have a1 : (Mathri.Real.ln2Lo : ℝ) ^ i / k ≤ L ^ i / k :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ h0 hL.1 i) hk'.le
  have a2 : L ^ i / k ≤ (Mathri.Real.ln2Hi : ℝ) ^ i / k :=
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (h0.trans hL.1) hL.2 i) hk'.le
  unfold e64D
  push_cast
  rw [abs_le]
  constructor
  · have := le_max_right |(c : ℝ) - (Mathri.Real.ln2Lo : ℝ) ^ i / k|
      |(c : ℝ) - (Mathri.Real.ln2Hi : ℝ) ^ i / k|
    have := neg_abs_le ((c : ℝ) - (Mathri.Real.ln2Hi : ℝ) ^ i / k)
    linarith
  · have := le_max_left |(c : ℝ) - (Mathri.Real.ln2Lo : ℝ) ^ i / k|
      |(c : ℝ) - (Mathri.Real.ln2Hi : ℝ) ^ i / k|
    have := le_abs_self ((c : ℝ) - (Mathri.Real.ln2Lo : ℝ) ^ i / k)
    linarith

private theorem e64Term {z : ℝ} (hz : |z| ≤ 1 / 8192) (c : ℚ) (i k : ℕ) (hk : 0 < k) {L : ℝ}
    (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |z ^ i * ((c : ℝ) - L ^ i / k)| ≤ (1 / 8192) ^ i * (e64D c i k : ℝ) := by
  rw [abs_mul, abs_pow]
  exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg z) hz i) (e64D_spec c i k hk hL) (abs_nonneg _)
    (by positivity)

private theorem e64PolyOK_spec {c1 c2 c3 c4 : ℚ} (h : e64PolyOK c1 c2 c3 c4 = true) {z : ℝ}
    (hz : |z| ≤ 1 / 8192) {L : ℝ} (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi) :
    |z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) + z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) +
      z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24)| ≤ 7 / 2 ^ 71 := by
  unfold e64PolyOK at h
  have h' := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h)
  push_cast at h'
  have t1 := e64Term hz c1 1 1 (by norm_num) hL
  have t2 := e64Term hz c2 2 2 (by norm_num) hL
  have t3 := e64Term hz c3 3 6 (by norm_num) hL
  have t4 := e64Term hz c4 4 24 (by norm_num) hL
  simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat] at t1 t2 t3 t4
  have := abs_add_le (z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) +
    z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6)) (z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24))
  have := abs_add_le (z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2))
    (z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6))
  have := abs_add_le (z * ((c1 : ℝ) - L)) (z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2))
  linarith

/-- The exponential against its Taylor polynomial of degree 4. -/
private theorem exp_taylor4 {t : ℝ} (ht : |t| ≤ 1) :
    |Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)| ≤ |t| ^ 5 * (1 / 100) := by
  have h := Real.exp_bound ht (n := 5) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at h
  norm_num at h
  convert h using 2

/-- **The approximation**: `z·(c1 + c2·z + c3·z² + c4·z³)` against `2^z - 1`. -/
theorem e64Approx {c1 c2 c3 c4 : ℚ} (h : e64PolyOK c1 c2 c3 c4 = true) {z : ℝ}
    (hz : |z| ≤ 1 / 8192) :
    |z * ((c1 : ℝ) + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - ((2 : ℝ) ^ z - 1)| ≤ 1 / 2 ^ 68 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hLh : L ≤ 7 / 10 := by
    have : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  have hob := e64PolyOK_spec h hz (L := L) ⟨h1, h2⟩
  set t := z * L with ht
  have hta : |t| ≤ 7 / 81920 := by
    rw [ht, abs_mul, abs_of_pos hL0]
    calc |z| * L ≤ 1 / 8192 * (7 / 10) := mul_le_mul hz hLh hL0.le (by norm_num)
      _ = 7 / 81920 := by norm_num
  have hT := exp_taylor4 (t := t) (hta.trans (by norm_num))
  have hT5 : |t| ^ 5 * (1 / 100) ≤ 1 / 2 ^ 74 := by
    have : |t| ^ 5 ≤ (7 / 81920) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hta 5
    calc |t| ^ 5 * (1 / 100) ≤ (7 / 81920) ^ 5 * (1 / 100) := by gcongr
      _ ≤ 1 / 2 ^ 74 := by norm_num
  rw [Mathri.Real.two_rpow_eq]
  have e : z * ((c1 : ℝ) + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - (Real.exp (z * L) - 1) =
      (z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 / 2) + z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) +
        z ^ 4 * ((c4 : ℝ) - L ^ 4 / 24)) -
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24)) := by
    rw [ht]; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  linarith only [hob, hT, hT5]

end Mathri.Exp2
