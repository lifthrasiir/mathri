/-
The accurate path of the binary64 `erfc_cr` above `7/16` (`Mathri.Erfc.ecuN`) against `erfc`, on the
word `w` of `7/16 ≤ x < 27.25`:

* `T = Q·V` is within `2^134.2` of `y = erfcx(x)·2^S·e^(-x²)·2^(2176 - J)` (`ecQ_spec`,
  `ecExp_spec`), so `T' = T·2^q ∈ [2^255, 2^256)` is within `2^137` of `y' = y·2^q`, and
  `erfc x = y'·2^(J - 2176 - S - q)`;
* the decision on `G = ⌊T'/2^138⌋` is `Mathri.Erf.eaDec T' (202 + a)` at `2^138 - 1` or `2^138`
  (`ecOut_dec`, `ecOut_of_dec`), and the cell `n` of `T'/2^(202 + a)` on the grid
  (`Mathri.F64.g54`) is the cell of `erfc x` (`ec_grid`);
* `ecu_spec`: a result other than `2^64 - 1` is the cell of `erfc x`;
* `ecu_ne`: the result is not `2^64 - 1` when `erfc x` is farther than `erfc x/2^116` from the grid.
-/
module

public import Mathri.Erfc.F64.CR.AccExp
public import Mathri.F64.Cell
import Mathri.Erf.F64.CR.AccCell
import Mathri.F64.CellRound

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.Exp2 Mathri.Erf FloatLib.Floats FloatLib.Numerics

set_option exponentiation.threshold 2000

/-! ## The decision -/

/-- The decision of `ecOut`, as `eaDec` on `T'` with `G = ⌊T'/2^138⌋`. -/
abbrev ecCond (G a : ℕ) : Prop :=
  (G % 2 ^ 64 ≠ 0 ∨ G / 2 ^ 64 % 2 ^ a ≠ 0) ∧
    (G % 2 ^ 64 ≠ 2 ^ 64 - 1 ∨ G / 2 ^ 64 % 2 ^ a ≠ 2 ^ a - 1)

private theorem mod_split (T a : ℕ) :
    T % 2 ^ (202 + a) = ((T / 2 ^ 138 / 2 ^ 64 % 2 ^ a) * 2 ^ 64 + T / 2 ^ 138 % 2 ^ 64) * 2 ^ 138 +
      T % 2 ^ 138 := by
  have e1 : (2 : ℕ) ^ (202 + a) = 2 ^ 138 * (2 ^ 64 * 2 ^ a) := by
    rw [← pow_add, ← pow_add]; ring_nf
  rw [e1, Nat.mod_mul, Nat.mod_mul]
  ring

theorem ecOut_dec {T a : ℕ} (h : ecCond (T / 2 ^ 138) a) : eaDec T (202 + a) (2 ^ 138 - 1) = true := by
  unfold ecCond at h
  simp only [eaDec, Bool.and_eq_true, decide_eq_true_eq]
  rw [mod_split]
  have hK : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have e2 : (2 : ℕ) ^ (202 + a) = 2 ^ a * 2 ^ 202 := by rw [pow_add]; ring
  rw [e2]
  have hu : T / 2 ^ 138 / 2 ^ 64 % 2 ^ a < 2 ^ a := Nat.mod_lt _ (by positivity)
  have hg : T / 2 ^ 138 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hr : T % 2 ^ 138 < 2 ^ 138 := Nat.mod_lt _ (by positivity)
  generalize T / 2 ^ 138 / 2 ^ 64 % 2 ^ a = u at h hu
  generalize T / 2 ^ 138 % 2 ^ 64 = g at h hg
  generalize T % 2 ^ 138 = r at hr
  generalize 2 ^ a = K at h hu hK
  constructor <;> omega

theorem ecOut_of_dec {T a : ℕ} (h : eaDec T (202 + a) (2 ^ 138) = true) : ecCond (T / 2 ^ 138) a := by
  unfold ecCond
  simp only [eaDec, Bool.and_eq_true, decide_eq_true_eq] at h
  rw [mod_split] at h
  have e2 : (2 : ℕ) ^ (202 + a) = 2 ^ a * 2 ^ 202 := by rw [pow_add]; ring
  rw [e2] at h
  have hK : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hu : T / 2 ^ 138 / 2 ^ 64 % 2 ^ a < 2 ^ a := Nat.mod_lt _ (by positivity)
  have hg : T / 2 ^ 138 % 2 ^ 64 < 2 ^ 64 := Nat.mod_lt _ (by positivity)
  have hr : T % 2 ^ 138 < 2 ^ 138 := Nat.mod_lt _ (by positivity)
  generalize T / 2 ^ 138 / 2 ^ 64 % 2 ^ a = u at h hu ⊢
  generalize T / 2 ^ 138 % 2 ^ 64 = g at h hg ⊢
  generalize T % 2 ^ 138 = r at h hr
  generalize 2 ^ a = K at h hu hK ⊢
  constructor <;> omega

theorem ecOut_eq {G a eb : ℕ} :
    ecOut G a eb = if ecCond G a then G / 2 ^ 64 / 2 ^ a + eb * 2 ^ 53 else 2 ^ 64 - 1 := by
  unfold ecOut ecCond; rfl

/-! ## The grid -/

/-- The cell `n` of `N0 = ⌊T'/2^(202 + a)⌋` on the grid, in the scale `2^(J - 2176 - S - q)`. -/
theorem ec_grid {T J c : ℕ} (h1 : 2 ^ 255 ≤ T) (h2 : T < 2 ^ 256) (hJ : J ≤ 2047) (hc : 1026 ≤ c) :
    let a := c - J
    let N0 := T / 2 ^ (202 + a)
    let n := N0 + (J - c) * 2 ^ 53
    n < 2 ^ 63 ∧
      g54 n = (N0 : ℝ) * 2 ^ (202 + a) * 2 ^ ((J : ℤ) - 1076 - c - 201) ∧
      g54 (n + 1) = ((N0 : ℝ) + 1) * 2 ^ (202 + a) * 2 ^ ((J : ℤ) - 1076 - c - 201) := by
  intro a N0 n
  by_cases hJc : c ≤ J
  · have ha : a = 0 := by omega
    have hN1 : 2 ^ 53 ≤ N0 := by
      simp only [N0, ha, Nat.add_zero]; exact (Nat.le_div_iff_mul_le (by positivity)).2 (by omega)
    have hN2 : N0 < 2 ^ 54 := by
      simp only [N0, ha, Nat.add_zero]; exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
    have en : n = (J - c + 1) * 2 ^ 53 + (N0 - 2 ^ 53) := by simp only [n]; omega
    have en1 : n + 1 = (J - c + 1) * 2 ^ 53 + (N0 + 1 - 2 ^ 53) := by simp only [n]; omega
    have hsc : (((J - c + 1 : ℕ) : ℤ) - 1076) = 202 + ((J : ℤ) - 1076 - c - 201) := by
      push_cast [Nat.cast_sub hJc]; ring
    refine ⟨by simp only [n]; omega, ?_, ?_⟩
    · rw [en, g54_pt (by omega) hN1 hN2.le, hsc, ha, zpow_add₀ (by norm_num)]
      push_cast; ring
    · rw [en1, g54_pt (by omega) (by omega) (by omega), hsc, ha, zpow_add₀ (by norm_num)]
      push_cast; ring
  · have hJ0 : J - c = 0 := by omega
    have hN : N0 < 2 ^ 53 := by
      have e : (2 : ℕ) ^ (202 + a) = 2 ^ 203 * 2 ^ (a - 1) := by
        rw [← pow_add]; congr 1; omega
      simp only [N0]
      rw [Nat.div_lt_iff_lt_mul (by positivity), e]
      have : 1 ≤ 2 ^ (a - 1) := Nat.one_le_two_pow
      calc T < 2 ^ 256 := h2
        _ = 2 ^ 53 * 2 ^ 203 * 1 := by norm_num
        _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
    have en : n = N0 := by simp only [n, hJ0, Nat.zero_mul, Nat.add_zero]
    have hsc : (2 : ℝ) ^ (202 + a) * 2 ^ ((J : ℤ) - 1076 - c - 201) = 2 ^ (-1075 : ℤ) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]
      congr 1; push_cast [show a = c - J from rfl, Nat.cast_sub (show J ≤ c by omega)]; ring
    refine ⟨by omega, ?_, ?_⟩
    · rw [en, mul_assoc, hsc]; unfold g54; simp only [hN, ↓reduceIte]
    · rw [en, mul_assoc, hsc]
      rcases Nat.lt_or_ge (N0 + 1) (2 ^ 53) with h | h
      · unfold g54; rw [ite_eq_left h]; push_cast; ring
      · have e : N0 + 1 = 1 * 2 ^ 53 + (2 ^ 53 - 2 ^ 53) := by omega
        have hN1 : (N0 : ℝ) + 1 = 2 ^ 53 := by exact_mod_cast (show N0 + 1 = 2 ^ 53 by omega)
        rw [e, g54_pt le_rfl le_rfl (by norm_num), hN1]
        norm_num

/-! ## The error -/

/-- `T = Q·V` against `y = X·W`, `|Q - X| ≤ 34`, `V ≤ W ≤ V + 20`. -/
private theorem prod_err {Q V : ℕ} {X W : ℝ} (hQ : |(Q : ℝ) - X| ≤ 34) (hQ2 : Q < 2 ^ 127)
    (hV1 : (V : ℝ) ≤ W) (hV2 : W ≤ V + 20) (hV : V < 2 ^ 129) :
    |((Q * V : ℕ) : ℝ) - X * W| ≤ 2 ^ 134 + 2 ^ 132 := by
  have hQr : (Q : ℝ) < 2 ^ 127 := by exact_mod_cast hQ2
  have hVr : (V : ℝ) < 2 ^ 129 := by exact_mod_cast hV
  have hQ0 : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  have hV0 : (0 : ℝ) ≤ V := Nat.cast_nonneg _
  obtain ⟨a1, a2⟩ := abs_le.1 hQ
  set d1 := (Q : ℝ) - X
  set d2 := W - V
  have hX : X = Q - d1 := by simp only [d1]; ring
  have hW : W = V + d2 := by simp only [d2]; ring
  have e : ((Q * V : ℕ) : ℝ) - X * W = d1 * V - Q * d2 + d1 * d2 := by rw [hX, hW]; push_cast; ring
  rw [e]
  have b1 : |d1 * V| ≤ 34 * 2 ^ 129 := by
    rw [abs_mul, abs_of_nonneg hV0]; exact mul_le_mul hQ hVr.le hV0 (by norm_num)
  have b2 : |(Q : ℝ) * d2| ≤ 2 ^ 127 * 20 := by
    rw [abs_mul, abs_of_nonneg hQ0, abs_of_nonneg (by simp only [d2]; linarith only [hV1])]
    exact mul_le_mul hQr.le (by simp only [d2]; linarith only [hV2]) (by simp only [d2]; linarith only [hV1])
      (by norm_num)
  have b3 : |d1 * d2| ≤ 34 * 20 := by
    rw [abs_mul, abs_of_nonneg (by simp only [d2]; linarith only [hV1] : (0 : ℝ) ≤ d2)]
    exact mul_le_mul hQ (by simp only [d2]; linarith only [hV2]) (by simp only [d2]; linarith only [hV1])
      (by norm_num)
  calc _ ≤ |d1 * V - Q * d2| + |d1 * d2| := abs_add_le _ _
    _ ≤ |d1 * V| + |(Q : ℝ) * d2| + |d1 * d2| := by gcongr; exact abs_sub _ _
    _ ≤ 34 * 2 ^ 129 + 2 ^ 127 * 20 + 34 * 20 := by linarith only [b1, b2, b3]
    _ ≤ 2 ^ 134 + 2 ^ 132 := by norm_num

/-- `q` normalizes `T ∈ [2^253, 2^256)`. -/
private theorem norm_T {T : ℕ} (h1 : 2 ^ 253 ≤ T) (h2 : T < 2 ^ 256) :
    ecq (T / 2 ^ 128) ≤ 2 ∧ 2 ^ 255 ≤ T * 2 ^ ecq (T / 2 ^ 128) ∧ T * 2 ^ ecq (T / 2 ^ 128) < 2 ^ 256 ∧
      T / 2 ^ 128 * 2 ^ ecq (T / 2 ^ 128) / 2 ^ 10 = T * 2 ^ ecq (T / 2 ^ 128) / 2 ^ 138 := by
  have hd : T / 2 ^ 128 / 2 ^ 64 = T / 2 ^ 192 := by rw [Nat.div_div_eq_div_mul, ← pow_add]
  unfold ecq
  rw [hd]
  have e10 : ∀ q : ℕ, q ≤ 2 → T / 2 ^ 128 * 2 ^ q / 2 ^ 10 = T * 2 ^ q / 2 ^ 138 := by
    intro q hq
    interval_cases q <;> norm_num <;> omega
  split_ifs with a1 a2 a2
  · exact ⟨by norm_num, by omega, by omega, e10 2 (by norm_num)⟩
  · omega
  · exact ⟨by norm_num, by omega, by omega, e10 1 (by norm_num)⟩
  · exact ⟨by norm_num, by omega, by omega, e10 0 (by norm_num)⟩

theorem erfc_eq_erfcx (v : ℝ) : erfc v = erfcx v * Real.exp (-v ^ 2) := by
  unfold erfcx
  rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; simp

/-- The real target `y' = erfcx(x)·2^S·e^(-x²)·2^(2176 - J)·2^q`, with `erfc x` and `T'`. -/
private theorem ec_core {D : A64Data} (hD : A64DataOK D = true) {I : ℕ} (hI : Mathri.Exp.AE64Inst I)
    {cells : List XACell} (hC : XACellsOK cells) {x : Binary64} (fx : Fin64 x)
    (h1 : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x403b400000000000) :
    let w : ℕ := ExecFloat.Binary.toNatBits x
    let T : ℕ := ecT D I cells w
    let q : ℕ := ecq (T / 2 ^ 128)
    let J : ℕ := ecY I w / 2 ^ 128
    ∃ y : ℝ, |((T * 2 ^ q : ℕ) : ℝ) - y| ≤ 2 ^ 137 ∧ 2 ^ 255 ≤ T * 2 ^ q ∧ T * 2 ^ q < 2 ^ 256 ∧
      T / 2 ^ 128 * 2 ^ q / 2 ^ 10 = T * 2 ^ q / 2 ^ 138 ∧ q ≤ 2 ∧
      976 ≤ J ∧ J ≤ 2047 ∧ 127 ≤ ecS w ∧ ecS w ≤ 131 ∧
      erfc (val x) = y * 2 ^ ((J : ℤ) - 1076 - ((899 + ecS w + q : ℕ) : ℤ) - 201) := by
  intro w T q J
  obtain ⟨hQ, hQ1, hQ2⟩ := ecQ_spec hC fx h1 (by omega)
  obtain ⟨hJ1, hJ2, hV1, hV2, hW1, hW2⟩ := ecExp_spec hD hI hC.1 fx h1 h2
  set Q := ecQ cells w
  set V := 2 ^ 128 + (a64KerY D (ecY I w)).1
  have hT : T = Q * V := rfl
  have hT1 : 2 ^ 253 ≤ T := by
    rw [hT]; calc 2 ^ 253 = 2 ^ 125 * 2 ^ 128 := by norm_num
      _ ≤ Q * V := Nat.mul_le_mul hQ1 hV1
  have hT2 : T < 2 ^ 256 := by
    rw [hT]; calc Q * V < 2 ^ 127 * 2 ^ 129 := Nat.mul_lt_mul'' hQ2 hV2
      _ = 2 ^ 256 := by norm_num
  obtain ⟨q2, n1, n2, n3⟩ := norm_T hT1 hT2
  have he := prod_err hQ hQ2 hW1 hW2 hV2
  set X := erfcx (val x) * 2 ^ ecS w
  set W := Real.exp (-(val x) ^ 2) * 2 ^ ((2176 : ℤ) - (J : ℕ))
  have hS1 : 127 ≤ ecS w := by unfold ecS; split_ifs <;> omega
  have hS2 : ecS w ≤ 131 := by
    obtain ⟨-, -, -, -, hE2, -⟩ := ec_word_nat hC.1 h1 (by omega)
    have hE2' : ecE w ≤ 1027 := hE2
    unfold ecS; split_ifs <;> omega
  refine ⟨X * W * 2 ^ q, ?_, n1, n2, n3, q2, hJ1, hJ2, hS1, hS2, ?_⟩
  · have hq : (2 : ℝ) ^ q ≤ 4 := by
      calc (2 : ℝ) ^ q ≤ 2 ^ 2 := pow_le_pow_right₀ (by norm_num) q2
        _ = 4 := by norm_num
    have e : ((T * 2 ^ q : ℕ) : ℝ) - X * W * 2 ^ q = (((Q * V : ℕ) : ℝ) - X * W) * 2 ^ q := by
      rw [hT]; push_cast; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ q)]
    calc _ ≤ (2 ^ 134 + 2 ^ 132) * 4 := mul_le_mul he hq (by positivity) (by norm_num)
      _ ≤ 2 ^ 137 := by norm_num
  · have h2z : (2 : ℝ) ≠ 0 := by norm_num
    have hz : ((ecS w : ℕ) : ℤ) + ((2176 : ℤ) - (J : ℕ)) + ((q : ℕ) : ℤ) +
        ((J : ℤ) - 1076 - ((899 + ecS w + q : ℕ) : ℤ) - 201) = 0 := by push_cast; ring
    have hp : (2 : ℝ) ^ ecS w * 2 ^ ((2176 : ℤ) - (J : ℕ)) * 2 ^ q *
        2 ^ ((J : ℤ) - 1076 - ((899 + ecS w + q : ℕ) : ℤ) - 201) = 1 := by
      rw [← zpow_natCast, ← zpow_natCast (n := q), ← zpow_add₀ h2z, ← zpow_add₀ h2z, ← zpow_add₀ h2z,
        hz, zpow_zero]
    rw [erfc_eq_erfcx]
    simp only [X, W]
    linear_combination (-(erfcx (val x) * Real.exp (-(val x) ^ 2))) * hp

/-! ## The accurate path above `7/16` -/

/-- **The decided cell**: a result other than `2^64 - 1` is the cell of `erfc x`. -/
theorem ecu_spec {D : A64Data} (hD : A64DataOK D = true) {I : ℕ} (hI : Mathri.Exp.AE64Inst I)
    {cells : List XACell} (hC : XACellsOK cells) {x : Binary64} (fx : Fin64 x)
    (h1 : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x403b400000000000)
    (hn : ecuN D I cells (ExecFloat.Binary.toNatBits x) ≠ 2 ^ 64 - 1) :
    ecuN D I cells (ExecFloat.Binary.toNatBits x) < 2 ^ 63 ∧
      g54 (ecuN D I cells (ExecFloat.Binary.toNatBits x)) < erfc (val x) ∧
      erfc (val x) < g54 (ecuN D I cells (ExecFloat.Binary.toNatBits x) + 1) := by
  obtain ⟨y, hy, t1, t2, tG, q2, hJ1, hJ2, hS1, hS2, hE⟩ := ec_core hD hI hC fx h1 h2
  set w := ExecFloat.Binary.toNatBits x
  set T := ecT D I cells w
  set q := ecq (T / 2 ^ 128)
  set J := ecY I w / 2 ^ 128
  set c := 899 + ecS w + q
  have hN : ecuN D I cells w = ecOut (T * 2 ^ q / 2 ^ 138) (c - J) (J - c) := by
    unfold ecuN; simp only; rw [tG]
  rw [hN, ecOut_eq] at hn ⊢
  split_ifs at hn ⊢ with hcond
  · have hd := ecOut_dec hcond
    obtain ⟨d1, d2⟩ := dec_cell hy (by norm_num) hd
    have hq : T * 2 ^ q / 2 ^ 138 / 2 ^ 64 / 2 ^ (c - J) = T * 2 ^ q / 2 ^ (202 + (c - J)) := by
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
        show 138 + (64 + (c - J)) = 202 + (c - J) by omega]
    obtain ⟨g0, g1, g2⟩ := ec_grid t1 t2 hJ2 (c := c) (by omega)
    rw [hq]
    refine ⟨g0, ?_, ?_⟩
    · rw [g1, hE]
      have : (0 : ℝ) < 2 ^ ((J : ℤ) - 1076 - (c : ℕ) - 201) := zpow_pos (by norm_num) _
      nlinarith only [d1, this]
    · rw [g2, hE]
      have : (0 : ℝ) < 2 ^ ((J : ℤ) - 1076 - (c : ℕ) - 201) := zpow_pos (by norm_num) _
      nlinarith only [d2, this]
  · exact absurd rfl hn

/-- **The path decides** when `erfc x` is farther than `erfc x/2^116` from the grid. -/
theorem ecu_ne {D : A64Data} (hD : A64DataOK D = true) {I : ℕ} (hI : Mathri.Exp.AE64Inst I)
    {cells : List XACell} (hC : XACellsOK cells) {x : Binary64} (fx : Fin64 x)
    (h1 : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits x)
    (h2 : ExecFloat.Binary.toNatBits x < 0x403b400000000000)
    (ht : ∀ k, erfc (val x) / 2 ^ 116 < |g54 k - erfc (val x)|) :
    ecuN D I cells (ExecFloat.Binary.toNatBits x) ≠ 2 ^ 64 - 1 := by
  obtain ⟨y, hy, t1, t2, tG, q2, hJ1, hJ2, hS1, hS2, hE⟩ := ec_core hD hI hC fx h1 h2
  set w := ExecFloat.Binary.toNatBits x
  set T := ecT D I cells w
  set q := ecq (T / 2 ^ 128)
  set J := ecY I w / 2 ^ 128
  set c := 899 + ecS w + q
  have hN : ecuN D I cells w = ecOut (T * 2 ^ q / 2 ^ 138) (c - J) (J - c) := by
    unfold ecuN; simp only; rw [tG]
  obtain ⟨g0, g1, g2⟩ := ec_grid t1 t2 hJ2 (c := c) (by omega)
  set N0 := T * 2 ^ q / 2 ^ (202 + (c - J))
  set n := N0 + (J - c) * 2 ^ 53
  set sc : ℝ := 2 ^ ((J : ℤ) - 1076 - (c : ℕ) - 201)
  have hsc : 0 < sc := zpow_pos (by norm_num) _
  have hy0 : (2 : ℝ) ^ 255 - 2 ^ 137 ≤ y := by
    generalize T * 2 ^ q = Tq at hy t1
    have : (2 : ℝ) ^ 255 ≤ (Tq : ℝ) := by exact_mod_cast t1
    obtain ⟨-, a2⟩ := abs_le.1 hy; linarith only [this, a2]
  have k0 := ht n
  have k1 := ht (n + 1)
  rw [hE, g1] at k0
  rw [hE, g2] at k1
  have f0 : (2 : ℝ) ^ 138 + 2 ^ 137 < |y - (N0 : ℝ) * 2 ^ (202 + (c - J))| := by
    have e : |(N0 : ℝ) * 2 ^ (202 + (c - J)) * sc - y * sc| = |y - (N0 : ℝ) * 2 ^ (202 + (c - J))| * sc := by
      rw [← sub_mul, abs_mul, abs_of_pos hsc, abs_sub_comm]
    rw [e] at k0
    have : y * sc / 2 ^ 116 = y / 2 ^ 116 * sc := by ring
    rw [this] at k0
    have k0' := lt_of_mul_lt_mul_right k0 hsc.le
    linarith only [k0', hy0]
  have f1 : (2 : ℝ) ^ 138 + 2 ^ 137 < |y - ((N0 : ℝ) + 1) * 2 ^ (202 + (c - J))| := by
    have e : |((N0 : ℝ) + 1) * 2 ^ (202 + (c - J)) * sc - y * sc| =
        |y - ((N0 : ℝ) + 1) * 2 ^ (202 + (c - J))| * sc := by
      rw [← sub_mul, abs_mul, abs_of_pos hsc, abs_sub_comm]
    rw [e] at k1
    have : y * sc / 2 ^ 116 = y / 2 ^ 116 * sc := by ring
    rw [this] at k1
    have k1' := lt_of_mul_lt_mul_right k1 hsc.le
    linarith only [k1', hy0]
  have hd := dec_ok (s := 202 + (c - J)) (e := 2 ^ 138) hy (by exact_mod_cast f0)
    (by exact_mod_cast f1)
  have hc := ecOut_of_dec hd
  have hq : T * 2 ^ q / 2 ^ 138 / 2 ^ 64 / 2 ^ (c - J) = T * 2 ^ q / 2 ^ (202 + (c - J)) := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
      show 138 + (64 + (c - J)) = 202 + (c - J) by omega]
  rw [hN, ecOut_eq, ite_eq_left_of_eq_true _ _ (eq_true hc), hq]
  have := g0
  omega

end Mathri.Erfc
