/-
The accurate path of the correctly rounded binary64 `log10`, as a model on natural numbers, and its
error: the accurate path of the binary64 `log` (`Mathri.Log.F64.CR.Acc`) with `log10 2` in place of
`log 2`, and one exception.

It is the accurate path of the binary64 `log2` (`Mathri.Log2.l64AccKer`) up to `T = |S1 - S2| ≈
|log2 x|·2^256` and its sign, then `T' = ⌊T·C/2^256⌋` with `C = ⌊log10 2·2^256⌋` (`lg2N256`, within
two units), so `T' ≈ |log10 x|·2^256`, rounded by `log2`'s output (`Mathri.Log2.l64OutT`). The word
of `Mathri.TMD.log10HardX`, whose `log10` lies within `2^-121.7·|log10 x|` of a midpoint, gives
`Mathri.TMD.log10HardY` instead.

* `lgT_err`: from `S1 - S2` within `2^-120·|y|·2^256` of `y·2^256`, `±T'` is within
  `(2^-120 + 2^-180)·|y·log10 2|·2^256` of `y·log10 2·2^256`.
* `lgAcc_spec`: the word is `RN(log10 x)` under `Mathri.TMD.log10_tmd`.
* `lgAccLin_pre`: `T' = 0` or `T' ≥ 2^194`, which the word program of the output needs.
-/
module

public import Mathri.Log2.F64.CR.AccSpec
public import Mathri.Log10.F64.CR.TMD
public import Mathri.Log10.Real
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log10

open Mathri.F64 Mathri.Log2 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- `T' = ⌊|S1 - S2|·C/2^256⌋`. -/
def lgT (S1 S2 : ℕ) : ℕ := (if S1 < S2 then S2 - S1 else S1 - S2) * Mathri.Log10.lg2N256 / 2 ^ 256

/-- The accurate path without the exception: the word of `RN(log10 x)` from the word `W`. -/
def lgAccM (D : L64AccData) (W : ℕ) : ℕ :=
  l64OutT (lgT (l64AccKer D W).1 (l64AccKer D W).2) (decide ((l64AccKer D W).1 < (l64AccKer D W).2))

/-- **The accurate path**: `lgAccM`, but `Mathri.TMD.log10HardY` at `Mathri.TMD.log10HardX`. -/
def lgAcc (D : L64AccData) (W : ℕ) : ℕ :=
  if W = Mathri.TMD.log10HardX then Mathri.TMD.log10HardY else lgAccM D W

/-- `±T'` against `y·log 2·2^256`, on real numbers. -/
private theorem lgT_real {σ T T' C y Λ : ℝ} (hσ : |σ| = 1) (hT0 : 0 ≤ T)
    (hD : |σ * T - y * 2 ^ 256| ≤ |y| * 2 ^ 256 / 2 ^ 120) (hy1 : |y| ≤ 1075)
    (hy : 1 / 2 ^ 54 ≤ |y|) (hΛ : 30102 / 100000 < Λ) (hC : |C / 2 ^ 256 - Λ| ≤ 2 / 2 ^ 256)
    (hT' : |T' - T * C / 2 ^ 256| ≤ 1) :
    |σ * T' - y * Λ * 2 ^ 256| ≤ |y * Λ| * 2 ^ 256 / 2 ^ 120 + |y * Λ| * 2 ^ 256 / 2 ^ 180 := by
  have hΛ0 : 0 < Λ := by linarith only [hΛ]
  have hyΛ : |y * Λ| = |y| * Λ := by rw [abs_mul, abs_of_pos hΛ0]
  rw [hyΛ]
  have hY0 := abs_nonneg y
  -- `T ≤ 1076·2^256`
  have hTb : T ≤ 1076 * 2 ^ 256 := by
    have h1 : |σ * T| = T := by rw [abs_mul, hσ, one_mul, abs_of_nonneg hT0]
    have h2 := abs_sub_abs_le_abs_sub (σ * T) (y * 2 ^ 256)
    rw [h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)] at h2
    have : |y| * 2 ^ 256 / 2 ^ 120 ≤ 1075 * 2 ^ 256 / 2 ^ 120 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hy1 (by positivity)) (by positivity)
    have h3 : |y| * 2 ^ 256 ≤ 1075 * 2 ^ 256 := mul_le_mul_of_nonneg_right hy1 (by positivity)
    have h4 : |y| * 2 ^ 256 / 2 ^ 120 ≤ 2 ^ 256 := by
      have : (1075 : ℝ) * 2 ^ 256 / 2 ^ 120 ≤ 2 ^ 256 := by norm_num
      linarith only [this, ‹|y| * 2 ^ 256 / 2 ^ 120 ≤ 1075 * 2 ^ 256 / 2 ^ 120›]
    have h5 := h2.trans (hD.trans h4)
    have h6 : (1075 : ℝ) * 2 ^ 256 + 2 ^ 256 = 1076 * 2 ^ 256 := by ring
    linarith only [h5, h3, h6]
  have e : σ * T' - y * Λ * 2 ^ 256 = σ * (T' - T * C / 2 ^ 256) + σ * T * (C / 2 ^ 256 - Λ) +
      Λ * (σ * T - y * 2 ^ 256) := by ring
  rw [e]
  have p1 : |σ * (T' - T * C / 2 ^ 256)| ≤ 1 := by rw [abs_mul, hσ, one_mul]; exact hT'
  have p2 : |σ * T * (C / 2 ^ 256 - Λ)| ≤ 1076 * 2 ^ 256 * (2 / 2 ^ 256) := by
    rw [abs_mul, abs_mul, hσ, one_mul, abs_of_nonneg hT0]
    exact mul_le_mul hTb hC (abs_nonneg _) (by positivity)
  have p3 : |Λ * (σ * T - y * 2 ^ 256)| ≤ Λ * (|y| * 2 ^ 256 / 2 ^ 120) := by
    rw [abs_mul, abs_of_pos hΛ0]; exact mul_le_mul_of_nonneg_left hD hΛ0.le
  have h3 := abs_add_three (σ * (T' - T * C / 2 ^ 256)) (σ * T * (C / 2 ^ 256 - Λ))
    (Λ * (σ * T - y * 2 ^ 256))
  -- the small terms against `|y|·Λ·2^76`
  have hs : 1 + 1076 * 2 ^ 256 * (2 / 2 ^ 256) ≤ |y| * Λ * 2 ^ 256 / 2 ^ 180 := by
    have : (1 / 2 ^ 54 : ℝ) * (30102 / 100000) ≤ |y| * Λ := mul_le_mul hy hΛ.le (by norm_num) hY0
    have h4 : (1 : ℝ) + 1076 * 2 ^ 256 * (2 / 2 ^ 256) ≤ 1 / 2 ^ 54 * (30102 / 100000) * 2 ^ 256 / 2 ^ 180 := by
      norm_num
    have : 1 / 2 ^ 54 * (30102 / 100000) * 2 ^ 256 / 2 ^ 180 ≤ |y| * Λ * 2 ^ 256 / 2 ^ 180 := by
      gcongr
    linarith only [h4, this]
  have : Λ * (|y| * 2 ^ 256 / 2 ^ 120) = |y| * Λ * 2 ^ 256 / 2 ^ 120 := by ring
  linarith only [h3, p1, p2, p3, hs, this]

/-- **`±T'` against `log x·2^256`**: from `S1 - S2` within `2^-120·|y|·2^256` of `y·2^256`. -/
theorem lgT_err {S1 S2 : ℕ} {y : ℝ} (hy1 : |y| ≤ 1075) (hy0 : y = 0 ∨ 1 / 2 ^ 54 ≤ |y|)
    (hD : |((S1 : ℝ) - S2) - y * 2 ^ 256| ≤ |y| * 2 ^ 256 / 2 ^ 120) :
    |(if decide (S1 < S2) then -1 else 1) * (lgT S1 S2 : ℝ) - y * Real.logb 10 2 * 2 ^ 256| ≤
      |y * Real.logb 10 2| * 2 ^ 256 / 2 ^ 120 + |y * Real.logb 10 2| * 2 ^ 256 / 2 ^ 180 := by
  set T := if S1 < S2 then S2 - S1 else S1 - S2 with hTd
  set σ : ℝ := if decide (S1 < S2) then -1 else 1 with hσd
  have hσ : |σ| = 1 := by rw [hσd]; split_ifs <;> simp
  have hDT : ((S1 : ℝ) - S2) = σ * T := by
    rw [hσd, hTd]
    by_cases h : S1 < S2
    · simp only [h, decide_true, ite_true]; rw [Nat.cast_sub h.le]; ring
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rw [Nat.cast_sub (not_lt.1 h)]; ring
  rcases hy0 with h0 | hy
  · simp only [h0, abs_zero, zero_mul, zero_div, sub_zero] at hD ⊢
    have hSS : (S1 : ℝ) = S2 := by linarith only [(abs_le.1 hD).1, (abs_le.1 hD).2]
    have hSS' : S1 = S2 := by exact_mod_cast hSS
    have : lgT S1 S2 = 0 := by unfold lgT; rw [hSS']; simp
    rw [this]; simp
  · rw [hDT] at hD
    obtain ⟨c1, c2⟩ := Mathri.Log10.lg2_256
    have hC : |(Mathri.Log10.lg2N256 : ℝ) / 2 ^ 256 - Real.logb 10 2| ≤ 2 / 2 ^ 256 := by
      have a : (Mathri.Log10.lg2N256 : ℝ) / 2 ^ 256 ≤ Real.logb 10 2 :=
        (div_le_iff₀ (by positivity)).2 c1
      have b : Real.logb 10 2 < (Mathri.Log10.lg2N256 : ℝ) / 2 ^ 256 + 2 / 2 ^ 256 := by
        rw [← add_div]; exact (lt_div_iff₀ (by positivity)).2 c2
      rw [abs_le]; constructor <;> linarith only [a, b]
    have hT' : |(lgT S1 S2 : ℝ) - T * Mathri.Log10.lg2N256 / 2 ^ 256| ≤ 1 := by
      have h1 : lgT S1 S2 * 2 ^ 256 ≤ T * Mathri.Log10.lg2N256 := Nat.div_mul_le_self _ _
      have h2 : T * Mathri.Log10.lg2N256 < lgT S1 S2 * 2 ^ 256 + 2 ^ 256 :=
        Nat.lt_div_mul_add (show 0 < 2 ^ 256 by positivity)
      have h1' : (lgT S1 S2 : ℝ) * 2 ^ 256 ≤ T * Mathri.Log10.lg2N256 := by
        have := (Nat.cast_le (α := ℝ)).2 h1; rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat] at this
      have h2' : (T : ℝ) * Mathri.Log10.lg2N256 < lgT S1 S2 * 2 ^ 256 + 2 ^ 256 := by
        have := (Nat.cast_lt (α := ℝ)).2 h2; rwa [Nat.cast_mul, Nat.cast_add, Nat.cast_mul,
          Nat.cast_pow, Nat.cast_ofNat] at this
      have a : (lgT S1 S2 : ℝ) ≤ T * Mathri.Log10.lg2N256 / 2 ^ 256 :=
        (le_div_iff₀ (by positivity)).2 h1'
      have b : (T : ℝ) * Mathri.Log10.lg2N256 / 2 ^ 256 < lgT S1 S2 + 1 :=
        (div_lt_iff₀ (by positivity)).2 (by linarith only [h2'])
      rw [abs_le]; constructor <;> linarith only [a, b]
    exact lgT_real hσ (Nat.cast_nonneg _) hD hy1 hy Mathri.Log10.lg2_gt hC hT'

/-- A binary64 other than `1` is at least `2^-53` away from it. -/
theorem f64_sub_one {X : ℝ} (hX : OnGrid X) (h1 : X ≠ 1) : (2 : ℝ) ^ (-53 : ℤ) ≤ |X - 1| := by
  obtain ⟨m, e, hm, hm1, -⟩ := hX
  have hm' : |(m : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hm1
  by_cases he : e < -53
  · -- `|X| < 1/2`
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-54 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |X| ≤ 2 ^ 53 * 2 ^ (-54 : ℤ) := by
      rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
      exact mul_le_mul hm'.le h1 (by positivity) (by positivity)
    have h3 : (2 : ℝ) ^ 53 * 2 ^ (-54 : ℤ) = 1 / 2 := by norm_num
    rw [h3] at h2
    have h5 : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 := by norm_num
    have h6 : 1 / 2 ≤ |X - 1| := by
      have := abs_sub_abs_le_abs_sub 1 X
      rw [abs_one, abs_sub_comm] at this; linarith
    generalize (2 : ℝ) ^ (-53 : ℤ) = c at h5 ⊢
    linarith
  · -- `X·2^53` is an integer
    push Not at he
    set N : ℤ := m * 2 ^ (e + 53).toNat - 2 ^ 53 with hN
    have hX' : X - 1 = N * 2 ^ (-53 : ℤ) := by
      rw [hm, hN]; push_cast
      rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), sub_mul, mul_assoc,
        ← zpow_add₀ (by norm_num)]
      norm_num
    have hN0 : N ≠ 0 := by
      intro h0; apply h1; rw [← sub_eq_zero, hX', h0]; simp
    have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
    rw [hX', abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-53 : ℤ))]
    calc (2 : ℝ) ^ (-53 : ℤ) = 1 * 2 ^ (-53 : ℤ) := (one_mul _).symm
      _ ≤ |(N : ℝ)| * 2 ^ (-53 : ℤ) := mul_le_mul_of_nonneg_right hN1 (by positivity)

/-- `log2 x` of a finite `x > 0` is `0` or at least `2^-53` in magnitude. -/
theorem logb2_ge64 {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Real.logb 2 (val x) = 0 ∨ 1 / 2 ^ 53 ≤ |Real.logb 2 (val x)| := by
  by_cases h1 : val x = 1
  · left; rw [h1, Real.logb_one]
  · right
    have hd := f64_sub_one (onGrid_val hx) h1
    rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hd
    by_cases hn : |val x - 1| ≤ 1 / 32
    · have := Mathri.Real.logb2_near hpos (by linarith [(abs_le.1 hn).2])
      linarith only [this, hd]
    · have := Mathri.Real.logb2_far hpos (le_of_lt (not_le.1 hn))
      linarith only [this]

/-- `|log10 x|` against `|log2 x|`. -/
theorem lg_bounds {y : ℝ} (hy1 : |y| ≤ 1075) (hy0 : y = 0 ∨ 1 / 2 ^ 53 ≤ |y|) :
    |y * Real.logb 10 2| ≤ 1100 ∧ (y * Real.logb 10 2 = 0 ∨ 1 / 2 ^ 55 ≤ |y * Real.logb 10 2|) := by
  have hΛ := Mathri.Log10.lg2_gt
  have hΛ' := Mathri.Log10.lg2_lt
  have hΛ0 : 0 < Real.logb 10 2 := Mathri.Log10.lg2_pos
  rw [abs_mul, abs_of_pos hΛ0]
  refine ⟨by nlinarith only [hy1, hΛ', hΛ0, abs_nonneg y], ?_⟩
  rcases hy0 with h | h
  · left; rw [h, zero_mul]
  · right; nlinarith only [h, hΛ]

/-- **The accurate path is `RN(log10 x)`** (axiom `Mathri.TMD.log10_tmd`), on every finite
`x > 0`. -/
theorem lgAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (ExecFloat.Binary.ofNatBits (lgAcc D (l64AccW x)) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (lgAcc D (l64AccW x)) : Binary64) =
        Model.roundAt fmt (Real.logb 10 (val x)) := by
  obtain ⟨htmd, hhard⟩ := Mathri.TMD.log10_tmd
  have hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x hx).2.1 (by omega); linarith
  by_cases hh : l64AccW x = Mathri.TMD.log10HardX
  · -- the exception: `x` was not scaled, and `x'` is `x`
    unfold lgAcc; rw [ite_eq_left hh]
    obtain ⟨sc, hsc, hW, hy⟩ := l64AccW_eq hx hpos
    obtain ⟨-, hlo, -, -⟩ := l64Pre_spec hx hpos hw63
    have hs0 : sc = 0 := by
      rw [hW] at hh; unfold Mathri.TMD.log10HardX at hh; omega
    subst hs0
    rw [hW, zero_mul, add_zero] at hh
    have hx' : (l64Pre x).1 = ExecFloat.Binary.ofNatBits Mathri.TMD.log10HardX := by
      rw [← hh, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [hx'] at hy hlo
    have hv : val x = val (ExecFloat.Binary.ofNatBits Mathri.TMD.log10HardX : Binary64) := by
      have hp : (0 : ℝ) < val (ExecFloat.Binary.ofNatBits Mathri.TMD.log10HardX : Binary64) :=
        lt_of_lt_of_le (by positivity) hlo
      rw [Nat.cast_zero, mul_zero, sub_zero] at hy
      exact Real.logb_injOn_pos (by norm_num) hpos hp hy
    obtain ⟨hf, -⟩ := val_ofNatBits_normal false 1030 0x02d4f53729e45 (by norm_num) (by norm_num)
      (by norm_num)
    have e0 : Mathri.TMD.log10HardY = (if false then 2 ^ 63 else 0) + 1030 * 2 ^ 52 + 0x02d4f53729e45 := by
      unfold Mathri.TMD.log10HardY; norm_num
    rw [hv, hhard]
    exact ⟨by rw [e0]; exact hf, rfl⟩
  have hne : ExecFloat.Binary.toNatBits x ≠ Mathri.TMD.log10HardX := by
    intro h; apply hh
    have hm : wMinN.toNat = 2 ^ 52 := rfl
    unfold l64AccW l64Pre
    rw [h, hm, BitVec.toNat_ofNat, ite_eq_right (by unfold Mathri.TMD.log10HardX; norm_num)]
    simp only [BitVec.or_zero, BitVec.toNat_ofNat]
    rw [h]; unfold Mathri.TMD.log10HardX; norm_num
  unfold lgAcc lgAccM; rw [ite_eq_right hh]
  have hY0 := logb2_ge64 hx hpos
  have hYb := (abs_logb2_le64 hx hpos).trans (show (1074 : ℝ) ≤ 1075 by norm_num)
  have hY0' : Real.logb 2 (val x) = 0 ∨ 1 / 2 ^ 54 ≤ |Real.logb 2 (val x)| :=
    hY0.imp id (le_trans (by norm_num))
  obtain ⟨-, hE⟩ := l64AccKer_err hI hD hx hpos
  obtain ⟨hl1, hl0⟩ := lg_bounds hYb hY0
  obtain ⟨hf, v, hv, he⟩ := l64OutT_spec hl1 hl0 (lgT_err hYb hY0' hE)
  refine ⟨hf, he.trans ?_⟩
  rw [← Mathri.Log10.logb10_eq] at hv
  exact round_eq_of_tmd64 (by unfold Mathri.TMD.log10B; positivity) (htmd x hx hpos hne) hv

/-- **What the output of the word program needs**, on every finite `x > 0`: `T' = 0` or
`T' ≥ 2^194`. -/
theorem lgAccLin_pre {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    lgT (l64AccKer D (l64AccW x)).1 (l64AccKer D (l64AccW x)).2 = 0 ∨
      2 ^ 194 ≤ lgT (l64AccKer D (l64AccW x)).1 (l64AccKer D (l64AccW x)).2 := by
  have hY0 := logb2_ge64 hx hpos
  have hYb := (abs_logb2_le64 hx hpos).trans (show (1074 : ℝ) ≤ 1075 by norm_num)
  obtain ⟨-, hE⟩ := l64AccKer_err hI hD hx hpos
  obtain ⟨-, hl0⟩ := lg_bounds hYb hY0
  have hT := lgT_err hYb (hY0.imp id (le_trans (by norm_num))) hE
  have hσ : |(if decide ((l64AccKer D (l64AccW x)).1 < (l64AccKer D (l64AccW x)).2) then -1 else 1
      : ℝ)| = 1 := by split_ifs <;> simp
  generalize lgT (l64AccKer D (l64AccW x)).1 (l64AccKer D (l64AccW x)).2 = T' at hT ⊢
  generalize (if decide ((l64AccKer D (l64AccW x)).1 < (l64AccKer D (l64AccW x)).2) then -1 else 1
    : ℝ) = σ at hT hσ
  generalize Real.logb 2 (val x) * Real.logb 10 2 = Y at hT hl0
  have h1 : |σ * (T' : ℝ)| = T' := by rw [abs_mul, hσ, one_mul, Nat.abs_cast]
  rcases hl0 with h0 | hl
  · left
    simp only [h0, abs_zero, zero_mul, zero_div, add_zero, sub_zero, h1] at hT
    exact_mod_cast le_antisymm hT (Nat.cast_nonneg T')
  · right
    have h2 := abs_sub_abs_le_abs_sub (Y * 2 ^ 256) (σ * T')
    rw [abs_sub_comm, h1, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)] at h2
    have h3 : (2 : ℝ) ^ 194 ≤ |Y| * 2 ^ 256 - (|Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180) := by
      have e : |Y| * 2 ^ 256 - (|Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180) =
          |Y| * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) := by ring
      rw [e]
      have : (1 / 2 ^ 55 : ℝ) * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) ≤ |Y| * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) :=
        mul_le_mul_of_nonneg_right hl (by norm_num)
      have h4 : (2 : ℝ) ^ 194 ≤ 1 / 2 ^ 55 * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) := by norm_num
      linarith only [this, h4]
    have h5 := h2.trans hT
    have : (2 : ℝ) ^ 194 ≤ T' := by linarith only [h5, h3]
    exact_mod_cast this

end Mathri.Log10
