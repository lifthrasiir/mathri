/-
The reduction of the CellPoly kernel of `sinhf`, `coshf` and `tanhf` against the exact one: for
`z = s·a` (`s = 2` for tanh, else `1`), `k` and the exact `w = z/log 2 - k/64`,

    e^z = 2^(k/64)·2^w,   0 ≤ w ≤ 1/64 + 2^-21,   |r - w| ≤ 2^-52·w + 2^-70,

and `r ≥ 2^-12` when `k = 0` (`hcpRed_real`). `IH + IL` is within `2^-80` of `1/log 2`.
-/
module

public import Mathri.Sinh.F32.CR.CellPoly.Red
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The factor of `z = s·|x|`: 2 for tanh, else 1. -/
def hcpS : HKind → ℝ
  | .tanh => 2
  | _ => 1

/-- `IH` and `IL` of sinh and cosh. -/
def hcpIH0 : ℚ := 387270501 / 2 ^ 28
def hcpIL0 : ℚ := 6123725912795264 / 2 ^ 83

theorem hcpIHq_eq (kind : HKind) : ((hcpIHq kind : ℚ) : ℝ) = hcpS kind * (hcpIH0 : ℝ) := by
  cases kind <;> · unfold hcpIHq hcpIHe hcpS hcpIH0; push_cast; norm_num

theorem hcpILq_eq (kind : HKind) : ((hcpILq kind : ℚ) : ℝ) = hcpS kind * (hcpIL0 : ℝ) := by
  cases kind <;> · unfold hcpILq hcpS hcpIL0; push_cast; norm_num

theorem hcpS_mem (kind : HKind) : 1 ≤ hcpS kind ∧ hcpS kind ≤ 2 := by
  cases kind <;> · unfold hcpS; norm_num

/-- `IH + IL` against `1/log 2`. -/
theorem hcp_const :
    |1 / Real.log 2 - ((hcpIH0 : ℝ) + hcpIL0)| ≤ 1 / 2 ^ 80 ∧ (hcpIH0 : ℝ) ≤ 1 / Real.log 2 ∧
      1 / Real.log 2 - hcpIH0 ≤ 1 / 2 ^ 30 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlo : (0 : ℝ) < (Mathri.Real.ln2Lo : ℝ) := by unfold Mathri.Real.ln2Lo; norm_num
  set L := Real.log 2
  have key : ∀ X : ℝ, 0 < X → (X * (Mathri.Real.ln2Lo : ℝ) ≥ 1 → 1 / L ≤ X) ∧
      (X * (Mathri.Real.ln2Hi : ℝ) ≤ 1 → X ≤ 1 / L) := by
    intro X hX
    constructor
    · intro h; rw [div_le_iff₀ hL0]; nlinarith only [h, h1, hX]
    · intro h; rw [le_div_iff₀ hL0]; nlinarith only [h, h2, hX]
  have a1 := (key ((hcpIH0 : ℝ) + hcpIL0 + 1 / 2 ^ 80) (by unfold hcpIH0 hcpIL0; norm_num)).1
    (by unfold hcpIH0 hcpIL0 Mathri.Real.ln2Lo; norm_num)
  have a2 := (key ((hcpIH0 : ℝ) + hcpIL0 - 1 / 2 ^ 80) (by unfold hcpIH0 hcpIL0; norm_num)).2
    (by unfold hcpIH0 hcpIL0 Mathri.Real.ln2Hi; norm_num)
  have a3 := (key ((hcpIH0 : ℝ)) (by unfold hcpIH0; norm_num)).2
    (by unfold hcpIH0 Mathri.Real.ln2Hi; norm_num)
  have a4 := (key ((hcpIH0 : ℝ) + 1 / 2 ^ 30) (by unfold hcpIH0; norm_num)).1
    (by unfold hcpIH0 Mathri.Real.ln2Lo; norm_num)
  refine ⟨?_, a3, by linarith only [a4]⟩
  rw [abs_le]; constructor <;> linarith only [a1, a2]

/-- **The reduction against the exact one.** -/
theorem hcpRed_real (m : Mode) (kind : HKind) {a : Binary32} (ha : F32.Fin32 a)
    (h0 : 1 / 2 ^ 12 ≤ F32.val a) (h1 : F32.val a * ((hcpIHq kind : ℚ) : ℝ) < 130) :
    ∃ K : ℕ, K < 8320 ∧ (hcpRedM m kind (extM m a)).1 = BitVec.ofNat 64 K ∧
      Fin64 (hcpRedM m kind (extM m a)).2 ∧
      0 ≤ hcpS kind * F32.val a / Real.log 2 - K / 64 ∧
      hcpS kind * F32.val a / Real.log 2 - K / 64 ≤ 1 / 64 + 1 / 2 ^ 21 ∧
      |val (hcpRedM m kind (extM m a)).2 - (hcpS kind * F32.val a / Real.log 2 - K / 64)| ≤
        1 / 2 ^ 52 * (hcpS kind * F32.val a / Real.log 2 - K / 64) + 1 / 2 ^ 70 ∧
      1 / 2 ^ 44 ≤ val (hcpRedM m kind (extM m a)).2 ∧
      val (hcpRedM m kind (extM m a)).2 ≤ 1 / 64 + 1 / 2 ^ 21 ∧
      (K = 0 → 1 / 2 ^ 12 ≤ val (hcpRedM m kind (extM m a)).2) := by
  obtain ⟨K, hK, hk, hK1, hK2, hrf, hrerr, -, -⟩ := hcpRedM_spec m kind ha h0 h1
  refine ⟨K, hK, hk, hrf, ?_⟩
  obtain ⟨hc1, hc2, hc3⟩ := hcp_const
  obtain ⟨hs1, hs2⟩ := hcpS_mem kind
  rw [hcpIHq_eq] at hK1 hK2 h1 hrerr
  rw [hcpILq_eq] at hrerr
  set A := F32.val a
  set s := hcpS kind
  set L := Real.log 2
  set IH := (hcpIH0 : ℝ)
  set IL := (hcpIL0 : ℝ)
  set r := val (hcpRedM m kind (extM m a)).2
  have hIH : IH = 387270501 / 2 ^ 28 := by simp only [IH, hcpIH0]; push_cast; ring
  have hIL : IL = 6123725912795264 / 2 ^ 83 := by simp only [IL, hcpIL0]; push_cast; ring
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) h0
  have hsA : s * A ≤ 91 := by
    have : A * (s * IH) < 130 := h1
    rw [hIH] at this; nlinarith only [this, hs1, hA0]
  have hsA0 : 0 < s * A := by nlinarith only [hs1, hA0]
  -- `w = T - K/64 + s·A·(1/L - IH)` and `w' = T - K/64 + s·A·IL`
  set T := A * (s * IH)
  set w := s * A / L - K / 64
  have hw : w = T - K / 64 + s * A * (1 / L - IH) := by
    simp only [w, T]; ring
  set w' := T - K / 64 + A * (s * IL)
  have hd : |w - w'| ≤ 1 / 2 ^ 72 := by
    have e : w - w' = s * A * (1 / L - (IH + IL)) := by rw [hw]; simp only [w']; ring
    rw [e, abs_mul, abs_of_pos hsA0]
    calc s * A * |1 / L - (IH + IL)| ≤ 91 * (1 / 2 ^ 80) :=
          mul_le_mul hsA hc1 (abs_nonneg _) (by norm_num)
      _ ≤ 1 / 2 ^ 72 := by norm_num
  have hT0 : 0 ≤ T - K / 64 := by linarith only [hK1]
  have hT1 : T - K / 64 < 1 / 64 := by linarith only [hK2]
  have hg0 : 0 ≤ 1 / L - IH := by linarith only [hc2]
  have hg1 : s * A * (1 / L - IH) ≤ 1 / 2 ^ 23 := by
    calc s * A * (1 / L - IH) ≤ 91 * (1 / 2 ^ 30) := mul_le_mul hsA hc3 hg0 (by norm_num)
      _ ≤ 1 / 2 ^ 23 := by norm_num
  have hw0 : 0 ≤ w := by rw [hw]; have := mul_nonneg hsA0.le hg0; linarith only [hT0, this]
  have hw1 : w ≤ 1 / 64 + 1 / 2 ^ 21 := by rw [hw]; linarith only [hT1, hg1]
  have hAIL : A * (s * IL) ≤ 1 / 2 ^ 23 := by
    have : A * (s * IL) = s * A * IL := by ring
    rw [this, hIL]; nlinarith only [hsA, hsA0]
  have hAIL0 : 1 / 2 ^ 43 ≤ A * (s * IL) := by
    have : A * (s * IL) = s * A * IL := by ring
    rw [this, hIL]; nlinarith only [hs1, h0]
  have hw'0 : 0 ≤ w' := by simp only [w']; linarith only [hT0, hAIL0]
  refine ⟨hw0, hw1, ?_, ?_, ?_, ?_⟩
  · have h2 : |r - w| ≤ |r - w'| + |w - w'| := by
      have := abs_sub_le r w' w; rw [abs_sub_comm w' w] at this; exact this
    have h3 : 1 / 2 ^ 52 * w' ≤ 1 / 2 ^ 52 * w + 1 / 2 ^ 52 * (1 / 2 ^ 72) := by
      have := (abs_le.1 hd).1
      have : w' ≤ w + 1 / 2 ^ 72 := by linarith only [this]
      linarith only [this]
    linarith only [h2, hrerr, hd, h3]
  · have := (abs_le.1 hrerr).1
    have h4 : 1 / 2 ^ 52 * w' ≤ 1 / 2 ^ 52 * (1 / 64 + 1 / 2 ^ 23) := by
      have : w' ≤ 1 / 64 + 1 / 2 ^ 23 := by simp only [w']; linarith only [hT1, hAIL]
      exact mul_le_mul_of_nonneg_left this (by norm_num)
    simp only [w'] at this h4 ⊢
    linarith only [this, hAIL0, hT0, h4]
  · have := (abs_le.1 hrerr).2
    have h4 : 1 / 2 ^ 52 * w' ≤ 1 / 2 ^ 52 * (1 / 64 + 1 / 2 ^ 23) := by
      have : w' ≤ 1 / 64 + 1 / 2 ^ 23 := by simp only [w']; linarith only [hT1, hAIL]
      exact mul_le_mul_of_nonneg_left this (by norm_num)
    simp only [w'] at this h4 ⊢
    linarith only [this, hT1, hAIL, h4]
  · intro hK0
    have := (abs_le.1 hrerr).1
    have hT : 1 / 2 ^ 12 * 1 ≤ T := by
      simp only [T]
      have : 1 ≤ s * IH := by rw [hIH]; nlinarith only [hs1]
      nlinarith only [this, h0]
    have h4 : 1 / 2 ^ 52 * w' ≤ 1 / 2 ^ 52 * (1 / 64 + 1 / 2 ^ 23) := by
      have : w' ≤ 1 / 64 + 1 / 2 ^ 23 := by simp only [w']; linarith only [hT1, hAIL]
      exact mul_le_mul_of_nonneg_left this (by norm_num)
    simp only [w', hK0] at this h4
    push_cast at this h4
    linarith only [this, hT, hAIL0, h4]

/-- `e^z = 2^(k/64)·2^w` with `w = z/log 2 - k/64`. -/
theorem hcp_exp_split (z : ℝ) (K : ℕ) :
    Real.exp z = (2 : ℝ) ^ (K / 64) * 2 ^ ((((K % 64 : ℕ) : ℝ)) / 64) *
      2 ^ (z / Real.log 2 - K / 64) := by
  have hL0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK : (K : ℝ) = 64 * ((K / 64 : ℕ) : ℝ) + ((K % 64 : ℕ) : ℝ) := by
    have := Nat.div_add_mod K 64; exact_mod_cast this.symm
  rw [← Real.rpow_natCast 2 (K / 64), ← Mathri.Real.two_rpow_add, ← Mathri.Real.two_rpow_add,
    Mathri.Real.two_rpow_eq]
  congr 1
  rw [hK]
  field_simp
  ring

end Mathri.Sinh
