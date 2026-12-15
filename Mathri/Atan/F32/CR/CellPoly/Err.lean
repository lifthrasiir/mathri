/-
The kernel of `mathri_atanf_cr` in any rounding mode against its exact rational value
`Qx = T[i] + hx·(1 + P(hx))` (`acpKer_spec`): finite and within

    (1 + 2^-8)·2^-52·|Qx| + K·|hx|,     K = 0 for a < 2^-6, else 3.1·2^-52,

from the reduction (`acpRed_spec`), the evaluation (`acpEval_spec`) and the Lipschitz bound of
`h ↦ h·(1 + P(h))` (`acp_lip`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.RedSpec
public import Mathri.Atan.F32.CR.CellPoly.Tab
public import Mathri.Atan.F32.CR.CellPoly.Eval

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The checks of the words of an instance, beside the polynomial's accuracy. -/
structure ACPInst (W : ACPWords) (c2 c4 c6 : ℚ) (d : ℕ) : Prop where
  dec : (decodes W.wC2 c2 && decodes W.wC4 c4 && decodes W.wC6 c6) = true
  bnd : |c2| ≤ 3 / 8 ∧ |c4| ≤ 1 / 4 ∧ |c6| ≤ 1 / 4
  C : acpCOK W.C = true
  T : acpTOK d W.T = true

/-- The exact value of the kernel on the word `w`: `T[i] + hx·(1 + P(hx))`. -/
noncomputable def acpQX (W : ACPWords) (c2 c4 c6 : ℚ) (w : ℕ) : ℝ :=
  val (ExecFloat.Binary.ofNatBits (W.T.getD (acpIx w) 0).toNat : Binary64) +
    (acpHQ w : ℝ) * (1 + acpPolyR c2 c4 c6 (acpHQ w))

/-- The absolute part of the kernel's error bound, per `|hx|`. -/
noncomputable def acpK (w : ℕ) : ℝ := if w < 0x3c800000 then 0 else 31 / 10 / 2 ^ 52

/-- **Lipschitz**: `|g(h) - g(x)| ≤ 1.001·|h - x|` for `g(t) = t·(1 + P(t))`, `|h|, |x| ≤ 1/63`. -/
theorem acp_lip {c2 c4 c6 h x : ℝ} (hc2 : |c2| ≤ 3 / 8) (hc4 : |c4| ≤ 1 / 4) (hc6 : |c6| ≤ 1 / 4)
    (hh : |h| ≤ 1 / 63) (hx : |x| ≤ 1 / 63) :
    |h * (1 + acpPolyR c2 c4 c6 h) - x * (1 + acpPolyR c2 c4 c6 x)| ≤ 1001 / 1000 * |h - x| := by
  set H := h * h with hH
  set X := x * x with hX
  have hH0 : 0 ≤ H := mul_self_nonneg h
  have hX0 : 0 ≤ X := mul_self_nonneg x
  have hH1 : H ≤ 1 / 3969 := by
    rw [hH, ← abs_mul_abs_self]; nlinarith only [hh, abs_nonneg h]
  have hX1 : X ≤ 1 / 3969 := by
    rw [hX, ← abs_mul_abs_self]; nlinarith only [hx, abs_nonneg x]
  set R := c2 + c4 * (H + X) + c6 * (H * H + H * X + X * X) with hR
  have e : h * (1 + acpPolyR c2 c4 c6 h) - x * (1 + acpPolyR c2 c4 c6 x) =
      (h - x) * (1 + acpPolyR c2 c4 c6 h + x * (h + x) * R) := by
    rw [hR, hH, hX]; unfold acpPolyR; ring
  rw [e, abs_mul, mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  -- the bounds of the factor
  have hHH : H * H ≤ 1 / 3969 * (1 / 3969) := mul_le_mul hH1 hH1 hH0 (by norm_num)
  have hHX : H * X ≤ 1 / 3969 * (1 / 3969) := mul_le_mul hH1 hX1 hX0 (by norm_num)
  have hXX : X * X ≤ 1 / 3969 * (1 / 3969) := mul_le_mul hX1 hX1 hX0 (by norm_num)
  have hR1 : |R| ≤ 38 / 100 := by
    rw [hR]
    have a1 : |c4 * (H + X)| ≤ 1 / 4 * (2 / 3969) := by
      have h0 : 0 ≤ H + X := by linarith only [hH0, hX0]
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul hc4 (by linarith only [hH1, hX1]) h0 (by norm_num)
    have a2 : |c6 * (H * H + H * X + X * X)| ≤ 1 / 4 * (3 / 3969 ^ 2) := by
      have h0 : 0 ≤ H * H + H * X + X * X :=
        add_nonneg (add_nonneg (mul_nonneg hH0 hH0) (mul_nonneg hH0 hX0)) (mul_nonneg hX0 hX0)
      rw [abs_mul, abs_of_nonneg h0]
      exact mul_le_mul hc6 (by linarith only [hHH, hHX, hXX]) h0 (by norm_num)
    have := abs_add_le (c2 + c4 * (H + X)) (c6 * (H * H + H * X + X * X))
    have := abs_add_le c2 (c4 * (H + X))
    linarith only [hc2, a1, a2, ‹|c2 + c4 * (H + X)| ≤ _›,
      ‹|c2 + c4 * (H + X) + c6 * (H * H + H * X + X * X)| ≤ _›]
  have hP1 : |acpPolyR c2 c4 c6 h| ≤ 1 / 10000 := by
    have e2 : acpPolyR c2 c4 c6 h = H * (c2 + H * (c4 + H * c6)) := by rw [hH]; rfl
    rw [e2, abs_mul, abs_of_nonneg hH0]
    have b1 : |H * c6| ≤ 1 / 3969 * (1 / 4) := by
      rw [abs_mul, abs_of_nonneg hH0]; exact mul_le_mul hH1 hc6 (abs_nonneg _) (by norm_num)
    have b2 : |H * (c4 + H * c6)| ≤ 1 / 3969 * (1 / 4 + 1 / 3969 * (1 / 4)) := by
      rw [abs_mul, abs_of_nonneg hH0]
      exact mul_le_mul hH1 ((abs_add_le _ _).trans (by linarith only [hc4, b1])) (abs_nonneg _)
        (by norm_num)
    have b3 : |c2 + H * (c4 + H * c6)| ≤ 3 / 8 + 1 / 3969 * (1 / 4 + 1 / 3969 * (1 / 4)) :=
      (abs_add_le _ _).trans (by linarith only [hc2, b2])
    have := mul_le_mul hH1 b3 (abs_nonneg _) (by norm_num)
    linarith only [this]
  have hxhx : |x * (h + x)| ≤ 1 / 63 * (2 / 63) := by
    rw [abs_mul]
    exact mul_le_mul hx ((abs_add_le _ _).trans (by linarith only [hh, hx])) (abs_nonneg _)
      (by norm_num)
  have hxR : |x * (h + x) * R| ≤ 1 / 63 * (2 / 63) * (38 / 100) := by
    rw [abs_mul]; exact mul_le_mul hxhx hR1 (abs_nonneg _) (by norm_num)
  have := abs_add_le (1 + acpPolyR c2 c4 c6 h) (x * (h + x) * R)
  have := abs_add_le (1 : ℝ) (acpPolyR c2 c4 c6 h)
  linarith only [hP1, hxR, ‹|1 + acpPolyR c2 c4 c6 h| ≤ _›,
    ‹|1 + acpPolyR c2 c4 c6 h + x * (h + x) * R| ≤ _›, abs_one (α := ℝ)]

/-- The table entry of the word `w` and its angle. -/
theorem acpT_word {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d) {w : ℕ}
    (hw1 : w < 0x7f800000) :
    acpTab W.T (acpIdx (BitVec.ofNat 32 w)) =
        ExecFloat.Binary.ofNatBits (W.T.getD (acpIx w) 0).toNat ∧
      Fin64 (ExecFloat.Binary.ofNatBits (W.T.getD (acpIx w) 0).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (W.T.getD (acpIx w) 0).toNat : Binary64) - acpBase w| ≤
        65 / 64 / 2 ^ 53 * acpBase w ∧ 0 ≤ acpBase w ∧ (w < 0x3c800000 ↔ acpBase w = 0) := by
  have hT := hI.T
  have hlen : W.T.length = 256 := by
    simp only [acpTOK, Bool.and_eq_true, beq_iff_eq] at hT; exact hT.1
  have hix : acpIx w ≤ 193 := by unfold acpIx; split_ifs <;> omega
  have hB : acpBase w = acpTarget (acpIx w) := by
    by_cases h1 : w < 0x3c800000
    · have hi : acpIx w = 0 := by unfold acpIx; rw [ite_eq_left h1]
      rw [acpBase, ite_eq_left h1, hi, acpTarget, ite_eq_right (by norm_num)]
      simp [acpCQ]
    · by_cases h2 : w < 0x42800000
      · have hi : acpIx w ≠ 193 := by unfold acpIx; rw [ite_eq_right h1, ite_eq_left h2]; omega
        rw [acpBase, ite_eq_right h1, ite_eq_left h2, acpTarget, ite_eq_right hi]
      · have hi : acpIx w = 193 := by unfold acpIx; rw [ite_eq_right h1, ite_eq_right h2]
        rw [acpBase, ite_eq_right h1, ite_eq_right h2, hi, acpTarget, ite_eq_left rfl]
  obtain ⟨f, e⟩ := acpT_spec hT hix
  refine ⟨?_, f, hB ▸ e, hB ▸ acpTarget_nonneg _, ?_⟩
  · rw [acpIdx_eq hw1, acpTab, hlen, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : acpIx w < 2 ^ 32), Nat.mod_eq_of_lt (by omega : acpIx w < 256)]
  · constructor
    · intro h; rw [acpBase, ite_eq_left h]
    · intro h0
      by_contra hs
      rw [acpBase, ite_eq_right hs] at h0
      split_ifs at h0 with hb
      · -- `C[i] > 0`
        have hi0 : acpIx w ≠ 0 := by unfold acpIx; rw [ite_eq_right hs, ite_eq_left hb]; omega
        have hc : (0 : ℝ) < acpCQ (acpIx w) := by
          unfold acpCQ; rw [ite_eq_right hi0]; push_cast; positivity
        have := arctan_pos.2 hc
        linarith only [this, h0]
      · have := pi_pos; linarith only [this, h0]

/-- **The kernel against its exact value.** -/
theorem acpKer_spec (m : Mode) {W : ACPWords} {c2 c4 c6 : ℚ} {d : ℕ} (hI : ACPInst W c2 c4 c6 d)
    {w : ℕ} (hw0 : 0x39800000 ≤ w) (hw1 : w < 0x7f800000) :
    Fin64 (acpKerM m W (BitVec.ofNat 32 w)) ∧
      |val (acpKerM m W (BitVec.ofNat 32 w)) - acpQX W c2 c4 c6 w| ≤
        (1 + 1 / 256) / 2 ^ 52 * |acpQX W c2 c4 c6 w| + acpK w * |(acpHQ w : ℝ)| := by
  obtain ⟨fh, eh, hlo, hhi, -, -⟩ := acpRed_spec m W hI.C hw0 hw1
  obtain ⟨htab, fT, eT, hB0, hBz⟩ := acpT_word hI hw1
  set h := acpRedM m W (BitVec.ofNat 32 w) with hdef
  set x : ℝ := (acpHQ w : ℝ) with hxdef
  set T := (ExecFloat.Binary.ofNatBits (W.T.getD (acpIx w) 0).toNat : Binary64) with hTdef
  have hδ : (if w < 0x3c800000 then 0 else acpδ) ≤ acpδ := by split_ifs <;> norm_num [acpδ]
  have hδ0 : (0 : ℝ) ≤ (if w < 0x3c800000 then 0 else acpδ) := by split_ifs <;> norm_num [acpδ]
  have eh' : |val h - x| ≤ (1 / 2 ^ 51 + 1 / 2 ^ 100) * |x| :=
    eh.trans (mul_le_mul_of_nonneg_right hδ (abs_nonneg _))
  -- `|h|`
  have hh1 : |val h| ≤ 1 / 63 := by
    have := abs_sub_abs_le_abs_sub (val h) x
    have h2 : (1 / 2 ^ 51 + 1 / 2 ^ 100) * |x| ≤ (1 / 2 ^ 51 + 1 / 2 ^ 100) * (1 / 64 + 1 / 2 ^ 29) :=
      mul_le_mul_of_nonneg_left hhi (by norm_num)
    have h3 : (1 / 64 + 1 / 2 ^ 29) + (1 / 2 ^ 51 + 1 / 2 ^ 100) * (1 / 64 + 1 / 2 ^ 29) ≤
        (1 / 63 : ℝ) := by norm_num
    linarith only [this, eh', h2, hhi, h3]
  have hh0 : 1 / 2 ^ 200 ≤ |val h| := by
    have := abs_sub_abs_le_abs_sub x (val h)
    rw [abs_sub_comm] at this
    have h2 : (1 / 2 ^ 51 + 1 / 2 ^ 100) * |x| ≤ 1 / 2 * |x| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [this, eh', h2, hlo]
  -- `|T| ≤ 2`
  have hT2 : |val T| ≤ 2 := by
    have hB : acpBase w ≤ π / 2 := by
      unfold acpBase; split_ifs
      · linarith only [pi_pos]
      · exact (arctan_lt_pi_div_two _).le
      · exact le_rfl
    have := abs_sub_abs_le_abs_sub (val T) (acpBase w)
    have h2 := pi_lt_four
    rw [abs_of_nonneg hB0] at this
    have h3 : 65 / 64 / 2 ^ 53 * acpBase w ≤ 65 / 64 / 2 ^ 53 * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [hB, h2]) (by norm_num)
    have h5 := pi_lt_d2
    linarith only [this, eT, h3, hB, h5]
  -- the evaluation
  have hk : acpKerM m W (BitVec.ofNat 32 w) =
      add64M m T (add64M m h (mul64M m h (acpPolyM m W h))) := by
    rw [← htab]; rfl
  rw [hk]
  obtain ⟨hc2, hc4, hc6⟩ := hI.bnd
  have rc2 : |(c2 : ℝ)| ≤ 3 / 8 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have rc4 : |(c4 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have rc6 : |(c6 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc6; push_cast at this; exact this
  obtain ⟨fy, ey⟩ := acpEval_spec m hI.dec ⟨hc2, hc4, hc6⟩ fh hh1 hh0 fT hT2
  refine ⟨fy, ?_⟩
  have hQX : acpQX W c2 c4 c6 w = val T + x * (1 + acpPolyR c2 c4 c6 x) := rfl
  rw [hQX]
  by_cases hs : w < 0x3c800000
  · -- `T = 0`, `h = x`
    have hB := hBz.1 hs
    rw [hB, mul_zero, abs_sub_comm, abs_le] at eT
    have hT0 : val T = 0 := by linarith only [eT.1, eT.2]
    rw [ite_eq_left hs, zero_mul] at eh
    have hhx : val h = x := by
      have := abs_nonneg (val h - x)
      have : |val h - x| = 0 := le_antisymm eh this
      exact sub_eq_zero.1 (abs_eq_zero.1 this)
    rw [hhx, hT0, ite_eq_left rfl, add_zero] at ey
    rw [hT0, acpK, ite_eq_left hs, zero_mul, add_zero]
    exact ey
  · rw [acpK, ite_eq_right hs]
    have hlip := acp_lip rc2 rc4 rc6 hh1 (le_trans hhi (by norm_num))
    have hd := eh'
    have hA : |val h| ≤ (1 + (1 / 2 ^ 51 + 1 / 2 ^ 100)) * |x| := by
      have := abs_sub_abs_le_abs_sub (val h) x
      linarith only [this, hd]
    have hite : (if val T = 0 then (0 : ℝ) else 101 / 100 / 2 ^ 52 * |val h|) ≤
        101 / 100 / 2 ^ 52 * |val h| := by
      split_ifs
      · positivity
      · exact le_rfl
    set Qh := val T + val h * (1 + acpPolyR c2 c4 c6 (val h)) with hQh
    set Qx := val T + x * (1 + acpPolyR c2 c4 c6 x) with hQx
    have hdiff : Qh - Qx = val h * (1 + acpPolyR c2 c4 c6 (val h)) -
        x * (1 + acpPolyR c2 c4 c6 x) := by rw [hQh, hQx]; ring
    have hL : |Qh - Qx| ≤ 1001 / 1000 * ((1 / 2 ^ 51 + 1 / 2 ^ 100) * |x|) := by
      rw [hdiff]
      exact hlip.trans (mul_le_mul_of_nonneg_left hd (by norm_num))
    have hQh1 : |Qh| ≤ |Qx| + |Qh - Qx| := by
      have := abs_sub_abs_le_abs_sub Qh Qx; linarith only [this]
    have h1 : (1 + 1 / 256) / 2 ^ 52 * |Qh| ≤ (1 + 1 / 256) / 2 ^ 52 * (|Qx| + |Qh - Qx|) :=
      mul_le_mul_of_nonneg_left hQh1 (by norm_num)
    have h2 : 101 / 100 / 2 ^ 52 * |val h| ≤
        101 / 100 / 2 ^ 52 * ((1 + (1 / 2 ^ 51 + 1 / 2 ^ 100)) * |x|) :=
      mul_le_mul_of_nonneg_left hA (by norm_num)
    have h3 := abs_sub_le (val (add64M m T (add64M m h (mul64M m h (acpPolyM m W h))))) Qh Qx
    have hx0 := abs_nonneg x
    linarith only [h3, ey, hite, h1, h2, hL, hx0]


end Mathri.Atan
