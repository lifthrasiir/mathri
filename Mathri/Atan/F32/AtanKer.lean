/-
The binary32 `atan` kernel (`Mathri.Atan.atanKerF`) on the word of `|x|`: within `atB` of
`arctan |x|`.
-/
module

public import Mathri.Atan.F32.Arc
import Mathri.Atan.F32.OutErr

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf word_abs_toNat)

/-! ## The word test -/

set_option maxRecDepth 4000 in
/-- A binary32 with exponent field `0` is below `2^-126` in magnitude. -/
theorem abs_lt_of_exp0 {x : Binary32} (h0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0) :
    |F32.val x| < 2 ^ (-126 : ℤ) := by
  obtain ⟨m, hm⟩ : ∃ m : Model F32.fmt, ExecFloat.Binary.toModel x = m := ⟨_, rfl⟩
  have hb : ExecFloat.Binary.toNatBits x = m.bits.toNat := by rw [← hm]; rfl
  have he0 : m.expField = 0 := (F32.fields_of_word m).2.1.trans (hb ▸ h0)
  have hv : F32.val x = m.toReal := by rw [← hm]; rfl
  rw [hv]; exact F32.model_abs_toReal_lt_of_expField_eq_zero m he0

/-- A finite binary32 with a nonzero exponent field, in magnitude. -/
theorem abs_of_word {x : Binary32} (hx : F32.Fin32 x)
    (h0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0) :
    |F32.val x| = ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) *
      (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
  rw [F32.val_of_word x hx h0, abs_mul, abs_mul]
  have hs : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> simp
  rw [hs, one_mul, Nat.abs_cast, abs_of_pos (by positivity)]

set_option maxRecDepth 4000 in
/-- A word of `|x|` up to that of `1` is at most `1`. -/
private theorem word_le_one {x : Binary32} (hx : F32.Fin32 x)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800001) : |F32.val x| ≤ 1 := by
  by_cases h0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 0
  · exact (abs_lt_of_exp0 h0).le.trans (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
  rw [abs_of_word hx h0]
  by_cases h127 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 127
  · have hF : ExecFloat.Binary.toNatBits x % 2 ^ 23 = 0 := by omega
    rw [h127, hF]; norm_num
  · have hm : ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) ≤ 2 ^ 24 := by
      have : ExecFloat.Binary.toNatBits x % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
      exact_mod_cast (by omega : 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 ≤ 2 ^ 24)
    have hE : (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) ≤ -24 := by omega
    calc ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) *
          2 ^ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150)
        ≤ 2 ^ 24 * 2 ^ (-24 : ℤ) :=
          mul_le_mul hm (zpow_le_zpow_right₀ (by norm_num) hE) (by positivity) (by positivity)
      _ = 1 := by norm_num

/-- A word of `|x|` above that of `1` is at least the next binary32, `1 + 2^-23`. -/
theorem word_gt_one {x : Binary32} (hx : F32.Fin32 x)
    (h : 0x3f800001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    1 + 1 / 2 ^ 23 ≤ |F32.val x| := by
  have h0 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 ≠ 0 := by omega
  rw [abs_of_word hx h0]
  by_cases h127 : ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 = 127
  · have hF : (2 ^ 23 + 1 : ℝ) ≤ ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 23 + 1 ≤ 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23)
    rw [h127, show ((127 : ℕ) : ℤ) - 150 = -23 by norm_num]
    calc (1 : ℝ) + 1 / 2 ^ 23 = (2 ^ 23 + 1) * 2 ^ (-23 : ℤ) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right hF (by positivity)
  · have hm : (2 ^ 23 : ℝ) ≤ ((2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 23 ≤ 2 ^ 23 + ExecFloat.Binary.toNatBits x % 2 ^ 23)
    have hE : (-22 : ℤ) ≤ (((ExecFloat.Binary.toNatBits x / 2 ^ 23 % 256 : ℕ) : ℤ) - 150) := by
      omega
    calc (1 : ℝ) + 1 / 2 ^ 23 ≤ 2 ^ 23 * 2 ^ (-22 : ℤ) := by norm_num
      _ ≤ _ := mul_le_mul hm (zpow_le_zpow_right₀ (by norm_num) hE) (by positivity) (by positivity)

/-- The word test against `1`. -/
theorem word_lt_one_iff {x : Binary32} (hx : F32.Fin32 x) :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat ↔ |F32.val x| ≤ 1 := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rw [word_abs_toNat _ hw, show (0x3f800001#32).toNat = 0x3f800001 from rfl]
  refine ⟨word_le_one hx, fun h => ?_⟩
  by_contra hc
  have := word_gt_one hx (by omega)
  have : (0 : ℝ) < 1 / 2 ^ 23 := by norm_num
  linarith

/-! ## The kernel -/

theorem η_le1070 : η ≤ 1 / 2 ^ 1070 := by
  rw [show (1 : ℝ) / 2 ^ 1070 = 2 ^ (-1070 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- A binary32 is `0` or far above `η`. -/
private theorem f32_η {x : Binary32} (hx : F32.Fin32 x) :
    |F32.val x| = 0 ∨ η ≤ |F32.val x| / 2 ^ 800 := by
  rcases eq_or_ne (F32.val x) 0 with h | h
  · left; rw [h, abs_zero]
  right
  obtain ⟨m, e, hv, -, he⟩ := F32.onGrid_val hx
  have hm : m ≠ 0 := by rintro rfl; rw [Int.cast_zero, zero_mul] at hv; exact h hv
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hm
  have h2 : (2 : ℝ) ^ (-149 : ℤ) ≤ |F32.val x| := by
    rw [hv, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e)]
    calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ e := zpow_le_zpow_right₀ (by norm_num) he
      _ = 1 * 2 ^ e := (one_mul _).symm
      _ ≤ |(m : ℝ)| * 2 ^ e := mul_le_mul_of_nonneg_right hm1 (by positivity)
  have hη : η ≤ (2 : ℝ) ^ (-149 : ℤ) / 2 ^ 800 := by
    refine η_le1070.trans ?_
    rw [show (2 : ℝ) ^ (-149 : ℤ) = 1 / 2 ^ 149 by norm_num]; norm_num
  exact hη.trans (div_le_div_of_nonneg_right h2 (by positivity))

/-- `q = RN(1/A)` for `A > 1` a binary32: in `(0, 1]`, far above `η`, relatively close to
`1/A`. -/
private theorem inv_q_real {A q : ℝ} (hA : 1 + 1 / 2 ^ 23 ≤ A) (hA2 : A ≤ 2 ^ 128)
    (hq : |q - 1 / A| ≤ u * |1 / A| + η) :
    0 ≤ q ∧ q ≤ 1 ∧ η ≤ q / 2 ^ 800 ∧ |q - 1 / A| ≤ (u + 1 / 2 ^ 900) * (1 / A) := by
  have hA0 : 0 < A := by linarith only [hA]
  have hQ0 : 0 < 1 / A := by positivity
  have hQ1 : 1 / A ≤ 1 - 1 / 2 ^ 24 := by
    rw [div_le_iff₀ hA0]; linarith only [hA]
  have hQ2 : 1 / 2 ^ 128 ≤ 1 / A := one_div_le_one_div_of_le hA0 hA2
  have hη := η_le1070
  rw [abs_of_pos hQ0] at hq
  rw [u_eq] at hq ⊢
  generalize 1 / A = Q at *
  generalize η = E at *
  obtain ⟨h1, h2⟩ := abs_le.1 hq
  refine ⟨by linarith only [h1, hQ2, hη], by linarith only [h2, hQ1, hη],
    by linarith only [h1, hQ2, hη], abs_le.2 ⟨by linarith only [h1, hQ2, hη],
      by linarith only [h2, hQ2, hη]⟩⟩

/-- The kernel for `a ≤ 1`. -/
private theorem atanKer_small {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {a : Binary64} (fa : Fin64 a) (h0 : 0 ≤ val a) (h1 : val a ≤ 1)
    (hη : val a = 0 ∨ η ≤ val a / 2 ^ 800) :
    Fin64 (atKF W a) ∧ |val (atKF W a) - Real.arctan (val a)| ≤ atB (Real.arctan (val a)) := by
  obtain ⟨fK, hK⟩ := atK_q hI fa h0 h1 hη
  refine ⟨fK, hK.trans ?_⟩
  unfold atB
  exact mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num) (Real.arctan_nonneg.2 h0)

/-- The kernel for `a > 1`: `π/2 - K(RN(1/a))`. -/
private theorem atanKer_big {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {a : Binary64} (fa : Fin64 a) (hA : 1 + 1 / 2 ^ 23 ≤ val a) (hA2 : val a ≤ 2 ^ 128) :
    Fin64 (f64w wPI2 - atKF W (f64w wOne / a)) ∧
      |val (f64w wPI2 - atKF W (f64w wOne / a)) - Real.arctan (val a)| ≤
        atB (Real.arctan (val a)) := by
  obtain ⟨fOne, vOne⟩ := wOne_spec
  obtain ⟨fC, hC⟩ := wPI2_spec
  have hA0 : 0 < val a := by linarith only [hA]
  have fq : Fin64 (f64w wOne / a) := div_fin fOne fa hA0.ne' (by
    rw [vOne, abs_of_pos (by positivity), big1023]
    calc 1 / val a ≤ 1 := by rw [div_le_one hA0]; linarith only [hA]
      _ ≤ 2 ^ 1023 := by norm_num)
  have eq : |val (f64w wOne / a) - 1 / val a| ≤ u * |1 / val a| + η := by
    rw [div_val fa fq, vOne]; exact roundAt_err _
  obtain ⟨hq0, hq1, hqη, hqε⟩ := inv_q_real hA hA2 eq
  obtain ⟨fK, hK⟩ := atK_q hI fq hq0 hq1 (Or.inr hqη)
  set q := f64w wOne / a with hqdef
  set K := atKF W q with hKdef
  set C := f64w wPI2 with hCdef
  have hpi4 := Real.pi_lt_d2
  have hpi3 := Real.pi_gt_three
  have hT0 : 0 ≤ Real.arctan (val q) := Real.arctan_nonneg.2 hq0
  have hT1 : Real.arctan (val q) ≤ Real.pi / 4 := Mathri.Real.arctan_le_pi_div_four hq1
  have hKa : |val K| ≤ 2 := by
    obtain ⟨k1, k2⟩ := abs_le.1 hK
    rw [u_eq] at k1 k2
    exact abs_le.2 ⟨by linarith only [k1, hT0], by linarith only [k2, hT1, hpi4]⟩
  have hCa : |val C| ≤ 2 := by
    obtain ⟨c1, c2⟩ := abs_le.1 hC
    exact abs_le.2 ⟨by linarith only [c1, hpi3], by linarith only [c2, hpi4]⟩
  have fr : Fin64 (C - K) := sub_fin fC fK (by
    rw [big1023]
    calc |val C - val K| ≤ |val C| + |val K| := abs_sub _ _
      _ ≤ 2 ^ 1023 := by norm_num; linarith only [hKa, hCa])
  have hr : |val (C - K) - (val C + -1 * val K)| ≤ u * |val C + -1 * val K| + η := by
    rw [show val C + -1 * val K = val C - val K by ring, sub_val fr]; exact roundAt_err _
  -- `F = arctan a = π/2 - arctan (1/a)`
  have hF : Real.arctan (val a) = Real.pi / 2 + -1 * Real.arctan (1 / val a) := by
    have := Real.arctan_inv_of_pos hA0
    rw [one_div, this]; ring
  have hQ1 : 1 / val a ≤ 1 := by rw [div_le_one hA0]; linarith only [hA]
  have hQT := Mathri.Real.arctan_le_pi_div_four hQ1
  have hF4 : Real.pi / 4 ≤ Real.arctan (val a) := by rw [hF]; linarith only [hQT]
  have hη : η ≤ Real.arctan (val a) / 2 ^ 800 := by
    refine η_le1070.trans ?_
    rw [le_div_iff₀ (by norm_num)]
    linarith only [hF4, hpi3]
  have hout := at_out_real (σ := -1) (c0 := Real.pi / 2) (le_of_lt (by positivity)) hq0 hqε
    (by positivity) (by rw [u_eq]; norm_num) hK (Or.inr rfl) hC hF
    (by linarith only [hF4, hQT]) (by linarith only [hF4]) hη hr
  refine ⟨fr, hout.trans ?_⟩
  have hF0 : 0 ≤ Real.arctan (val a) := by linarith only [hF4, hpi3]
  have hc : (9 + 1 / 32) * u + (1 + 1 / 2 ^ 20) * (u + 1 / 2 ^ 900) ≤ 12 / 2 ^ 53 := by
    rw [u_eq]; norm_num
  unfold atB
  calc (9 + 1 / 32) * u * Real.arctan (val a) +
        (1 + 1 / 2 ^ 20) * (u + 1 / 2 ^ 900) * Real.arctan (val a)
      = ((9 + 1 / 32) * u + (1 + 1 / 2 ^ 20) * (u + 1 / 2 ^ 900)) * Real.arctan (val a) := by
        ring
    _ ≤ 12 / 2 ^ 53 * Real.arctan (val a) := mul_le_mul_of_nonneg_right hc hF0

set_option maxRecDepth 4000 in
/-- **The `atan` kernel.** -/
theorem atanKer_spec {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d)
    {x : Binary32} (hx : F32.Fin32 x) :
    Fin64 (atanKerF W (wordOf x &&& 0x7fffffff#32)) ∧
      |val (atanKerF W (wordOf x &&& 0x7fffffff#32)) - Real.arctan (|F32.val x|)| ≤
        atB (Real.arctan (|F32.val x|)) := by
  obtain ⟨fa, va⟩ := ofW_spec hx
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  have h1 := word_lt_one_iff hx
  have hb := word_gt_one hx
  have hb2 := F32.abs_val_lt x hx
  have hη := f32_η hx
  rw [← va] at h1 hb hb2 hη
  simp only [atanKerF]
  rw [← va]
  split_ifs with hc
  · exact atanKer_small hI fa (by rw [va]; exact abs_nonneg _) (h1.1 hc) hη
  · rw [word_abs_toNat _ hw, show (0x3f800001#32).toNat = 0x3f800001 from rfl] at hc
    exact atanKer_big hI fa (hb (by omega)) (hb2.le.trans_eq (by norm_num))

end Mathri.Atan
