/-
The core of the correctly rounded binary32 `sin` in a rounding mode `m` (`crCoreM`): as `crCore`,
with the kernel `crKFM m` and a reduced argument within `2u·|T| + δ`, the kernel is within
`(2u + 4G)·|sin x| + 4(π/128)δ + 2^-189` of `sin x`.
-/
module

public import Mathri.Sin.F32.AnyMode.Kernel
import Mathri.Sin.F32.CR.Poly

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The core in the mode `m`: reduction, table and kernel. -/
private theorem crCoreM (m : Mode) {P : CRTab} (hok : P.ok = true)
    (hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
      Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ))
    {D0 D1 S0 S1 : Binary64} (hD0 : Fin64 D0) (hD1 : Fin64 D1) (hS0 : Fin64 S0) (hS1 : Fin64 S1)
    (hd0 : |val D0| ≤ 1 / 2048) (hd1 : |val D1| ≤ 1 / 2 ^ 25) (hs0 : |val S0| ≤ 1 / 8192)
    (hs1 : |val S1| ≤ 1 / 2 ^ 28)
    (hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * val D0 + (Real.pi / 128) ^ 2 / 2) +
        S ^ 2 * (P.c0 * val D1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
          1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2))
    (hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * val S0 + (Real.pi / 128) ^ 2 / 6) +
        S ^ 2 * (P.s0 * val S1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
          1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6))
    {x : ℝ} {K : ℤ} {sn cs t : Binary64}
    (hsn : Fin64 sn ∧ val sn = ((P.snQ.getD (K % 256).toNat 0 : ℚ) : ℝ))
    (hcs : Fin64 cs ∧ val cs = ((P.csQ.getD (K % 256).toNat 0 : ℚ) : ℝ))
    (ht : Fin64 t) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 40)
    (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ 2 * u * |x * (128 / Real.pi) - K| + δ) :
    Fin64 (crKFM m D0 D1 S0 S1 sn cs t) ∧
      |val (crKFM m D0 D1 S0 S1 sn cs t) - Real.sin x| ≤
        (2 * u + 4 * P.G) * |Real.sin x| + 4 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 := by
  obtain ⟨hc0, hs0', hεt, hεc, hεs, hG, hKb1, hsn1, hcs1⟩ := crTab_scalars hok
  set i := (K % 256).toNat with hi
  have hi256 : i < 256 := by
    have := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    have := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    omega
  obtain ⟨hS, hC, hrel⟩ := crTab_spec hok hencl hi256
  set T := x * (128 / Real.pi) - K with hTdef
  set k := Real.pi / 128 with hk
  set a := (i : ℝ) * Real.pi / 128 with ha
  have hk0 : 0 < k := by positivity
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have hu : u = 1 / 9007199254740992 := u_eq
  -- casts of the table scalars
  have hc0R : (0 : ℝ) < P.c0 := by exact_mod_cast hc0
  have hs0R : (0 : ℝ) < P.s0 := by exact_mod_cast hs0'
  have hεtR : (0 : ℝ) ≤ P.εt := by exact_mod_cast hεt
  have hεcR : (0 : ℝ) ≤ P.εc := by exact_mod_cast hεc
  have hεsR : (0 : ℝ) ≤ P.εs := by exact_mod_cast hεs
  have hKa : ((P.Ka : ℚ) : ℝ) = crKa P.c0 P.εt P.εc := by
    unfold CRTab.Ka crKa; push_cast; rw [crUQ_eq]
  have hKb : ((P.Kb : ℚ) : ℝ) = crKb P.s0 P.εt P.εs := by
    unfold CRTab.Kb crKb; push_cast; rw [crUQ_eq]
  have hKc : ((P.Kc : ℚ) : ℝ) = u * (crKb P.s0 P.εt P.εs + 2) := by
    unfold CRTab.Kc; push_cast; rw [crUQ_eq, ← hKb]
  have hKb1R : crKb P.s0 P.εt P.εs ≤ 1 := by rw [← hKb]; exact_mod_cast hKb1
  have hKb0 : 0 ≤ crKb P.s0 P.εt P.εs := by unfold crKb; positivity
  have hKbV0 : 0 ≤ crKbV (2 * u) P.s0 P.εt P.εs := by unfold crKbV; positivity
  have hKbV1 : crKbV (2 * u) P.s0 P.εt P.εs ≤ 2 := by
    have : 2 * crKb P.s0 P.εt P.εs - crKbV (2 * u) P.s0 P.εt P.εs =
      P.εt * (1 + P.εs) + P.εs := by unfold crKb crKbV; ring
    have : 0 ≤ (P.εt : ℝ) * (1 + P.εs) + P.εs := by positivity
    linarith
  have hKa0 : 0 ≤ crKa P.c0 P.εt P.εc := by unfold crKa; positivity
  -- the reduced argument
  have htb : |val t| ≤ 1 / 2 + 1 / 2 ^ 19 := by
    have := abs_le_of_sub htT
    have : 2 * u * |T| ≤ 2 * u * (1 / 2 + 1 / 2 ^ 20) := mul_le_mul_of_nonneg_left hT (by positivity)
    have hu' : 2 * u * (1 / 2 + 1 / 2 ^ 20) ≤ 1 / 2 ^ 40 := by rw [hu]; norm_num
    calc |val t| ≤ |T| + (2 * u * |T| + δ) := ‹_›
      _ ≤ (1 / 2 + 1 / 2 ^ 20) + (1 / 2 ^ 40 + 1 / 2 ^ 40) :=
          add_le_add hT (add_le_add (this.trans hu') hδ)
      _ ≤ 1 / 2 + 1 / 2 ^ 19 := by norm_num
  have ht51 : |val t| ≤ 51 / 100 := htb.trans (by norm_num)
  -- the entries
  have hkhi := le_kHi
  have hSN : |val sn| ≤ 1 := by
    rw [hsn.2]
    have := abs_le_of_sub hS
    have h1 : |(P.c0 : ℝ) * Real.sin (i * Real.pi / 128)| ≤ P.c0 := by
      rw [abs_mul, abs_of_pos hc0R]
      exact mul_le_of_le_one_right hc0R.le (Real.abs_sin_le_one _)
    have h2 : (P.εt : ℝ) * P.c0 * |Real.sin (i * Real.pi / 128)| ≤ P.εt * P.c0 :=
      mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have h3 : ((P.c0 * (1 + P.εt) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hsn1
    push_cast at h3
    linarith
  have hCS : |val cs| ≤ 1 / 32 := by
    rw [hcs.2]
    have := abs_le_of_sub hC
    have hc1 := Real.abs_cos_le_one (i * Real.pi / 128)
    have h1 : |(P.s0 : ℝ) * k * Real.cos (i * Real.pi / 128)| ≤ P.s0 * kHi := by
      rw [abs_mul, abs_mul, abs_of_pos hs0R, abs_of_pos hk0]
      calc (P.s0 : ℝ) * k * |Real.cos (i * Real.pi / 128)| ≤ P.s0 * k * 1 :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ ≤ P.s0 * kHi := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hkhi hs0R.le
    have h2 : (P.εt : ℝ) * P.s0 * k * |Real.cos (i * Real.pi / 128)| ≤ P.εt * P.s0 * kHi := by
      calc (P.εt : ℝ) * P.s0 * k * |Real.cos (i * Real.pi / 128)| ≤ P.εt * P.s0 * k * 1 :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ ≤ P.εt * P.s0 * kHi := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hkhi (by positivity)
    have h3 : ((P.s0 * kHi * (1 + P.εt) : ℚ) : ℝ) ≤ ((1 / 32 : ℚ) : ℝ) := Rat.cast_le.2 hcs1
    push_cast at h3
    linarith
  -- the kernel's rounding, then its error at `t`, then at `T`
  obtain ⟨hfin, hr⟩ := crK_roundM m hD0 hD1 hS0 hS1 hsn.1 hcs.1 ht ht51 hSN hCS hd0 hd1 hs0 hs1
  have hkt : |k * val t| ≤ 1 / 81 := kτ_le htb
  have hcθ : 0 ≤ Real.cos (k * val t) := by
    apply Real.cos_nonneg_of_mem_Icc
    have := abs_le.1 hkt
    have := Real.pi_gt_three
    constructor <;> linarith
  have hpc := crPoly_cos (c0 := P.c0) (d0 := val D0) (d1 := val D1) hoc hεcR htb
  have hps := crPoly_sin (s0 := P.s0) (e0 := val S0) (e1 := val S1) hos hεsR htb
  rw [hsn.2, hcs.2] at hr
  rw [← hsn.2] at hS
  rw [← hcs.2] at hC
  have h1 := crK_sinV (v := 2 * u) (E := 1 / 2 ^ 189) (by positivity) (a := a) (k := k) hc0R hs0R hk0 hεtR hεcR hεsR hcθ hS hC hpc hps
    (by rw [hsn.2, hcs.2]; exact hr)
  have h2 := crK_shiftV (v := 2 * u) (by positivity) (by rw [hu]; norm_num) (T := T)
    (ρ := 2 * u) (δ := δ) hk0 hKbV0 hKbV1 (by positivity) hδ0
    (Real.abs_cos_le_one a) h1 htT
  -- the table's budget
  have hθ : |k * T| ≤ θmQ := by
    rw [abs_mul, abs_of_pos hk0]
    unfold θmQ; push_cast
    exact mul_le_mul hkhi hT (abs_nonneg _) (le_trans hk0.le hkhi)
  have h3 := hrel (k * T) hθ
  rw [hKa, hKb, hKc] at h3
  refine ⟨hfin, ?_⟩
  have hx : Real.sin x = Real.sin (a + k * T) := sin_split x K
  rw [hx]
  -- the doubled coefficients against the table's
  have eKa : 2 * crKa P.c0 P.εt P.εc - crKaV (2 * u) P.c0 P.εt P.εc =
      P.εt * (1 + P.εc) + P.εc := by unfold crKa crKaV; ring
  have eKb : 2 * crKb P.s0 P.εt P.εs - crKbV (2 * u) P.s0 P.εt P.εs =
      P.εt * (1 + P.εs) + P.εs := by unfold crKb crKbV; ring
  have hE1 : 0 ≤ (P.εt : ℝ) * (1 + P.εc) + P.εc := by positivity
  have hE2 : 0 ≤ (P.εt : ℝ) * (1 + P.εs) + P.εs := by positivity
  have hA0 := abs_nonneg (Real.sin a)
  have hY0 : 0 ≤ |Real.cos a| * |k * T| := by positivity
  have hθ0 := abs_nonneg (k * T)
  have q1 : crKaV (2 * u) P.c0 P.εt P.εc * |Real.sin a| ≤
      4 * (crKa P.c0 P.εt P.εc * |Real.sin a|) :=
    by nlinarith only [eKa, hE1, hA0, hKa0]
  have q2 : crKbV (2 * u) P.s0 P.εt P.εs * (|Real.cos a| * |k * T|) ≤
      4 * (crKb P.s0 P.εt P.εs * (|Real.cos a| * |k * T|)) :=
    by nlinarith only [eKb, hE2, hY0, hKb0]
  have q3 : 2 * u * (crKbV (2 * u) P.s0 P.εt P.εs + 2) * |k * T| ≤
      4 * (u * (crKb P.s0 P.εt P.εs + 2) * |k * T|) := by
    have : 2 * u * (crKbV (2 * u) P.s0 P.εt P.εs + 2) ≤ 4 * (u * (crKb P.s0 P.εt P.εs + 2)) := by
      nlinarith only [eKb, hE2, hu0, hKb0]
    nlinarith only [this, hθ0]
  calc _ ≤ _ := h2
    _ ≤ _ := by linear_combination q1 + q2 + q3 + 4 * h3

/-- The kernel at the table entry `i`, in the mode `m`. -/
def crKerFM (m : Mode) (W : CRWords) (t : Binary64) (i : BitVec 32) : Binary64 :=
  crKFM m (ExecFloat.Binary.ofNatBits W.wD0) (ExecFloat.Binary.ofNatBits W.wD1)
    (ExecFloat.Binary.ofNatBits W.wS0) (ExecFloat.Binary.ofNatBits W.wS1)
    (ExecFloat.Binary.ofNatBits (W.SN.getD (i.toNat % W.SN.length) 0).toNat)
    (ExecFloat.Binary.ofNatBits (W.CS.getD (i.toNat % W.CS.length) 0).toNat) t

/-- The kernel at the index of a reduction, in the mode `m`. -/
theorem crKerM_spec (m : Mode) {P : CRTab} {W : CRWords} {hard : List (ℕ × ℕ)} (hP : P.ok = true)
    (hW : W.ok P hard = true)
    (hencl : ∀ j < 65, ((P.sLo.getD j 0 : ℚ) : ℝ) ≤ Real.sin (j * Real.pi / 128) ∧
      Real.sin (j * Real.pi / 128) ≤ ((P.sHi.getD j 0 : ℚ) : ℝ))
    (hoc : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.c0 : ℚ) : ℝ) - 1 + S * (P.c0 * W.qD0 + (Real.pi / 128) ^ 2 / 2) +
        S ^ 2 * (P.c0 * W.qD1 - (Real.pi / 128) ^ 4 / 24) + S ^ 3 * ((Real.pi / 128) ^ 6 / 720)| +
          1 / 2 ^ 65 ≤ P.εc * (1 - (Real.pi / 128) ^ 2 * S / 2))
    (hos : ∀ S ∈ Set.Icc (0 : ℝ) ((1 / 2 + 1 / 2 ^ 19) ^ 2),
      |((P.s0 : ℚ) : ℝ) - 1 + S * (P.s0 * W.qS0 + (Real.pi / 128) ^ 2 / 6) +
        S ^ 2 * (P.s0 * W.qS1 - (Real.pi / 128) ^ 4 / 120) + S ^ 3 * ((Real.pi / 128) ^ 6 / 5040)| +
          1 / 2 ^ 68 ≤ P.εs * (1 - (Real.pi / 128) ^ 2 * S / 6))
    {x : ℝ} {K : ℤ} {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64}
    (ht : Fin64 t) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 40)
    (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ 2 * u * |x * (128 / Real.pi) - K| + δ) :
    Fin64 (crKerFM m W t i) ∧
      |val (crKerFM m W t i) - Real.sin x| ≤
        100 / 2 ^ 54 * |Real.sin x| + 4 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 := by
  obtain ⟨f0, v0, f1, v1, f2, v2, f3, v3, a0, a1, a2, a3, lSN, lCS, -, -, -, -, hsc, -, -, hG⟩ :=
    crWords_spec hW
  have hK : (K % 256).toNat < 256 := by
    have := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    have := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    omega
  obtain ⟨fs, vs, fc, vc⟩ := hsc _ hK
  unfold crKerFM
  rw [lSN, lCS, hi]
  rw [← v0, ← v1] at hoc
  rw [← v2, ← v3] at hos
  obtain ⟨hfin, hb⟩ := crCoreM m hP hencl f0 f1 f2 f3 (by rw [v0]; exact a0) (by rw [v1]; exact a1)
    (by rw [v2]; exact a2) (by rw [v3]; exact a3) hoc hos (x := x) (K := K) ⟨fs, vs⟩ ⟨fc, vc⟩ ht hδ0
    hδ hT htT
  refine ⟨hfin, hb.trans ?_⟩
  have hu0 : (0 : ℝ) ≤ u := by positivity
  have : (2 * u + 4 * P.G) * |Real.sin x| ≤ 100 / 2 ^ 54 * |Real.sin x| :=
    mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  linarith

end Mathri.Sin
