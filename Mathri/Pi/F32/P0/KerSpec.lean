/-
A kernel `K` with the rounding error `PfKerOK` (the kernel of `sinf_cr` in any mode, with FMA,
`pfKerOK_fma`, or without, `pfKerOK_plain`) at the exact reduced argument of the π functions: within
`2^-39·|sin(πA)| + 2^-189` of `sin(πA)` (`pfKerGM_spec`), as `Mathri.Pi.pfKerM_spec`.
-/
module

import Mathri.Pi.F32.AnyMode.Kernel
public import Mathri.Sin.F32.P0.AnyKerFma
import Mathri.Pi.F32.Err
import Mathri.F64.Mode
public import Mathri.Pi.F32.AnyMode.Fn
import Mathri.Sin.F32.CR.Poly

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.Tan Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The exact kernel polynomial is at most `2·(|sn| + |cs·t|)`. -/
private theorem crKR_abs_le {d0 d1 s0 s1 sn cs t : ℝ} (hT : |t| ≤ 51 / 100)
    (hd0 : |d0| ≤ 1 / 2048) (hd1 : |d1| ≤ 1 / 2 ^ 25) (hs0 : |s0| ≤ 1 / 8192)
    (hs1 : |s1| ≤ 1 / 2 ^ 28) :
    |crKR d0 d1 s0 s1 sn cs t| ≤ 2 * |sn| + 2 * |cs * t| := by
  have ht2 : |t * t| ≤ 1 := by
    rw [abs_mul]; nlinarith [abs_nonneg t]
  have hp : |t * t * (d0 + d1 * (t * t))| ≤ 1 := by
    rw [abs_mul]
    have h1 : |d0 + d1 * (t * t)| ≤ 1 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul hd1 ht2 (abs_nonneg _) (by norm_num)
      linarith
    nlinarith [abs_nonneg (t * t), abs_nonneg (d0 + d1 * (t * t))]
  have hq : |t * t * (s0 + s1 * (t * t))| ≤ 1 := by
    rw [abs_mul]
    have h1 : |s0 + s1 * (t * t)| ≤ 1 := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      have := mul_le_mul hs1 ht2 (abs_nonneg _) (by norm_num)
      linarith
    nlinarith [abs_nonneg (t * t), abs_nonneg (s0 + s1 * (t * t))]
  have e : crKR d0 d1 s0 s1 sn cs t =
      sn * (1 + t * t * (d0 + d1 * (t * t))) + cs * t * (1 + t * t * (s0 + s1 * (t * t))) := by
    unfold crKR; ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul (cs * t)]
  have h1 : |1 + t * t * (d0 + d1 * (t * t))| ≤ 2 :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have h2 : |1 + t * t * (s0 + s1 * (t * t))| ≤ 2 :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith)
  have := mul_le_mul_of_nonneg_left h1 (abs_nonneg sn)
  have := mul_le_mul_of_nonneg_left h2 (abs_nonneg (cs * t))
  linarith

/-- The rounding error the π functions need of a kernel `K7` at their bounds: that of the plain
kernel program in a mode (`pfKerOK_plain`), and of the program with FMA (`pfKerOK_fma`). -/
def PfKerOK (K7 : Ker7) : Prop :=
  ∀ ⦃D0 D1 S0 S1 sn cs t : Binary64⦄, Fin64 D0 → Fin64 D1 → Fin64 S0 → Fin64 S1 → Fin64 sn →
    Fin64 cs → Fin64 t → |val t| ≤ 51 / 100 → |val sn| ≤ 1 → |val cs| ≤ 1 / 32 →
    |val D0| ≤ 1 / 2048 → |val D1| ≤ 1 / 2 ^ 25 → |val S0| ≤ 1 / 8192 → |val S1| ≤ 1 / 2 ^ 28 →
    Fin64 (K7 D0 D1 S0 S1 sn cs t) ∧
      |val (K7 D0 D1 S0 S1 sn cs t) -
          crKR (val D0) (val D1) (val S0) (val S1) (val sn) (val cs) (val t)| ≤
        1 / 2 ^ 49 * (|val sn| + |val cs * val t|) + 1 / 2 ^ 190

/-- **The kernel without FMA** has the rounding error of `PfKerOK`, in the mode `m`. -/
theorem pfKerOK_plain (m : Mode) : PfKerOK (crKFM m) := by
  intro D0 D1 S0 S1 sn cs t hD0 hD1 hS0 hS1 hsn hcs ht hT hSN hCS hd0 hd1 hs0 hs1
  show Fin64 (pfKFM m D0 D1 S0 S1 sn cs t) ∧ _
  have hT1 : |val t| ≤ 1 := hT.trans (by norm_num)
  have hD0' : |val D0| ≤ 1 := hd0.trans (by norm_num)
  have hD1' : |val D1| ≤ 1 := hd1.trans (by norm_num)
  have hS0' : |val S0| ≤ 1 := hs0.trans (by norm_num)
  have hS1' : |val S1| ≤ 1 := hs1.trans (by norm_num)
  have hCS' : |val cs| ≤ 1 := hCS.trans (by norm_num)
  obtain ⟨f1, e1, b1⟩ := rm_mul m ht ht hT1 hT1 (by norm_num)
  obtain ⟨f2, e2, b2⟩ := rm_mul m hcs ht hCS' hT1 (by norm_num)
  obtain ⟨f3, e3, b3⟩ := rm_mul m hD1 f1 hD1' b1 (by norm_num)
  obtain ⟨f4, e4, b4⟩ := rm_add m hD0 f3 hD0' b3 (by norm_num)
  obtain ⟨f5, e5, b5⟩ := rm_mul m hS1 f1 hS1' b1 (by norm_num)
  obtain ⟨f6, e6, b6⟩ := rm_add m hS0 f5 hS0' b5 (by norm_num)
  obtain ⟨f7, e7, b7⟩ := rm_mul m hsn f1 hSN b1 (by norm_num)
  obtain ⟨f8, e8, b8⟩ := rm_mul m f7 f4 b7 b4 (by norm_num)
  obtain ⟨f9, e9, b9⟩ := rm_add m hsn f8 hSN b8 (by norm_num)
  obtain ⟨f10, e10, b10⟩ := rm_mul m f2 f1 b2 b1 (by norm_num)
  obtain ⟨f11, e11, b11⟩ := rm_mul m f10 f6 b10 b6 (by norm_num)
  obtain ⟨f12, e12, b12⟩ := rm_add m f2 f11 b2 b11 (by norm_num)
  obtain ⟨f13, e13, -⟩ := rm_add m f9 f12 b9 b12 (by norm_num)
  exact ⟨f13, pfKM_real hT hSN hCS hd0 hd1 hs0 hs1 (weakenM e1) (weakenM e2) (weakenM e3)
    (weakenM e4) (weakenM e5) (weakenM e6) (weakenM e7) (weakenM e8) (weakenM e9) (weakenM e10)
    (weakenM e11) (weakenM e12) (weakenM e13)⟩

/-- **The kernel with FMA** has the rounding error of `PfKerOK`, in the mode `m`. -/
theorem pfKerOK_fma (m : Mode) : PfKerOK (crKFmaM m) := by
  intro D0 D1 S0 S1 sn cs t hD0 hD1 hS0 hS1 hsn hcs ht hT hSN hCS hd0 hd1 hs0 hs1
  obtain ⟨hf, hb⟩ := crKFma_roundM m hD0 hD1 hS0 hS1 hsn hcs ht hT hSN hCS hd0 hd1 hs0 hs1
  refine ⟨hf, hb.trans ?_⟩
  have hk := crKR_abs_le (sn := val sn) (cs := val cs) hT hd0 hd1 hs0 hs1
  have hu : u = 1 / 2 ^ 53 := by norm_num
  rw [hu]
  have h1 := abs_nonneg (val sn)
  have h2 := abs_nonneg (val cs * val t)
  linarith

/-- `|sin a| + |θ| ≤ 256·|sin(a + θ)|` at `a = jπ/128`, `θ = (π/128)·T`, `|T| ≤ 1/2`. -/
private theorem sin_sum_le (j : ℕ) {T : ℝ} (hT : |T| ≤ 1 / 2) :
    |Real.sin (j * Real.pi / 128)| + |Real.pi / 128 * T| ≤
      256 * |Real.sin (j * Real.pi / 128 + Real.pi / 128 * T)| := by
  have hp := Real.pi_pos
  have hp4 : Real.pi ≤ 4 := Real.pi_le_four
  set w := ((j : ℝ) + T) / 128 with hw
  set n := round w
  set r := w - n with hr
  have hr2 : |r| ≤ 1 / 2 := abs_sub_round _
  have e : (j : ℝ) * Real.pi / 128 + Real.pi / 128 * T = Real.pi * r + n * Real.pi := by
    rw [hr, hw]; ring
  have hpm : |((-1 : ℝ)) ^ n| = 1 := by rw [abs_zpow, abs_neg, abs_one, one_zpow]
  have hφ : |Real.sin ((j : ℝ) * Real.pi / 128 + Real.pi / 128 * T)| = |Real.sin (Real.pi * r)| := by
    rw [e, Real.sin_add_int_mul_pi, abs_mul, hpm, one_mul]
  rw [hφ]
  have hs := sin_pi_ge hr2
  have hkT : |Real.pi / 128 * T| = Real.pi / 128 * |T| := by
    rw [abs_mul, abs_of_pos (by positivity)]
  rw [hkT]
  by_cases hj : (j : ℤ) = 128 * n
  · have hj' : (j : ℝ) = 128 * n := by exact_mod_cast hj
    have h0 : Real.sin ((j : ℝ) * Real.pi / 128) = 0 := by
      rw [show (j : ℝ) * Real.pi / 128 = n * Real.pi by rw [hj']; ring]
      exact Real.sin_int_mul_pi n
    have hrT : r = T / 128 := by rw [hr, hw, hj']; ring
    rw [h0, abs_zero, zero_add, hrT]
    rw [hrT, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)] at hs
    have : Real.pi / 128 * |T| ≤ 4 / 128 * |T| :=
      mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    linarith [abs_nonneg T]
  · have h1 : (1 : ℝ) ≤ |(j : ℝ) - 128 * n| := by
      have : (1 : ℤ) ≤ |(j : ℤ) - 128 * n| := Int.one_le_abs (sub_ne_zero.2 hj)
      exact_mod_cast this
    have hrj : r = ((j : ℝ) - 128 * n + T) / 128 := by rw [hr, hw]; ring
    have h2 : 1 / 256 ≤ |r| := by
      rw [hrj, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
      have := abs_sub_abs_le_abs_sub ((j : ℝ) - 128 * n) (-T)
      rw [abs_neg, sub_neg_eq_add] at this
      linarith
    have h3 := Real.abs_sin_le_one ((j : ℝ) * Real.pi / 128)
    have h4 : Real.pi / 128 * |T| ≤ 4 / 128 * (1 / 2) :=
      mul_le_mul (by linarith) hT (abs_nonneg _) (by norm_num)
    linarith

set_option maxHeartbeats 2000000 in
/-- **The kernel in any mode** at the exact reduced argument `t = 128·A - K`. -/
theorem pfKerGM_spec {K7 : Ker7} (hKR : PfKerOK K7) {P : CRTab} {W : CRWords} (hI : CRInst P W) {A : ℝ} {K : ℤ}
    {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t)
    (htv : val t = 128 * A - K) (hT : |128 * A - K| ≤ 1 / 2) :
    Fin64 (kerAt K7 W t i) ∧
      |val (kerAt K7 W t i) - Real.sin (Real.pi * A)| ≤
        1 / 2 ^ 39 * |Real.sin (Real.pi * A)| + 1 / 2 ^ 189 := by
  obtain ⟨hP, ⟨hard, hW⟩, hencl, hoc, hos⟩ := hI
  obtain ⟨f0, v0, f1, v1, f2, v2, f3, v3, a0, a1, a2, a3, lSN, lCS, -, -, -, -, hsc, -, -, hG⟩ :=
    crWords_spec hW
  have hK : (K % 256).toNat < 256 := by
    have := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
    have := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
    omega
  obtain ⟨fs, vs, fc, vc⟩ := hsc _ hK
  unfold kerAt
  rw [lSN, lCS, hi]
  rw [← v0, ← v1] at hoc
  rw [← v2, ← v3] at hos
  set j := (K % 256).toNat with hj
  set sn : Binary64 := ExecFloat.Binary.ofNatBits (W.SN.getD j 0).toNat
  set cs : Binary64 := ExecFloat.Binary.ofNatBits (W.CS.getD j 0).toNat
  obtain ⟨hc0, hs0', hεt, hεc, hεs, -, -, hsn1, hcs1⟩ := crTab_scalars hP
  obtain ⟨hS, hC, hrel⟩ := crTab_spec hP hencl hK
  set T := 128 * A - K with hTd
  set k := Real.pi / 128 with hk
  set a := (j : ℝ) * Real.pi / 128 with ha
  have hk0 : 0 < k := by positivity
  have hc0R : (0 : ℝ) < P.c0 := by exact_mod_cast hc0
  have hs0R : (0 : ℝ) < P.s0 := by exact_mod_cast hs0'
  have hεtR : (0 : ℝ) ≤ P.εt := by exact_mod_cast hεt
  have hεcR : (0 : ℝ) ≤ P.εc := by exact_mod_cast hεc
  have hεsR : (0 : ℝ) ≤ P.εs := by exact_mod_cast hεs
  have hKa : ((P.Ka : ℚ) : ℝ) = crKa P.c0 P.εt P.εc := by
    unfold CRTab.Ka crKa; push_cast; rw [crUQ_eq]
  have hKb : ((P.Kb : ℚ) : ℝ) = crKb P.s0 P.εt P.εs := by
    unfold CRTab.Kb crKb; push_cast; rw [crUQ_eq]
  have hKcR : (0 : ℝ) ≤ P.Kc := by
    have : 0 ≤ P.Kb := by unfold CRTab.Kb crUQ; positivity
    have : 0 ≤ P.Kc := by unfold CRTab.Kc crUQ; positivity
    exact_mod_cast this
  -- the reduced argument
  have htb : |val t| ≤ 1 / 2 + 1 / 2 ^ 19 := by rw [htv]; linarith
  have ht51 : |val t| ≤ 51 / 100 := htb.trans (by norm_num)
  -- the entries
  have hsnA : |val sn| ≤ |Real.sin a| := by
    rw [vs]
    have := abs_le_of_sub hS
    rw [abs_mul, abs_of_pos hc0R] at this
    have h3 : ((P.c0 * (1 + P.εt) : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hsn1
    push_cast at h3
    have h4 : (P.c0 : ℝ) * (1 + P.εt) * |Real.sin a| ≤ 1 * |Real.sin a| :=
      mul_le_mul_of_nonneg_right h3 (abs_nonneg _)
    linarith
  have hSN : |val sn| ≤ 1 := hsnA.trans (Real.abs_sin_le_one _)
  have hCS : |val cs| ≤ 1 / 32 := by
    rw [vc]
    have := abs_le_of_sub hC
    have hc1 := Real.abs_cos_le_one a
    have hkhi := le_kHi
    have h1 : |(P.s0 : ℝ) * k * Real.cos a| ≤ P.s0 * kHi := by
      rw [abs_mul, abs_mul, abs_of_pos hs0R, abs_of_pos hk0]
      calc (P.s0 : ℝ) * k * |Real.cos a| ≤ P.s0 * k * 1 :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ ≤ P.s0 * kHi := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hkhi hs0R.le
    have h2 : (P.εt : ℝ) * P.s0 * k * |Real.cos a| ≤ P.εt * P.s0 * kHi := by
      calc (P.εt : ℝ) * P.s0 * k * |Real.cos a| ≤ P.εt * P.s0 * k * 1 :=
            mul_le_mul_of_nonneg_left hc1 (by positivity)
        _ ≤ P.εt * P.s0 * kHi := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left hkhi (by positivity)
    have h3 : ((P.s0 * kHi * (1 + P.εt) : ℚ) : ℝ) ≤ ((1 / 32 : ℚ) : ℝ) := Rat.cast_le.2 hcs1
    push_cast at h3
    linarith
  have hcsT : |val cs * val t| ≤ 2 * |k * T| := by
    rw [abs_mul, abs_mul, abs_of_pos hk0, ← htv]
    have hk64 : 1 / 64 ≤ k := by rw [hk]; linarith [Real.pi_gt_three]
    have h1 := mul_le_mul_of_nonneg_right hCS (abs_nonneg (val t))
    have h2 := mul_le_mul_of_nonneg_right hk64 (abs_nonneg (val t))
    linarith
  -- the rounding, the polynomials and the table
  obtain ⟨hfin, hr⟩ := hKR f0 f1 f2 f3 fs fc ht ht51 hSN hCS (by rw [v0]; exact a0)
    (by rw [v1]; exact a1) (by rw [v2]; exact a2) (by rw [v3]; exact a3)
  have hcθ : 0 ≤ Real.cos (k * val t) := by
    have hkt : |k * val t| ≤ 1 / 81 := kτ_le htb
    apply Real.cos_nonneg_of_mem_Icc
    have := abs_le.1 hkt
    have := Real.pi_gt_three
    constructor <;> linarith
  have hpc := crPoly_cos (c0 := P.c0) (d0 := val (ExecFloat.Binary.ofNatBits W.wD0))
    (d1 := val (ExecFloat.Binary.ofNatBits W.wD1)) hoc hεcR htb
  have hps := crPoly_sin (s0 := P.s0) (e0 := val (ExecFloat.Binary.ofNatBits W.wS0))
    (e1 := val (ExecFloat.Binary.ofNatBits W.wS1)) hos hεsR htb
  rw [← vs] at hS
  rw [← vc] at hC
  have h1 := crK_sin (a := a) (k := k) hc0R hs0R hk0 hεtR hεcR hεsR hcθ hS hC hpc hps
    (r := crKR (val (ExecFloat.Binary.ofNatBits W.wD0)) (val (ExecFloat.Binary.ofNatBits W.wD1))
      (val (ExecFloat.Binary.ofNatBits W.wS0)) (val (ExecFloat.Binary.ofNatBits W.wS1)) (val sn)
      (val cs) (val t))
    (by rw [sub_self, abs_zero]; positivity)
  rw [htv] at h1
  have hθ : |k * T| ≤ θmQ := by
    rw [abs_mul, abs_of_pos hk0]
    unfold θmQ; push_cast
    exact mul_le_mul le_kHi (hT.trans (by norm_num)) (abs_nonneg _) (le_trans hk0.le le_kHi)
  have h3 := hrel (k * T) hθ
  rw [hKa, hKb] at h3
  have hx : Real.sin (Real.pi * A) = Real.sin (a + k * T) := by
    rw [sin_split (Real.pi * A) K, pi_red_arg]
  have hsum := sin_sum_le j hT
  rw [← ha, ← hk] at hsum
  rw [← hx] at hsum h3 h1
  refine ⟨hfin, ?_⟩
  set R := Real.sin (Real.pi * A)
  have hR0 := abs_nonneg R
  have hKc3 : 0 ≤ (P.Kc : ℝ) * |k * T| := mul_nonneg hKcR (abs_nonneg _)
  have hGu : u * |R| + (P.G : ℝ) * |R| ≤ 25 / 2 ^ 54 * |R| := by
    have := mul_le_mul_of_nonneg_right hG hR0; linarith
  have e : val (K7 (ExecFloat.Binary.ofNatBits W.wD0) (ExecFloat.Binary.ofNatBits W.wD1)
      (ExecFloat.Binary.ofNatBits W.wS0) (ExecFloat.Binary.ofNatBits W.wS1) sn cs t) - R =
      (val (K7 (ExecFloat.Binary.ofNatBits W.wD0) (ExecFloat.Binary.ofNatBits W.wD1)
        (ExecFloat.Binary.ofNatBits W.wS0) (ExecFloat.Binary.ofNatBits W.wS1) sn cs t) -
        crKR (val (ExecFloat.Binary.ofNatBits W.wD0)) (val (ExecFloat.Binary.ofNatBits W.wD1))
          (val (ExecFloat.Binary.ofNatBits W.wS0)) (val (ExecFloat.Binary.ofNatBits W.wS1))
          (val sn) (val cs) T) +
      (crKR (val (ExecFloat.Binary.ofNatBits W.wD0)) (val (ExecFloat.Binary.ofNatBits W.wD1))
          (val (ExecFloat.Binary.ofNatBits W.wS0)) (val (ExecFloat.Binary.ofNatBits W.wS1))
          (val sn) (val cs) T - R) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [htv] at hr hcsT
  have h5 : 1 / 2 ^ 49 * (|val sn| + |val cs * T|) ≤ 1 / 2 ^ 49 * (2 * (|Real.sin a| + |k * T|)) :=
    mul_le_mul_of_nonneg_left (by linarith [abs_nonneg (Real.sin a), abs_nonneg (k * T)]) (by norm_num)
  linarith

end Mathri.Pi
