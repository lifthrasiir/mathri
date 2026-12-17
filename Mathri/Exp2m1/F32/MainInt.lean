/-
The main path of the binary32 `exp2m1` kernel at an integer `x` from `-25` to `53`: `r = 0`,
the table entry `1 + 0`, and every operation exact, so the result is `2^x - 1` (`mainM_int`).
-/
module

public import Mathri.Exp2m1.F32.Main

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 FloatLib.Floats Mathri.Real
open Mathri.IR (Mode)
open Mathri.Exp2 (tabW wSH tabF e2ScaleF)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **An integer `x`** from `-25` to `53`, not `0`: the main path is exactly `2^x - 1`. -/
theorem mainM_int (m : Mode) {x : Binary32} (hx : F32.Fin32 x) {N : ℤ} (hN : F32.val x = N)
    (hN0 : N ≠ 0) (hN1 : -25 ≤ N) (hN2 : N ≤ 53) :
    Fin64 (mainM m (extM m x)) ∧ val (mainM m (extM m x)) = (2 : ℝ) ^ N - 1 := by
  have h7 : 1 / 128 ≤ |F32.val x| := by
    rw [hN]
    have : (1 : ℝ) ≤ |(N : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
    linarith
  have hlo : -25 ≤ F32.val x := by rw [hN]; exact_mod_cast hN1
  have hhi : F32.val x < 128 := by
    rw [hN]; have : (N : ℝ) ≤ 53 := by exact_mod_cast hN2
    linarith
  obtain ⟨k, e, j, hj, hke, he1, he2, hrf, hrv, -, hkfc, -, hTH, hTL, hscf, hscv⟩ :=
    main_parts m hx h7 hlo hhi
  have h64 : 64 * F32.val x = ((64 * N : ℤ) : ℝ) := by rw [hN]; push_cast; ring
  have hk : k = 64 * N := by
    rcases hkfc with h | h
    · rw [h, h64, Int.floor_intCast]
    · rw [h, h64, Int.ceil_intCast]
  have hj0 : j = 0 := by omega
  have heN : e = N := by omega
  subst hj0 heN
  have hr0 : val (sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH)) (f64w wSH))) = 0 := by
    rw [hrv, hk, hN]; push_cast; ring
  set sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m (extM m x) (f64w wSH)))
  set r := sub64M m (extM m x) (sub64M m (add64M m (extM m x) (f64w wSH)) (f64w wSH)) with hrd
  have hmain : mainM m (extM m x) = coreM m sb r := rfl
  rw [hmain]
  unfold coreM
  simp only [hTH, hTL]
  obtain ⟨fh, vh⟩ := of_decodes (w := (TH.getD 0 0).toNat) (q := 1) (by decide +kernel)
  obtain ⟨fl, vl⟩ := of_decodes (w := (TL.getD 0 0).toNat) (q := 0) (by decide +kernel)
  have h2e : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) e
  have hsb : (2 : ℝ) ^ e ≤ 2 ^ (53 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hN2
  -- th = 2^e, tl = 0
  have hth := mulM_exact m fh hscf (by
      rw [show val (tabW TH 0) = 1 by unfold tabW; rw [vh]; norm_num, hscv, one_mul,
        abs_of_pos h2e]
      exact hsb.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    (by rw [show val (tabW TH 0) = 1 by unfold tabW; rw [vh]; norm_num, one_mul, hscv]
        have := onGrid_of_int 1 e (by norm_num) (by omega)
        simpa using this)
  rw [show val (tabW TH 0) = 1 by unfold tabW; rw [vh]; norm_num, hscv, one_mul] at hth
  obtain ⟨fth, vth⟩ := hth
  have hl0 : val (tabW TL 0) = 0 := by unfold tabW; rw [vl]; norm_num
  obtain ⟨ftl, vtl⟩ := mulM_exact m fl hscf (by rw [hl0, zero_mul, abs_zero]; positivity)
    (by rw [hl0, zero_mul]; exact onGrid_zero)
  rw [hl0, zero_mul] at vtl
  -- q = 0
  obtain ⟨fq, eq⟩ := qM_spec m hrf (by rw [hr0, abs_zero]; norm_num) (Or.inl hr0)
  rw [hr0, abs_zero, mul_zero, Real.rpow_zero, sub_self, sub_zero] at eq
  have vq : val (qM m r) = 0 := abs_nonpos_iff.1 eq
  -- the last operations, exact
  obtain ⟨fone, vone⟩ := vOne
  have hsub : |val (ExecFloat.Binary.mul (tabW TH 0) (e2ScaleF sb) m) - val (f64w wOne64)| ≤
      2 ^ (1023 : ℤ) := by
    rw [vth, vone]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos h2e, abs_one]
    exact le_trans (add_le_add_left hsb 1) (by norm_num : (2 : ℝ) ^ (53 : ℤ) + 1 ≤ 2 ^ (1023 : ℤ))
  obtain ⟨fhi, vhi⟩ := subM_exact m fth fone hsub (by rw [vth, vone]; exact onGrid_pow_sub_one hN1 hN2)
  obtain ⟨fp, vp⟩ := mulM_exact m fth fq (by rw [vq, mul_zero, abs_zero]; positivity)
    (by rw [vq, mul_zero]; exact onGrid_zero)
  rw [vq, mul_zero] at vp
  obtain ⟨flo, vlo⟩ := addM_exact m fp ftl (by rw [vp, vtl, add_zero, abs_zero]; positivity)
    (by rw [vp, vtl, add_zero]; exact onGrid_zero)
  rw [vp, vtl, add_zero] at vlo
  rw [vth, vone] at vhi
  obtain ⟨fy, vy⟩ := addM_exact m fhi flo
    (by rw [vhi, vlo, add_zero]
        refine (abs_sub _ _).trans ?_
        rw [abs_of_pos h2e, abs_one]
        exact le_trans (add_le_add_left hsb 1) (by norm_num : (2 : ℝ) ^ (53 : ℤ) + 1 ≤ 2 ^ (1023 : ℤ)))
    (by rw [vhi, vlo, add_zero]; exact onGrid_pow_sub_one hN1 hN2)
  exact ⟨fy, by rw [vy, vhi, vlo, add_zero]⟩

end Mathri.Exp2m1
