/-
**The binary64 `asech` is within `8` ulp** (`asechF_spec`), with no axiom, on any faithful `arsinh`:
the argument `√((1 - x)(1 + x))/x` is within `5·2^-53`, relative (`asechArg_near`), and `arsinh` keeps
its relative error (`Mathri.F64.near_ulp`); below `2^-1000`, `Mathri.Special.Acsch.bigK_spec`.
-/
module

public import Mathri.Special.Asech.F64.Fn
public import Mathri.Special.Asech.Spec
import Mathri.Special.F64.NearU
import Mathri.F64.Class
import Mathri.Special.F32.Via64
import Mathri.Special.Acsch.F64.Spec

@[expose] public section

namespace Mathri.Special.Asech

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem w0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := zero64_spec

private theorem m900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 60 := by
  rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem le_big {v : ℝ} (h : |v| ≤ 4) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans ((by norm_num : (4 : ℝ) = 2 ^ (2 : ℤ)).le.trans
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

/-- `arcosh(1/v) = arsinh(√((1 - v)(1 + v))/v)`. -/
private theorem asech_arsinh {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1) :
    Real.arcosh v⁻¹ = Real.arsinh (Real.sqrt ((1 - v) * (1 + v)) / v) := by
  have h := Real.sinh_arcosh ((one_le_inv₀ h0).2 h1)
  rw [← Real.arsinh_sinh (Real.arcosh v⁻¹), h]
  congr 1
  rw [show v⁻¹ ^ 2 - 1 = (1 - v) * (1 + v) / v ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq h0.le]

/-- A binary64 below `1` is at most `1 - 2^-53`. -/
theorem lt_one_le {v : ℝ} (hg : OnGrid v) (h1 : v < 1) : v ≤ 1 - 1 / 2 ^ 53 := by
  by_contra hc
  rw [not_le] at hc
  obtain ⟨n, hn⟩ := exists_int_of_le hg (-1) (by
    rw [abs_of_pos (by linarith only [hc, (by norm_num : (1 : ℝ) / 2 ^ 53 < 1)])]
    refine le_trans ?_ hc.le; norm_num)
  rw [show (2 : ℝ) ^ ((-1 : ℤ) - 52) = 1 / 2 ^ 53 by norm_num] at hn
  have a1 : (n : ℝ) < 2 ^ 53 := by
    rw [hn, mul_one_div, div_lt_one (by positivity)] at h1; exact h1
  have a2 : (2 : ℝ) ^ 53 - 1 < n := by
    rw [hn] at hc
    have := mul_lt_mul_of_pos_right hc (by positivity : (0 : ℝ) < 2 ^ 53)
    rw [mul_assoc, show (1 : ℝ) / 2 ^ 53 * 2 ^ 53 = 1 by norm_num, mul_one, sub_mul,
      show (1 : ℝ) / 2 ^ 53 * 2 ^ 53 = 1 by norm_num, one_mul] at this
    exact this
  have b1 : n < 2 ^ 53 := by exact_mod_cast a1
  have b2 : (2 : ℤ) ^ 53 - 1 < n := by exact_mod_cast a2
  omega

/-- The argument of `arsinh`. -/
private theorem asechArg_near {x : Binary64} (fx : Fin64 x) (h0 : 2 ^ (-1000 : ℤ) ≤ val x) (h1 : val x < 1) :
    Fin64 (asechArg x) ∧
      NearU (5 + 1 / 2 ^ 30) (val (asechArg x)) (Real.sqrt ((1 - val x) * (1 + val x)) / val x) := by
  have h1' := lt_one_le (onGrid_val fx) h1
  have hv : 0 < val x := lt_of_lt_of_le (by positivity) h0
  set v := val x
  have hd : 1 / 2 ^ 53 ≤ 1 - v := by linarith only [h1']
  have hd0 : 0 < 1 - v := by linarith only [h1]
  have hs0 : 0 < 1 + v := by linarith only [hv]
  unfold asechArg
  have fa : Fin64 (d64 0x3ff0000000000000 - x) := sub_fin w1.1 fx (by
    rw [w1.2]; exact le_big (by rw [abs_of_pos hd0]; linarith only [hv]))
  have fb : Fin64 (d64 0x3ff0000000000000 + x) := add_fin w1.1 fx (by
    rw [w1.2]; exact le_big (by rw [abs_of_pos hs0]; linarith only [h1]))
  have na : NearU (1 + 1 / 2 ^ 40) (val (d64 0x3ff0000000000000 - x)) (1 - v) := by
    rw [sub_val fa, w1.2]
    exact near_rn (by rw [abs_of_pos hd0]; exact m900.trans (le_trans (by norm_num) hd))
  have nb : NearU (1 + 1 / 2 ^ 40) (val (d64 0x3ff0000000000000 + x)) (1 + v) := by
    rw [add_val fb, w1.2]
    exact near_rn (by rw [abs_of_pos hs0]; exact m900.trans (le_trans (by norm_num) (show (1 : ℝ) ≤ 1 + v by linarith only [hv])))
  have nab := na.mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) nb
  set P := (1 - v) * (1 + v)
  have hP0 : 1 / 2 ^ 53 ≤ P := hd.trans (le_mul_of_one_le_right hd0.le (by linarith only [hv]))
  have hP1 : P ≤ 1 := by
    have : P = 1 - v * v := by ring
    have := mul_pos hv hv
    linarith only [this, ‹P = 1 - v * v›]
  have hPp : 0 < P := lt_of_lt_of_le (by positivity) hP0
  have hpb : P / 2 ≤ val (d64 0x3ff0000000000000 - x) * val (d64 0x3ff0000000000000 + x) ∧
      val (d64 0x3ff0000000000000 - x) * val (d64 0x3ff0000000000000 + x) ≤ 2 := by
    obtain ⟨u1, u2⟩ := abs_le.1 nab
    rw [abs_of_pos hPp] at u1 u2
    constructor <;> linarith only [u1, u2, hPp, hP1]
  have hpp : 0 < val (d64 0x3ff0000000000000 - x) * val (d64 0x3ff0000000000000 + x) := by
    linarith only [hpb.1, hPp]
  have fm : Fin64 ((d64 0x3ff0000000000000 - x) * (d64 0x3ff0000000000000 + x)) := mul_fin fa fb
    (le_big (by rw [abs_of_pos hpp]; linarith only [hpb.2]))
  have nm : NearU (3 + 1 / 2 ^ 35) (val ((d64 0x3ff0000000000000 - x) * (d64 0x3ff0000000000000 + x))) P := by
    rw [mul_val fm]
    refine (nab.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) (near_rn ?_)).mono
      (by norm_num)
    rw [abs_of_pos hpp]
    exact m900.trans (le_trans (by norm_num) ((by linarith only [hP0] : 1 / 2 ^ 53 / 2 ≤ P / 2).trans hpb.1))
  set p := (d64 0x3ff0000000000000 - x) * (d64 0x3ff0000000000000 + x)
  have hp0 : 0 ≤ val p := by
    have := (abs_le.1 nm).1
    rw [abs_of_pos hPp] at this
    linarith only [this, hPp]
  have fq := sqrt_fin fm hp0
  have ns := nm.sqrt (by norm_num) (by norm_num) hPp.le
  set s := Real.sqrt P
  have hs1 : s ≤ 1 := Real.sqrt_le_one.2 hP1
  have hs2 : 1 / 2 ^ 53 ≤ s := hP0.trans (Real.le_sqrt_of_sq_le (by nlinarith only [hP1, hPp]))
  have hsp : 0 < s := lt_of_lt_of_le (by positivity) hs2
  have hS : s / 2 ≤ Real.sqrt (val p) := by
    have := (abs_le.1 ns).1
    rw [abs_of_pos hsp] at this; linarith only [this, hsp]
  have nq : NearU (4 + 1 / 2 ^ 34) (val (ExecFloat.Binary.sqrt p)) s := by
    rw [sqrt_val fm hp0]
    refine (ns.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) (near_rn ?_)).mono
      (by norm_num)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact m900.trans (le_trans (by norm_num) ((by linarith only [hs2] : 1 / 2 ^ 53 / 2 ≤ s / 2).trans hS))
  have nt := nq.mul (by norm_num) le_rfl (by norm_num) (by norm_num) (NearU.refl v⁻¹)
  rw [← div_eq_mul_inv, ← div_eq_mul_inv] at nt
  have hb : s / 2 ≤ val (ExecFloat.Binary.sqrt p) ∧ val (ExecFloat.Binary.sqrt p) ≤ 2 := by
    obtain ⟨u1, u2⟩ := abs_le.1 nq
    rw [abs_of_pos hsp] at u1 u2
    constructor <;> linarith only [u1, u2, hsp, hs1]
  have hq : 0 < val (ExecFloat.Binary.sqrt p) := by linarith only [hb.1, hsp]
  have ht : 0 < val (ExecFloat.Binary.sqrt p) / v := div_pos hq hv
  have ft : Fin64 (ExecFloat.Binary.sqrt p / x) := div_fin fq fx hv.ne' (by
    rw [abs_of_pos ht, div_le_iff₀ hv]
    refine hb.2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left h0 (by positivity)))
    rw [← zpow_add₀ (by norm_num)]
    refine le_trans (by norm_num : (2 : ℝ) ≤ 2 ^ (1 : ℤ)) (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨ft, ?_⟩
  rw [div_val fx ft]
  refine (nt.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) (near_rn ?_)).mono
    (by norm_num)
  rw [abs_of_pos ht]
  refine m900.trans (le_trans ?_ (le_div_self hq.le hv h1.le))
  refine le_trans ?_ ((by linarith only [hs2] : 1 / 2 ^ 53 / 2 ≤ s / 2).trans hb.1)
  norm_num

/-- `arcosh(1/v)` is `log(2/v)` for a tiny `v`. -/
theorem asech_log {v : ℝ} (h0 : 0 < v) (h1 : v ≤ 1 / 2 ^ 70) :
    |Real.arcosh v⁻¹ - Real.log (2 / v)| ≤ 1 / 2 ^ 60 := by
  have hv1 : v ≤ 1 := h1.trans (by norm_num)
  set r := Real.sqrt ((1 - v) * (1 + v))
  have r0 : 0 ≤ (1 - v) * (1 + v) := mul_nonneg (by linarith only [hv1]) (by linarith only [h0])
  have r1 : r ≤ 1 := Real.sqrt_le_one.2 (by nlinarith only [h0])
  have r2 : 1 - v ≤ r := Real.le_sqrt_of_sq_le (by nlinarith only [h0, hv1])
  have e : Real.arcosh v⁻¹ = Real.log ((1 + r) / v) := by
    have h := Real.exp_arcosh ((one_le_inv₀ h0).2 hv1)
    rw [← Real.log_exp (Real.arcosh v⁻¹), h]
    congr 1
    rw [show v⁻¹ ^ 2 - 1 = (1 - v) * (1 + v) / v ^ 2 by field_simp; ring,
      Real.sqrt_div' _ (by positivity), Real.sqrt_sq h0.le]
    field_simp
    rfl
  have hr : 0 < 1 + r := by linarith only [r2, hv1]
  rw [e, Real.log_div hr.ne' h0.ne', Real.log_div two_ne_zero h0.ne']
  have g1 := Real.log_le_log hr (show 1 + r ≤ 2 by linarith only [r1])
  have g2 := Real.log_le_sub_one_of_pos (show 0 < 2 / (1 + r) by positivity)
  rw [Real.log_div two_ne_zero hr.ne'] at g2
  have g3 : 2 / (1 + r) - 1 ≤ v := by
    rw [sub_le_iff_le_add, div_le_iff₀ hr]
    nlinarith only [r2, h0, hv1]
  have g4 : (1 : ℝ) / 2 ^ 70 ≤ 1 / 2 ^ 60 := by norm_num
  rw [abs_le]; constructor <;> linarith only [g1, g2, g3, g4, h1]

/-- **`asech` is within `8` ulp**, with no axiom. -/
theorem asechF_spec {A : Binary64 → Binary64} (hA : Mathri.Asinh.AsinhSpec64 A 0) :
    AsechSpec64 (asechF A) 3 := by
  refine ⟨fun x hx h0 h1 => ?_, ?_, fun x hx h0 => ?_, fun x hx => ?_⟩
  · unfold asechF asechR
    rw [ite_eq_left ((lt_iff w0.1 hx).2 (by rw [w0.2]; exact h0)),
      ite_eq_left ((lt_iff hx w1.1).2 (by rw [w1.2]; exact h1))]
    have w := Mathri.Special.Acsch.wm1000
    have e8 : (2 : ℝ) ^ (3 : ℤ) = 8 := by norm_num
    split_ifs with h
    · rw [lt_iff hx w.1, w.2] at h
      obtain ⟨f, k⟩ := Mathri.Special.Acsch.bigK_spec hA hx h0 h (asech_log h0 (h.le.trans (by
        rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
        exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
      refine ⟨f, k.trans ?_⟩
      rw [e8]
      exact mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by positivity) (ulp_ge _))
    · rw [lt_iff hx w.1, w.2, not_lt] at h
      obtain ⟨f, n⟩ := asechArg_near hx h h1
      obtain ⟨fy, ey⟩ := hA.1 _ f
      rw [zpow_zero, one_mul] at ey
      rw [asech_arsinh h0 h1.le]
      refine ⟨fy, (near_ulp Mathri.Real.subHom_arsinh (by norm_num) (by norm_num)
        (div_nonneg (Real.sqrt_nonneg _) h0.le) n ey).trans ?_⟩
      rw [e8]
      exact mul_le_mul_of_nonneg_right (by norm_num) (le_trans (by positivity) (ulp_ge _))
  · unfold asechF
    rw [ite_eq_left (by decide), ite_eq_right (by decide)]; decide +kernel
  · unfold asechF
    rw [ite_eq_right (by rw [lt_iff w0.1 hx, w0.2, h0]; exact lt_irrefl _), ite_eq_left ?_]
    · rfl
    · rcases zero_cases64 hx h0 with h | h <;> rw [h] <;> decide +kernel
  · have hnan : ExecFloat.Binary.isNaN (d64 0x7ff8000000000000) = true := sp64_isNaN_nan
    unfold asechF
    split_ifs with a1 a2 a3 a4 a5
    · exfalso
      rcases cases64 x with h | h | h | h
      · rw [lt_iff w0.1 h, w0.2] at a1; rw [lt_iff h w1.1, w1.2] at a2
        exact hx ⟨h, a1.le, a2.le⟩
      · rw [h] at a2; exact absurd a2 (by decide)
      · rw [h] at a1; exact absurd a1 (by decide)
      · exact lt_nan_right h a1
    · exfalso
      rcases cases64 x with h | h | h | h
      · rw [lt_iff w0.1 h, w0.2] at a1; rw [lt_iff h w1.1, w1.2] at a2
        exact hx ⟨h, a1.le, a2.le⟩
      · rw [h] at a2; exact absurd a2 (by decide)
      · rw [h] at a1; exact absurd a1 (by decide)
      · exact lt_nan_right h a1
    · exfalso
      have e : x = d64 0x3ff0000000000000 := by
        rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← sp64_bits, a4]; rfl
      exact hx (by rw [e, w1.2]; exact ⟨w1.1, by norm_num, le_rfl⟩)
    · exact hnan
    · exfalso
      have e : ExecFloat.Binary.toNatBits (d64 (absW x).toNat) = 0 := by rw [← sp64_bits, a5]; rfl
      have e2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
        rw [sp64_absW] at e
        rwa [toNatBits_ofNatBits_lt _ (by omega)] at e
      obtain ⟨f, z⟩ := zero_of_magword e2
      exact hx ⟨f, z.ge, by rw [z]; norm_num⟩
    · exact hnan

end Mathri.Special.Asech
