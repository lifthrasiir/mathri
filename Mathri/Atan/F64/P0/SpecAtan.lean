/-
**The binary64 `atan_p0` is faithful** (`atan64F_faithful`), given the core's contract
`A64KerOK W`, with no axiom: on `|x| < 2^-27` it returns `x`, within `2^-53` relative of
`arctan x`; from `2^54` up `±RN(π/2)`, within `2^-53 + 2^-54` of `±arctan x`; between, `K(a)`
rounded (`a ≤ 1`) or `π/2 - K(1/a)` (`a > 1`), within `2^-54` relative before the last rounding.
-/
import Mathri.Atan.F64.P0.SpecKer
import Mathri.Atan.F64.P0.RedDivS
import Mathri.Atan.Spec

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Within `2^-53` relative: within an ulp. -/
theorem sp64_rel_ulp {z f : ℝ} (h : |z - f| ≤ |f| / 2 ^ 53) : |z - f| ≤ 2 ^ (0 : ℤ) * ulp f := by
  have := ulp_ge f
  rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at this
  rw [zpow_zero, one_mul]; linarith only [this, h]

/-- `|x|` below a word: below its value, or `2^-55` for a subnormal word. -/
theorem sp64_abs_le_of {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : |val x| ≤ max (wordAbs c) (1 / 2 ^ 55) := by
  by_cases h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 52
  · exact (sp64_sub h0).trans (le_max_right _ _)
  · exact (sp64_abs_lt hx hc h).le.trans (le_max_left _ _)

/-- `arctan` of the positive `a`, `2^-27 ≤ a < 2^54`. -/
theorem sp64_atanK {W : A64Words} (hK : A64KerOK W) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 27 ≤ val a) (ha1 : val a < 2 ^ 54)
    (ht : (bits64 a).toNat < wOne64 + 1 → val a ≤ 1)
    (hf : ¬ (bits64 a).toNat < wOne64 + 1 → 1 < val a) :
    Fin64 (a64AtanK W a) ∧ |val (a64AtanK W a) - Real.arctan (val a)| ≤
      ulp (Real.arctan (val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨fz, vz⟩ := sp64_zero64
  unfold a64AtanK
  split_ifs with h
  · have h1 := ht h
    have k := sp64_ker hK fa fz (by linarith only [ha0]) h1 (by rw [vz]; simp; positivity) hA
      (by rw [vz]; simp; positivity)
    exact sp64_out_sum k
  · have h1 := hf h
    obtain ⟨fo, vo⟩ := one64
    obtain ⟨fqh, fql, hq0, hq1, hql, hQ⟩ := a64DivS_spec fo fz fa (by rw [vo]) (by rw [vz, vo]; norm_num)
      (by linarith only [h1]) ha1.le (by rw [vo, le_div_iff₀ hA]; linarith only [ha1])
      (by rw [vo]; exact h1.le)
    rw [vo, vz, add_zero] at hQ
    have hr : 0 < 1 / val a := by positivity
    have k := sp64_ker hK fqh fql hq0 hq1 hql hr (by linarith only [hQ, hr])
    obtain ⟨f1, f2, h3, h4, h5, h6⟩ := sp64_PI2_ok
    have := sp64_out_sub k f1 f2 h3 h4 h5 h6 sp64_pi_ge
    rwa [one_div, Real.arctan_inv_of_pos hA, sub_sub_cancel] at this

/-- From `2^54` up: `RN(π/2)`. -/
theorem sp64_atan_huge {a : ℝ} (ha : 2 ^ 54 ≤ a) :
    |val (d64 wPI2h) - Real.arctan a| ≤ ulp (Real.arctan a) := by
  obtain ⟨h1, h2⟩ := sp64_atan_big ha
  have hp := sp64_pi2.2
  have hpi := Real.pi_gt_three
  have hu := ulp_ge_pow (v := Real.arctan a) (E := 0)
    (by rw [abs_of_pos (by linarith only [h1, hpi])]; norm_num; linarith only [h1, hpi])
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
  have hp' := abs_le.1 hp
  rw [abs_le]; constructor <;> linarith only [hp'.1, hp'.2, h1, h2, hu]

theorem sp64_inf_val : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64) =
    0x7ff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)

theorem sp64_ninf_val : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0xfff0000000000000 : Binary64) =
    0xfff0000000000000 := toNatBits_ofNatBits_lt _ (by norm_num)

theorem sp64_neg_PI2h : -(d64 wPI2h) = ExecFloat.Binary.ofNatBits 0xbff921fb54442d18 := by
  rw [← sp64_xor_neg, toNatBits_ofNatBits_lt _ (by unfold wPI2h; norm_num)]
  rfl

/-- `atan` on NaN, `±∞` and `±0`. -/
theorem atan64F_ends (W : A64Words) : AtanEnds64 (atan64F W) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    unfold atan64F; rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]; exact sp64_isNaN_nan
  · unfold atan64F; rw [sp64_absW, sp64_inf_val, sp64_sgn, sp64_inf_val]
    simp only [show 0x7ff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; rfl
  · unfold atan64F; rw [sp64_absW, sp64_ninf_val, sp64_sgn, sp64_ninf_val]
    simp only [show 0xfff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; exact sp64_neg_PI2h
  · have h := sp64_zero hx h0
    unfold atan64F; rw [sp64_absW, h]; norm_num

/-- **`atan_p0` is faithful**, given the core's contract, with no axiom. -/
theorem atan64F_faithful {W : A64Words} (hK : A64KerOK W) : AtanSpec64 (atan64F W) 0 := by
  refine ⟨fun x hx => ?_, atan64F_ends W⟩
  have hfl := sp64_fin_lt hx
  unfold atan64F
  rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  split_ifs with h1 h2
  · -- tiny: `x`
    refine ⟨hx, sp64_rel_ulp ?_⟩
    have := sp64_abs_le_of hx (c := 0x3e40000000000000) (by norm_num) h2
    rw [sp64_wa_at, max_eq_left (by norm_num)] at this
    exact sp64_atan_tiny this
  · -- main
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hm := sp64_atanK hK fa
      (by rw [va, ← sp64_wa_at]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← sp64_wa_huge]; exact sp64_lt hn h1)
      (fun h => by
        rw [hb] at h; rw [va, ← sp64_wa_one]
        exact sp64_le hn (by unfold wOne64 at h ⊢; omega))
      (fun h => by
        rw [hb] at h
        have := sp64_le (by unfold wOne64; norm_num) (not_lt.1 h)
        rw [sp64_wa_one1] at this; rw [va]
        exact lt_of_lt_of_le (by norm_num) this)
    rw [va] at hm
    exact sp64_odd Real.arctan_neg hx hn hm.1 hm.2
  · -- huge: `±RN(π/2)`
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    refine sp64_odd Real.arctan_neg hx hn sp64_PI2h.1 (sp64_atan_huge ?_)
    rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)

end Mathri.Atan
