/-
**The binary64 `atan_p0` on the extended table is faithful** (`atan64XF_faithful`), with no axiom:
as `Mathri.Atan.atan64F_faithful`, with the table branch `Mathri.Atan.a64KerXB` on
`129/2048 ≤ a < 255` (`a64KerXB_spec`: within `2^-56` relative before the last rounding).
-/
module

public import Mathri.Atan.F64.P0.XFn
public import Mathri.Atan.F64.P0.SpecAtan
import Mathri.Atan.F64.P0.XKerF
import Mathri.Atan.F64.P0.Core
import Mathri.Atan.F64.RedDivS
import Mathri.Atan.F64.Comb
import Mathri.Atan.F64.SpecReal
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- From `wX255` up, `a ≥ 255`. -/
private theorem a64_x255_ge {x : Binary64} (fx : Fin64 x) (h0 : 1 / 2 ^ 56 ≤ val x)
    (h : ¬ (bits64 x).toNat < wX255) : 255 ≤ val x := by
  obtain ⟨-, hs, hv⟩ := a64_word_pos fx h0
  rw [F64.sp64_bits] at h
  rw [hv, ← wordAbs_wX255]
  rcases (show ExecFloat.Binary.toNatBits x = wX255 ∨ wX255 < ExecFloat.Binary.toNatBits x by
    omega) with e | e
  · rw [e]
  · exact (wordAbs_lt (by unfold wX255; norm_num) e).le

/-- `arctan` of the positive `a`, `2^-27 ≤ a < 2^54`. -/
private theorem sp64_atanX {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 27 ≤ val a) (ha1 : val a < 2 ^ 54) :
    Fin64 (a64AtanX fm W a) ∧ |val (a64AtanX fm W a) - Real.arctan (val a)| ≤
      ulp (Real.arctan (val a)) := by
  have hK : A64KerOK W := fun _ _ a b c d e => a64Ker_spec hI a b c d e
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  have h56 : 1 / 2 ^ 56 ≤ val a := le_trans (by norm_num) ha0
  obtain ⟨fz, vz⟩ := sp64_zero64
  unfold a64AtanX
  split_ifs with h hX
  · have h1 : val a ≤ 1 := (a64_tay_lt fa h56 h).le.trans (by norm_num)
    have k := sp64_ker hK fa fz h56 h1 (by rw [vz]; simp; positivity) hA
      (by rw [vz]; simp; positivity)
    exact sp64_out_sum k
  · obtain ⟨fH, fL, hs, hE, hA0⟩ := a64KerXB_spec (fm := fm) hI fa h56 h hX
    obtain ⟨f, v⟩ := a64Sum_spec fH fL hs
    exact ⟨f, v ▸ sp64_faith hA0 (by linarith only [hE, hA0])⟩
  · have h1 : 1 < val a := lt_of_lt_of_le (by norm_num) (a64_x255_ge fa h56 hX)
    obtain ⟨fo, vo⟩ := wOne64_spec
    obtain ⟨fqh, fql, hq0, hq1, hql, hQ⟩ := a64DivS_spec (fm := fm) fo fz fa (by rw [vo])
      (by rw [vz, vo]; norm_num) (by linarith only [h1]) ha1.le
      (by rw [vo, le_div_iff₀ hA]; linarith only [ha1]) (by rw [vo]; exact h1.le)
    rw [vo, vz, add_zero] at hQ
    have hr : 0 < 1 / val a := by positivity
    have k := sp64_ker hK fqh fql hq0 hq1 hql hr (by linarith only [hQ, hr])
    obtain ⟨f1, f2, h3, h4, h5, h6⟩ := sp64_PI2_ok
    have := sp64_out_sub k f1 f2 h3 h4 h5 h6 sp64_pi_ge
    rwa [one_div, Real.arctan_inv_of_pos hA, sub_sub_cancel] at this

/-- From `2^54` up: `RN(π/2)`. -/
private theorem sp64_atanX_huge {a : ℝ} (ha : 2 ^ 54 ≤ a) :
    |val (d64 wPI2h) - Real.arctan a| ≤ ulp (Real.arctan a) := by
  obtain ⟨h1, h2⟩ := sp64_atan_big ha
  have hp := sp64_pi2.2
  have hpi := Real.pi_gt_three
  have hu := ulp_ge_pow (v := Real.arctan a) (E := 0)
    (by rw [abs_of_pos (by linarith only [h1, hpi])]; norm_num; linarith only [h1, hpi])
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
  have hp' := abs_le.1 hp
  rw [abs_le]; constructor <;> linarith only [hp'.1, hp'.2, h1, h2, hu]

/-- `atan` on NaN, `±∞` and `±0`. -/
private theorem atan64XF_ends (W : A64Words) : AtanEnds64 (atan64XF fm W) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    unfold atan64XF; rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact sp64_isNaN_nan
  · unfold atan64XF; rw [sp64_absW, sp64_inf_val, sp64_sgn, sp64_inf_val]
    simp only [show 0x7ff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; rfl
  · unfold atan64XF; rw [sp64_absW, sp64_ninf_val, sp64_sgn, sp64_ninf_val]
    simp only [show 0xfff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; exact sp64_neg_PI2h
  · have h := sp64_zero hx h0
    unfold atan64XF; rw [sp64_absW, h]; norm_num

/-- **`atan_p0` on the extended table is faithful**, with no axiom. -/
theorem atan64XF_faithful {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) : AtanSpec64 (atan64XF fm W) 0 := by
  refine ⟨fun x hx => ?_, atan64XF_ends (fm := fm) W⟩
  have hfl := sp64_fin_lt hx
  unfold atan64XF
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
    have hm := sp64_atanX (fm := fm) hI fa
      (by rw [va, ← sp64_wa_at]; exact sp64_le (by norm_num) (by omega))
      (by rw [va, ← sp64_wa_huge]; exact sp64_lt hn h1)
    rw [va] at hm
    exact sp64_odd Real.arctan_neg hx hn hm.1 hm.2
  · -- huge: `±RN(π/2)`
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    refine sp64_odd Real.arctan_neg hx hn sp64_PI2h.1 (sp64_atanX_huge ?_)
    rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)

end Mathri.Atan
