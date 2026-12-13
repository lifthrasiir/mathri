/-
**The binary64 `asin_p0` is faithful** (`asin64F_faithful`), given the core's contract
`A64KerOK W`, with no axiom: on `|x| < 2^-26` it returns `x`, within `2^-53` relative of
`arcsin x`; at `±1`, `±RN(π/2)`; between, `RN(K(a/√(1 - a²)))` below `RN(1/√2)` and
`π/2 - K(√(1 - a²)/a)` from it up, within `2^-54` relative before the last rounding.
-/
module

public import Mathri.Atan.F64.SpecLo
import Mathri.Atan.F64.SpecHi
public import Mathri.Atan.F64.P0.SpecAtan
import Mathri.Atan.F64.SpecReal

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `arcsin` of the positive `a`, `2^-26 ≤ a < 1`. -/
private theorem sp64_asinK {W : A64Words} (hK : A64KerOK W) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a < 1)
    (ht : (bits64 a).toNat < wISq2 → val a ≤ 1592262918131443 / 2 ^ 51)
    (hf : ¬ (bits64 a).toNat < wISq2 → 6369051672525773 / 2 ^ 53 ≤ val a) :
    Fin64 (a64AsinK fm W a) ∧ |val (a64AsinK fm W a) - Real.arcsin (val a)| ≤
      ulp (Real.arcsin (val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  unfold a64AsinK
  split_ifs with h
  · have k := sp64_klo (fm := fm) hK fa (le_trans (by norm_num) ha0) (ht h)
    rw [Mathri.Real.arcsin_eq_atan_div hA.le ha1]
    exact sp64_out_sum k
  · have k := sp64_khi (fm := fm) hK fa (hf h) ha1
    obtain ⟨f1, f2, h3, h4, h5, h6⟩ := sp64_PI2_ok
    rw [Mathri.Real.arcsin_eq_pi_div_two_sub hA]
    exact sp64_out_sub k f1 f2 h3 h4 h5 h6 sp64_pi_ge

/-- At `1`: `RN(π/2)`. -/
private theorem sp64_PI2h_ulp : |val (d64 wPI2h) - Real.pi / 2| ≤ ulp (Real.pi / 2) := by
  have hp := sp64_pi2.2
  have hpi := Real.pi_gt_three
  have hu := ulp_ge_pow (v := Real.pi / 2) (E := 0)
    (by rw [abs_of_pos (by linarith only [hpi])]; norm_num; linarith only [hpi])
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hu
  linarith only [hp, hu]

/-- Off `[-1, 1]` and on NaNs, a NaN. -/
private theorem asin64F_nan (W : A64Words) : ArcNaN64 (asin64F fm W) := by
  intro x hx
  unfold asin64F
  rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`asin_p0` is faithful**, given the core's contract, with no axiom. -/
theorem asin64F_faithful {W : A64Words} (hK : A64KerOK W) : AsinSpec64 (asin64F fm W) 0 := by
  refine ⟨fun x hx hx1 => ?_, asin64F_nan (fm := fm) W, fun x hx h0 => ?_⟩
  · unfold asin64F
    rw [sp64_absW]
    split_ifs with h1 h2 h3
    · -- tiny: `x`
      refine ⟨hx, sp64_rel_ulp ?_⟩
      have := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
      rw [sp64_wa_as, max_eq_left (by norm_num)] at this
      exact sp64_asin_tiny this
    · -- main
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, -⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa ta va
      have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
          ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
      have hm := sp64_asinK (fm := fm) hK fa
        (by rw [va, ← sp64_wa_as]; exact sp64_le (by norm_num) (by omega))
        (by rw [va, ← sp64_wa_one]; exact sp64_lt hn h1)
        (fun h => by
          rw [hb] at h; rw [va, ← sp64_wa_isq1]
          exact sp64_le hn (by unfold wISq2 at h ⊢; omega))
        (fun h => by
          rw [hb] at h; rw [va, ← sp64_wa_isq]
          exact sp64_le (by unfold wISq2; norm_num) (not_lt.1 h))
      rw [va] at hm
      exact sp64_odd Real.arcsin_neg hx hn hm.1 hm.2
    · -- `±1`: `±RN(π/2)`
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
      refine sp64_odd Real.arcsin_neg hx hn sp64_PI2h.1 ?_
      rw [he, sp64_wa_one, Real.arcsin_one]
      exact sp64_PI2h_ulp
    · exfalso
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
      have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
      rw [sp64_wa_one1, ← hv] at this
      exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)
  · have h := sp64_zero hx h0
    unfold asin64F wOne64; rw [sp64_absW, h]; norm_num

end Mathri.Atan
