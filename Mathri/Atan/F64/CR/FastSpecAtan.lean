/-
**The binary64 `atan` `cr` is correctly rounded** (`atan64CRF_spec`), given an accurate path `acc`
that is on `2^-27 ≤ |x| < 2^54`: on `|x| < 2^-27` it returns `x`, which is `RN(arctan x)`; from
`2^54` up `±RN(π/2)`, which is `RN(arctan x)`; between, the fast path's double-double around
`arctan |x|` (`K2(a)` for `a ≤ 1`, `π/2 - K2(1/a)` above) passes Ziv's test only when it rounds to
`RN(arctan |x|)`, and otherwise the answer is `acc`'s.
-/
module

public import Mathri.Atan.F64.CR.FastKer
public import Mathri.Atan.F64.CR.FastSpecOut
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Atan.F64.RedDivA
import Mathri.Atan.F64.RedDivS
import Mathri.Atan.F64.SpecWord
public import Mathri.Atan.Spec
import Mathri.Atan.F64.CoreW
import Mathri.Atan.F64.SpecKer
import Mathri.Atan.F64.SpecReal

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The core's contract, from `a64K2_spec`. -/
theorem a64K2_ok {W : A64CRWords} (hI : A64CRInst W) : A64K2OK W :=
  fun _ _ f1 f2 h0 h1 hl => a64K2_spec hI f1 f2 h0 h1 hl

/-- The fast path of `arctan` on the positive `a`, `2^-27 ≤ a < 2^54`. -/
theorem fk_atanF {W : A64CRWords} (hK : A64K2OK W) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 27 ≤ val a) (ha1 : val a < 2 ^ 54)
    (ht : (bits64 a).toNat < wOne64 + 1 → val a ≤ 1)
    (hf : ¬ (bits64 a).toNat < wOne64 + 1 → 1 < val a) :
    ZivIn (a64AtanF fm W a) (Real.arctan (val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨fz, vz⟩ := sp64_zero64
  unfold a64AtanF
  split_ifs with h
  · have h1 := ht h
    refine fk_zin_sum (fk_ker hK fa fz (by linarith only [ha0]) h1 (by rw [vz]; simp; positivity) hA
      (by rw [vz]; simp; positivity))
  · have h1 := hf h
    obtain ⟨fo, vo⟩ := wOne64_spec
    obtain ⟨fqh, fql, hq0, hq1, hql, hQ⟩ := a64DivS_spec67 (fm := fm) fo fz fa (by rw [vo])
      (by rw [vz, vo]; norm_num) (by linarith only [h1]) ha1.le
      (by rw [vo, le_div_iff₀ hA]; linarith only [ha1]) (by rw [vo]; exact h1.le)
    rw [vo, vz, add_zero] at hQ
    have hr : 0 < 1 / val a := by positivity
    have k := fk_ker hK fqh fql hq0 hq1 hql hr (by linarith only [hQ, hr])
    obtain ⟨f1, f2, h3, h4, h5, h6⟩ := sp64_PI2_ok
    have := fk_zin_sub k f1 f2 h3 h4 h5 h6 sp64_pi_ge (by linarith only [Real.pi_le_four])
    rwa [one_div, Real.arctan_inv_of_pos hA, sub_sub_cancel] at this

private theorem atan64CRF_ends (W : A64CRWords) (acc : BitVec 64 → Binary64) :
    AtanEnds64 (atan64CRF fm W acc) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h := sp64_nan_word hx
    unfold atan64CRF; rw [sp64_absW, ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    exact sp64_isNaN_nan
  · unfold atan64CRF; rw [sp64_absW, sp64_inf_val, sp64_sgn, sp64_inf_val]
    simp only [show 0x7ff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; rfl
  · unfold atan64CRF; rw [sp64_absW, sp64_ninf_val, sp64_sgn, sp64_ninf_val]
    simp only [show 0xfff0000000000000 % 2 ^ 63 = 0x7ff0000000000000 by norm_num]
    norm_num; exact sp64_neg_PI2h
  · have h := sp64_zero hx h0
    unfold atan64CRF; rw [sp64_absW, h]; norm_num

/-- **`atan` `cr` is correctly rounded**, given its accurate path on `2^-27 ≤ |x| < 2^54`. -/
theorem atan64CRF_spec {W : A64CRWords} (hI : A64CRInst W) {acc : BitVec 64 → Binary64}
    (hacc : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 27 ≤ |val x| → |val x| < 2 ^ 54 →
      Fin64 (acc (bits64 x)) ∧ val (acc (bits64 x)) = Model.roundAt fmt (Real.arctan (val x))) :
    AtanSpec64CR (atan64CRF fm W acc) := by
  refine ⟨fun x hx => ?_, atan64CRF_ends (fm := fm) W acc⟩
  have hfl := sp64_fin_lt hx
  unfold atan64CRF
  rw [sp64_absW, ite_eq_left_of_eq_true _ _ (eq_true (by omega))]
  split_ifs with h1 h2
  · -- tiny: `x`
    refine ⟨hx, ?_⟩
    have hs := sp64_abs_le_of hx (c := 0x3e40000000000000) (by norm_num) h2
    rw [sp64_wa_at, max_eq_left (by norm_num)] at hs
    by_cases h0 : val x = 0
    · rw [h0, Real.arctan_zero, roundAt_of_onGrid onGrid_zero]
    · exact (fk_rn_tiny (onGrid_val hx) h0 (fk_atan_small hs)).symm
  · -- main
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hlo : 1 / 2 ^ 27 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      rw [← sp64_wa_at]; exact sp64_le (by norm_num) (by omega)
    have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 2 ^ 54 := by
      rw [← sp64_wa_huge]; exact sp64_lt hn h1
    have hz := fk_atanF (fm := fm) (a64K2_ok hI) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
      (fun h => by
        rw [hb] at h; rw [va, ← sp64_wa_one]
        exact sp64_le hn (by unfold wOne64 at h ⊢; omega))
      (fun h => by
        rw [hb] at h
        have := sp64_le (by unfold wOne64; norm_num) (not_lt.1 h)
        rw [sp64_wa_one1] at this; rw [va]
        exact lt_of_lt_of_le (by norm_num) this)
    refine fk_sel (P := fun z => Fin64 z ∧ val z = Model.roundAt fmt (Real.arctan (val x))) hz
      (hacc x hx (by rw [hxa]; exact hlo) (by rw [hxa]; exact hhi)) (fun z fz vz => ?_)
    rw [va] at vz
    exact fk_odd_cr Real.arctan_neg hx hn fz vz
  · -- huge: `±RN(π/2)`
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have hw : 2 ^ 54 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      rw [← sp64_wa_huge]; exact sp64_le (by norm_num) (by omega)
    obtain ⟨e1, e2⟩ := sp64_atan_big hw
    refine fk_odd_cr Real.arctan_neg hx hn sp64_PI2h.1 (fk_rn_PI2 e1 ?_).symm
    linarith only [e2]

end Mathri.Atan
