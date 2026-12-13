/-
**The binary64 `asin` `cr` is correctly rounded** (`asin64CRF_spec`), given an accurate path
`acc` that is on `2^-26 ≤ |x| < 1`: on `|x| < 2^-26` it returns `x`, which is `RN(arcsin x)`; at
`±1`, `±RN(π/2)`; between, the fast path's double-double around `arcsin |x|`
(`K2(a/√(1 - a²))` below `RN(1/√2)`, `π/2 - K2(√(1 - a²)/a)` from it up) passes Ziv's test only
when it rounds to `RN(arcsin |x|)`, and otherwise the answer is `acc`'s.
-/
module

public import Mathri.Atan.F64.CR.FastSpecAtan
public import Mathri.Atan.F64.CR.FastSpecLoHi
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Atan.F64.SpecKer
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The fast path of `arcsin` on the positive `a`, `2^-26 ≤ a < 1`. -/
theorem fk_asinF {W : A64CRWords} (hK : A64K2OK W) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 26 ≤ val a) (ha1 : val a < 1)
    (ht : (bits64 a).toNat < wISq2 → val a ≤ 1592262918131443 / 2 ^ 51)
    (hf : ¬ (bits64 a).toNat < wISq2 → 6369051672525773 / 2 ^ 53 ≤ val a) :
    ZivIn (a64AsinF fm W a) (Real.arcsin (val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  unfold a64AsinF
  split_ifs with h
  · have k := fk_klo (fm := fm) hK fa (le_trans (by norm_num) ha0) (ht h)
    rw [Mathri.Real.arcsin_eq_atan_div hA.le ha1]
    exact fk_zin_sum k
  · have k := fk_khi (fm := fm) hK fa (hf h) ha1
    obtain ⟨f1, f2, h3, h4, h5, h6⟩ := sp64_PI2_ok
    rw [Mathri.Real.arcsin_eq_pi_div_two_sub hA]
    exact fk_zin_sub k f1 f2 h3 h4 h5 h6 sp64_pi_ge (by linarith only [Real.pi_le_four])

/-- Off `[-1, 1]` and on NaNs, a NaN. -/
private theorem asin64CRF_nan (W : A64CRWords) (acc : BitVec 64 → Binary64) :
    ArcNaN64 (asin64CRF fm W acc) := by
  intro x hx
  unfold asin64CRF
  rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`asin` `cr` is correctly rounded**, given its accurate path on `2^-26 ≤ |x| < 1`. -/
theorem asin64CRF_spec {W : A64CRWords} (hI : A64CRInst W) {acc : BitVec 64 → Binary64}
    (hacc : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 26 ≤ |val x| → |val x| < 1 →
      Fin64 (acc (bits64 x)) ∧ val (acc (bits64 x)) = Model.roundAt fmt (Real.arcsin (val x))) :
    AsinSpec64CR (asin64CRF fm W acc) := by
  refine ⟨fun x hx hx1 => ?_, asin64CRF_nan (fm := fm) W acc, fun x hx h0 => ?_⟩
  · unfold asin64CRF
    rw [sp64_absW]
    split_ifs with h1 h2 h3
    · -- tiny: `x`
      refine ⟨hx, ?_⟩
      have hs := sp64_abs_le_of hx (c := 0x3e50000000000000) (by norm_num) h2
      rw [sp64_wa_as, max_eq_left (by norm_num)] at hs
      by_cases h0 : val x = 0
      · rw [h0, Real.arcsin_zero, roundAt_of_onGrid onGrid_zero]
      · exact (fk_rn_tiny (onGrid_val hx) h0 (fk_asin_small hs)).symm
    · -- main
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
      obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
      rw [sp64_absW] at fa ta va
      have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
          ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
      have hlo : 1 / 2 ^ 26 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
        rw [← sp64_wa_as]; exact sp64_le (by norm_num) (by omega)
      have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 1 := by
        rw [← sp64_wa_one]; exact sp64_lt hn h1
      have hz := fk_asinF (fm := fm) (a64K2_ok hI) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
        (fun h => by
          rw [hb] at h; rw [va, ← sp64_wa_isq1]
          exact sp64_le hn (by unfold wISq2 at h ⊢; omega))
        (fun h => by
          rw [hb] at h; rw [va, ← sp64_wa_isq]
          exact sp64_le (by unfold wISq2; norm_num) (not_lt.1 h))
      refine fk_sel (P := fun z => Fin64 z ∧ val z = Model.roundAt fmt (Real.arcsin (val x))) hz
        (hacc x hx (by rw [hxa]; exact hlo) (by rw [hxa]; exact hhi)) (fun z fz vz => ?_)
      rw [va] at vz
      exact fk_odd_cr Real.arcsin_neg hx hn fz vz
    · -- `±1`: `±RN(π/2)`
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
      refine fk_odd_cr Real.arcsin_neg hx hn sp64_PI2h.1 ?_
      rw [he, sp64_wa_one, Real.arcsin_one]
      exact (fk_rn_PI2 (by linarith only) (by linarith only)).symm
    · exfalso
      have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
      obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
      have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
      rw [sp64_wa_one1, ← hv] at this
      exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)
  · have h := sp64_zero hx h0
    unfold asin64CRF wOne64; rw [sp64_absW, h]; norm_num

end Mathri.Atan
