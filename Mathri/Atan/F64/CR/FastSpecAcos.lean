/-
**The binary64 `acos` `cr` is correctly rounded** (`acos64CRF_spec`), given an accurate path
`acc` that is on `2^-55 ≤ |x| < 1`: on `|x| < 2^-55` it returns `RN(π/2)`, which is
`RN(arccos x)`; at `1` and `-1`, `0` and `RN(π)`; between, with `a = |x|`, the fast path's
double-double around `arccos x` (`π/2 ∓ K2(a/√(1 - a²))` below `RN(1/√2)`, and from it up
`K2(√(1 - a²)/a)` for `x > 0`, `π - K2(√(1 - a²)/a)` for `x < 0`) passes Ziv's test only when it
rounds to `RN(arccos x)`, and otherwise the answer is `acc`'s.
-/
module

public import Mathri.Atan.F64.CR.FastSpecAsin
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Atan.F64.SpecKer
import Mathri.Atan.F64.SpecReal

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The fast path of `arccos (±a)`, `2^-55 ≤ a < 1`, the sign by `neg`. -/
theorem fk_acosF {W : A64CRWords} (hK : A64K2OK W) {a : Binary64} (fa : Fin64 a)
    (ha0 : 1 / 2 ^ 55 ≤ val a) (ha1 : val a < 1)
    (ht : (bits64 a).toNat < wISq2 → val a ≤ 1592262918131443 / 2 ^ 51)
    (hf : ¬ (bits64 a).toNat < wISq2 → 6369051672525773 / 2 ^ 53 ≤ val a) (neg : Bool) :
    ZivIn (a64AcosF fm W a neg) (Real.arccos (if neg then -val a else val a)) := by
  have hA : 0 < val a := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨f1, f2, h3, h4, h5, h6⟩ := sp64_PI2_ok
  obtain ⟨g1, g2, g3, g4, g5, g6⟩ := sp64_PI_ok
  have hpi : 3 / 2 ≤ Real.pi := by linarith only [Real.pi_gt_three]
  have hp4 := Real.pi_le_four
  unfold a64AcosF
  split_ifs with h hn hn
  · have k := fk_klo (fm := fm) hK fa (le_trans (by norm_num) ha0) (ht h)
    rw [Real.arccos_neg, Real.arccos_eq_pi_div_two_sub_arcsin,
      Mathri.Real.arcsin_eq_atan_div hA.le ha1, show Real.pi - (Real.pi / 2 -
        Real.arctan (val a / √(1 - val a ^ 2))) = Real.pi / 2 + Real.arctan (val a / √(1 - val a ^ 2))
        by ring]
    exact fk_zin_add k f1 f2 h3 h4 h5 h6 sp64_pi_ge (by linarith only [hp4])
  · have k := fk_klo (fm := fm) hK fa (le_trans (by norm_num) ha0) (ht h)
    rw [Mathri.Real.arccos_eq_pi_div_two_sub hA.le ha1]
    exact fk_zin_sub k f1 f2 h3 h4 h5 h6 sp64_pi_ge (by linarith only [hp4])
  · have k := fk_khi (fm := fm) hK fa (hf h) ha1
    rw [Real.arccos_neg, Mathri.Real.arccos_eq_atan_div hA]
    exact fk_zin_sub k g1 g2 g3 g4 g5 g6 hpi hp4
  · have k := fk_khi (fm := fm) hK fa (hf h) ha1
    rw [Mathri.Real.arccos_eq_atan_div hA]
    exact fk_zin_sum k

/-- Below `2^-55`: `RN(arccos x) = RN(π/2)`. -/
private theorem fk_acos_tiny {x : ℝ} (h : |x| ≤ 1 / 2 ^ 55) :
    Model.roundAt fmt (Real.arccos x) = val (d64 wPI2h) := by
  have h26 : |x| ≤ 1 / 2 ^ 26 := h.trans (by norm_num)
  have ht := sp64_asin_tiny h26
  have hs := sp64_asin_small h26
  have h2 := abs_sub_abs_le_abs_sub (Real.arcsin x) x
  rw [abs_sub_comm] at ht
  have hb : |Real.arcsin x| ≤ 1 / 2 ^ 55 * (1 + 1 / 2 ^ 51) := by
    linarith only [h2, ht, hs, h]
  have hb' := abs_le.1 hb
  rw [Real.arccos_eq_pi_div_two_sub_arcsin]
  exact fk_rn_PI2 (by linarith only [hb'.2]) (by linarith only [hb'.1])

/-- Off `[-1, 1]` and on NaNs, a NaN. -/
private theorem acos64CRF_nan (W : A64CRWords) (acc : BitVec 64 → Binary64) :
    ArcNaN64 (acos64CRF fm W acc) := by
  intro x hx
  unfold acos64CRF
  rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`acos` `cr` is correctly rounded**, given its accurate path on `2^-55 ≤ |x| < 1`. -/
theorem acos64CRF_spec {W : A64CRWords} (hI : A64CRInst W) {acc : BitVec 64 → Binary64}
    (hacc : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 55 ≤ |val x| → |val x| < 1 →
      Fin64 (acc (bits64 x)) ∧ val (acc (bits64 x)) = Model.roundAt fmt (Real.arccos (val x))) :
    AcosSpec64CR (acos64CRF fm W acc) := by
  refine ⟨fun x hx hx1 => ?_, acos64CRF_nan (fm := fm) W acc⟩
  unfold acos64CRF
  rw [sp64_absW]
  split_ifs with h1 h2 h3 h4
  · -- tiny: `RN(π/2)`
    have := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h2
    rw [sp64_wa_ac, max_self] at this
    exact ⟨sp64_PI2h.1, (fk_acos_tiny this).symm⟩
  · -- main
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    obtain ⟨fa, ta, va, hxa⟩ := sp64_abs hx hn
    rw [sp64_absW] at fa ta va
    have hb : (bits64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).toNat =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by rw [sp64_bits, ta]
    have hlo : 1 / 2 ^ 55 ≤ wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
      rw [← sp64_wa_ac]; exact sp64_le (by norm_num) (by omega)
    have hhi : wordAbs (ExecFloat.Binary.toNatBits x % 2 ^ 63) < 1 := by
      rw [← sp64_wa_one]; exact sp64_lt hn h1
    have hz := fk_acosF (fm := fm) (a64K2_ok hI) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
      (fun h => by
        rw [hb] at h; rw [va, ← sp64_wa_isq1]
        exact sp64_le hn (by unfold wISq2 at h ⊢; omega))
      (fun h => by
        rw [hb] at h; rw [va, ← sp64_wa_isq]
        exact sp64_le (by unfold wISq2; norm_num) (not_lt.1 h))
      (!decide ((bits64 x).toNat < 2 ^ 63))
    refine fk_sel (P := fun z => Fin64 z ∧ val z = Model.roundAt fmt (Real.arccos (val x))) hz
      (hacc x hx (by rw [hxa]; exact hlo) (by rw [hxa]; exact hhi)) (fun z fz vz => ⟨fz, ?_⟩)
    show val z = _
    rw [vz, va, sp64_val_sign hx hn, sp64_bits]
    by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
    · rw [decide_eq_true hs, ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul]; rfl
    · rw [decide_eq_false hs, ite_eq_right_of_eq_false _ _ (eq_false hs), neg_one_mul]; rfl
  · -- `1`: `0`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_bits] at h4
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h4), one_mul,
      Real.arccos_one, roundAt_of_onGrid onGrid_zero]
    exact sp64_zero64
  · -- `-1`: `RN(π)`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_bits] at h4
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h4),
      neg_one_mul, Real.arccos_neg_one, fk_rn_PI]
    exact ⟨sp64_PIh.1, rfl⟩
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

end Mathri.Atan
