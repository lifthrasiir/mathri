/-
**The correctly rounded binary64 `acospi`** (axiom `Mathri.TMD.acospi_tmd`): the model
`acospi64CRF` around the cold accurate path `acospiColdF` keeps `AcospiSpec64CR`
(`acospi64CRF_spec`).

* `|x| < 2^-55`: `acospi x` lies within `2^-55·2/(3·2)` of `1/2`, so it rounds to `1/2`;
* the fast path's pair, `acos`'s times `1/π`, meets Ziv's test at `40·2^-69` (`mulZ_ziv`); the cold
  path rounds right on `2^-55 ≤ |x| < 1` (`acospiAcc_spec`);
* `1` gives `+0`, `-1` gives `1`.
-/
module

public import Mathri.Atanpi.F64.CR.AsinFn
public import Mathri.Atanpi.Spec64
public import Mathri.Atan.F64.CR.AccInst
import Mathri.Atanpi.F64.AccSpecSin
import Mathri.Atanpi.F64.CR.Spec
import Mathri.Atanpi.F64.CR.TMD
import Mathri.Atanpi.F64.Ziv
import Mathri.Atan.F64.CR.SqSpec
import Mathri.Atan.F64.CR.FastSpecOut
import Mathri.Atan.F64.CR.FastSpecRound
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.F64.Bits
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real

variable {fm : Bool}

/-- **Ziv's test at `40·2^-69`, no sign.** -/
theorem ap_selU {k : Binary64 × Binary64} {y : ℝ} (hz : ZivInPi k y) {acc : BitVec 64 → Binary64}
    {x : Binary64} {P : Binary64 → Prop} (hacc : P (acc (bits64 x)))
    (hf : ∀ z : Binary64, Fin64 z → val z = Model.roundAt fmt y → P z) :
    P (ap64SelU k acc x) := by
  unfold ap64SelU
  by_cases hb : 0 < (bits64 (ap64Ziv k).1 ^^^ bits64 (ap64Ziv k).2).toNat
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hb)]; exact hacc
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hb)]
    have heq : k.1 + (k.2 - k.1 * d64 wEZ) = k.1 + (k.2 + k.1 * d64 wEZ) := fk_xor_eq hb
    obtain ⟨fh, fl, hy, hl, hlow, hy1⟩ := hz
    obtain ⟨fE, vE⟩ := fk_EZ
    obtain ⟨f, v⟩ := zivPi fh fl fE vE hy hl hlow hy1 (by rw [heq])
    exact hf _ f v

/-- `arccos v ≥ 2^-27` below `1 - 2^-53`. -/
theorem arccos_low27 {v : ℝ} (h0 : -1 ≤ v) (h1 : v ≤ 1 - 1 / 2 ^ 53) : 1 / 2 ^ 27 ≤ arccos v := by
  by_contra hlt
  rw [not_le] at hlt
  have hc := one_sub_sq_div_two_le_cos (x := arccos v)
  rw [cos_arccos h0 (by linarith only [h1])] at hc
  have hn := arccos_nonneg v
  have hsq : arccos v ^ 2 ≤ 1 / 2 ^ 27 * (1 / 2 ^ 27) := by
    rw [sq]; exact mul_le_mul hlt.le hlt.le hn (by norm_num)
  linarith only [hc, hsq, h1]

/-- `|X| ≤ 2^-55`: `acospi X` rounds to `1/2`. -/
theorem rn_acospi_tiny {X : ℝ} (h : |X| ≤ 1 / 2 ^ 55) : Model.roundAt fmt (acospiR X) = 1 / 2 := by
  have hg : OnGrid (1 / 2 : ℝ) := by
    have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
    convert this using 1; norm_num
  have hs := sp64_asin_small (h.trans (by norm_num))
  have hp3 := pi_gt_three
  have hp : 0 < π := pi_pos
  have e : acospiR X - 1 / 2 = -(arcsin X / π) := by
    unfold acospiR; rw [arccos_eq_pi_div_two_sub_arcsin]; field_simp; ring
  have hb : |arcsin X / π| < 1 / 2 ^ 55 := by
    rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    linarith only [hs, h, hp3]
  refine fk_rn_near hg (-2) (by norm_num) ?_
  rw [e, abs_neg, show (2 : ℝ) ^ ((-2 : ℤ) - 52) = 1 / 2 ^ 54 by norm_num]
  linarith only [hb]

/-- **The cold accurate path rounds right** on `2^-55 ≤ |x| < 1`. -/
theorem acospiColdF_spec {D : ArcAccData} (hI : ArcAccInst D) (hL : ArcLinOK D = true) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 55 ≤ |val x|) (hhi : |val x| < 1) :
    Fin64 (acospiColdF D (bits64 x)) ∧
      val (acospiColdF D (bits64 x)) = Model.roundAt fmt (acospiR (val x)) := by
  obtain ⟨hP, f, v⟩ := acospiAcc_spec hI hx hlo hhi
  rw [acospiColdF_acc hL (by rw [sp64_bits]; exact hP), sp64_bits]
  exact ⟨f, v⟩

private theorem acospi64CRF_nan (acc : BitVec 64 → Binary64) : ArcNaN64 (acospi64CRF fm acc) := by
  intro x hx
  unfold acospi64CRF; rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact sp64_isNaN_nan

/-- **`acospi` `cr` is correctly rounded**, given its accurate path on `2^-55 ≤ |x| < 1`. -/
theorem acospi64CRF_spec {acc : BitVec 64 → Binary64}
    (hacc : ∀ x : Binary64, Fin64 x → 1 / 2 ^ 55 ≤ |val x| → |val x| < 1 →
      Fin64 (acc (bits64 x)) ∧ val (acc (bits64 x)) = Model.roundAt fmt (acospiR (val x))) :
    AcospiSpec64CR (acospi64CRF fm acc) := by
  refine ⟨fun x hx hx1 => ?_, acospi64CRF_nan acc⟩
  unfold acospi64CRF; rw [sp64_absW]
  split_ifs with h1 h2 h3 h4
  · -- tiny: `1/2`
    have := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h2
    rw [sp64_wa_ac, max_self] at this
    exact ⟨fk_half.1, by rw [fk_half.2, rn_acospi_tiny this]⟩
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
    have hc : (0x3fe0000000000000#64).toNat = 0x3fe0000000000000 := rfl
    have hw : wordAbs 0x3fe0000000000000 = 1 / 2 := by unfold wordAbs; norm_num
    have hz := sqAcosCRF_ziv (fm := fm) fa (by rw [va]; exact hlo) (by rw [va]; exact hhi)
      (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_lt hn h)
      (fun h => by rw [hb, hc] at h; rw [va, ← hw]; exact sp64_le (by norm_num) (not_lt.1 h))
      (!decide ((bits64 x).toNat < 2 ^ 63))
    have e : (if (!decide ((bits64 x).toNat < 2 ^ 63)) = true then
        -val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))
        else val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))) = val x := by
      rw [va, sp64_val_sign hx hn, sp64_bits]
      by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
      · rw [decide_eq_true hs, ite_eq_left_of_eq_true _ _ (eq_true hs), one_mul]; rfl
      · rw [decide_eq_false hs, ite_eq_right_of_eq_false _ _ (eq_false hs), neg_one_mul]; rfl
    rw [e] at hz
    have hlo' : 1 / 2 ^ 55 ≤ |val x| := by rw [hxa]; exact hlo
    have hhi' : |val x| < 1 := by rw [hxa]; exact hhi
    have hv' := abs_le.1 (arc_word_lt1 hx hhi' hn)
    have hT0 := arccos_low27 (v := val x) (by linarith only [hv'.1]) hv'.2
    have hT1 : arccos (val x) ≤ 7 / 2 := by linarith only [arccos_le_pi (val x), pi_lt_d2]
    refine ap_selU (P := fun z => Fin64 z ∧ val z = Model.roundAt fmt (acospiR (val x)))
      (mulZ_ziv fm hz (le_trans (by norm_num) hT0) hT1) (hacc x hx hlo' hhi') (fun z fz vz => ?_)
    rw [mul_one_div] at vz
    exact ⟨fz, vz⟩
  · -- `1`: `+0`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_bits] at h4
    obtain ⟨fz, vz⟩ := sp64_zero64
    refine ⟨fz, ?_⟩
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h4), one_mul, vz]
    unfold acospiR
    rw [arccos_one, zero_div, roundAt_of_onGrid onGrid_zero]
  · -- `-1`: `1`
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_bits] at h4
    obtain ⟨fo, vo⟩ := wOne64_spec
    refine ⟨fo, ?_⟩
    have g : OnGrid (1 : ℝ) := by
      have := onGrid_of_int 1 0 (by norm_num) (by norm_num)
      convert this using 1; norm_num
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h4), neg_one_mul,
      vo]
    unfold acospiR
    rw [arccos_neg_one, div_self pi_pos.ne', roundAt_of_onGrid g]
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h3)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

end Mathri.Atanpi
