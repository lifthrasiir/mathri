/-
**The binary64 `acospi_in` encloses `acospi x`** (`acospi64InFn_spec`), given an accurate path
whose ends enclose `acospi x` on `2^-55 ≤ |x| < 1` (`AcospiInAccSpec`; `IN.AcosGen` proves it of
the cold path under the axiom `Mathri.TMD.acospi_in_tmd`):

* `|x| < 2^-55`: `acospi x` lies within `2^-55` of `1/2`, below it for `x > 0` and above it for
  `x < 0`: `[1/2 - 2^-54, 1/2]`, `[1/2, 1/2 + 2^-53]`, and `[1/2, 1/2]` at `±0`;
* the main path: `acos`'s fast pair times `1/π` meets `ZivIn62` (`mulZ_ziv`, `ap_in_sel`), strict by
  `acospi_strict`;
* `1` and `-1`: `[+0, +0]` and `[1, 1]`.
-/
module

public import Mathri.Atanpi.F64.IN.AsinFn
public import Mathri.Atanpi.Spec64
import Mathri.Atanpi.F64.IN.Ends
import Mathri.Atanpi.F64.IN.Spec
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Atanpi.F64.IN.TMD
import Mathri.Atanpi.F64.CR.AcosSpec
import Mathri.Atanpi.F64.CR.Spec
import Mathri.Atan.F64.IN.Spec
import Mathri.Atan.F64.CR.SqSpec
import Mathri.Atan.F64.SpecReal
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.CoreW
import Mathri.F64.Interval
import Mathri.F64.EndsX
import Mathri.F64.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  _root_.Real

variable {fm : Bool}

set_option exponentiation.threshold 2000

/-- What `acospi_in` asks of its accurate path: on `2^-55 ≤ |x| < 1`, the ends from `c` and
`bits(c)` enclose `acospi x`. -/
def AcospiInAccSpec (acc : BitVec 64 → Binary64) : Prop :=
  ∀ x : Binary64, Fin64 x → 1 / 2 ^ 55 ≤ |val x| → |val x| < 1 →
    Fin64 (acc (bits64 x)) ∧
      Encl (endsSF (acc (bits64 x)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc (bits64 x))))).1
        (endsSF (acc (bits64 x)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acc (bits64 x))))).2
        (acospiR (val x))

/-- **An enclosure of `acospi x` is strict** on `2^-60 ≤ |x| < 1`. -/
theorem acospi_strict {lo hi : Binary64} {x : Binary64} (hx : Fin64 x)
    (hE : Encl lo hi (acospiR (val x))) (hlo : 1 / 2 ^ 60 ≤ |val x|) (h1 : |val x| < 1)
    (hA : 1 / 2 ^ 27 ≤ arccos (val x)) :
    EnclX lo hi (acospiR (val x)) := by
  have hp := pi_lt_d2
  have hp0 := pi_pos
  refine enclX_of_ne hE ?_ ?_
  · intro z hz e
    have := Mathri.TMD.acospi_in_tmd x hx hlo h1 z hz
    unfold acospiR at e
    rw [e, sub_self, abs_zero] at this
    exact absurd this (not_lt.2 (by positivity))
  · unfold acospiR
    rw [abs_of_nonneg (div_nonneg (arccos_nonneg _) hp0.le), le_div_iff₀ hp0, zpow_neg]
    nlinarith only [hA, hp]

/-- `1/2 ≤ v ≤ 1/2 + 2^-53`: `v` between them. -/
private theorem half_encl_up {v : ℝ} (h1 : 1 / 2 ≤ v) (h2 : v ≤ 1 / 2 + 1 / 2 ^ 53) :
    Encl (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) (ExecFloat.Binary.ofNatBits 0x3fe0000000000001) v := by
  have a := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  have b := of_decodes (w := 0x3fe0000000000001) (q := 1 / 2 + 1 / 2 ^ 53) (by decide +kernel)
  have hn : (ExecFloat.Binary.ofNatBits 0x3fe0000000000001 : Binary64) =
      ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits
        (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) + 1) := by
    rw [toNatBits_ofNatBits_lt _ (by norm_num)]
  obtain ⟨-, hnext⟩ := next_spec a.1 (by rw [a.2]; norm_num)
  refine ⟨.inr ⟨a.1, by rw [a.2]; push_cast; exact h1⟩, .inr ⟨b.1, by rw [b.2]; push_cast; exact h2⟩,
    fun z fz hl hg => ?_⟩
  rcases hl with hl | ⟨-, hl⟩
  · exact ninf_not_fin (hl ▸ a.1)
  rcases hg with hg | ⟨-, hg⟩
  · exact pinf_not_fin (hg ▸ b.1)
  have := (hnext z fz hl).2
  rw [← hn] at this
  exact absurd hg (not_lt.2 this)

/-- On `|x| ≤ 2^-55`: `|acospi x - 1/2| < 2^-55`, `acospi x - 1/2` of the sign of `-x`. -/
private theorem acospi_near_half {X : ℝ} (h : |X| ≤ 1 / 2 ^ 55) :
    acospiR X = 1 / 2 - arcsin X / π ∧ |arcsin X / π| < 1 / 2 ^ 55 := by
  have hs := sp64_asin_small (h.trans (by norm_num))
  have hp3 := pi_gt_three
  have hp : 0 < π := pi_pos
  refine ⟨?_, ?_⟩
  · unfold acospiR; rw [arccos_eq_pi_div_two_sub_arcsin]; field_simp
  · rw [abs_div, abs_of_pos hp, div_lt_iff₀ hp]
    nlinarith only [hs, h, hp3, abs_nonneg X]

/-- The tiny branch, `0 < |x| < 2^-55`. -/
private theorem acospi_in_tiny {x : Binary64} (hx : Fin64 x)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c80000000000000)
    (h0 : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0) :
    EnclX (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then (d64 wHalfD64, d64 wHalf64)
        else (d64 wHalf64, d64 wHalfU64)).1
      (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then (d64 wHalfD64, d64 wHalf64)
        else (d64 wHalf64, d64 wHalfU64)).2 (acospiR (val x)) := by
  have hle := sp64_abs_le_of hx (c := 0x3c80000000000000) (by norm_num) h2
  rw [sp64_wa_ac, max_self] at hle
  obtain ⟨e, hb⟩ := acospi_near_half hle
  have hb' := abs_lt.1 hb
  have hw := toNatBits_lt64 x
  -- `x ≠ 0` and its sign
  have hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63 → 0 < val x := fun hs => by
    by_cases hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
    · have hv := sp64_val_sign hx hn
      rw [ite_eq_left hs, one_mul] at hv
      rw [hv]; exact lt_of_lt_of_le (by unfold wordAbs; norm_num)
        (sp64_le (a := 2 ^ 52) (by norm_num) hn)
    · have ha := sub_abs (x := x) (by omega)
      have hsg := sub_sign (x := x) (by omega)
      rw [ite_eq_left hs, one_mul] at hsg
      rw [hsg, ha]
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) (by positivity)
  have hneg : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 → val x < 0 := fun hs => by
    by_cases hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63
    · have hv := sp64_val_sign hx hn
      rw [ite_eq_right hs, neg_one_mul] at hv
      rw [hv, neg_neg_iff_pos]; exact lt_of_lt_of_le (by unfold wordAbs; norm_num)
        (sp64_le (a := 2 ^ 52) (by norm_num) hn)
    · have ha := sub_abs (x := x) (by omega)
      have hsg := sub_sign (x := x) (by omega)
      rw [ite_eq_right hs, neg_one_mul] at hsg
      rw [hsg, ha, neg_neg_iff_pos]
      exact mul_pos (by exact_mod_cast Nat.pos_of_ne_zero h0) (by positivity)
  have hp := pi_pos
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left hs]
    have ha : 0 < arcsin (val x) / π := div_pos (arcsin_pos.2 (hpos hs)) hp
    have v1 : 1 / 2 - 1 / 2 ^ 54 < acospiR (val x) := by rw [e]; linarith only [hb'.2]
    have v2 : acospiR (val x) < 1 / 2 := by rw [e]; linarith only [ha]
    refine enclX_of_ne (half_encl v1.le v2.le) (half_ne v1 v2) ?_
    rw [abs_of_pos (by linarith only [v1])]
    exact le_trans (by rw [zpow_neg]; norm_num) v1.le
  · rw [ite_eq_right hs]
    have ha : arcsin (val x) / π < 0 := div_neg_of_neg_of_pos (arcsin_lt_zero.2 (hneg hs)) hp
    have v1 : 1 / 2 < acospiR (val x) := by rw [e]; linarith only [ha]
    have v2 : acospiR (val x) < 1 / 2 + 1 / 2 ^ 53 := by rw [e]; linarith only [hb'.1]
    refine enclX_of_ne (half_encl_up v1.le v2.le) ?_ ?_
    · refine ne_of_gap (a := 1 / 2) (E := -1) ?_ (by rw [zpow_neg]; norm_num) v1 ?_
      · have := onGrid_of_int 1 (-1) (by norm_num) (by norm_num)
        convert this using 1; norm_num
      · rw [show (-1 : ℤ) - 52 = -53 by norm_num, zpow_neg]; norm_num; linarith only [v2]
    · rw [abs_of_pos (by linarith only [v1])]
      exact le_trans (by rw [zpow_neg]; norm_num) v1.le

/-- The main path. -/
private theorem acospi_in_main {acc : BitVec 64 → Binary64}
    (hacc : AcospiInAccSpec acc) {x : Binary64} (hx : Fin64 x)
    (h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64)
    (h3 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c80000000000000) :
    EnclX (endsSF (acospi64InMainF fm acc x).1 (acospi64InMainF fm acc x).2).1
      (endsSF (acospi64InMainF fm acc x).1 (acospi64InMainF fm acc x).2).2 (acospiR (val x)) := by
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
  have hz2 := mulZ_ziv fm hz (le_trans (by norm_num) hT0) hT1
  rw [mul_one_div, show arccos (val x) / π = acospiR (val x) from rfl] at hz2
  have hp := pi_lt_d2
  have hp0 := pi_pos
  have hA : 0 ≤ acospiR (val x) := div_nonneg (arccos_nonneg _) hp0.le
  have hA0 : 1 / 2 ^ 55 ≤ |acospiR (val x)| := by
    rw [abs_of_nonneg hA]
    unfold acospiR
    rw [le_div_iff₀ hp0]
    nlinarith only [hT0, hp]
  have hA1 : |acospiR (val x)| ≤ 1100 := by
    rw [abs_of_nonneg hA]
    unfold acospiR
    rw [div_le_iff₀ hp0]
    nlinarith only [hT1, pi_gt_three]
  unfold acospi64InMainF
  rw [sp64_absW]
  exact acospi_strict hx (ap_in_sel hz2 hA0 hA1 (hacc x hx hlo' hhi').2)
    (le_trans (by norm_num) hlo') hhi' hT0

/-- **`acospi_in` encloses `acospi x` on finite inputs of `[-1, 1]`**, strictly. -/
private theorem acospi64InF_fin {acc : BitVec 64 → Binary64}
    (hacc : AcospiInAccSpec acc) {x : Binary64} (hx : Fin64 x) (hx1 : |val x| ≤ 1) :
    EnclX (acospi64InF fm acc x).1 (acospi64InF fm acc x).2 (acospiR (val x)) := by
  unfold acospi64InF
  rw [sp64_absW]
  have hw := toNatBits_lt64 x
  split_ifs with h1 h3 h0 h4 h2 h5
  · have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      have := congrArg BitVec.toNat h0
      rw [sp64_absW] at this; exact this
    have hv : val x = 0 := by
      rw [val_of_word_sub x (by omega), show ExecFloat.Binary.toNatBits x % 2 ^ 52 = 0 by omega]
      simp
    have e : acospiR (val x) = val (d64 wHalf64) := by
      rw [hv, fk_half.2]; unfold acospiR; rw [arccos_zero]; field_simp
    rw [e]; exact enclX_self fk_half.1
  · have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by rw [sp64_absW, h]; rfl))
    have h4' : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by simpa only [sp64_bits] using h4
    have := acospi_in_tiny hx h3 hz
    rwa [ite_eq_left h4'] at this
  · have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := fun h => h0 (BitVec.eq_of_toNat_eq (by rw [sp64_absW, h]; rfl))
    have h4' : ¬ ExecFloat.Binary.toNatBits x < 2 ^ 63 := by simpa only [sp64_bits] using h4
    have := acospi_in_tiny hx h3 hz
    rwa [ite_eq_right h4'] at this
  · exact acospi_in_main hacc hx h1 h3
  · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_bits] at h5
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_left_of_eq_true _ _ (eq_true h5), one_mul]
    unfold acospiR
    rw [arccos_one, zero_div]
    obtain ⟨f0, v0⟩ := sp64_zero64; rw [← v0]; exact enclX_self f0
  · have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 := by omega
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at he; omega
    rw [sp64_bits] at h5
    rw [sp64_val_sign hx hn, he, sp64_wa_one, ite_eq_right_of_eq_false _ _ (eq_false h5), neg_one_mul]
    unfold acospiR
    rw [arccos_neg_one, div_self pi_pos.ne']
    obtain ⟨f1, v1⟩ := wOne64_spec; rw [← v1]; exact enclX_self f1
  · exfalso
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by unfold wOne64 at h1; omega
    obtain ⟨-, -, -, hv⟩ := sp64_abs hx hn
    have := sp64_le (a := wOne64 + 1) (by unfold wOne64; norm_num) (not_lt.1 h2)
    rw [sp64_wa_one1, ← hv] at this
    exact absurd (lt_of_lt_of_le (by norm_num : (1 : ℝ) < 1 + 1 / 2 ^ 52) this) (not_lt.2 hx1)

/-- **`acospi_in` keeps `AcospiSpec64In`**, given its accurate path. -/
theorem acospi64InF_spec {acc : BitVec 64 → Binary64} (hacc : AcospiInAccSpec acc) :
    AcospiSpec64In (acospi64InF fm acc) := by
  refine ⟨fun x hx hx1 => acospi64InF_fin hacc hx hx1, fun x hx => ?_⟩
  unfold acospi64InF; rw [sp64_absW]
  have h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1 := fun h => hx (sp64_dom h)
  have h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 := fun h => h1 (by omega)
  rw [ite_eq_right_of_eq_false _ _ (eq_false h0), ite_eq_right_of_eq_false _ _ (eq_false h1)]
  exact ⟨sp64_isNaN_nan, sp64_isNaN_nan⟩

/-- **`acospi_in` as a program keeps `AcospiSpec64In`.** -/
theorem acospi64InFn_spec {acc : (Γ : List IR.Ty) → IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hir : ArcAccIR acc accF) (hacc : AcospiInAccSpec accF) (name : String) :
    AcospiSpec64In (acospi64InFn fm acc name).run := by
  rw [show (acospi64InFn fm acc name).run = acospi64InF fm accF from
    funext (acospi64InFn_run hir name)]
  exact acospi64InF_spec hacc

end Mathri.Atanpi
