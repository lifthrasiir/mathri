/-
**The binary64 `acosh_cr` is correctly rounded** (`acCRF_spec`), given its accurate path on
`x ≥ 1 + 2^-52` (`AcCRAccSpec`):

* `x = 1`: `+0`;
* `1 < x < 2^1022`: when the ends of Ziv's test are the same binary64, it is `RN(acosh x)`
  (`asZiv_spec` on `acCRArg_spec`); otherwise the accurate path;
* `x ≥ 2^1022`: the accurate path;
* `+∞`: `+∞`; every other input that is not a finite `x ≥ 1`: NaN (as `acosh_p0`).
-/
module

public import Mathri.Asinh.F64.CR.AcoshFastArg
public import Mathri.Asinh.F64.CR.AcoshLinPre
import Mathri.Asinh.F64.CR.Spec
public import Mathri.Asinh.F64.AcoshSpec
import Mathri.Asinh.F64.AcoshCore
import Mathri.Log.F64.CR.Spec

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

set_option maxRecDepth 20000 in
/-- **Ziv's test and the choice** on `1 + 2^-52 ≤ x < 2^1022`. -/
private theorem acCRSel_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : AcCRAccSpec acc) {x : Binary64} (hx : Fin64 x) (h1 : 1 + 1 / 2 ^ 52 ≤ val x)
    (h2 : val x < 2 ^ 1022)
    (hs : (F64.bits64 x).toNat < wBig.toNat → val x ≤ 2 ^ 25)
    (hb : ¬ (F64.bits64 x).toNat < wBig.toNat → 2 ^ 25 ≤ val x) :
    Fin64 (acCRSel (asZivN nf W (acCRArg nf x).2 (acCRArg nf x).1) acc x) ∧
      val (acCRSel (asZivN nf W (acCRArg nf x).2 (acCRArg nf x).1) acc x) =
        Model.roundAt fmt (Real.arcosh (val x)) := by
  unfold acCRSel
  split_ifs with hxor
  · exact hA x hx h1
  · have heq := eq_of_xor hxor
    obtain ⟨fc, fX, hlo, r1, r2⟩ := acCRArg_spec nf hx h1 h2 hs hb
    have hL := arcosh_ge h1
    have hℓ1 := asL_le (abs_logb2_normal fX hlo) (le_trans (by norm_num) hL) r1 r2
    exact asZivN_spec nf hI fX hlo fc (le_trans (by norm_num) hL) hℓ1 r2 r1 heq

set_option maxRecDepth 8000 in
/-- `acosh_cr` off its domain, on NaN and `+∞`. -/
private theorem acCRF_ends (nf : Bool) (W : L64Words) (acc : BitVec 64 → Binary64) :
    AcoshEnds64 (acCRF nf W acc) := by
  refine ⟨?_, fun x hx hi => ?_⟩
  · unfold acCRF Mathri.F64.inf64
    rw [sp64_bits, sp64_inf_val]; norm_num
  have hw := toNatBits_lt64 x
  unfold acCRF
  rw [sp64_bits]
  by_cases h1 : ExecFloat.Binary.toNatBits x < 0x7ff0000000000000
  · obtain ⟨fx, h0⟩ := acosh_pos_word h1
    have h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000000 := by
      by_contra h2
      exact hx ⟨fx, acosh_one_le fx h0 (by omega)⟩
    rw [ite_eq_left h1, ite_eq_left (by omega), ite_eq_left h2]; decide
  · rw [ite_eq_right h1]
    have h3 : ¬ ExecFloat.Binary.toNatBits x < 0x7ff0000000000001 := by
      intro h3
      apply hi
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, show ExecFloat.Binary.toNatBits x =
        0x7ff0000000000000 by omega]
      rfl
    rw [ite_eq_right h3]; decide

set_option maxRecDepth 8000 in
/-- **`acosh_cr` is correctly rounded**, given its accurate path. -/
private theorem acCRF_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {acc : BitVec 64 → Binary64}
    (hA : AcCRAccSpec acc) : AcoshSpec64CR (acCRF nf W acc) := by
  refine ⟨fun x hx h1 => ?_, acCRF_ends nf W acc⟩
  have hw := toNatBits_lt64 x
  have hp : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra hc
    have := (val_word_sign x hx).2.1 (by omega); linarith only [this, h1]
  have hfl := sp64_fin_lt hx
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 63 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt hp
  rw [hm] at hfl
  have hlo : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits x := by
    by_contra hc
    have := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).1 (by omega)
    rw [wa_one, abs_of_nonneg (by linarith only [h1])] at this
    linarith only [this, h1]
  unfold acCRF
  rw [sp64_bits, ite_eq_left (by omega), wHuge_toNat]
  by_cases h2 : ExecFloat.Binary.toNatBits x < 0x3ff0000000000001
  · -- `x = 1`: `+0`
    rw [ite_eq_left h2, ite_eq_right (by omega)]
    have he : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0x3ff0000000000000 := by omega
    have hv := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).2.1 he
    rw [wa_one, abs_of_nonneg (by linarith only [h1])] at hv
    obtain ⟨f0, v0⟩ := sp64_zero64
    refine ⟨f0, ?_⟩
    show val (d64 Mathri.F64.wZero64) = _
    rw [v0, hv, Real.arcosh_zero]
    exact (roundAt_of_onGrid onGrid_zero).symm
  · rw [ite_eq_right h2]
    have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by omega
    have va : val x = wordAbs (ExecFloat.Binary.toNatBits x) := by
      rw [sp64_val_sign hx hn, ite_eq_left hp, one_mul, hm]
    have hb : (F64.bits64 x).toNat = ExecFloat.Binary.toNatBits x := sp64_bits x
    have hx1 : 1 + 1 / 2 ^ 52 ≤ val x := by
      rw [va, ← wa_one1]; exact sp64_le (by norm_num) (by omega)
    split_ifs with h3
    · exact acCRSel_spec nf hI hA hx hx1
        (by rw [va, ← wa_huge]; exact sp64_lt (by omega) (by omega))
        (fun h => by
          rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le (by omega) h.le)
        (fun h => by
          rw [hb, wBig_toNat] at h; rw [va, ← wa_big]; exact sp64_le (by norm_num) (by omega))
    · exact hA x hx hx1

/-- **`acosh_cr` as a program is correctly rounded**, for an accurate path program that computes
`accF`. -/
theorem acCRFn_spec (nf : Bool) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {acc : (Γ : List Mathri.IR.Ty) → Mathri.IR.Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64}
    (hacc : AccIR64 acc accF) (hA : AcCRAccSpec accF) (name : String) :
    AcoshSpec64CR (acCRFn nf W acc name).run := by
  rw [show (acCRFn nf W acc name).run = acCRF nf W accF from funext (acCRFn_run nf W hacc name)]
  exact acCRF_spec nf hI hA

end Mathri.Asinh
