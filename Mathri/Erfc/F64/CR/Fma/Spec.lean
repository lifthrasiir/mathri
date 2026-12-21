/-
The binary64 `erfc_cr` with FMA keeps its promise in every rounding mode `m` (`ecfcF_round`), like
`Mathri.Erfc.ecfc_round`: the paths other than the fast path are those of `ecfc_round`, the fast
path's Ziv test is `cfFastF_spec`. On the axioms `Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`.
-/
module

public import Mathri.Erfc.F64.CR.Fma.Fn
public import Mathri.Erfc.F64.CR.Spec
public import Mathri.Erfc.F64.CR.Fma.SmallZiv
import Mathri.Erfc.F64.CR.AccRound
import Mathri.Erf.F64.Range
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Numerics
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (zivLb zivUb wTiny64 wBig64 wSmall64)

set_option exponentiation.threshold 2000

theorem csF_rounds (m : Mode) {x : Binary64} (hx : Fin64 x)
    (h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < crW55)
    (h1 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTiny64)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wBig64) (hx7 : val x < 7 / 16)
    (hd : EacDom (ExecFloat.Binary.toNatBits x)) :
    RoundsTo m x (csZF (eacAccR m) m x) := by
  unfold csZF
  dsimp only
  split_ifs with heq
  · have := csF_round m hx h1 h2 hx7 (eq_of_bits heq).symm
    exact small_rounds this.1 this.2 hx7.le
  · exact acc_rounds m hx h0 hd

theorem cfF_rounds (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h0 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < crW55)
    (h1 : w716 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wFast) (hd : EacDom (ExecFloat.Binary.toNatBits
      x)) :
    RoundsTo m x (cfZF (eacAccR m) m x) := by
  unfold cfZF
  dsimp only
  rw [axw_eq]
  split_ifs with heq
  · have := cfFastF_spec m hx rfl hpos h1 h2 (eq_of_bits heq).symm
    refine ⟨this.1, this.2, Or.inr ?_⟩
    rw [this.2]
    obtain ⟨-, -, -, -, -, -, hK, -, -, V, hV1, -, hVe⟩ := cfBigFM_spec m hx rfl hpos h1 h2
    refine round_ne0 m ?_
    rw [← hVe]
    have hz : (2 : ℝ) ^ (-((cfBigFM m F64.CR.FastData.words x
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))).1 >>> 8).toNat : ℤ) ≥
          2 ^ (-1013 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 8 * 2 ^ (-1013 : ℤ) := by norm_num
      _ ≤ _ := mul_le_mul hV1 hz (by positivity) (le_trans (by norm_num) hV1)
  · exact acc_rounds m hx h0 hd

theorem csZF_rounds : CsRounds csZF := @csF_rounds

theorem cfZF_rounds : CfRounds cfZF := @cfF_rounds

/-- **Every mode**: `erfc x` rounded in `m`, as `Mathri.CRMode64` asks. -/
theorem ecfcF_isRound (m : Mode) {x : Binary64} (hx : Fin64 x) :
    IsRound m (erfc (val x)) (ecfcFFn.runM m x) :=
  ecfcFn_isRound_of csZF_rounds cfZF_rounds ecfcFFn (fun m x => ecfcFFn_runM m x) m hx

/-- **Round-to-nearest**: `erfc x` correctly rounded, on the axioms `Mathri.TMD.erfc_tmd` and
`Mathri.TMD.erf_tmd`. -/
theorem ecfcF_spec : ErfcSpec64CR ecfcFFn.run :=
  ecfcFn_spec_of csZF_rounds cfZF_rounds ecfcFFn (fun m x => ecfcFFn_runM m x)

/-- **No run fails**, on the axioms `Mathri.TMD.erfc_tmd` and `Mathri.TMD.erf_tmd`. -/
theorem ecfcF_noFail (x : Binary64) : ecfcFFn.fails x = false :=
  ecfcFn_noFail_of ecfcFFn (fun x h => ecfcFG_fails _ _ x h) x

end Mathri.Erfc
