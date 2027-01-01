/-
`mathri_sinpif_p11` and `mathri_cospif_p11`, within `2^11` ulps, in round-to-nearest for scalar code on
targets with FMA: a quadratic in each row of the table of `cr` (`Mathri.Pi.F32.RowLow`).
-/
module

public import Mathri.Pi.F32.AnyRow.LowKer
public import Mathri.Pi.F32.P0.WideInst
public import Mathri.Pi.Promise
import Mathri.Pi.F32.AnyRow.P0Spec

@[expose] public section

namespace Mathri.Pi.F32.P11.Inst

open Mathri.Pi Mathri.Pi.AnyRow

def sinpif_p11 : CertifiedPi32 where
  which := .sin
  fn := ⟨"mathri_sinpif_p11", arIR .sin (.rn 0x48400000 3) kSin2 false none (hiOf .sin) P0.WideInst.sinpif_p0.fn "sinpif_p11_slow"⟩
  p := some 11
  theorem_ := "Mathri.Pi.F32.P11.Inst.sinpif_p11"
  sound := by
    rw [lowRow_run]
    exact sinG (Q := fun y v => Acc32 (some 11) y v) rn_sRed_sin (piSpec32_weaken (w := .sin) (a := .p 0) (b := .p 11) P0.WideInst.sinpif_p0.sound (by decide)) (sin_main_low (f := k2) rfl k2_low rn_sRed_sin)
      (sin_tiny_rn (by norm_num))

def cospif_p11 : CertifiedPi32 where
  which := .cos
  fn := ⟨"mathri_cospif_p11", arIR .cos (.rn 0x48400020 3) kSin2 false none (hiOf .cos) P0.WideInst.cospif_p0.fn "cospif_p11_slow"⟩
  p := some 11
  theorem_ := "Mathri.Pi.F32.P11.Inst.cospif_p11"
  sound := by
    rw [lowRow_run]
    exact cosG (Q := fun y v => Acc32 (some 11) y v) rn_sRed_cos (piSpec32_weaken (w := .cos) (a := .p 0) (b := .p 11) P0.WideInst.cospif_p0.sound (by decide)) (acc_one _ rfl) (cos_main_low (f := k2) rfl k2_low rn_sRed_cos)
      (cos_tiny_rn (by norm_num))

end Mathri.Pi.F32.P11.Inst
