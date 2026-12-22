/-
The FMA-free `mathri_atan2pif_p13`: binary32 `atan2pi` within `2^13` ulp on every pair of finite
nonzero inputs in round-to-nearest, with no axiom: the general case of the FMA-free
`mathri_atan2f_p13` (`Mathri.Atan2.F32.P13.NoFma`, binary64 without FMA, rounded to binary32 by the
hardware's conversion: within `2^12` ulp of `atan2`) times `RN(1/π)` in binary32
(`Mathri.Atanpi.Pn.atan2pfScaled_spec`), inside the exact special values of C23 F.10.1.5.
-/
module

public import Mathri.Atanpi.F32.Atan2Tier
public import Mathri.Atan2.F32.NoFma.Fn
public import Mathri.Atan.F32.P13.NoFma.AtPoly
import Mathri.Atan2.F32.NoFma.Spec

@[expose] public section

namespace Mathri.Atanpi.F32.P13.Atan2NoFma

open Mathri.Atan2 Mathri.Atanpi Mathri.Atanpi.Pn Mathri.Atan.F32.P13.NoFma

theorem atan2pif_spec : Atan2piSpec32 (atan2pfG (atan2pfScaled (genFN AtPoly.atPoly))) 13 :=
  atan2pfScaled_spec (N := 12) (M := 13) (by norm_num) (by norm_num)
    fun y x hy hx hy0 hx0 =>
      Mathri.Atan2.NoFma.genN_spec AtPoly.ok (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (C := 4923897 / 2 ^ 73) (c := 26991656266 / 2 ^ 48)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        hx hy hx0 hy0

def atan2pif_p13 : CertifiedAtan2pif where
  fn := atan2pifScaledFn (genIRN AtPoly.atPolyIR) "mathri_atan2pif_p13"
  p := 13
  theorem_ := "Mathri.Atanpi.F32.P13.Atan2NoFma.atan2pif_p13"
  sound := by
    rw [show (atan2pifScaledFn (genIRN AtPoly.atPolyIR) _).run =
        atan2pfG (atan2pfScaled (genFN AtPoly.atPoly)) from
      funext fun y => funext fun x =>
        atan2pifScaledFn_run (fun ux ax ay ρ =>
          genIRN_eval _ (fun s ρ => AtPoly.atPolyIR_eval _ s ρ) ux ax ay ρ) _ y x]
    exact atan2pif_spec

end Mathri.Atanpi.F32.P13.Atan2NoFma
