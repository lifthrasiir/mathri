/-
`mathri_atan2pif_p3`: binary32 `atan2pi` within `2^3` ulp on every pair of finite nonzero
inputs, in binary32 arithmetic with FMA: the general case of `mathri_atan2f_p2`
(`Mathri.Atan2.F32.P2.Fn`, within `2^2` ulp of `atan2`) times `RN(1/π)`
(`Mathri.Atanpi.Pn.atan2pfScaled_spec`), with no axiom, inside the exact special values of C23
F.10.1.5 (`Mathri.Atanpi.atan2pfG`).
-/
module

public import Mathri.Atanpi.F32.Atan2Tier
public import Mathri.Atan2.F32.P2.Gen

@[expose] public section

namespace Mathri.Atanpi.F32.P3.Atan2Gen

open Mathri.Atan2 Mathri.Atan2.Pn Mathri.Atanpi Mathri.Atanpi.Pn

theorem atan2pif_spec : Atan2piSpec32 (atan2pfG (atan2pfScaled (genF Mathri.Atan2.P2.tier.dF))) 3 :=
  atan2pfScaled_spec (N := 2) (M := 3) (by norm_num) (by norm_num)
    fun y x hy hx hy0 hx0 =>
      gen_spec Mathri.Atan2.F32.P2.Gen.approx (by decide) Mathri.Atan2.F32.P2.Pcs.pcs_ok hx hy
        hx0 hy0

def atan2pif_p3 : CertifiedAtan2pif where
  fn := atan2pifScaledFn (genIR Mathri.Atan2.P2.dIR) "mathri_atan2pif_p3"
  p := 3
  theorem_ := "Mathri.Atanpi.F32.P3.Atan2Gen.atan2pif_p3"
  sound := by
    rw [show (atan2pifScaledFn (genIR Mathri.Atan2.P2.dIR) _).run =
        atan2pfG (atan2pfScaled (genF Mathri.Atan2.P2.tier.dF)) from
      funext fun y => funext fun x =>
        atan2pifScaledFn_run (fun ux ax ay ρ =>
          genIR_eval _ (fun _ => rfl) Mathri.Atan2.P2.dIR_eval ux ax ay ρ) _ y x]
    exact atan2pif_spec

end Mathri.Atanpi.F32.P3.Atan2Gen
