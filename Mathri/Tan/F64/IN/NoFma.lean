/-
The binary64 `tan_in` without FMA: the program of `Mathri.Tan.t64InFn` with the fast path of the
correctly rounded `tan` without FMA (`Mathri.Tan.nfTanFastG`: Payne–Hanek from `2^-26` up, the pair
kernel and the quotient without FMA, within `2^-61·|tan x|`), and the test and step toward zero of
`tan_in` (`zStep`) in place of Ziv's test.
-/
module

public import Mathri.Tan.F64.TableRot
public import Mathri.Tan.F64.CR.NoFma
public import Mathri.Tan.F64.IN.Fn
public import Mathri.Tan.F64.IN.FastIR

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.NoFma Mathri.F64 Mathri.IR FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient kernel of `tan_in` without FMA (`wE112`). -/
def nfTanKerZIn (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 :=
  zStep (ExecFloat.Binary.ofNatBits wE112) (nfTanPairZ kp i rh rl).1 (nfTanPairZ kp i rh rl).2

/-- **The kernel of `tan_in` without FMA is a strict truncation or not finite.** -/
theorem nfTanKerZIn_ok {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64NfKerPOK kp) : TanNfKerG TruncOK (nfTanKerZIn kp) := by
  intro i K rh rl x hi frh frl hh hl hrh0 hr hred hS hC
  obtain ⟨fh, fl, hrel, hlr⟩ := nfTanPairZ_spec hk hi frh frl hh hl hrh0 hr hred hS hC
  obtain ⟨fE, vE⟩ := wE112_val
  exact tanZStepG_ok (e := 7 / 2 ^ 65) fh fl fE (by rw [vE]; norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hrel
    (hlr.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hS hC

/-- The kernel of `tan_in` without FMA as a program, in the context `[rl, rh, i, …]`: shared
`(sin, cos)` pair and one-division quotient without FMA, then the test and step (`wE112`). -/
def nfTanKerZInIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "tan from the sine and cosine pair without FMA, then the test and step toward zero.") <|
  .unpack (names := ["h", "l"]) (nfTanPairIR ws)
    (.call (ps := [.f64, .f64]) (params := ["h", "l"]) "tan_in_nf_step" .hot (zStepIR wE112)
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))

set_option maxRecDepth 100000 in
theorem nfTanKerZInIR_eval {ws : List (BitVec 64)} (hw : tabRot ws = true) :
    D1KerIR (nfTanKerZInIR ws) (nfTanKerZIn (c64FKPN true ws)) := by
  intro Γ i rh rl ρ
  simp only [nfTanKerZInIR, Exp.evalP, nfTanPairIR_eval hw, Env.pushT, List.reverseAux]
  refine (zStepIR_eval wE112 _).trans ?_
  simp only [Env.get, nfTanKerZIn]

set_option compiler.extract_closed false in
/-- The function without FMA, on the faithful family's table. -/
def nfT64InFn (name : String) : Fn1DI :=
  t64InFnG name (nfTanFastIR (kerCall "tan_in_nf_kernel" (nfTanKerZInIR Mathri.Sin.F64.TableData.T.ws)))
    (accTInCall _)

/-- **The binary64 `tan_in` without FMA** (axiom `Mathri.TMD.tan_in_tmd`). -/
theorem nfT64InFn_spec (name : String) : TanSpec64In (nfT64InFn name).run :=
  t64InFnG_spec (nfTanFastIR_eval (kerCall_eval _ (nfTanKerZInIR_eval T_rot)))
    (fun hx hlo => nfTanFastG_ok (fun _ h => truncOK_neg h)
      (nfTanKerZIn_ok (nfFKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)) hx hlo)
    (fun ρ _ hw hx hlo => accTInCall_eval _ ρ hw hx hlo) name

end Mathri.Tan
