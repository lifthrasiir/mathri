/-
The binary64 `tan_in` without FMA: the program of `Mathri.Tan.t64InFn` with the fast path of the
correctly rounded `tan` without FMA (`Mathri.Tan.nfTanFastG`: Payne–Hanek from `2^-26` up, the pair
kernel and the quotient without FMA, within `2^-61·|tan x|`), and the test and step toward zero of
`tan_in` (`zStep`) in place of Ziv's test.
-/
module

public import Mathri.Tan.F64.CR.NoFma
public import Mathri.Tan.F64.IN.Fn
public import Mathri.Tan.F64.IN.FastIR

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.NoFma Mathri.F64 Mathri.IR FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-- The quotient kernel of `tan_in` without FMA. -/
def nfTanKerZIn (kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 :=
  zStep (ExecFloat.Binary.ofNatBits wE60) (nfTanPairZ kp i rh rl).1 (nfTanPairZ kp i rh rl).2

/-- **The kernel of `tan_in` without FMA is a strict truncation or not finite.** -/
theorem nfTanKerZIn_ok {kp : BitVec 32 → Binary64 → Binary64 → Binary64 × Binary64}
    (hk : C64NfKerPOK kp) : TanNfKerG TruncOK (nfTanKerZIn kp) := by
  intro i K rh rl x hi frh frl hh hl hrh0 hr hred hS hC
  obtain ⟨fh, fl, hrel, hlr⟩ := nfTanPairZ_spec hk hi frh frl hh hl hrh0 hr hred hS hC
  exact tanZStep_ok fh fl hrel hlr hS hC

/-- The kernel of `tan_in` without FMA as a program, in the context `[rl, rh, i, …]`:
`nfTanKerZIR` with the test and the step toward zero in place of Ziv's test. -/
def nfTanKerZInIR (ws : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  -- [sl, sh, rl, rh, i]
  .unpack (.call (ps := [.u32, .f64, .f64]) "sin_cr_nf_pair" .hot (nfFKPIR ws (Γ := []))
    (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil))))
  -- [cl, ch, sl, sh, rl, rh, i]
  (.unpack (Γ := .f64 :: .f64 :: .f64 :: .f64 :: .u32 :: Γ)
    (.call (ps := [.u32, .f64, .f64]) "sin_cr_nf_pair" .hot (nfFKPIR ws (Γ := []))
      (.tcons (.iadd (v# 4) (.word 64#32))
        (.tcons (v# 3) (.tcons (v# 2) .tnil))))
  -- q: [q, cl, ch, sl, sh, …]
  (.let_ (.div64 (v# 3) (v# 1))
  -- t: [t, q, cl, ch, sl, sh, …]
  (.let_ (resNIR true (v# 0) (v# 2) (v# 4))
  -- t2: [t2, t, q, cl, ch, sl, sh, …]
  (.let_ (fnmaNIR true (v# 1) (v# 2) (.add64 (v# 0) (v# 4)))
    (.call (ps := [.f64, .f64]) "tan_in_step" .hot (zStepIR wE60)
      (.tcons (v# 2)
        (.tcons (.div64 (v# 0) (.add64 (v# 4)
          (v# 3))) .tnil)))))))

set_option maxRecDepth 10000 in
theorem nfTanKerZInIR_eval (ws : List (BitVec 64)) :
    D1KerIR (nfTanKerZInIR ws) (nfTanKerZIn (c64FKPN true ws)) := by
  intro Γ i rh rl ρ
  simp only [nfTanKerZInIR, Exp.evalP, resNIR, fnmaNIR, ↓reduceIte, Env.pushT, List.reverseAux,
    Env.get, nfFKPIR_eval, dkPCall_eval]
  refine (zStepIR_eval _ _).trans ?_
  simp only [Env.get, nfTanKerZIn, nfTanPairZ, tanQN, resN, fnmaN, ↓reduceIte]

set_option compiler.extract_closed false in
/-- The function without FMA, on the faithful family's table. -/
def nfT64InFn (name : String) : Fn1DI :=
  t64InFnG name (nfTanFastIR (kerCall "tan_in_nf_kernel" (nfTanKerZInIR Mathri.Sin.F64.TableData.T.ws)))
    (accTInCall _)

/-- **The binary64 `tan_in` without FMA** (axiom `Mathri.TMD.tan_in_tmd`). -/
theorem nfT64InFn_spec (name : String) : TanSpec64In (nfT64InFn name).run :=
  t64InFnG_spec (nfTanFastIR_eval (kerCall_eval _ (nfTanKerZInIR_eval _)))
    (fun hx hlo => nfTanFastG_ok (fun _ h => truncOK_neg h)
      (nfTanKerZIn_ok (nfFKP_ok Mathri.Sin.F64.TableData.T_ok d1TabCR_ok)) hx hlo)
    (fun ρ _ hw hx hlo => accTInCall_eval _ ρ hw hx hlo) name

end Mathri.Tan
