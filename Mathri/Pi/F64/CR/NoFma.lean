/-
The FMA-free variants of the correctly rounded binary64 `sinpi`, `cospi` and `tanpi`.

* `sinpi`, `cospi`: the program of `Mathri.Pi.F64.CR.Fn` with the double-double `t·π/128` computed
  without FMA (`ppnDD`, within `2^-71` relative) and the correctly rounded kernel of `sin` without
  FMA (`Mathri.NoFma.nfCRKer`, Ziv's test), which asks the reduction for `2^-69`; the accurate path
  when the test fails. Correctly rounded under the same axioms (`ppnCRFn_spec`).
* `tanpi`: the same double-double on the quotient kernel of `tan` without FMA
  (`Mathri.Tan.nfTanKerZ`, Ziv's test); the accurate path when the test fails (`ppnTanCRFn_spec`).
-/
module

public import Mathri.Tan.F64.TableRot
public import Mathri.Pi.F64.CR.Spec
public import Mathri.Pi.F64.NoFma.Red
public import Mathri.Sin.F64.CR.NoFma.FastKernelIR
public import Mathri.Tan.F64.CR.NoFma

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.TMD Mathri.NoFma FloatLib.Floats Formats.BinaryInterchange

set_option maxRecDepth 10000

/-! ## `sinpi` and `cospi` -/

/-- The context of the accurate path in the rest without FMA. -/
abbrev NAccCtx : List Ty := .u64 :: .f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: RestCtx

/-- The rest of a correctly rounded main path of `fn` without FMA, in the context `RestCtx`, on a
kernel program `kerIR` and an accurate path `accIR` on the word on top of its context. -/
def ppnRestCRIRK (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (fn : PiFn)
    (accIR : Exp NAccCtx .f64) : Exp RestCtx .f64 :=
  -- [p, i, t, …]
  .note (.rem "t*pi/128 as a double-double rh + rl without FMA: split both factors into high and") <|
  .note (.rem "low parts, so that the product of the high parts is exact.") <|
  .let_ "p" (.mul64 (hiIR (.f64 wP1) 27) (hiIR (v# 1) 26)) <|
  -- [l, p, i, t, …]
  .let_ "l" (.add64 (.add64 (.mul64 (hiIR (.f64 wP1) 27) (.sub64 (v# 2) (hiIR (v# 2) 26)))
      (.mul64 (.sub64 (.f64 wP1) (hiIR (.f64 wP1) 27)) (v# 2))) (.mul64 (v# 2) (.f64 wP2))) <|
  -- [i, l, p, i, t, …]
  .let_ "i" (v# 2) <|
  -- [rh, i, l, p, i, t, …]
  .let_ "rh" (.add64 (v# 2) (v# 1)) <|
  -- [rl, rh, i, l, p, i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ "rl" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) <|
  -- [k, rl, rh, i, l, p, i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ "k" kerIR <|
  .note (.rem "A finite k is decided: add the sign. Otherwise the kernel could not decide") <|
  .note (.rem "the rounding: take the accurate path.") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
    (.ofBits64 (.xor (.bits64 (v# 0)) (ppSgnIR fn (v# 15))))
    (.let_ "ux" (v# 15) accIR)

theorem ppnRestCRIRK_ok {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (fn : PiFn)
    {accIR : Exp NAccCtx .f64} {acc : BitVec 64 → Binary64}
    (hacc : ∀ (w : BitVec 64) (ρ : Env (.f64 :: .f64 :: .f64 :: .u32 :: .f64 :: .f64 :: RestCtx)),
      accIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = acc w) :
    RestIROK (ppnRestCRIRK kerIR fn accIR) (ppRestCRK (ppKtD ppnDD ker) fn acc) := by
  intro i t kf y a2 n2 h a ax ux x
  cases fn <;>
  · simp only [ppnRestCRIRK, ppSgnIR, hiIR, Exp.evalP, Env.get, decide_eq_true_eq]
    rw [hk, hacc]
    unfold ppRestCRK ppKtD ppnDD hi hiWord ppSgn
    rfl

/-- The correctly rounded kernel without FMA, as a call of `sin_nfcr_kernel` (at the entry `K + 64`
for `cospi`). -/
def nfcrKerIR (ws : List (BitVec 64)) (cos : Bool) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  if cos then Mathri.Cos.kerCallAt "sin_nfcr_kernel" (nfCRKerIR ws) 64#32
  else kerCall "sin_nfcr_kernel" (nfCRKerIR ws)

private theorem nfcrKerIR_eval (ws : List (BitVec 64)) (cos : Bool) :
    D1KerIR (nfcrKerIR ws cos) (crKerG (nfCRKer ws) cos) := by
  cases cos
  · exact kerCall_eval _ (nfCRKerIR_eval ws)
  · exact Mathri.Cos.kerCallAt_eval _ _ (nfCRKerIR_eval ws)

/-- The program of `sinpi` (`cos = false`) or `cospi` without FMA. -/
def ppnCRIR (ws : List (BitVec 64)) (cos : Bool) : Exp [.f64] .f64 :=
  ppIRG (ppFnOf cos)
    (ppMainIRG (ppFnOf cos) (ppnRestCRIRK (nfcrKerIR ws cos) (ppFnOf cos) (accCallP cos _)))
    (ppTinyCRIR cos)

/-- The function an instance names. -/
def ppnCRFn (ws : List (BitVec 64)) (cos : Bool) (name : String) : Fn1D := ⟨name, ppnCRIR ws cos⟩

/-- **The correctly rounded binary64 `sinpi` and `cospi` without FMA** (axioms
`Mathri.TMD.sinpi_tmd`, `cospi_tmd`, `pix_tmd`), on any table whose kernel without FMA keeps its
promise. -/
theorem ppnCRFn_spec {ws : List (BitVec 64)} (hok : NfCRKerOK (nfCRKer ws)) (cos : Bool)
    (name : String) : PiSpec64 (ppFnOf cos) (ppnCRFn ws cos name).run none := by
  have e : (ppnCRFn ws cos name).run = ppCRFD ppnDD (nfCRKer ws) cos :=
    funext (ppIRG_run _ (ppnRestCRIRK_ok (nfcrKerIR_eval ws cos) _ fun w ρ => accCallP_top cos _ w ρ)
      (ppTinyCRIR_ok cos) name)
  rw [e]
  have hd : PPDDOK ppnDD (1 / 2 ^ 69) (1 / 2 ^ 126) :=
    PPDDOK.mono @ppnDD_ok (by norm_num) (by norm_num)
  cases cos
  · exact ⟨fun x hx hn => ppCRFD_acc hd hok false hx (fun ⟨n, h⟩ => hn n h),
      fun x hx _ hN => ppFG_sin_int _ _ ppTinyCR_zero hx hN,
      fun x hx => ppFG_nan _ _ _ hx⟩
  · exact ⟨fun x hx hn => ppCRFD_acc hd hok true hx (fun ⟨n, h⟩ => hn n h),
      fun x hx _ hN => ppFG_cos_half _ _ hx hN,
      fun x hx => ppFG_nan _ _ _ hx⟩

/-! ## `tanpi` -/

/-- The program of `tanpi` without FMA: the quotient kernel of `tan` without FMA
(`Mathri.Tan.nfTanKerZ`, as the C function `tan_cr_nf_kernel`). -/
def ppnTanCRIR (ws : List (BitVec 64)) : Exp [.f64] .f64 :=
  ppIRG .tan (ppMainIRG .tan (ppnRestCRIRK (kerCall "tan_cr_nf_kernel" (Mathri.Tan.nfTanKerZIR ws))
    .tan (accCallTP _))) (ppTinyCRIR false)

/-- The function an instance names. -/
def ppnTanCRFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name, ppnTanCRIR ws⟩

/-- **The correctly rounded binary64 `tanpi` without FMA** (axioms `Mathri.TMD.tanpi_tmd`,
`pix_tmd`), on any table whose pair kernel without FMA keeps its promise. -/
theorem ppnTanCRFn_spec {ws : List (BitVec 64)} (hw : Mathri.Tan.tabRot ws = true)
    (hk : C64NfKerPOK (c64FKPN true ws)) (name : String) :
    PiSpec64 .tan (ppnTanCRFn ws name).run none :=
  ppTanCRFD_spec (PPDDOK.mono @ppnDD_ok (by norm_num) (by norm_num) : PPDDOK ppnDD (1 / 2 ^ 69) (1 / 2 ^ 126))
    (Mathri.Tan.nfTanKerZ_ok hk)
    (funext (ppIRG_run _ (ppnRestCRIRK_ok (kerCall_eval _ (Mathri.Tan.nfTanKerZIR_eval hw)) _
      fun w ρ => accCallTP_top _ w ρ) (ppTinyCRIR_ok false) name))

end Mathri.Pi
