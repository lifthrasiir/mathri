/-
The correctly rounded binary64 `sinpi`, `cospi` and `tanpi`. The program is the faithful one's
(`Mathri.Pi.ppIRG`) with two paths swapped:

* the rest of the main path: a correctly rounded kernel with Ziv's test; its result if finite,
  with the sign, else the accurate path on the word of `x`:
  * `sinpi`, `cospi`: the kernel `c64FKer` of `sin` at the entry `i` or `i + 64`, and `accCallP`
    (`Mathri.Pi.F64.CR.Acc`);
  * `tanpi`: the quotient kernel `tanKerZ` of `tan`, and `accCallTP`
    (`Mathri.Pi.F64.CR.AccTan`);
* below `2^-60`: `1` for `cospi` (`Mathri.Cos.roundAt_cos_tiny64`), the integer path `tinyCallP`
  (`Mathri.Pi.F64.CR.LinTiny`), `RN(πx)`, for `sinpi` and `tanpi`.

The exact points, the integers above `2^52` and NaN are the faithful program's. Under the axioms
`Mathri.TMD.sinpi_tmd`, `cospi_tmd`, `tanpi_tmd` and `pix_tmd` it meets `PiSpec64 _ _ none`.
-/
module

public import Mathri.Tan.F64.TableRot
public import Mathri.Pi.F64.Spec
public import Mathri.Pi.F64.CR.Acc
public import Mathri.Pi.F64.CR.AccTan
public import Mathri.Pi.F64.CR.LinTiny
import Mathri.Sin.F64.CR.FastKernelIR
import Mathri.Cos.F64.CR.Acc
public import Mathri.Tan.F64.CR.Fn

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.TMD FloatLib.Floats Formats.BinaryInterchange

/-! ## The program -/

/-- The correctly rounded kernel at `i` (`sinpi`) or `i + 64` (`cospi`). -/
def crKerG (ker : BitVec 32 → Binary64 → Binary64 → Binary64) (cos : Bool) (i : BitVec 32)
    (rh rl : Binary64) : Binary64 :=
  ker (if cos then i + 64#32 else i) rh rl

/-- The correctly rounded kernel of `sinpi` or `cospi` on a table. -/
def crKer (ws : List (BitVec 64)) (cos : Bool) : BitVec 32 → Binary64 → Binary64 → Binary64 :=
  crKerG (c64FKer ws) cos

/-- The kernel as a call of `sin_cr_kernel`, in the context `[rl, rh, i, …]`. -/
def crKerIR (ws : List (BitVec 64)) (cos : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  if cos then
    .call (ps := [.u32, .f64, .f64]) (params := ["i", "rh", "rl"]) "sin_cr_kernel" .hot (c64FKerIR ws (Γ := []))
      (.tcons (.iadd (v# 2) (.word 64#32))
        (.tcons (v# 1) (.tcons (v# 0) .tnil)))
  else kerCall "sin_cr_kernel" (c64FKerIR ws)

private theorem crKerIR_eval (ws : List (BitVec 64)) (cos : Bool) : D1KerIR (crKerIR ws cos) (crKer ws cos) := by
  intro Γ i rh rl ρ
  cases cos
  · exact kerCall_eval _ (c64FKerIR_eval ws) i rh rl ρ
  · simp only [crKerIR, crKer, crKerG, ite_true, Exp.evalP, Env.get, Env.pushT]
    exact c64FKerIR_eval ws _ rh rl .nil

/-- The accurate path on the word `ux`. -/
def accF (cos : Bool) (ux : BitVec 64) : Binary64 :=
  (accCallP cos []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux .nil)

/-- The rest of a correctly rounded main path of `fn`, on a kernel `kt` of the reduced `t` and an
accurate path `acc`: the kernel's result if finite, with the sign, else the accurate path. -/
def ppRestCRK (kt : BitVec 32 → Binary64 → Binary64) (fn : PiFn)
    (acc : BitVec 64 → Binary64) (ux : BitVec 64) (i : BitVec 32) (t : Binary64) : Binary64 :=
  let k := kt i t
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
      (0x7ff0000000000000#64).toNat then
    ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) ^^^ ppSgn fn ux).toNat)
  else acc ux

/-- The rest of the correctly rounded main path of `sinpi` or `cospi`. -/
def ppRestCR (ws : List (BitVec 64)) (cos : Bool) :=
  ppRestCRK (ppKt (crKer ws cos)) (ppFnOf cos) (accF cos)

/-- The context of the accurate path in the rest. -/
abbrev AccCtx : List Ty := .u64 :: .f64 :: .f64 :: .f64 :: RestCtx

/-- The rest of a correctly rounded main path of `fn`, in the context `RestCtx`, on a kernel
program `kerIR` and an accurate path `accIR` on the word on top of its context. -/
def ppRestCRIRK (kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64) (fn : PiFn)
    (accIR : Exp AccCtx .f64) : Exp RestCtx .f64 :=
  -- [rh, i, t, …]
  .note (.rem "t*pi/128 as a double-double rh + rl, then the correctly rounded kernel.") <|
  .let_ "rh" (.mul64 (v# 1) (.f64 wP1)) <|
  -- [rl, rh, i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ "rl" (.fma64 (v# 2) (.f64 wP2) (.fma64 (v# 2) (.f64 wP1) (.neg64 (v# 0)))) <|
  -- [k, rl, rh, i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ "k" kerIR <|
  .note (.rem "A finite k is decided: add the sign. Otherwise the kernel could not decide") <|
  .note (.rem "the rounding: take the accurate path.") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
    (.ofBits64 (.xor (.bits64 (v# 0)) (ppSgnIR fn (v# 12))))
    (.let_ "ux" (v# 12) accIR)

/-- The rest, in the context `RestCtx`. -/
def ppRestCRIR (ws : List (BitVec 64)) (cos : Bool) : Exp RestCtx .f64 :=
  ppRestCRIRK (crKerIR ws cos) (ppFnOf cos) (accCallP cos _)

theorem accCallP_top (cos : Bool) (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (w : BitVec 64)
    (ρ : Env Γ) : (accCallP cos Γ).evalP pool (.cons w ρ) = (accCallP cos []).evalP pool (.cons w .nil) := by
  rw [accCallP, accCallP, call_top, call_top]

set_option maxRecDepth 10000 in
private theorem ppRestCRIRK_ok {kerIR : {Γ : List Ty} → Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {ker : BitVec 32 → Binary64 → Binary64 → Binary64} (hk : D1KerIR kerIR ker) (fn : PiFn)
    {accIR : Exp AccCtx .f64} {acc : BitVec 64 → Binary64}
    (hacc : ∀ (w : BitVec 64) (ρ : Env (.f64 :: .f64 :: .f64 :: RestCtx)),
      accIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = acc w) :
    RestIROK (ppRestCRIRK kerIR fn accIR) (ppRestCRK (ppKt ker) fn acc) := by
  intro i t kf y a2 n2 h a ax ux x
  cases fn <;>
  · simp only [ppRestCRIRK, ppSgnIR, Exp.evalP, Env.get, decide_eq_true_eq]
    rw [hk, hacc]
    unfold ppRestCRK ppKt ppRL ppRH ppSgn
    rfl

private theorem ppRestCRIR_ok (ws : List (BitVec 64)) (cos : Bool) : RestIROK (ppRestCRIR ws cos) (ppRestCR ws cos) :=
  ppRestCRIRK_ok (crKerIR_eval ws cos) _ fun w ρ => accCallP_top cos _ w ρ

/-- The path below `2^-60`, on the word `ux` of `x`. -/
def ppTinyCR (cos : Bool) (x : Binary64) : Binary64 :=
  if cos then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
  else (tinyCallP []).evalP (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil)

/-- The path below `2^-60`, in the context `[ax, ux, x]`. -/
def ppTinyCRIR (cos : Bool) : Exp [.u64, .u64, .f64] .f64 :=
  if cos then .note (.rem "|x| < 2^-60: cospi(x) = 1.") (.f64 0x3ff0000000000000)
  else .note (.rem "|x| < 2^-60: pi*x, correctly rounded in integers.") <|
    .let_ "ux" (v# 1) (tinyCallP _)

theorem ppTinyCRIR_ok (cos : Bool) : TinyIROK (ppTinyCRIR cos) (ppTinyCR cos) := by
  intro x
  cases cos
  · simp only [ppTinyCRIR, ppTinyCR, Bool.false_eq_true, ite_false, Exp.evalP, Env.get]
    rw [tinyCallP, tinyCallP, call_top, call_top]
  · rfl

/-- The correctly rounded program. -/
def ppCRIR (ws : List (BitVec 64)) (cos : Bool) : Exp [.f64] .f64 :=
  ppIRG (ppFnOf cos) (ppMainIRG (ppFnOf cos) (ppRestCRIR ws cos)) (ppTinyCRIR cos)

/-- The function an instance names. -/
def ppCRFn (ws : List (BitVec 64)) (cos : Bool) (name : String) : Fn1D := ⟨name, ppCRIR ws cos⟩

/-- The function as a model. -/
def ppCRF (ws : List (BitVec 64)) (cos : Bool) : Binary64 → Binary64 :=
  ppFG (ppFnOf cos) (ppMainG (ppFnOf cos) (ppRestCR ws cos)) (ppTinyCR cos)

theorem ppCRFn_run (ws : List (BitVec 64)) (cos : Bool) (name : String) (x : Binary64) :
    (ppCRFn ws cos name).run x = ppCRF ws cos x :=
  ppIRG_run _ (ppRestCRIR_ok ws cos) (ppTinyCRIR_ok cos) name x

/-! ## `tanpi` -/

/-- The accurate path of `tanpi` on the word `ux`. -/
def accFT (ux : BitVec 64) : Binary64 :=
  (accCallTP []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux .nil)

/-- The rest of the correctly rounded main path of `tanpi`. -/
def ppTanRestCR (ws : List (BitVec 64)) :=
  ppRestCRK (ppKt (Mathri.Tan.tanKerZ (c64FKP ws))) .tan accFT

/-- The rest of the correctly rounded main path of `tanpi`, in the context `RestCtx`; the kernel is
the C function `tan_cr_kernel`. -/
def ppTanRestCRIR (ws : List (BitVec 64)) : Exp RestCtx .f64 :=
  ppRestCRIRK (kerCall "tan_cr_kernel" (Mathri.Tan.tanKerZIR ws)) .tan (accCallTP _)

private theorem ppTanRestCRIR_ok {ws : List (BitVec 64)} (hw : Mathri.Tan.tabRot ws = true) :
    RestIROK (ppTanRestCRIR ws) (ppTanRestCR ws) :=
  ppRestCRIRK_ok (kerCall_eval _ (Mathri.Tan.tanKerZIR_eval hw)) _ fun w ρ => accCallTP_top _ w ρ

/-- The correctly rounded program of `tanpi`. -/
def ppTanCRIR (ws : List (BitVec 64)) : Exp [.f64] .f64 :=
  ppIRG .tan (ppMainIRG .tan (ppTanRestCRIR ws)) (ppTinyCRIR false)

/-- The function an instance names. -/
def ppTanCRFn (ws : List (BitVec 64)) (name : String) : Fn1D := ⟨name, ppTanCRIR ws⟩

/-- The function as a model. -/
def ppTanCRF (ws : List (BitVec 64)) : Binary64 → Binary64 :=
  ppFG .tan (ppMainG .tan (ppTanRestCR ws)) (ppTinyCR false)

theorem ppTanCRFn_run {ws : List (BitVec 64)} (hw : Mathri.Tan.tabRot ws = true) (name : String)
    (x : Binary64) :
    (ppTanCRFn ws name).run x = ppTanCRF ws x :=
  ppIRG_run _ (ppTanRestCRIR_ok hw) (ppTinyCRIR_ok false) name x

end Mathri.Pi
