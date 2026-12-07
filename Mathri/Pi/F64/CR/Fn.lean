/-
The correctly rounded binary64 `sinpi` and `cospi`. The program is the faithful one's
(`Mathri.Pi.ppIRG`) with two paths swapped:

* the rest of the main path: the correctly rounded kernel `c64FKer` with Ziv's test at the entry
  `i` (`sinpi`) or `i + 64` (`cospi`); its result if finite, with the sign, else the accurate path
  `accCallP` (`Mathri.Pi.F64.CR.Acc`) on the word of `x`;
* below `2^-60`: `1` for `cospi` (`Mathri.Cos.roundAt_cos_tiny64`), the integer path `tinyCallP`
  (`Mathri.Pi.F64.CR.LinTiny`) for `sinpi`.

The exact points, the integers above `2^52` and NaN are the faithful program's. Under the axioms
`Mathri.TMD.sinpi_tmd`, `cospi_tmd` and `pix_tmd` it meets `PiSpec64 _ _ none`.
-/
import Mathri.Pi.F64.Spec
import Mathri.Pi.F64.CR.Acc
import Mathri.Pi.F64.CR.LinTiny
import Mathri.Sin.F64.CR.FastKernelIR
import Mathri.Cos.F64.CR.Acc

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.IR Mathri.TMD FloatLib.Floats Formats.BinaryInterchange

/-! ## The program -/

/-- The correctly rounded kernel at `i` (`sinpi`) or `i + 64` (`cospi`). -/
def crKer (ws : List (BitVec 64)) (cos : Bool) (i : BitVec 32) (rh rl : Binary64) : Binary64 :=
  c64FKer ws (if cos then i + 64#32 else i) rh rl

/-- The kernel as a call of `sin_cr_kernel`, in the context `[rl, rh, i, …]`. -/
def crKerIR (ws : List (BitVec 64)) (cos : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  if cos then
    .call (ps := [.u32, .f64, .f64]) "sin_cr_kernel" .hot (c64FKerIR ws (Γ := []))
      (.tcons (.iadd (.var (.succ (.succ .zero))) (.word 64#32))
        (.tcons (.var (.succ .zero)) (.tcons (.var .zero) .tnil)))
  else kerCall "sin_cr_kernel" (c64FKerIR ws)

theorem crKerIR_eval (ws : List (BitVec 64)) (cos : Bool) : D1KerIR (crKerIR ws cos) (crKer ws cos) := by
  intro Γ i rh rl ρ
  cases cos
  · exact kerCall_eval _ (c64FKerIR_eval ws) i rh rl ρ
  · simp only [crKerIR, crKer, ite_true, Exp.evalP, Env.get, Env.pushT]
    exact c64FKerIR_eval ws _ rh rl .nil

/-- The accurate path on the word `ux`. -/
def accF (cos : Bool) (ux : BitVec 64) : Binary64 :=
  (accCallP cos []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux .nil)

/-- The rest of the correctly rounded main path, on an accurate path `acc`. -/
def ppRestCRG (ws : List (BitVec 64)) (cos : Bool) (acc : BitVec 64 → Binary64) (ux : BitVec 64)
    (i : BitVec 32) (t : Binary64) : Binary64 :=
  let k := crKer ws cos i (ppRH t) (ppRL t)
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) &&& 0x7fffffffffffffff#64).toNat <
      (0x7ff0000000000000#64).toNat then
    ExecFloat.Binary.ofNatBits
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits k) ^^^ ppSgn (ppFnOf cos) ux).toNat)
  else acc ux

/-- The rest of the correctly rounded main path. -/
def ppRestCR (ws : List (BitVec 64)) (cos : Bool) := ppRestCRG ws cos (accF cos)

/-- The context of the accurate path in the rest. -/
abbrev AccCtx : List Ty := .u64 :: .f64 :: .f64 :: .f64 :: RestCtx

/-- The rest of the correctly rounded main path, in the context `RestCtx`, on an accurate path
`accIR` on the word on top of its context. -/
def ppRestCRIRG (ws : List (BitVec 64)) (cos : Bool) (accIR : Exp AccCtx .f64) : Exp RestCtx .f64 :=
  -- [rh, i, t, …]
  .let_ (.mul64 (.var (.succ .zero)) (.f64 wP1)) <|
  -- [rl, rh, i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ (.fma64 (.var (.succ (.succ .zero))) (.f64 wP2) (.fma64 (.var (.succ (.succ .zero))) (.f64 wP1) (.neg64 (.var .zero)))) <|
  -- [k, rl, rh, i, t, kf, y, a2, n2, h, a, ax, ux, x]
  .let_ (crKerIR ws cos) <|
  .ite (.ult (.and (.bits64 (.var .zero)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
    (.ofBits64 (.xor (.bits64 (.var .zero)) (ppSgnIR (ppFnOf cos) (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))))))
    (.let_ (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))))))) accIR)

/-- The rest, in the context `RestCtx`. -/
def ppRestCRIR (ws : List (BitVec 64)) (cos : Bool) : Exp RestCtx .f64 := ppRestCRIRG ws cos (accCallP cos _)

theorem accCallP_top (cos : Bool) (pool : ℕ → FloatLib.Floats.Binary32) {Γ : List Ty} (w : BitVec 64)
    (ρ : Env Γ) : (accCallP cos Γ).evalP pool (.cons w ρ) = (accCallP cos []).evalP pool (.cons w .nil) := by
  rw [accCallP, accCallP, call_top, call_top]

set_option maxRecDepth 10000 in
theorem ppRestCRIRG_ok (ws : List (BitVec 64)) (cos : Bool) {accIR : Exp AccCtx .f64}
    {acc : BitVec 64 → Binary64}
    (hacc : ∀ (w : BitVec 64) (ρ : Env (.f64 :: .f64 :: .f64 :: RestCtx)),
      accIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = acc w) :
    RestIROK (ppRestCRIRG ws cos accIR) (ppRestCRG ws cos acc) := by
  intro i t kf y a2 n2 h a ax ux x
  cases cos <;>
  · simp only [ppRestCRIRG, ppFnOf, Bool.false_eq_true, ite_true, ite_false, ppSgnIR, Exp.evalP,
      Env.get, decide_eq_true_eq]
    rw [crKerIR_eval, hacc]
    unfold ppRestCRG ppRL ppRH ppSgn ppFnOf
    rfl

theorem ppRestCRIR_ok (ws : List (BitVec 64)) (cos : Bool) : RestIROK (ppRestCRIR ws cos) (ppRestCR ws cos) :=
  ppRestCRIRG_ok ws cos fun w ρ => accCallP_top cos _ w ρ

/-- The path below `2^-60`, on the word `ux` of `x`. -/
def ppTinyCR (cos : Bool) (x : Binary64) : Binary64 :=
  if cos then ExecFloat.Binary.ofNatBits 0x3ff0000000000000
  else (tinyCallP []).evalP (fun w => ExecFloat.Binary.ofNatBits w)
    (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) .nil)

/-- The path below `2^-60`, in the context `[ax, ux, x]`. -/
def ppTinyCRIR (cos : Bool) : Exp [.u64, .u64, .f64] .f64 :=
  if cos then .f64 0x3ff0000000000000 else .let_ (.var (.succ .zero)) (tinyCallP _)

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

end Mathri.Pi
