/-
The correctly rounded binary64 `atan2` in two stages, with FMA and without (`…NoFma`): `mathri_atan2_cr`,
the first stage `Mathri.Atan2.atan2ZK` on the rows of `Mathri.Atan2.F64.CR.ZData` in the frame of
`Mathri.Atan2.z2CrFn`. The program of `Mathri.Atan2.F64.CR.Inst` (axiom `Mathri.TMD.atan2_tmd`) takes the
inputs the rounding test rejects and those outside the frame, but for the far quotients (`rest`), in a
cold function; `atan2_crV`, for the lanes of a vector, and the FMA-free program have the latter inline.
As that program, it can fail: `exact` rests on no axiom.
-/
module

public import Mathri.Atan2.F64.CR.Inst
public import Mathri.Atan2.F64.CR.ZFrame
public import Mathri.Atan2.F64.Far
import Mathri.Atan2.F64.CR.FarFails
public import Mathri.Atan2.F64.CR.ZData
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.CR.FastInst
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan2.F64.CR.ZInst

open Mathri.IR Mathri.F64 Mathri.Atan2 Mathri.Atan FloatLib.Floats
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- The tables of `atan2`: the rows, and `0`, `±π/2`, `±π` by `|y| > |x|`, `x < 0`, `y < 0` (bits 0,
1, 2 of the index) as double-doubles. -/
def W : Z2W where
  T := ZData.T
  wC := [0x0000000000000000#64, 0x3ff921fb54442d18#64, 0x400921fb54442d18#64, 0x3ff921fb54442d18#64,
    0x0000000000000000#64, 0xbff921fb54442d18#64, 0xc00921fb54442d18#64, 0xbff921fb54442d18#64]
  wCl := [0x0000000000000000#64, 0x3c91a62633145c07#64, 0x3ca1a62633145c07#64, 0x3c91a62633145c07#64,
    0x0000000000000000#64, 0xbc91a62633145c07#64, 0xbca1a62633145c07#64, 0xbc91a62633145c07#64]

private theorem c0 : Z2C 1 (d64 0) (d64 0) 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [Rat.cast_zero] at v
  exact ⟨f, f, Or.inl ⟨v, v, rfl⟩⟩

private theorem c1 : Z2C 1 (d64 wPI2h) (d64 wPI2l) (Real.pi / 2) := by
  refine ⟨sp64_PI2h.1, sp64_PI2l.1, Or.inr ⟨sp64_pi2.1, ?_, ?_, ?_⟩⟩
  · rw [sp64_PI2l.2, abs_of_pos (by norm_num)]; norm_num
  · rw [sp64_PI2h.2, abs_of_pos (by norm_num)]; norm_num
  · rw [sp64_PI2h.2, abs_of_pos (by norm_num)]; norm_num

private theorem c2 : Z2C 1 (d64 wPIh) (d64 wPIl) Real.pi := by
  refine ⟨sp64_PIh.1, sp64_PIl.1, Or.inr ⟨sp64_pi.1, ?_, ?_, ?_⟩⟩
  · rw [sp64_PIl.2, abs_of_pos (by norm_num)]; norm_num
  · rw [sp64_PIh.2, abs_of_pos (by norm_num)]; norm_num
  · rw [sp64_PIh.2, abs_of_pos (by norm_num)]; norm_num

private theorem con (nx ny gt : Bool) : Z2C 1 (d64 (W.wC.getD (z2q nx ny gt) 0).toNat)
    (d64 (W.wCl.getD (z2q nx ny gt) 0).toNat) (z2Cs 1 nx ny gt) := by
  have n1 := c1.neg (w := wPI2h) (wl := wPI2l) (by unfold wPI2h; norm_num) (by unfold wPI2l; norm_num)
  have n2 := c2.neg (w := wPIh) (wl := wPIl) (by unfold wPIh; norm_num) (by unfold wPIl; norm_num)
  unfold z2Cs
  cases nx <;> cases ny <;> cases gt <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, one_mul, mul_zero, neg_one_mul]
  · exact c0
  · exact c1
  · exact c0
  · exact n1
  · exact c2
  · exact c1
  · exact n2
  · exact n1

theorem inst : Z2Inst W 1 where
  κ0 := by norm_num
  κ1 := le_rfl
  len := ZData.len
  row := fun _ hj => ZData.rows hj
  lenC := rfl
  lenCl := rfl
  con := con

private theorem coef : Z2Coef Mathri.Atan.F64.CR.FastData.W 1 where
  c3 := by rw [Z2Cf, one_mul]; exact Mathri.Atan.F64.CR.FastData.inst.c3
  c5 := by rw [Z2Cf, one_mul]; exact Mathri.Atan.F64.CR.FastData.inst.c5
  c7 := by rw [Z2Cf, one_mul]; exact Mathri.Atan.F64.CR.FastData.inst.c7
  c9 := by rw [Z2Cf, one_mul]; exact Mathri.Atan.F64.CR.FastData.inst.c9

theorem ker (fm : Bool) : Z2KerOK 1 (atan2ZK Mathri.Atan.F64.CR.FastData.W fm) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hA => atan2ZK_spec coef fm hA

theorem kfail (fm : Bool) (Γ : List Ty) :
    (atan2ZKIR Mathri.Atan.F64.CR.FastData.W fm (Γ := Γ)).hasFail = false := by
  cases fm <;> rfl

/-- The far quotients, and `Mathri.Atan2.F64.CR.Inst` inline for the rest. -/
def rest (fm : Bool) : Exp Flat .f64 :=
  farIR wPI2h wPIh a2TinyIR (Inst.fn fm).body (if fm then "atan2_rest" else "atan2_rest_nf")

theorem rest_run (fm : Bool) (y x : Binary64) :
    (rest fm).eval (flatEnv y x) = (Inst.fn fm).run y x :=
  farIR_atan2 (a2TinyIR_ok _) (a2TailCRIR_ok _ _ Inst.accWBody) _ _ y x

theorem rest_fails (fm : Bool) (y x : Binary64) :
    (rest fm).failsP (fun w => ExecFloat.Binary.ofNatBits w) (flatEnv y x) =
      (Inst.fn fm).fails y x :=
  farIR_fails (tnB := fun _ _ => false) (fun _ _ _ => Inst.tiny_nf _)
    (fun y x => atan2Fn_fails Inst.tiny_nf (a2TailCRIR_fails _ _ Inst.accWBody Inst.accWBody_nf) _ y x) _ y x

/-- The two-stage function; `inl` for the lanes of a vector (`Mathri.Atan2.z2CrFn`). -/
def fn (fm inl : Bool) : Fn2D :=
  z2CrFn W (atan2ZKIR Mathri.Atan.F64.CR.FastData.W fm) fm inl (rest fm)
    (if fm then "atan2_slow" else "atan2_slow_nf") "mathri_atan2_cr"

theorem nofail (fm inl : Bool) (y x : Binary64) : (fn fm inl).fails y x = false :=
  z2Cr_nofail inst (atan2ZKIR_ok _ fm) (kfail fm) (ker fm) fm inl (rest_run fm) (rest_fails fm) _ _
    (Inst.cert fm "").noFail y x

theorem exact_ {fm inl : Bool} {y x : Binary64} (hf : (fn fm inl).fails y x = false) (hy : Fin64 y)
    (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    Fin64 ((fn fm inl).run y x) ∧
      val ((fn fm inl).run y x) = Formats.BinaryInterchange.Model.roundAt fmt (atan2R (val y) (val x)) := by
  have := z2Cr_exact inst (atan2ZKIR_ok _ fm) (kfail fm) (ker fm) fm inl (rest_run fm) (rest_fails fm) _ _
    (fun h => by rw [one_mul]; exact Inst.fn_exact h hy hx hy0 hx0) hf
  rwa [one_mul] at this

/-- The certificate of `mathri_atan2_cr` with or without FMA. -/
def cert (fm inl : Bool) (theorem_ : String) : CertifiedAtan2CR where
  fn := fn fm inl
  theorem_ := theorem_
  sound := ⟨fun y x hy hx hy0 hx0 => exact_ (nofail fm inl y x) hy hx hy0 hx0,
    z2Cr_ends inst (atan2ZKIR_ok _ fm) (kfail fm) (ker fm) fm inl (rest_run fm) (rest_fails fm) _ _
      (Inst.cert fm "").sound.2⟩
  noFail := nofail fm inl
  exact := fun _ _ hf hy hx hy0 hx0 => exact_ hf hy hx hy0 hx0

/-- `mathri_atan2_cr` with FMA, in two stages. -/
def atan2_cr : CertifiedAtan2CR := cert true false "Mathri.Atan2.F64.CR.ZInst.atan2_cr"

/-- `mathri_atan2_cr` with FMA for the lanes of a vector. -/
def atan2_crV : CertifiedAtan2CR := cert true true "Mathri.Atan2.F64.CR.ZInst.atan2_crV"

/-- `mathri_atan2_cr` without FMA, in two stages. -/
def atan2_crNoFma : CertifiedAtan2CR := cert false true "Mathri.Atan2.F64.CR.ZInst.atan2_crNoFma"

end Mathri.Atan2.F64.CR.ZInst
