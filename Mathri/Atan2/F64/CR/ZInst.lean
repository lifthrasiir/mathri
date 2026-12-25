/-
The correctly rounded binary64 `atan2` in two stages, with FMA and without (`…NoFma`): `mathri_atan2_cr`, the first stage
`Mathri.Atan2.atan2ZK` on the rows of `Mathri.Atan2.F64.CR.ZData` with its test after the result, and
the program of `Mathri.Atan2.F64.CR.Inst` (axiom `Mathri.TMD.atan2_tmd`), a cold call, on a rejected
input and outside the first stage's range. As that program, it can fail: `exact` rests on no axiom.
-/
module

public import Mathri.Atan2.F64.CR.Inst
public import Mathri.Atan2.F64.CR.ZSpec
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

theorem exact_ {c : CertifiedAtan2CR} {fm : Bool} {name cold : String} {y x : Binary64}
    (hf : (⟨name, atan2ZIR z2Corr W (atan2ZKIR Mathri.Atan.F64.CR.FastData.W fm) cold c.fn.body fm⟩ :
      Fn2D).fails y x = false) (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    Fin64 ((⟨name, atan2ZIR z2Corr W (atan2ZKIR Mathri.Atan.F64.CR.FastData.W fm) cold c.fn.body fm⟩ :
        Fn2D).run y x) ∧
      val ((⟨name, atan2ZIR z2Corr W (atan2ZKIR Mathri.Atan.F64.CR.FastData.W fm) cold c.fn.body fm⟩ :
        Fn2D).run y x) = Formats.BinaryInterchange.Model.roundAt fmt (atan2R (val y) (val x)) := by
  have := z2_exact (fm := fm) (name' := c.fn.name) (rest := c.fn.body) inst (atan2ZKIR_ok _ fm) (kfail fm) (ker fm)
    hy hx hy0 hx0 (fun h => by rw [one_mul]; exact c.exact y x h hy hx hy0 hx0) hf
  rwa [one_mul] at this

/-- The two-stage function around a correctly rounded one. -/
def cert (fm : Bool) (c : CertifiedAtan2CR) (theorem_ : String) : CertifiedAtan2CR where
  fn := ⟨"mathri_atan2_cr", atan2ZIR z2Corr W (atan2ZKIR Mathri.Atan.F64.CR.FastData.W fm)
    (if fm then "atan2_rest" else "atan2_rest_nf") c.fn.body fm⟩
  theorem_ := theorem_
  sound := ⟨fun _ _ hy hx hy0 hx0 => exact_ (z2_nofail (fm := fm) (name' := c.fn.name) (atan2ZKIR_ok _ fm)
      (kfail fm) c.noFail _ _) hy hx hy0 hx0,
    z2_ends (fm := fm) (name' := c.fn.name) (atan2ZKIR_ok _ fm) (kfail fm) c.sound.2⟩
  noFail := z2_nofail (fm := fm) (name' := c.fn.name) (atan2ZKIR_ok _ fm) (kfail fm) c.noFail
  exact := fun _ _ hf hy hx hy0 hx0 => exact_ hf hy hx hy0 hx0

/-- `mathri_atan2_cr` with FMA, in two stages. -/
def atan2_cr : CertifiedAtan2CR := cert true Inst.atan2_cr "Mathri.Atan2.F64.CR.ZInst.atan2_cr"

/-- `mathri_atan2_cr` without FMA, in two stages. -/
def atan2_crNoFma : CertifiedAtan2CR :=
  cert false Inst.atan2_crNoFma "Mathri.Atan2.F64.CR.ZInst.atan2_crNoFma"

end Mathri.Atan2.F64.CR.ZInst
