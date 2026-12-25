/-
The correctly rounded binary64 `atan2pi` in two stages, with FMA and without (`…NoFma`): `mathri_atan2pi_cr`, the first stage
`Mathri.Atanpi.atan2piZK` on the rows of `Mathri.Atanpi.F64.CR.Atan2ZData` with its test after the
result, and the program of `Mathri.Atanpi.F64.CR.Atan2Gen` (axiom `Mathri.TMD.atan2pi_tmd`), a cold
call, on a rejected input and outside the first stage's range. As that program, it can fail: `exact`
rests on no axiom.
-/
module

public import Mathri.Atanpi.F64.CR.Atan2Gen
public import Mathri.Atanpi.F64.CR.Atan2ZFn
public import Mathri.Atanpi.F64.CR.Atan2ZData
public import Mathri.Atanpi.F64.CR.ZData
public import Mathri.Atan2.F64.CR.ZSpec
import Mathri.Atanpi.F64.CR.Atan2ZKerF
import Mathri.Atanpi.F64.CR.ZKerF
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi.F64.CR.Atan2ZGen

open Mathri.IR Mathri.F64 Mathri.Atan2 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open Mathri.Real (atan2R)

set_option exponentiation.threshold 2000

/-- The tables of `atan2pi`: the rows, and `0`, `±1/2`, `±1` by `|y| > |x|`, `x < 0`, `y < 0` (bits 0,
1, 2 of the index), exact. -/
def W : Z2W where
  T := Atan2ZData.T
  wC := [0x0000000000000000#64, 0x3fe0000000000000#64, 0x3ff0000000000000#64, 0x3fe0000000000000#64,
    0x0000000000000000#64, 0xbfe0000000000000#64, 0xbff0000000000000#64, 0xbfe0000000000000#64]
  wCl := [0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64]

private theorem z0 : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [Rat.cast_zero] at v; exact ⟨f, v⟩

private theorem c0 : Z2C (1 / Real.pi) (d64 0) (d64 0) 0 := ⟨z0.1, z0.1, Or.inl ⟨z0.2, z0.2, rfl⟩⟩

/-- An exact constant `c = ±1/2`, `±1`. -/
private theorem cc {w : ℕ} {q : ℚ} {c : ℝ} (h : decodes w q = true) (hq : (q : ℝ) = c)
    (h1 : 1 / 2 ≤ |c|) (h2 : |c| ≤ 1) : Z2C (1 / Real.pi) (d64 w) (d64 0) c := by
  obtain ⟨f, v⟩ := of_decodes h
  rw [hq] at v
  refine ⟨f, z0.1, Or.inr ⟨by rw [v, z0.2, add_zero, sub_self, abs_zero]; positivity,
    by rw [z0.2, abs_zero]; positivity, ?_, by rw [v]; linarith only [h2]⟩⟩
  rw [v]
  refine le_trans ?_ h1
  rw [mul_one_div, div_le_iff₀ Real.pi_pos]; linarith only [Real.pi_gt_three]

private theorem con (nx ny gt : Bool) : Z2C (1 / Real.pi) (d64 (W.wC.getD (z2q nx ny gt) 0).toNat)
    (d64 (W.wCl.getD (z2q nx ny gt) 0).toNat) (z2Cs (1 / Real.pi) nx ny gt) := by
  have e1 : 1 / Real.pi * (Real.pi / 2) = 1 / 2 := by field_simp
  have e2 : 1 / Real.pi * Real.pi = 1 := by field_simp
  have a1 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
  have p1 := cc (w := 0x3fe0000000000000) (q := 1 / 2) (c := 1 / 2) (by decide +kernel) (by norm_num)
    a1.ge (by rw [a1]; norm_num)
  have n1 := cc (w := 0xbfe0000000000000) (q := -1 / 2) (c := -(1 / 2)) (by decide +kernel)
    (by norm_num) (by rw [abs_neg]; exact a1.ge) (by rw [abs_neg, a1]; norm_num)
  have p2 := cc (w := 0x3ff0000000000000) (q := 1) (c := 1) (by decide +kernel) (by norm_num)
    (by norm_num) (by norm_num)
  have n2 := cc (w := 0xbff0000000000000) (q := -1) (c := -1) (by decide +kernel) (by norm_num)
    (by norm_num) (by norm_num)
  unfold z2Cs
  cases nx <;> cases ny <;> cases gt <;>
    simp only [ite_true, ite_false, Bool.false_eq_true, one_mul, mul_zero, neg_one_mul, e1, e2]
  · exact c0
  · exact p1
  · exact c0
  · exact n1
  · exact p2
  · exact p1
  · exact n2
  · exact n1

theorem inst : Z2Inst W (1 / Real.pi) where
  κ0 := by rw [le_div_iff₀ Real.pi_pos]; linarith only [Real.pi_lt_d2]
  κ1 := by rw [div_le_one Real.pi_pos]; linarith only [Real.pi_gt_three]
  len := Atan2ZData.len
  row := fun _ hj => Atan2ZData.rows hj
  lenC := rfl
  lenCl := rfl
  con := con

/-- The coefficients over `π`, in the words of the first stage's polynomial. -/
def cW : A64CRWords := ⟨ZData.wC3, ZData.wC5, ZData.wC7, ZData.wC9, 0, [], []⟩

private theorem coef : Z2Coef cW (1 / Real.pi) :=
  ⟨ap64_coef.1, ap64_coef.2.1, ap64_coef.2.2.1, ap64_coef.2.2.2⟩

private theorem real (y x : ℝ) : 1 / Real.pi * atan2R y x = atan2piR y x := by unfold atan2piR; ring

theorem ker (fm : Bool) : Z2KerOK (1 / Real.pi) (atan2piZK cW fm) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ hA => atan2piZK_spec coef fm hA

theorem kfail (fm : Bool) (Γ : List Ty) :
    (atan2piZKIR cW fm (Γ := Γ)).hasFail = false := by
  cases fm <;> rfl

theorem exact_ {c : CertifiedAtan2piCR} {fm : Bool} {name cold : String} {y x : Binary64}
    (hf : (⟨name, atan2ZIR z2Corr W (atan2piZKIR cW fm) cold c.fn.body fm⟩ :
      Fn2D).fails y x = false) (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    Fin64 ((⟨name, atan2ZIR z2Corr W (atan2piZKIR cW fm) cold c.fn.body fm⟩ :
        Fn2D).run y x) ∧
      val ((⟨name, atan2ZIR z2Corr W (atan2piZKIR cW fm) cold c.fn.body fm⟩ :
        Fn2D).run y x) = Formats.BinaryInterchange.Model.roundAt fmt (atan2piR (val y) (val x)) := by
  have := z2_exact (fm := fm) (name' := c.fn.name) (rest := c.fn.body) inst (atan2piZKIR_ok _ fm) (kfail fm) (ker fm)
    hy hx hy0 hx0 (fun h => by rw [real]; exact c.exact y x h hy hx hy0 hx0) hf
  rwa [real] at this

/-- The two-stage function around a correctly rounded one. -/
def cert (fm : Bool) (c : CertifiedAtan2piCR) (theorem_ : String) : CertifiedAtan2piCR where
  fn := ⟨"mathri_atan2pi_cr", atan2ZIR z2Corr W (atan2piZKIR cW fm)
    (if fm then "atan2pi_rest" else "atan2pi_rest_nf") c.fn.body fm⟩
  theorem_ := theorem_
  sound := ⟨fun _ _ hy hx hy0 hx0 => exact_ (z2_nofail (fm := fm) (name' := c.fn.name) (atan2piZKIR_ok _ fm)
      (kfail fm) c.noFail _ _) hy hx hy0 hx0,
    z2_ends (fm := fm) (name' := c.fn.name) (atan2piZKIR_ok _ fm) (kfail fm) c.sound.2⟩
  noFail := z2_nofail (fm := fm) (name' := c.fn.name) (atan2piZKIR_ok _ fm) (kfail fm) c.noFail
  exact := fun _ _ hf hy hx hy0 hx0 => exact_ hf hy hx hy0 hx0

/-- `mathri_atan2pi_cr` with FMA, in two stages. -/
def cr : CertifiedAtan2piCR := cert true Atan2Gen.cr "Mathri.Atanpi.F64.CR.Atan2ZGen.cr"

/-- `mathri_atan2pi_cr` without FMA, in two stages. -/
def crNoFma : CertifiedAtan2piCR :=
  cert false Atan2Gen.crNoFma "Mathri.Atanpi.F64.CR.Atan2ZGen.crNoFma"

end Mathri.Atanpi.F64.CR.Atan2ZGen
