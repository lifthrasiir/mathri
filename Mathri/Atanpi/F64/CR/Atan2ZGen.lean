/-
The correctly rounded binary64 `atan2pi` in two stages, with FMA and without (`…NoFma`):
`mathri_atan2pi_cr`, the first stage `Mathri.Atanpi.atan2piZK` on the rows of
`Mathri.Atanpi.F64.CR.Atan2ZData` in the frame of `Mathri.Atan2.z2CrFn`. The program of
`Mathri.Atanpi.F64.CR.Atan2Gen` (axiom `Mathri.TMD.atan2pi_tmd`) takes the inputs the rounding test
rejects and those outside the frame, but for the far quotients (`rest`), in a cold function; `crV`, for
the lanes of a vector, and the FMA-free program have the latter inline. As that program, it can fail:
`exact` rests on no axiom.
-/
module

public import Mathri.Atanpi.F64.CR.Atan2Gen
public import Mathri.Atanpi.F64.CR.Atan2ZFn
public import Mathri.Atanpi.F64.CR.Atan2ZData
public import Mathri.Atanpi.F64.CR.ZData
public import Mathri.Atan2.F64.CR.ZFrame
public import Mathri.Atanpi.F64.Atan2Far
import Mathri.Atan2.F64.CR.FarFails
import Mathri.Atanpi.F64.CR.Atan2Fails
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

/-- The far quotients, and `Mathri.Atanpi.F64.CR.Atan2Gen` inline for the rest. -/
def rest (fm : Bool) : Exp Flat .f64 :=
  farIR wHalf64 wOne64 (a2pTinyCRIR fm Atan2Gen.tinyW) (Atan2Gen.fn fm).body
    (if fm then "atan2pi_rest" else "atan2pi_rest_nf")

theorem rest_run (fm : Bool) (y x : Binary64) :
    (rest fm).eval (flatEnv y x) = (Atan2Gen.fn fm).run y x :=
  farIR_atan2pi (a2pTinyCRIR_ok fm _) (a2pTail64CRIR_ok _ Atan2Gen.accW) _ _ y x

theorem rest_fails (fm : Bool) (y x : Binary64) :
    (rest fm).failsP (fun w => ExecFloat.Binary.ofNatBits w) (flatEnv y x) =
      (Atan2Gen.fn fm).fails y x :=
  farIR_fails (fun a b ρ => a2pTinyCRIR_fails fm Atan2Gen.tinyW Atan2Gen.tinyW_nf a b ρ)
    (fun y x => atan2pFn_fails (fun a b ρ => a2pTinyCRIR_fails fm Atan2Gen.tinyW Atan2Gen.tinyW_nf a b ρ)
      (a2pTail64CRIR_fails _ Atan2Gen.accW Atan2Gen.accW_nf) _ y x) _ y x

/-- The two-stage function; `inl` for the lanes of a vector (`Mathri.Atan2.z2CrFn`). -/
def fn (fm inl : Bool) : Fn2D :=
  z2CrFn W (atan2piZKIR cW fm) fm inl (rest fm)
    (if fm then "atan2pi_slow" else "atan2pi_slow_nf") "mathri_atan2pi_cr"

theorem nofail (fm inl : Bool) (y x : Binary64) : (fn fm inl).fails y x = false :=
  z2Cr_nofail inst (atan2piZKIR_ok _ fm) (kfail fm) (ker fm) fm inl (rest_run fm) (rest_fails fm) _ _
    (Atan2Gen.cert fm "").noFail y x

theorem exact_ {fm inl : Bool} {y x : Binary64} (hf : (fn fm inl).fails y x = false) (hy : Fin64 y)
    (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    Fin64 ((fn fm inl).run y x) ∧
      val ((fn fm inl).run y x) = Formats.BinaryInterchange.Model.roundAt fmt (atan2piR (val y) (val x)) := by
  have := z2Cr_exact inst (atan2piZKIR_ok _ fm) (kfail fm) (ker fm) fm inl (rest_run fm) (rest_fails fm) _ _
    (fun h => by rw [real]; exact Atan2Gen.fn_exact h hy hx hy0 hx0) hf
  rwa [real] at this

/-- The certificate of `mathri_atan2pi_cr` with or without FMA. -/
def cert (fm inl : Bool) (theorem_ : String) : CertifiedAtan2piCR where
  fn := fn fm inl
  theorem_ := theorem_
  sound := ⟨fun y x hy hx hy0 hx0 => exact_ (nofail fm inl y x) hy hx hy0 hx0,
    z2Cr_ends inst (atan2piZKIR_ok _ fm) (kfail fm) (ker fm) fm inl (rest_run fm) (rest_fails fm) _ _
      (Atan2Gen.cert fm "").sound.2⟩
  noFail := nofail fm inl
  exact := fun _ _ hf hy hx hy0 hx0 => exact_ hf hy hx hy0 hx0

/-- `mathri_atan2pi_cr` with FMA, in two stages. -/
def cr : CertifiedAtan2piCR := cert true false "Mathri.Atanpi.F64.CR.Atan2ZGen.cr"

/-- `mathri_atan2pi_cr` with FMA for the lanes of a vector. -/
def crV : CertifiedAtan2piCR := cert true true "Mathri.Atanpi.F64.CR.Atan2ZGen.crV"

/-- `mathri_atan2pi_cr` without FMA, in two stages. -/
def crNoFma : CertifiedAtan2piCR := cert false true "Mathri.Atanpi.F64.CR.Atan2ZGen.crNoFma"

end Mathri.Atanpi.F64.CR.Atan2ZGen
