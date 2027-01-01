/-
The binary64 `exp2m1` with FMA outside round-to-nearest, in the caller's mode on every finite `x`: every
`mathri_exp2m1_pN` with FMA runs `point` (`Mathri.AltMode64`), and `mathri_exp2m1_cr` first tries `crFn` for
`2^-1021 ≤ |x|` (`Mathri.AltDir64`). No TMD axiom is used.
-/
module

public import Mathri.Expm1.F64.AnyMode.WideSpec
public import Mathri.Exp2m1.F64.AnyMode.NoFma.Inst
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Bits
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1.F64.AnyMode.WideInst

open Mathri.IR Mathri.Exp2m1 Mathri.Expm1 Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.Exp2m1.F64.AnyMode.Inst (on64 value_eq)
open Mathri.Exp2m1.F64.AnyMode.NoFma (baseNf)
open Mathri.Exp2m1.F64.AnyMode.NoFma.Inst (wAll wSlope slope sqOK alt64_nf wCrLo all_fin cr_lo over_big over_word)

/-- The ends: for `p = 0` the corrected product with `log 2`, for `p ≥ 2` the plain one. -/
def ends (p : ℤ) : Exp [.f64] .f64 :=
  if p = 0 then bxEndsPIR base wTinyB.toNat (mulFixIR base.wH)
  else endsPIR wTinyB.toNat (.mul64 (v# 0) (.f64 wSlope))

/-- The program of the directed modes. -/
def point (p : ℤ) (name : String) : Fn1D := bxWidePFn baseNf kerIR (ends p) name

theorem ends_spec {p : ℤ} (hp : p = 0 ∨ 2 ≤ p) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (pool : ℕ → Binary32) {x : Binary64} (hx : Fin64 x) :
    let y := (ends p).evalM m pool (.cons x .nil)
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat →
      (Fin64 y ∧ |val y - (Real.exp (val x * Real.log 2) - 1)| ≤
        2 ^ p * ulp (Real.exp (val x * Real.log 2) - 1)) ∧ (val x = 0 → y = x)) ∧
    (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat →
      y = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then inf64 else d64 wMOne) := by
  rcases hp with rfl | hp
  · obtain ⟨fc, vc⟩ := of_decodes (w := base.wH) (q := 6243314768165359 / 9007199254740992) (by decide +kernel)
    obtain ⟨lo, hi⟩ := Mathri.Real.ln2_mem
    unfold Mathri.Real.ln2Lo at lo
    unfold Mathri.Real.ln2Hi at hi
    push_cast at lo hi vc
    unfold ends
    rw [ite_eq_left rfl]
    refine bxEndsPIR_spec (f := fun m x => mulFix m (d64 base.wH) x) baseOK (by decide) (by norm_num) hm pool hx rfl
      fun a b => mulFix_close (δ := 5 / 8) hm fc hx a b (by linarith only [lo]) (by linarith only [hi]) ?_
        (by linarith only [hi])
    rw [abs_le]
    constructor <;> linarith only [vc, lo, hi]
  · unfold ends
    rw [ite_eq_right (by omega)]
    have a := slope p
    unfold Mathri.Exp2m1.F64.AnyMode.NoFma.Inst.radius at a
    exact mulEnds_spec a hp hm pool hx

theorem point_spec {p : ℤ} (hp : p = 0 ∨ 2 ≤ p) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (name : String) {x : Binary64} (hx : Fin64 x) :
    ((val x < 1024 → Fin64 ((point p name).runM m x) ∧
        |val ((point p name).runM m x) - ((2 : ℝ) ^ val x - 1)| ≤ 2 ^ p * ulp ((2 : ℝ) ^ val x - 1)) ∧
      (1024 ≤ val x → (point p name).runM m x = inf64)) ∧
    (val x = 0 → (point p name).runM m x = x) := by
  have e := ends_spec hp hm (fun w => ExecFloat.Binary.ofNatBits w) hx
  have h := bxWideP_spec (B := baseNf) (ends := ends p) (p := p) baseOK sqOK kerIR_eval (by omega) (by decide)
    (by decide) (by decide) (by norm_num) name hm hx e.1 e.2
  simp only [value_eq] at h
  exact h

/-- `c` with `point`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedExp2m1) (hp : c.p = 0 ∨ 2 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨exp2m1, on64, fun _ a => by cases a <;> exact Iff.rfl, ofExp2m1 c, point c.p name, wAll,
    fun m hm => alt64_nf c.sound (fun _ hm _ hx => (point_spec hp hm name hx).1)
      (fun _ hm _ hx => (point_spec hp hm name hx).2) m hm, thm⟩

def p0 : AltMode64 := alt Exp2m1.F64.P0.Gen.certified (by decide) "mathri_exp2m1_p0_any"
  "Mathri.Exp2m1.F64.AnyMode.WideInst.p0"
def p9 : AltMode64 := alt Exp2m1.F64.P9.Gen.certified (by decide) "mathri_exp2m1_p9_any"
  "Mathri.Exp2m1.F64.AnyMode.WideInst.p9"
def p10 : AltMode64 := alt Exp2m1.F64.P10.Gen.certified (by decide) "mathri_exp2m1_p10_any"
  "Mathri.Exp2m1.F64.AnyMode.WideInst.p10"

/-- The correctly rounding program, which overflows from `1025` up. -/
def crFn : Fn1D := bxWideCRFn baseNf kerIR 0x4090040000000000 "mathri_exp2m1_cr_any"

/-- `mathri_exp2m1_cr` in the directed modes on finite `x` with `2^-1021 ≤ |x|`. -/
def altDir : AltDir64 where
  func := "exp2m1"
  F := .mk fun x => (2 : ℝ) ^ x - 1
  alt := crFn
  -- below it the result can be subnormal
  lo := wCrLo
  bound := wAll
  anyMode := fun m hm x _ hl hc => by
    have hf := all_fin hc
    have h := bxWideCR_spec (B := baseNf) (T := 0x4090040000000000) baseOK sqOK kerIR_eval (by decide) (by decide)
      (by decide) (by decide) over_word (fun v h => by rw [value_eq]; exact over_big h)
      "mathri_exp2m1_cr_any" hm hf (cr_lo hf hl)
    rw [value_eq] at h
    unfold crFn
    rw [Erased.out_mk]
    exact h
  theorem_ := "Mathri.Exp2m1.F64.AnyMode.WideInst.altDir"

end Mathri.Exp2m1.F64.AnyMode.WideInst
