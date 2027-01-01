/-
The binary64 `exp10m1` with FMA outside round-to-nearest, in the caller's mode on every finite `x`: every
`mathri_exp10m1_pN` with FMA runs `point` (`Mathri.AltMode64`), and `mathri_exp10m1_cr` first tries `crFn` for
`2^-1021 ≤ |x|` (`Mathri.AltDir64`). No TMD axiom is used.
-/
module

public import Mathri.Expm1.F64.AnyMode.WideSpec
public import Mathri.Exp10m1.F64.AnyMode.NoFma.Inst
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp10m1.F64.AnyMode.WideInst

open Mathri.IR Mathri.Exp10m1 Mathri.Expm1 Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.Exp10m1.F64.AnyMode.Inst (on64 value_eq)
open Mathri.Exp10m1.F64.AnyMode.NoFma (baseNf)
open Mathri.Exp10m1.F64.AnyMode.NoFma.Inst (wAll wSlope slope sqOK alt64_nf top_lt next_ge wCrLo
  all_fin cr_lo over_big over_word)

/-- `log 10 - 2` rounded: unlike that of `log 10` itself, its error is far below `2^-54`. -/
def wMid : ℕ := 0x3fd35d8dddaaa8ac

/-- The ends: for `p = 0` the corrected product with `log 10`, for `p ≥ 2` the plain one. -/
def ends (p : ℤ) : Exp [.f64] .f64 :=
  if p = 0 then bxEndsPIR base wTinyB.toNat (mulFix2IR wMid)
  else endsPIR wTinyB.toNat (.mul64 (v# 0) (.f64 wSlope))

/-- The program of the directed modes. -/
def point (p : ℤ) (name : String) : Fn1D := bxWidePFn baseNf kerIR (ends p) name

theorem ends_spec {p : ℤ} (hp : p = 0 ∨ 2 ≤ p) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (pool : ℕ → Binary32) {x : Binary64} (hx : Fin64 x) :
    let y := (ends p).evalM m pool (.cons x .nil)
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat →
      (Fin64 y ∧ |val y - (Real.exp (val x * Real.log 10) - 1)| ≤
        2 ^ p * ulp (Real.exp (val x * Real.log 10) - 1)) ∧ (val x = 0 → y = x)) ∧
    (¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wTinyB.toNat →
      y = if ExecFloat.Binary.toNatBits x < 2 ^ 63 then inf64 else d64 wMOne) := by
  rcases hp with rfl | hp
  · obtain ⟨fc, vc⟩ := of_decodes (w := wMid) (q := 1362722112055851 / 4503599627370496) (by decide +kernel)
    obtain ⟨lo, hi⟩ := Mathri.Exp10.ln10_mem
    unfold Mathri.Exp10.ln10Lo at lo
    unfold Mathri.Exp10.ln10Hi at hi
    push_cast at lo hi vc
    unfold ends
    rw [ite_eq_left rfl]
    refine bxEndsPIR_spec (f := fun m x => mulFix2 m (d64 wMid) x) baseOK (by decide) (by norm_num) hm pool hx rfl
      fun a b => mulFix2_close (δ := 1 / 16) hm fc hx a b (by linarith only [lo]) (by linarith only [hi]) ?_
        (by linarith only [hi]) (by linarith only [vc]) (by linarith only [vc])
    rw [abs_le]
    constructor <;> linarith only [vc, lo, hi]
  · unfold ends
    rw [ite_eq_right (by omega)]
    have a := slope p
    unfold Mathri.Exp10m1.F64.AnyMode.NoFma.Inst.radius at a
    rw [ite_eq_right (by omega)] at a
    exact mulEnds_spec a hp hm pool hx

theorem point_spec {p : ℤ} (hp : p = 0 ∨ 2 ≤ p) {m : Mode}
    (hm : m = .down ∨ m = .up ∨ m = .towardZero) (name : String) {x : Binary64} (hx : Fin64 x) :
    ((e10m1 (val x) < 2 ^ 1024 → Fin64 ((point p name).runM m x) ∧
        |val ((point p name).runM m x) - e10m1 (val x)| ≤ 2 ^ p * ulp (e10m1 (val x))) ∧
      (2 ^ 1024 ≤ e10m1 (val x) → (point p name).runM m x = inf64)) ∧
    (val x = 0 → (point p name).runM m x = x) := by
  have e := ends_spec hp hm (fun w => ExecFloat.Binary.ofNatBits w) hx
  have h := bxWideP_spec (B := baseNf) (ends := ends p) (p := p) baseOK sqOK kerIR_eval (by omega) (by decide)
    (by decide) (by decide) (by norm_num) name hm hx e.1 e.2
  simp only [value_eq] at h
  refine ⟨⟨fun hlt => h.1.1 (lt_of_not_ge fun c => absurd hlt (not_lt.2 (next_ge c))),
    fun hge => h.1.2 ?_⟩, h.2⟩
  rcases sqOK_cases sqOK hx with c | c
  · exact absurd hge (not_le.2 (top_lt c))
  · exact c

/-- `c` with `point`, printed as `name`, outside round-to-nearest. -/
def alt (c : CertifiedExp10m1) (hp : c.p = 0 ∨ 2 ≤ c.p) (name thm : String) : AltMode64 :=
  ⟨exp10m1, on64, fun _ a => by cases a <;> exact Iff.rfl, ofExp10m1 c, point c.p name, wAll,
    fun m hm => alt64_nf c.sound (fun _ hm _ hx => (point_spec hp hm name hx).1)
      (fun _ hm _ hx => (point_spec hp hm name hx).2) m hm, thm⟩

def p0 : AltMode64 := alt Exp10m1.F64.P0.Gen.certified (by decide) "mathri_exp10m1_p0_any"
  "Mathri.Exp10m1.F64.AnyMode.WideInst.p0"
def p9 : AltMode64 := alt Exp10m1.F64.P9.Gen.certified (by decide) "mathri_exp10m1_p9_any"
  "Mathri.Exp10m1.F64.AnyMode.WideInst.p9"
def p8 : AltMode64 := alt Exp10m1.F64.P8.Gen.certified (by decide) "mathri_exp10m1_p8_any"
  "Mathri.Exp10m1.F64.AnyMode.WideInst.p8"

/-- The correctly rounding program, which overflows from `309` up. -/
def crFn : Fn1D := bxWideCRFn baseNf kerIR 0x4073500000000000 "mathri_exp10m1_cr_any"

/-- `mathri_exp10m1_cr` in the directed modes on finite `x` with `2^-1021 ≤ |x|`. -/
def altDir : AltDir64 where
  func := "exp10m1"
  F := .mk fun x => (10 : ℝ) ^ x - 1
  alt := crFn
  -- below it the result can be subnormal
  lo := wCrLo
  bound := wAll
  anyMode := fun m hm x _ hl hc => by
    have hf := all_fin hc
    have h := bxWideCR_spec (B := baseNf) (T := 0x4073500000000000) baseOK sqOK kerIR_eval (by decide) (by decide)
      (by decide) (by decide) over_word (fun v h => by rw [value_eq]; exact over_big h)
      "mathri_exp10m1_cr_any" hm hf (cr_lo hf hl)
    rw [value_eq] at h
    unfold crFn
    rw [Erased.out_mk]
    exact h
  theorem_ := "Mathri.Exp10m1.F64.AnyMode.WideInst.altDir"

end Mathri.Exp10m1.F64.AnyMode.WideInst
