/-
The binary32 `cos` for targets without FMA: the correctly rounded program of `mathri_cosf_cr`,
which uses no FMA, without its hard cases, as one shared C function (`mathri_cosf_nofma`). It is
within one ulp of `cos` on every input with no axiom (`crCosNF_spec`), so it stands for every
binary32 `cos` of accuracy `p ≥ 0`, on every domain.
-/
module

public import Mathri.Cos.F32.CR.Faithful
public import Mathri.Sin.F32.CR.Gen
import Mathri.Cos.F32.P0.Gen
public import Mathri.Sin.F32.NoFma

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin Mathri.Cos Mathri.IR FloatLib.Floats

set_option maxRecDepth 100000 in
/-- Every finite binary32 value is at least `2^-30` from every odd multiple of π/2: the binade rows
of `mathri_cosf_p0`'s Payne–Hanek path, which cover twice every binary32 value. -/
theorem hdistCos32 : ∀ x : Binary32, F32.Fin32 x → ∀ k : ℤ, k % 2 = 1 →
    (1 / 2 ^ 30 : ℝ) ≤ |F32.val x - k * (Real.pi / 2)| := by
  have hR := Mathri.Cos.F32.P0.Gen.R_ok
  have hRC := Mathri.Cos.F32.P0.Gen.R_cos
  simp only [QPHParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hR
  obtain ⟨-, -, -, -, -, -, -, -, hcover, hrows, hsmall, -⟩ := hR
  simp only [QPHParams.cosOK, Bool.and_eq_true, decide_eq_true_eq] at hRC
  intro x hx k hk
  have h := Mathri.Cos.dist_half_of_binades Mathri.Cos.F32.P0.Gen.pi_lo
    Mathri.Cos.F32.P0.Gen.pi_hi _ _ hcover hrows hsmall (F32.onGrid_val hx) ?_ k hk
  · refine le_trans ?_ h
    simp only [Mathri.Cos.F32.P0.Gen.R]; norm_num
  · have h1 := F32.abs_val_lt x hx
    have h2 : (2 : ℝ) * 2 ^ (128 : ℤ) ≤ 2 ^ (Mathri.Cos.F32.P0.Gen.R.Emin +
        Mathri.Cos.F32.P0.Gen.R.rows.length) := by
      rw [← zpow_one_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast hRC.1)
    linarith

/-- The shared program, on its argument. -/
def cosfBody : Exp [.f32] .f32 := crCosIR Mathri.Sin.F32.CR.Gen.W.noEx

/-- The binary32 `cos` without FMA, under the name `name`: a call of `mathri_cosf_nofma`. -/
def cosfFn (name : String) : Fn1 := callFn name "cosf_nofma" cosfBody

/-- Within `2^p` ulp of `cos` on every input, for every `p ≥ 0`. -/
theorem cosf_spec (name : String) (p : ℤ) (hp : 0 ≤ p) : CosSpecFull (cosfFn name).run p := by
  have h := crCosNF_spec Mathri.Sin.F32.CR.Gen.P Mathri.Sin.F32.CR.Gen.W name
    Mathri.Sin.F32.CR.Gen.P_ok Mathri.Sin.F32.CR.Gen.W_ok Mathri.Sin.TableEncl.encl
    Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos hdistCos32 p hp
  have e : (cosfFn name).run = (crCosFn Mathri.Sin.F32.CR.Gen.W.noEx name).run :=
    funext (callFn_run name "cosf_nofma" cosfBody)
  rwa [e]

/-- The faithful program of scalar code without FMA (`mathri_cosf_p0_scalar`): as fast there as
`mathri_cosf_cr`, and proved with no axiom. The SPMD versions run `Mathri.Cos.F32.P0.NoFma`. -/
def cosfP0 : CertifiedCosFull :=
  ⟨cosfFn "mathri_cosf_p0_scalar", 0, "Mathri.NoFma.cosf_spec", cosf_spec _ 0 le_rfl⟩

/-- The variant of a domain-restricted function, when its accuracy allows. -/
def cosfOf (c : CertifiedCos) : Option CertifiedCos :=
  if h : 0 ≤ c.p then
    some ⟨cosfFn c.fn.name, c.M, c.p, "Mathri.NoFma.cosf_spec",
      cosSpec_of_full (cosf_spec c.fn.name c.p h) _⟩
  else none

end Mathri.NoFma
