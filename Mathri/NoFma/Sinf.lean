/-
The binary32 `sin` for targets without FMA: the correctly rounded program `mathri_sinf_cr`, which
uses no FMA, without its two hard cases, as one shared C function (`mathri_sinf_nofma`). It is
within one ulp of `sin` on every input with no axiom (`crNF_spec`), so it stands for every binary32
function of accuracy `p ≥ 0`, on every domain.
-/
import Mathri.Sin.CRFaithful
import Mathri.Gen.MathriSinfCR
import Mathri.Gen.MathriSinfP0

namespace Mathri.NoFma

open Mathri.Sin Mathri.IR FloatLib.Floats

set_option maxRecDepth 100000 in
/-- Every finite binary32 value is at least `2^-29` from every nonzero multiple of π: the binade
rows of `mathri_sinf_p0`'s Payne–Hanek path, which cover every binade. -/
theorem hdist32 : ∀ x : Binary32, F32.Fin32 x → ∀ k : ℤ, k ≠ 0 →
    (1 / 2 ^ 29 : ℝ) ≤ |F32.val x - k * Real.pi| := by
  have hR := Mathri.Gen.MathriSinfP0.R_ok
  simp only [QPHParams.ok, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at hR
  obtain ⟨-, -, -, -, -, -, -, -, hcover, hrows, hsmall, h128, -⟩ := hR
  intro x hx k hk
  have h := Mathri.F32.dist_of_binades Mathri.Gen.MathriSinfP0.pi_lo Mathri.Gen.MathriSinfP0.pi_hi
    _ _ hcover hrows hsmall (F32.onGrid_val hx)
    ((F32.abs_val_lt x hx).trans_le (zpow_le_zpow_right₀ (by norm_num) (by exact_mod_cast h128)))
    k hk
  have e : ((Mathri.Gen.MathriSinfP0.R.δ : ℚ) : ℝ) = 1 / 2 ^ 29 := by
    simp only [Mathri.Gen.MathriSinfP0.R]; norm_num
  rwa [e] at h

/-- The shared program, on its argument. -/
def sinfBody : Exp [.f32] .f32 := crIR Mathri.Gen.MathriSinfCR.W.noEx

/-- The function `name` whose C body calls the shared function `helper`, always inlined. -/
def callFn (name helper : String) (body : Exp [.f32] .f32) : Fn1 :=
  ⟨name, .call (ps := [.f32]) helper .hot body (.tcons (.var .zero) .tnil)⟩

theorem callFn_run (name helper : String) (body : Exp [.f32] .f32) (x : Binary32) :
    (callFn name helper body).run x = (⟨name, body⟩ : Fn1).run x := rfl

/-- The binary32 `sin` without FMA, under the name `name`: a call of `mathri_sinf_nofma`. -/
def sinfFn (name : String) : Fn1 := callFn name "sinf_nofma" sinfBody

/-- Within `2^p` ulp of `sin` on every input, for every `p ≥ 0`. -/
theorem sinf_spec (name : String) (p : ℤ) (hp : 0 ≤ p) : SinSpecFull (sinfFn name).run p := by
  have h := crNF_spec Mathri.Gen.MathriSinfCR.P Mathri.Gen.MathriSinfCR.W name
    Mathri.Gen.MathriSinfCR.P_ok Mathri.Gen.MathriSinfCR.W_ok Mathri.Gen.SinPi128.encl
    Mathri.Gen.MathriSinfCR.hoc Mathri.Gen.MathriSinfCR.hos hdist32 p hp
  have e : (sinfFn name).run = (crFn Mathri.Gen.MathriSinfCR.W.noEx name).run :=
    funext (callFn_run name "sinf_nofma" sinfBody)
  rwa [e]

/-- The variant of a domain-restricted function, when its accuracy allows. -/
def sinfOf (c : CertifiedSin) : Option CertifiedSin :=
  if h : 0 ≤ c.p then
    some ⟨sinfFn c.fn.name, c.M, c.p, "Mathri.NoFma.sinf_spec",
      sinSpec_of_full (sinf_spec c.fn.name c.p h) _⟩
  else none

/-- The variant of a full-domain function, when its accuracy allows. -/
def sinfFullOf (c : CertifiedSinFull) : Option CertifiedSinFull :=
  if h : 0 ≤ c.p then
    some ⟨sinfFn c.fn.name, c.p, "Mathri.NoFma.sinf_spec", sinf_spec c.fn.name c.p h⟩
  else none

end Mathri.NoFma
