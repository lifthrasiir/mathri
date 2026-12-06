/-
The binary64 `sin` for targets without FMA: the program of `mathri_sin_cr_acc`, whose accurate path
is integer arithmetic. It uses no FMA. It is correctly rounded under the axiom `Mathri.TMD.sin_tmd`,
so it stands for `mathri_sin_cr` (`c64Fn_spec`). With no axiom it is within one ulp of `sin`
(`sin_spec`), so it stands for every binary64 function of accuracy `p ≥ 0`.
-/
import Mathri.Sin.C64Fn

namespace Mathri.NoFma

open Mathri.Sin Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

/-- The binary64 `sin` without FMA under the name `name` is `c64Fn name`.

Within `2^p` ulp of `sin` on every input, for every `p ≥ 0`, with no axiom. -/
theorem sin_spec (name : String) (p : ℤ) (hp : 0 ≤ p) : SinSpec64 (c64Fn name).run p := by
  refine ⟨fun x hx => ?_, c64Fn_nan name, c64Fn_zero name⟩
  have hu0 : 0 ≤ ulp (Real.sin (val x)) :=
    le_trans (by positivity) (ulp_ge (Real.sin (val x)))
  have hup : ulp (Real.sin (val x)) ≤ 2 ^ p * ulp (Real.sin (val x)) :=
    le_mul_of_one_le_left hu0 (one_le_zpow₀ (by norm_num) hp)
  rcases c64Fn_fin name x hx with ⟨h1, h2⟩ | ⟨-, hf, v, hv, he⟩
  · rw [h1]
    refine ⟨hx, ?_⟩
    have h := faithful (z := Real.sin (val x)) (s := Real.sin (val x))
      (by rw [sub_self, abs_zero]; exact div_nonneg hu0 (by norm_num))
    rw [h2] at h
    exact h.trans hup
  · exact ⟨hf, by rw [he]; exact (faithful_of_near hv).trans hup⟩

/-- The variant of a faithful binary64 function, when its accuracy allows. -/
def sinOf (c : CertifiedSin64) : Option CertifiedSin64 :=
  if h : 0 ≤ c.p then
    some ⟨c64Fn c.fn.name, c.p, "Mathri.NoFma.sin_spec", sin_spec c.fn.name c.p h⟩
  else none

/-- The variant of a correctly rounded binary64 function. -/
def sinCROf (c : CertifiedSin64CR) : CertifiedSin64CR :=
  ⟨c64Fn c.fn.name, "Mathri.Sin.c64Fn_spec", c64Fn_spec c.fn.name⟩

end Mathri.NoFma
