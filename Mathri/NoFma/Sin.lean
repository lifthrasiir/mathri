/-
The binary64 `sin` for targets without FMA.

* Every function of accuracy `p ≥ 0` runs the fast faithful program `nfFn` (`Mathri.NoFma.Fast`):
  Payne–Hanek on every `|x| ≥ 2^-26` and a kernel whose products are split by clearing bits.
  `fast_spec`, with no axiom.
* `mathri_sin_cr` runs the program of `mathri_sin_cr_acc`, whose accurate path is integer
  arithmetic: correctly rounded under the axiom `Mathri.TMD.sin_tmd` (`c64Fn_spec`). With no axiom
  it is within one ulp too (`sin_spec`).
-/
import Mathri.Sin.C64Fn
import Mathri.NoFma.FastIR
import Mathri.Gen.SinTab64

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

/-- A kernel within `2^p` ulps is within `2^q` ulps for `q ≥ p`. -/
theorem kerOK_mono {ker : BitVec 32 → Binary64 → Binary64 → Binary64} {p q : ℤ} {ε : ℝ}
    (h : D1KerOK ker p ε) (hpq : p ≤ q) : D1KerOK ker q ε := by
  intro i K rh rl X r hi frh frl hh hl hrh0 hX hr hred hlow
  obtain ⟨hf, he⟩ := h hi frh frl hh hl hrh0 hX hr hred hlow
  have hu : 0 ≤ ulp (Real.sin X) := le_trans (by positivity) (ulp_ge (Real.sin X))
  exact ⟨hf, he.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hpq) hu)⟩

/-- The fast program without FMA under the name `name`, its kernel printed once as
`sin_nf_kernel`. -/
def fastFn (name : String) : Mathri.IR.Fn1D :=
  nfFn name (kerCall "sin_nf_kernel" (nfKerIR Mathri.Gen.SinTab64.T.ws))

/-- **The fast program is within `2^p` ulps** of `sin` on every input, for every `p ≥ 0`, with no
axiom. -/
theorem fast_spec (name : String) (p : ℤ) (hp : 0 ≤ p) : SinSpec64 (fastFn name).run p :=
  nfFn_spec (kerCall_eval _ (nfKerIR_eval _)) (kerOK_mono (nfKer_ok Mathri.Gen.SinTab64.T_ok) hp)
    le_rfl hp name

/-- The variant of a faithful binary64 function, when its accuracy allows. -/
def sinOf (c : CertifiedSin64) : Option CertifiedSin64 :=
  if h : 0 ≤ c.p then
    some ⟨fastFn c.fn.name, c.p, "Mathri.NoFma.fast_spec", fast_spec c.fn.name c.p h⟩
  else none

/-- The variant of a correctly rounded binary64 function. -/
def sinCROf (c : CertifiedSin64CR) : CertifiedSin64CR :=
  ⟨c64Fn c.fn.name, "Mathri.Sin.c64Fn_spec", c64Fn_spec c.fn.name⟩

end Mathri.NoFma
