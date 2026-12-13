/-
The binary64 `sin` for targets without FMA.

* Every function of accuracy `p ≥ 0` runs the fast faithful program `nfFn` (`Mathri.Sin.F64.NoFma.Fn`):
  Payne–Hanek on every `|x| ≥ 2^-26` and a kernel whose products are split by clearing bits.
  `fast_spec`, with no axiom.
* `mathri_sin_cr` runs `nfCRFn` (`Mathri.Sin.F64.CR.NoFma.Fn`): the same reduction and kernel with Ziv's
  test, and the integer accurate path of `mathri_sin_cr_acc` when the test fails. Correctly rounded
  under the axiom `Mathri.TMD.sin_tmd` (`nfCRFn_spec`), which only the accurate path uses.
-/
module

public import Mathri.Sin.F64.CR.NoFma.Fn
public import Mathri.Sin.F64.NoFma.FnIR
public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.NoFma

open Mathri.Sin Mathri.F64 FloatLib.Floats Formats.BinaryInterchange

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
  nfFn name (kerCall "sin_nf_kernel" (nfKerIR Mathri.Sin.F64.TableData.T.ws))

/-- **The fast program is within `2^p` ulps** of `sin` on every input, for every `p ≥ 0`, with no
axiom. -/
theorem fast_spec (name : String) (p : ℤ) (hp : 0 ≤ p) : SinSpec64 (fastFn name).run p :=
  nfFn_spec (kerCall_eval _ (nfKerIR_eval _)) (kerOK_mono (nfKer_ok Mathri.Sin.F64.TableData.T_ok) hp)
    le_rfl hp name

/-- The variant of a faithful binary64 function, when its accuracy allows. -/
def sinOf (c : CertifiedSin64) : Option CertifiedSin64 :=
  if h : 0 ≤ c.p then
    some ⟨fastFn c.fn.name, c.p, "Mathri.NoFma.fast_spec", fast_spec c.fn.name c.p h⟩
  else none

/-- The variant of a correctly rounded binary64 function. -/
def sinCROf (c : CertifiedSin64CR) : CertifiedSin64CR :=
  ⟨nfCRFn c.fn.name, "Mathri.NoFma.nfCRFn_spec", nfCRFn_spec c.fn.name⟩

end Mathri.NoFma
