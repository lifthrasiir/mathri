/-
The faithful binary32 powers with FMA: `mathri_powf_p0`, `mathri_pownf_p0` and `mathri_powrf_p0`,
within an ulp with no axiom. The core is a cubic `log2` on the tables of `log2f`
(`Mathri.Pow.pqLog`), `t = y·L`, and a quadratic `2^r` on the table of `exp2f`
(`Mathri.Pow.pqE`), with a fast path for positive finite `x ≠ 1` and finite `y ≠ 0`. The
FMA-free variants are the programs of `Mathri.Pow.F32.Inst`.
-/
module

public import Mathri.Pow.F32.P0.MagSpec
public import Mathri.Pow.F32.P0.Cert
public import Mathri.Pow.Spec

@[expose] public section

namespace Mathri.Pow.F32.P0.Inst

open Mathri.Pow Mathri.IR

def powf_p0 : CertifiedPowf where
  fn := ⟨"mathri_powf_p0", powfQIR magQ⟩
  p := 0
  theorem_ := "Mathri.Pow.F32.P0.Inst.powf_p0"
  sound := by
    have h : (⟨"mathri_powf_p0", powfQIR magQ⟩ : Fn2).run = powfQG pqMag :=
      funext fun x => funext fun y => powfQIR_eval magQ_ok x y
    rw [h]
    exact powfQ_p0 Cert.linst Cert.einst

def pownf_p0 : CertifiedPownf where
  fn := ⟨"mathri_pownf_p0", pownfQIR magQ⟩
  p := 0
  theorem_ := "Mathri.Pow.F32.P0.Inst.pownf_p0"
  sound := by
    have h : (⟨"mathri_pownf_p0", pownfQIR magQ⟩ : Fn2N).run = pownfQG pqMag :=
      funext fun x => funext fun n => pownfQIR_eval magQ_ok x n
    rw [h]
    exact pownfQ_p0 Cert.linst Cert.einst

def powrf_p0 : CertifiedPowrf where
  fn := ⟨"mathri_powrf_p0", powrfQIR magQ⟩
  p := 0
  theorem_ := "Mathri.Pow.F32.P0.Inst.powrf_p0"
  sound := by
    have h : (⟨"mathri_powrf_p0", powrfQIR magQ⟩ : Fn2).run = powrfQG pqMag :=
      funext fun x => funext fun y => powrfQIR_eval magQ_ok x y
    rw [h]
    exact powrfQ_p0 Cert.linst Cert.einst

end Mathri.Pow.F32.P0.Inst
