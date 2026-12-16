/-
The binary32 powers within `2^9` ulp, all in binary32 on the fast path (`Mathri.Pow.F32.PnFn`):
`mathri_powf_p9`, `mathri_pownf_p9` and `mathri_powrf_p9`, with no axiom. The `log2` kernel is the
fast path of `log2f_p1` (`Mathri.Log2.lq32Fast`, its tables, within 2 ulp), the `2^r` kernel that
of `exp2f_p6` (degree 4, `Mathri.Exp2.F32.P6.Cert`); the other inputs run the faithful programs
of `Mathri.Pow.F32.P0.Inst`.
-/
module

public import Mathri.Pow.F32.PnSpec
public import Mathri.Pow.F32.P0.Inst
public import Mathri.Log2.F32.P1.Data
public import Mathri.Log2.F32.P1.Core
public import Mathri.Exp2.F32.P6.Cert
public import Mathri.Exp2.F32.PnFn

@[expose] public section

namespace Mathri.Pow.F32.P9.Inst

open Mathri.Pow Mathri.IR FloatLib.Floats

/-- The `log2` kernel. -/
abbrev Lg : Binary32 → Binary32 := Log2.lq32Fast Log2.F32.P1.Data.P2

/-- The `2^r` kernel. -/
abbrev K : Binary32 → Binary32 :=
  Exp2.e2pK (Exp2.F32.P6.Cert.cw.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

theorem lg_ok : PzOK (fun {Δ} => Log2.lq32FastIR (Γ := Δ) Log2.F32.P1.Data.P2) Lg := by
  intro Δ a ρ
  simp only [Log2.lq32FastIR, Exp.evalP, Env.get]
  rfl

theorem ker_ok : PzOK (fun {Δ} => Exp2.e2pKIR (Γ := Δ) Exp2.F32.P6.Cert.cw) K :=
  fun a ρ => Exp2.e2pKIR_eval a ρ _

/-- `log2f_p1`'s fast path: within `2·2^-23` of `log2 x`, relatively. -/
theorem log_rel : PzLog Lg (2 ^ (1 : ℤ) * 2 ^ (-23 : ℤ)) := by
  have h := pzLog_of_ulp (Lg := Lg) (NL := 1) (fun x h1 h2 => by
    obtain ⟨hf, hb⟩ := Log2.lq32Fast_spec Log2.F32.P1.Data.inst2 h1 h2
    exact ⟨hf, hb.trans_eq (by rw [Log2.baseL_true]; norm_num)⟩)
  simpa using h

theorem bound : PzBound (2 ^ (1 : ℤ) * 2 ^ (-23 : ℤ)) Exp2.F32.P6.Cert.ε 9 where
  ρ0 := by positivity
  ρ1 := by norm_num
  ε0 := by unfold Exp2.F32.P6.Cert.ε; positivity
  ε8 := Exp2.F32.P6.Cert.ε_le8
  N0 := by norm_num
  a := ⟨437 / 2 ^ 24, by norm_num, by norm_num, by unfold Exp2.F32.P6.Cert.ε; norm_num⟩

def powf_p9 : CertifiedPowf where
  fn := ⟨"mathri_powf_p9", pzIR (Log2.lq32FastIR Log2.F32.P1.Data.P2)
    (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "powf_pn_slow" (powfQIR magQ)⟩
  p := 9
  theorem_ := "Mathri.Pow.F32.P9.Inst.powf_p9"
  sound := by
    have h : (⟨"mathri_powf_p9", pzIR (Log2.lq32FastIR Log2.F32.P1.Data.P2)
        (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "powf_pn_slow" (powfQIR magQ)⟩ : Fn2).run =
        pzG Lg K (powfQG pqMag) :=
      funext fun x => funext fun y =>
        pzIR_eval lg_ok ker_ok _ (fun x y => powfQIR_eval magQ_ok x y) x y
    rw [h]
    exact pzG_powf log_rel Exp2.F32.P6.Cert.ker_ok bound (powfQ_p0 F32.P0.Cert.linst F32.P0.Cert.einst)

def pownf_p9 : CertifiedPownf where
  fn := ⟨"mathri_pownf_p9", pznIR (Log2.lq32FastIR Log2.F32.P1.Data.P2)
    (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "pownf_pn_slow" (pownfQIR magQ)⟩
  p := 9
  theorem_ := "Mathri.Pow.F32.P9.Inst.pownf_p9"
  sound := by
    have h : (⟨"mathri_pownf_p9", pznIR (Log2.lq32FastIR Log2.F32.P1.Data.P2)
        (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "pownf_pn_slow" (pownfQIR magQ)⟩ : Fn2N).run =
        pznG Lg K (pownfQG pqMag) :=
      funext fun x => funext fun n =>
        pznIR_eval lg_ok ker_ok _ (fun x n => pownfQIR_eval magQ_ok x n) x n
    rw [h]
    exact pznG_pownf log_rel Exp2.F32.P6.Cert.ker_ok bound
      (pownfQ_p0 F32.P0.Cert.linst F32.P0.Cert.einst)

def powrf_p9 : CertifiedPowrf where
  fn := ⟨"mathri_powrf_p9", pzIR (Log2.lq32FastIR Log2.F32.P1.Data.P2)
    (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "powrf_pn_slow" (powrfQIR magQ)⟩
  p := 9
  theorem_ := "Mathri.Pow.F32.P9.Inst.powrf_p9"
  sound := by
    have h : (⟨"mathri_powrf_p9", pzIR (Log2.lq32FastIR Log2.F32.P1.Data.P2)
        (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "powrf_pn_slow" (powrfQIR magQ)⟩ : Fn2).run =
        pzG Lg K (powrfQG pqMag) :=
      funext fun x => funext fun y =>
        pzIR_eval lg_ok ker_ok _ (fun x y => powrfQIR_eval magQ_ok x y) x y
    rw [h]
    exact pzG_powrf log_rel Exp2.F32.P6.Cert.ker_ok bound
      (powrfQ_p0 F32.P0.Cert.linst F32.P0.Cert.einst)

end Mathri.Pow.F32.P9.Inst
