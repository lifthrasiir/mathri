/-
The binary32 powers within `2^14` ulp, all in binary32 on the fast path (`Mathri.Pow.F32.PnFn`):
`mathri_powf_p14`, `mathri_pownf_p14` and `mathri_powrf_p14`, with no axiom. The `log2` kernel is
the fast path of `log2f_p6` (`Mathri.Log2.lp32Fast`, no table, degree 6, within `2^6` ulp), the
`2^r` kernel that of `exp2f_p6` (degree 4, `Mathri.Exp2.F32.P6.Cert`); the other inputs run the
binary64 programs `_p14_f64` of `Mathri.Pow.F32.ClampInst`, called once and on vectors (`Mathri.Pow.pzIR1`):
these programs serve the SPMD versions.
-/
module

public import Mathri.Pow.F32.PnSpec
public import Mathri.Pow.F32.P0.Inst
public import Mathri.Pow.F32.PnLanes
public import Mathri.Pow.F32.ClampInst
public import Mathri.Pow.F32.ShortInst
public import Mathri.Log2.F32.P6.Data
public import Mathri.Log2.F32.PnCore
public import Mathri.Log2.F32.PnFn
public import Mathri.Exp2.F32.P6.Cert
public import Mathri.Exp2.F32.PnFn

@[expose] public section

namespace Mathri.Pow.F32.P14.Inst

open Mathri.Pow Mathri.IR FloatLib.Floats

/-- The `log2` kernel. -/
abbrev Lg : Binary32 → Binary32 := Log2.lp32Fast Log2.F32.P6.Data.P2

/-- The `2^r` kernel. -/
abbrev K : Binary32 → Binary32 :=
  Exp2.e2pK (Exp2.F32.P6.Cert.cw.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

theorem lg_ok : PzOK (fun {Δ} => Log2.lp32FastIR (Γ := Δ) Log2.F32.P6.Data.P2) Lg := by
  intro Δ a ρ
  simp only [Log2.lp32FastIR, Log2.F32.P6.Data.P2, Log2.lp32HornIR, Exp.evalP, Env.get]
  rfl

theorem ker_ok : PzOK (fun {Δ} => Exp2.e2pKIR (Γ := Δ) Exp2.F32.P6.Cert.cw) K :=
  fun a ρ => Exp2.e2pKIR_eval a ρ _

/-- `log2f_p6`'s fast path: within `2^6·2^-23` of `log2 x`, relatively. -/
theorem log_rel : PzLog Lg (2 ^ (6 : ℤ) * 2 ^ (-23 : ℤ)) :=
  pzLog_of_ulp (Lg := Lg) (NL := 6) (fun _ h1 h2 => Log2.lp32Fast_spec Log2.F32.P6.Data.inst2 h1 h2)

theorem bound : PzBound (2 ^ (6 : ℤ) * 2 ^ (-23 : ℤ)) Exp2.F32.P6.Cert.ε 14 where
  ρ0 := by positivity
  ρ1 := by norm_num
  ε0 := by unfold Exp2.F32.P6.Cert.ε; positivity
  ε8 := Exp2.F32.P6.Cert.ε_le8
  N0 := by norm_num
  a := ⟨11267 / 2 ^ 24, by norm_num, by norm_num, by unfold Exp2.F32.P6.Cert.ε; norm_num⟩

def powf_p14 : CertifiedPowf where
  fn := ⟨"mathri_powf_p14", pzIR1 (Log2.lp32FastIR Log2.F32.P6.Data.P2)
    (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "powf_p14_f64_clamp" ShortInst.powf_p14_f64.fn.body⟩
  p := 14
  theorem_ := "Mathri.Pow.F32.P14.Inst.powf_p14"
  sound := by
    have h : (⟨"mathri_powf_p14", pzIR1 (Log2.lp32FastIR Log2.F32.P6.Data.P2)
        (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "powf_p14_f64_clamp" ShortInst.powf_p14_f64.fn.body⟩ : Fn2).run =
        pzG Lg K ShortInst.powf_p14_f64.fn.run :=
      funext fun x => funext fun y =>
        pzIR1_eval lg_ok ker_ok _ (fun _ _ => rfl) x y
    rw [h]
    exact powSpec32_either (pzG_powf log_rel Exp2.F32.P6.Cert.ker_ok bound
      (powfQ_p0 F32.P0.Cert.linst F32.P0.Cert.einst))
      ShortInst.powf_p14_f64.sound (fun x y => pzG_either _ _ _ _ x y)

def pownf_p14 : CertifiedPownf where
  fn := ⟨"mathri_pownf_p14", pznIR1 (Log2.lp32FastIR Log2.F32.P6.Data.P2)
    (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "pownf_p14_f64_clamp" ClampInst.pownf_p14_f64.fn.body⟩
  p := 14
  theorem_ := "Mathri.Pow.F32.P14.Inst.pownf_p14"
  sound := by
    have h : (⟨"mathri_pownf_p14", pznIR1 (Log2.lp32FastIR Log2.F32.P6.Data.P2)
        (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "pownf_p14_f64_clamp" ClampInst.pownf_p14_f64.fn.body⟩ : Fn2N).run =
        pznG Lg K ClampInst.pownf_p14_f64.fn.run :=
      funext fun x => funext fun n =>
        pznIR1_eval lg_ok ker_ok _ (fun _ _ => rfl) x n
    rw [h]
    exact pownSpec32_either (pznG_pownf log_rel Exp2.F32.P6.Cert.ker_ok bound
      (pownfQ_p0 F32.P0.Cert.linst F32.P0.Cert.einst))
      ClampInst.pownf_p14_f64.sound (fun x n => pznG_either _ _ _ _ x n)

def powrf_p14 : CertifiedPowrf where
  fn := ⟨"mathri_powrf_p14", pzIR1 (Log2.lp32FastIR Log2.F32.P6.Data.P2)
    (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "powrf_p14_f64_clamp" ShortInst.powrf_p14_f64.fn.body⟩
  p := 14
  theorem_ := "Mathri.Pow.F32.P14.Inst.powrf_p14"
  sound := by
    have h : (⟨"mathri_powrf_p14", pzIR1 (Log2.lp32FastIR Log2.F32.P6.Data.P2)
        (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "powrf_p14_f64_clamp" ShortInst.powrf_p14_f64.fn.body⟩ : Fn2).run =
        pzG Lg K ShortInst.powrf_p14_f64.fn.run :=
      funext fun x => funext fun y =>
        pzIR1_eval lg_ok ker_ok _ (fun _ _ => rfl) x y
    rw [h]
    exact powrSpec32_either (pzG_powrf log_rel Exp2.F32.P6.Cert.ker_ok bound
      (powrfQ_p0 F32.P0.Cert.linst F32.P0.Cert.einst))
      ShortInst.powrf_p14_f64.sound (fun x y => pzG_either _ _ _ _ x y)

end Mathri.Pow.F32.P14.Inst
