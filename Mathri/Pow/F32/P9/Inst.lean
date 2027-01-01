/-
The binary32 powers within `2^9` ulp, all in binary32 on the fast path (`Mathri.Pow.F32.PnFn`):
`mathri_powf_p9`, `mathri_pownf_p9` and `mathri_powrf_p9`, with no axiom. The `log2` kernel is the
fast path of `log2f_p1` (`Mathri.Log2.lq32Fast`, its tables, within 2 ulp), the `2^r` kernel that
of `exp2f_p6` (degree 4, `Mathri.Exp2.F32.P6.Cert`); the other inputs run the binary64
programs `_p7` of `Mathri.Pow.F32.ClampInst`, called once and on vectors (`Mathri.Pow.pzIR1`): these programs serve
the SPMD versions.
-/
module

public import Mathri.Pow.F32.PnSpec
public import Mathri.Pow.F32.P0.Inst
public import Mathri.Pow.F32.PnLanes
public import Mathri.Pow.F32.ClampInst
public import Mathri.Pow.F32.ShortInst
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
  fn := ⟨"mathri_powf_p9", pzIR1 (Log2.lq32FastIR Log2.F32.P1.Data.P2)
    (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "powf_p7_clamp" ShortInst.powf_p7.fn.body⟩
  p := 9
  theorem_ := "Mathri.Pow.F32.P9.Inst.powf_p9"
  sound := by
    have h : (⟨"mathri_powf_p9", pzIR1 (Log2.lq32FastIR Log2.F32.P1.Data.P2)
        (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "powf_p7_clamp" ShortInst.powf_p7.fn.body⟩ : Fn2).run =
        pzG Lg K ShortInst.powf_p7.fn.run :=
      funext fun x => funext fun y =>
        pzIR1_eval lg_ok ker_ok _ (fun _ _ => rfl) x y
    rw [h]
    exact powSpec32_either (pzG_powf log_rel Exp2.F32.P6.Cert.ker_ok bound
      (powfQ_p0 F32.P0.Cert.linst F32.P0.Cert.einst))
      (powSpec32_le ShortInst.powf_p7.sound (by decide)) (fun x y => pzG_either _ _ _ _ x y)

def pownf_p9 : CertifiedPownf where
  fn := ⟨"mathri_pownf_p9", pznIR1 (Log2.lq32FastIR Log2.F32.P1.Data.P2)
    (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "pownf_p7_clamp" ClampInst.pownf_p7.fn.body⟩
  p := 9
  theorem_ := "Mathri.Pow.F32.P9.Inst.pownf_p9"
  sound := by
    have h : (⟨"mathri_pownf_p9", pznIR1 (Log2.lq32FastIR Log2.F32.P1.Data.P2)
        (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "pownf_p7_clamp" ClampInst.pownf_p7.fn.body⟩ : Fn2N).run =
        pznG Lg K ClampInst.pownf_p7.fn.run :=
      funext fun x => funext fun n =>
        pznIR1_eval lg_ok ker_ok _ (fun _ _ => rfl) x n
    rw [h]
    exact pownSpec32_either (pznG_pownf log_rel Exp2.F32.P6.Cert.ker_ok bound
      (pownfQ_p0 F32.P0.Cert.linst F32.P0.Cert.einst))
      (pownSpec32_le ClampInst.pownf_p7.sound (by decide)) (fun x n => pznG_either _ _ _ _ x n)

def powrf_p9 : CertifiedPowrf where
  fn := ⟨"mathri_powrf_p9", pzIR1 (Log2.lq32FastIR Log2.F32.P1.Data.P2)
    (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "powrf_p7_clamp" ShortInst.powrf_p7.fn.body⟩
  p := 9
  theorem_ := "Mathri.Pow.F32.P9.Inst.powrf_p9"
  sound := by
    have h : (⟨"mathri_powrf_p9", pzIR1 (Log2.lq32FastIR Log2.F32.P1.Data.P2)
        (Exp2.e2pKIR Exp2.F32.P6.Cert.cw) "powrf_p7_clamp" ShortInst.powrf_p7.fn.body⟩ : Fn2).run =
        pzG Lg K ShortInst.powrf_p7.fn.run :=
      funext fun x => funext fun y =>
        pzIR1_eval lg_ok ker_ok _ (fun _ _ => rfl) x y
    rw [h]
    exact powrSpec32_either (pzG_powrf log_rel Exp2.F32.P6.Cert.ker_ok bound
      (powrfQ_p0 F32.P0.Cert.linst F32.P0.Cert.einst))
      (powrSpec32_le ShortInst.powrf_p7.sound (by decide)) (fun x y => pzG_either _ _ _ _ x y)

end Mathri.Pow.F32.P9.Inst
