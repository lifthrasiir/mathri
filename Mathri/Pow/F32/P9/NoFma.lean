/-
The binary32 powers within `2^9` ulp without FMA: `mathri_powf_p9`, `mathri_pownf_p9` and
`mathri_powrf_p9` for targets without hardware FMA, with no axiom. The fast path of
`Mathri.Pow.F32.PnFn` with

* the `log2` kernel of the FMA-free faithful powers, in binary64 and rounded to binary32
  (`Mathri.Pow.lgN9`, relatively within `2^-24 + 2^-40`);
* the kernel `2^r` of `exp2f_p6` with a product and a sum per step (`Mathri.Pow.e2mK`,
  `Mathri.Pow.F32.NoFma.ExpCert`, relatively within `59.46·2^-24`);

and on the other inputs the FMA-free faithful programs of `Mathri.Pow.F32.Inst`, as cold functions.
With `ρ = 2^-24 + 2^-40` the error of `t = y·L` makes `a = 175·2^-24` (`Mathri.Pow.PzBound`), and the
total is below `235·2^-24`, within `2^9` ulp (and `2^8`).
-/
module

public import Mathri.Pow.F32.P9.NoFma.Log
public import Mathri.Pow.F32.NoFma.ExpCert
public import Mathri.Pow.F32.Inst
public import Mathri.Pow.F32.P0.Spec

@[expose] public section

namespace Mathri.Pow.F32.P9.NoFma

open Mathri.Pow Mathri.IR FloatLib.Floats

/-- The `2^r` kernel. -/
abbrev K : Binary32 → Binary32 :=
  e2mK (F32.NoFma.ExpCert.cw.map fun w => (ExecFloat.Binary.ofNatBits w : Binary32))

theorem ker_ok : PzOK (fun {Δ} => e2mKIR (Γ := Δ) F32.NoFma.ExpCert.cw) K :=
  fun a ρ => e2mKIR_eval a ρ _

/-- The faithful fallback. -/
abbrev magF : BitVec 32 → Binary64 → BitVec 32 :=
  pwMag (pwLog Log2.F32.Inst.W) Exp2.F32.Inst.W pwTailP0

theorem bound : PzBound (1 / 2 ^ 24 + 1 / 2 ^ 40) F32.NoFma.ExpCert.ε 9 where
  ρ0 := by positivity
  ρ1 := by norm_num
  ε0 := by unfold F32.NoFma.ExpCert.ε; positivity
  ε8 := F32.NoFma.ExpCert.ε_le8
  N0 := by norm_num
  a := ⟨175 / 2 ^ 24, by norm_num, by norm_num, by unfold F32.NoFma.ExpCert.ε; norm_num⟩

def powf_p9 : CertifiedPowf where
  fn := ⟨"mathri_powf_p9", pzIR lgN9IR (e2mKIR F32.NoFma.ExpCert.cw) "powf_nf_slow"
    (powfIR Inst.magP0)⟩
  p := 9
  theorem_ := "Mathri.Pow.F32.P9.NoFma.powf_p9"
  sound := by
    have h : (⟨"mathri_powf_p9", pzIR lgN9IR (e2mKIR F32.NoFma.ExpCert.cw) "powf_nf_slow"
        (powfIR Inst.magP0)⟩ : Fn2).run = pzG lgN9 K (powfG magF) :=
      funext fun x => funext fun y =>
        pzIR_eval lgN9_ok ker_ok _ (fun x y => powfIR_eval Inst.magP0_ok x y) x y
    rw [h]
    exact pzG_powf lgN9_rel F32.NoFma.ExpCert.ker_ok bound
      (Mathri.Pow.powf_p0 (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst)

def pownf_p9 : CertifiedPownf where
  fn := ⟨"mathri_pownf_p9", pznIR lgN9IR (e2mKIR F32.NoFma.ExpCert.cw) "pownf_nf_slow"
    (pownfIR Inst.magP0)⟩
  p := 9
  theorem_ := "Mathri.Pow.F32.P9.NoFma.pownf_p9"
  sound := by
    have h : (⟨"mathri_pownf_p9", pznIR lgN9IR (e2mKIR F32.NoFma.ExpCert.cw) "pownf_nf_slow"
        (pownfIR Inst.magP0)⟩ : Fn2N).run = pznG lgN9 K (pownfG magF) :=
      funext fun x => funext fun n =>
        pznIR_eval lgN9_ok ker_ok _ (fun x n => pownfIR_eval Inst.magP0_ok x n) x n
    rw [h]
    exact pznG_pownf lgN9_rel F32.NoFma.ExpCert.ker_ok bound
      (Mathri.Pow.pownf_p0 (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst)

def powrf_p9 : CertifiedPowrf where
  fn := ⟨"mathri_powrf_p9", pzIR lgN9IR (e2mKIR F32.NoFma.ExpCert.cw) "powrf_nf_slow"
    (powrfIR Inst.magP0)⟩
  p := 9
  theorem_ := "Mathri.Pow.F32.P9.NoFma.powrf_p9"
  sound := by
    have h : (⟨"mathri_powrf_p9", pzIR lgN9IR (e2mKIR F32.NoFma.ExpCert.cw) "powrf_nf_slow"
        (powrfIR Inst.magP0)⟩ : Fn2).run = pzG lgN9 K (powrfG magF) :=
      funext fun x => funext fun y =>
        pzIR_eval lgN9_ok ker_ok _ (fun x y => powrfIR_eval Inst.magP0_ok x y) x y
    rw [h]
    exact pzG_powrf lgN9_rel F32.NoFma.ExpCert.ker_ok bound
      (Mathri.Pow.powrf_p0 (pwLog_spec Log2.F32.Inst.inst) Exp2.F32.Inst.inst)

end Mathri.Pow.F32.P9.NoFma
