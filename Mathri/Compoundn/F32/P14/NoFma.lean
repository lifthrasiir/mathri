/-
`mathri_compoundnf_p14` without FMA: within `2^14` ulp with no axiom, all in binary32 on the fast
path (`Mathri.Compoundn.czCore`). The `log2(1 + x)` kernel is the FMA-free fast path of
`log2p1f_p6` (`Mathri.Log1p.l1pn32Fast`, within `2^6` ulp), the `2^r` kernel that of the FMA-free
`powf_p9` (`Mathri.Pow.F32.NoFma.ExpCert`); the other inputs run the faithful FMA-free core of
`compoundnf_p0`.
-/
module

public import Mathri.Compoundn.F32.PnSpec
public import Mathri.Compoundn.F32.P0.Inst
public import Mathri.Log2p1.F32.P6.Data
public import Mathri.Pow.F32.P9.NoFma
public import Mathri.Pow.F32.PnBoundT
import Mathri.Log1p.F32.PnSpec
import Mathri.Log2.P1.Table

@[expose] public section

namespace Mathri.Compoundn.F32.P14.NoFma

open Mathri.Compoundn Mathri.Pow Mathri.Log1p Mathri.IR Mathri.F32 FloatLib.Floats
open Mathri.Log2.F32.CR.CellPoly.Gen (W C)

/-- The `log2(1 + x)` kernel. -/
abbrev Lg : Binary32 → Binary32 := l1pn32Fast Log2p1.F32.P6.Data.P2

theorem lg_ok : PzOK (fun {Δ} => l1pn32FastIR (Γ := Δ) Log2p1.F32.P6.Data.P2) Lg :=
  fun a ρ => l1pn32FastIR_eval _ a ρ

/-- `log2p1f_p6`'s FMA-free fast path: within `2^6·2^-23` of `log2(1 + x)`, relatively. -/
theorem log_rel : CzLog Lg (2 ^ (6 : ℤ) * 2 ^ (-23 : ℤ)) :=
  czLog_of_ulp (NL := 6) fun x hx hlo hhi h1 => by
    have := l1pn32Fast_spec Log2p1.F32.P6.Data.inst2 hx hlo hhi h1
    rw [Log2.baseL_true] at this
    simpa using this

/-- The faithful FMA-free core of `compoundnf_p0`, on `(x, n)`, in the context `[n, x]`. -/
def slowIR : Exp [.u64, .f32] .u32 :=
  cmMagIR "compoundnf_log2p1_nofma" "compoundnf_ker_nofma" W C (pwE2CoreIR Exp2.F32.Inst.W)

theorem slow_ok (x : Binary32) (n : BitVec 64) :
    slowIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      cmMag W C (pwE2Core Exp2.F32.Inst.W) x n :=
  cmCallIR_ok "compoundnf_core_nofma" "compoundnf_log2p1_nofma" "compoundnf_ker_nofma" W C
    (ec := fun {Γ} => pwE2CoreIR (Γ := Γ) Exp2.F32.Inst.W) (ecF := pwE2Core Exp2.F32.Inst.W)
    (fun sb r ρ => pwE2CoreIR_eval _ _ sb r ρ) (Γ := [.u64, .f32]) (v# 1) (v# 0)
    (.cons n (.cons x .nil))

theorem slow_spec (x : Binary32) (n : BitVec 64) (hd : CompoundnDom32 x n) :
    (cmMag W C (pwE2Core Exp2.F32.Inst.W) x n).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (cmMag W C (pwE2Core Exp2.F32.Inst.W) x n)) ((1 + val x) ^ n.toInt) 0 :=
  cmMag_p0 Log2.F32.CR.CellPoly.Gen.tab Log2.F32.CR.CellPoly.Gen.inst
    (Log2.cpAcc_of_ok Log2.F32.CR.CellPoly.Gen.poly) (fun t htf h1 h2 => by
      obtain ⟨f, e⟩ := pwE_spec Exp2.F32.Inst.inst htf h1 h2
      exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩) hd

theorem bound : PzBoundT (1 / 2 ^ 22) (2 ^ (6 : ℤ) * 2 ^ (-23 : ℤ)) Pow.F32.NoFma.ExpCert.ε 14 :=
  pzBoundT14 (by positivity) (by norm_num) (by unfold Pow.F32.NoFma.ExpCert.ε; positivity)
    Pow.F32.NoFma.ExpCert.ε_le8 (by unfold Pow.F32.NoFma.ExpCert.ε; norm_num)

/-- The core, as the C function `compoundnf_core_p14_nofma`. -/
def mag {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  czCallIR (l1pn32FastIR Log2p1.F32.P6.Data.P2) (e2mKIR Pow.F32.NoFma.ExpCert.cw)
    "compoundnf_core_p14_nofma" "compoundnf_core_p14_nofma_slow" slowIR x n

theorem mag_ok : CmMagOK mag (czCore Lg Pow.F32.P9.NoFma.K (cmMag W C (pwE2Core Exp2.F32.Inst.W))) :=
  czCallIR_ok lg_ok Pow.F32.P9.NoFma.ker_ok _ _ slow_ok

/-- `mathri_compoundnf_p14` without FMA. -/
def compoundnf_p14 : CertifiedCompoundnf where
  fn := ⟨"mathri_compoundnf_p14", cmfIR mag⟩
  p := 14
  theorem_ := "Mathri.Compoundn.F32.P14.NoFma.compoundnf_p14"
  sound := by
    have h : (⟨"mathri_compoundnf_p14", cmfIR mag⟩ : Fn2N).run =
        cmfG (czCore Lg Pow.F32.P9.NoFma.K (cmMag W C (pwE2Core Exp2.F32.Inst.W))) :=
      funext fun x => funext fun n => by simp only [Fn2N.run, Exp.eval]; exact cmfIR_eval mag_ok x n
    rw [h]
    exact compoundnf_pn log_rel Pow.F32.NoFma.ExpCert.ker_ok bound slow_spec

end Mathri.Compoundn.F32.P14.NoFma
