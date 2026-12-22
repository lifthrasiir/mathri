/-
`mathri_compoundnf_p14`: within `2^14` ulp with no axiom, all in binary32 on the fast path
(`Mathri.Compoundn.czCore`). The `log2(1 + x)` kernel is the fast path of `log2p1f_p6`
(`Mathri.Log1p.l1p32Fast`, `Mathri.Log2p1.F32.P6.Data`, within `2^6` ulp), the `2^r` kernel that of
`exp2f_p6` (`Mathri.Pow.F32.P14.Inst`); the other inputs run the faithful core of
`compoundnf_p0` (`Mathri.Compoundn.cmMag`).
-/
module

public import Mathri.Compoundn.F32.PnSpec
public import Mathri.Compoundn.F32.P0.Inst
public import Mathri.Log2p1.F32.P6.Data
public import Mathri.Pow.F32.P14.Inst
public import Mathri.Pow.F32.PnBoundT
import Mathri.Log1p.F32.PnSpec
import Mathri.Log2.P1.Table

@[expose] public section

namespace Mathri.Compoundn.F32.P14.Inst

open Mathri.Compoundn Mathri.Pow Mathri.Log1p Mathri.IR Mathri.F32 FloatLib.Floats
open Mathri.Pow.F32.P14.Inst (K ker_ok)
open Mathri.Log2.F32.CR.CellPoly.Gen (W C)

/-- The `log2(1 + x)` kernel. -/
abbrev Lg : Binary32 → Binary32 := l1p32Fast Log2p1.F32.P6.Data.P2

theorem lg_ok : PzOK (fun {Δ} => l1p32FastIR (Γ := Δ) Log2p1.F32.P6.Data.P2) Lg :=
  fun a ρ => l1p32FastIR_eval _ a ρ

/-- `log2p1f_p6`'s fast path: within `2^6·2^-23` of `log2(1 + x)`, relatively. -/
theorem log_rel : CzLog Lg (2 ^ (6 : ℤ) * 2 ^ (-23 : ℤ)) :=
  czLog_of_ulp (NL := 6) fun x hx hlo hhi h1 => by
    have := l1p32Fast_spec Log2p1.F32.P6.Data.inst2 hx hlo hhi h1
    rw [Log2.baseL_true] at this
    simpa using this

/-- The faithful core of `compoundnf_p0`, on `(x, n)`, in the context `[n, x]`. -/
def slowIR : Exp [.u64, .f32] .u32 :=
  cmMagIR "compoundnf_log2p1" "compoundnf_ker" W C pqCoreIR

theorem slow_ok (x : Binary32) (n : BitVec 64) :
    slowIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      cmMag W C pqCoreF x n :=
  cmCallIR_ok "compoundnf_core" "compoundnf_log2p1" "compoundnf_ker" W C
    (fun sb r ρ => pqCoreIR_eval _ sb r ρ) (Γ := [.u64, .f32]) (v# 1) (v# 0) (.cons n (.cons x .nil))

theorem slow_spec (x : Binary32) (n : BitVec 64) (hd : CompoundnDom32 x n) :
    (cmMag W C pqCoreF x n).toNat < 2 ^ 31 ∧
      Close32 (ofW32 (cmMag W C pqCoreF x n)) ((1 + val x) ^ n.toInt) 0 :=
  cmMag_p0 Log2.F32.CR.CellPoly.Gen.tab Log2.F32.CR.CellPoly.Gen.inst
    (Log2.cpAcc_of_ok Log2.F32.CR.CellPoly.Gen.poly) (fun t htf h1 h2 => by
      obtain ⟨f, e⟩ := pqE_spec Pow.F32.P0.Cert.einst htf h1 h2
      exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))⟩) hd

theorem bound : PzBoundT (1 / 2 ^ 22) (2 ^ (6 : ℤ) * 2 ^ (-23 : ℤ)) Exp2.F32.P6.Cert.ε 14 :=
  pzBoundT14 (by positivity) (by norm_num) (by unfold Exp2.F32.P6.Cert.ε; positivity)
    Exp2.F32.P6.Cert.ε_le8 (by unfold Exp2.F32.P6.Cert.ε; norm_num)

/-- The core, as the C function `compoundnf_core_p14`. -/
def mag {Γ : List Ty} (x : Exp Γ .f32) (n : Exp Γ .u64) : Exp Γ .u32 :=
  czCallIR (l1p32FastIR Log2p1.F32.P6.Data.P2) (Exp2.e2pKIR Exp2.F32.P6.Cert.cw)
    "compoundnf_core_p14" "compoundnf_core_p14_slow" slowIR x n

theorem mag_ok : CmMagOK mag (czCore Lg K (cmMag W C pqCoreF)) :=
  czCallIR_ok lg_ok ker_ok _ _ slow_ok

/-- `mathri_compoundnf_p14`. -/
def compoundnf_p14 : CertifiedCompoundnf where
  fn := ⟨"mathri_compoundnf_p14", cmfIR mag⟩
  p := 14
  theorem_ := "Mathri.Compoundn.F32.P14.Inst.compoundnf_p14"
  sound := by
    have h : (⟨"mathri_compoundnf_p14", cmfIR mag⟩ : Fn2N).run =
        cmfG (czCore Lg K (cmMag W C pqCoreF)) :=
      funext fun x => funext fun n => by simp only [Fn2N.run, Exp.eval]; exact cmfIR_eval mag_ok x n
    rw [h]
    exact compoundnf_pn log_rel Exp2.F32.P6.Cert.ker_ok bound slow_spec

end Mathri.Compoundn.F32.P14.Inst
