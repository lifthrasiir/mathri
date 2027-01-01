/-
What `mathri_sinhf_p2`, `mathri_sinhf_p0_sel`, `mathri_coshf_p2`, `mathri_coshf_p0_tab` and
`mathri_coshf_p0_sel` with FMA run outside round-to-nearest (`Mathri.Registry.altModes32`): the table
kernels of `mathri_sinhf_cr` and `mathri_coshf_cr` (`Mathri.Sinh.Tab.hypFn`) below 88, correctly rounded in
the caller's mode, and the faithful programs of `Mathri.Sinh.F32.P0.Inst` from there up. `_cr` itself does
not serve: past the overflow threshold it gives the largest finite number in some modes, where the
promise of `_pN` is an infinity. Under the axioms of `_cr`, as `Mathri.Sinh.F32.P0.DirInst` without FMA.
-/
module

public import Mathri.Sinh.F32.CR.GenSinh
public import Mathri.Sinh.F32.CR.GenCosh
public import Mathri.Sinh.F32.P0.Inst
public import Mathri.Sinh.F32.P0.GenCoshTab
public import Mathri.Sinh.F32.P0.GenCoshSel
public import Mathri.Sinh.F32.P0.GenSinhSel
public import Mathri.Sinh.F32.P2.GenSinh
public import Mathri.Sinh.F32.P2.GenCosh
public import Mathri.Sinh.F32.P2.Alt
import Mathri.Exp2.F32.AnyMode.CREnds
import Mathri.F32.RoundUlp
import Mathri.F32.Class
import Mathri.F32.Grid
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Sinh.F32.P0.DirTab

open Mathri.F32 Mathri.Sinh.Tab FloatLib.Floats

/-- `mathri_sinhf_p0_any` with FMA. -/
def sinhf_fn : IR.Fn1 := hypFn SC false Inst.sinhf_p0.fn "mathri_sinhf_p0_any"

/-- `mathri_coshf_p0` with FMA, a work version. -/
def coshf_fn : IR.Fn1 := hypFn SC true Inst.coshf_p0.fn "mathri_coshf_p0"

private theorem near {x : Binary32} (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000) :
    Fin32 x ∧ |val x| < 88 := by
  have fx : Fin32 x := fin_of_magword (by omega)
  refine ⟨fx, ?_⟩
  have := (word_cmp32 fx (c := 0x42b00000) (by norm_num)).1 h
  rwa [show wordAbs32 0x42b00000 = 88 by unfold wordAbs32; norm_num] at this

private theorem le_max {y : ℝ} (h : |y| ≤ 2 ^ (127 : ℤ)) : |y| ≤ maxR := by
  refine h.trans ?_
  rw [maxR, posMax_eq]; norm_num

private theorem lt_max : maxR < 2 ^ 128 := by rw [maxR, posMax_eq]; norm_num

private theorem sinhf_faithful (m : IR.Mode) : SinhSpec32 (sinhf_fn.runM m) 0 := by
  have p := Inst.sinhf_p0_any m
  have c := CR.GenSinh.spec m
  have cases : ∀ x : Binary32, ∀ P : Binary32 → Prop, P (Inst.sinhf_p0.fn.runM m x) →
      (Fin32 x → |Real.sinh (val x)| ≤ maxR → P (CR.GenSinh.fn.runM m x)) → P (sinhf_fn.runM m x) := by
    intro x P hp hc
    by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000
    · rw [show sinhf_fn.runM m x = CR.GenSinh.fn.runM m x from hyp_on _ _ _ _ _ _ m h]
      obtain ⟨fx, hv⟩ := near h
      exact hc fx (le_max (by simpa only [hypR, Bool.false_eq_true, ite_false] using hypR_le false hv))
    · rw [show sinhf_fn.runM m x = Inst.sinhf_p0.fn.runM m x from hyp_off _ _ _ _ m (not_lt.1 h)]
      exact hp
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, ?_, ?_, fun x hx => ?_,
    fun x fx h0 => ?_⟩
  · refine cases x (fun y => Fin32 y ∧ |val y - Real.sinh (val x)| ≤
      2 ^ (0 : ℤ) * ulp (Real.sinh (val x))) (p.1 x fx hx) fun _ hb => ?_
    rw [zpow_zero, one_mul]
    by_cases h0 : val x = 0
    · rw [c.2.2.2.2 x fx h0, h0, Real.sinh_zero, sub_zero, abs_zero]
      exact ⟨fx, (ulp_spec 0).elim fun c hc => hc.2.1 ▸ (two_zpow_pos c).le⟩
    · exact Mathri.Exp2.isRound_err_ulp_abs (c.1 x fx h0) hb
  · refine cases x (fun y => y = inf32) (p.2.1 x fx hx) fun _ hb => ?_
    linarith only [hx, le_abs_self (Real.sinh (val x)), hb, lt_max]
  · refine cases x (fun y => y = ninf32) (p.2.2.1 x fx hx) fun _ hb => ?_
    linarith only [hx, neg_le_abs (Real.sinh (val x)), hb, lt_max]
  · exact cases inf32 (fun y => y = inf32) p.2.2.2.1 fun _ _ => c.2.1
  · exact cases ninf32 (fun y => y = ninf32) p.2.2.2.2.1 fun _ _ => c.2.2.1
  · exact cases x (fun y => ExecFloat.Binary.isNaN y = true) (p.2.2.2.2.2.1 x hx)
      fun _ _ => c.2.2.2.1 x hx
  · exact cases x (fun y => y = x) (p.2.2.2.2.2.2 x fx h0) fun _ _ => c.2.2.2.2 x fx h0

def sinhf_p0 : CertifiedSinhf where
  fn := sinhf_fn
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.DirTab.sinhf_p0"
  sound := by exact Inst.rn (sinhf_faithful .nearest)

/-- **Faithful in every rounding mode.** -/
theorem sinhf_any (m : IR.Mode) : SinhSpec32 (sinhf_p0.fn.runM m) sinhf_p0.p := sinhf_faithful m

private theorem coshf_faithful (m : IR.Mode) : CoshSpec32 (coshf_fn.runM m) 0 := by
  have p := Inst.coshf_p0_any m
  have c := CR.GenCosh.spec m
  have cases : ∀ x : Binary32, ∀ P : Binary32 → Prop, P (Inst.coshf_p0.fn.runM m x) →
      (Fin32 x → |Real.cosh (val x)| ≤ maxR → P (CR.GenCosh.fn.runM m x)) → P (coshf_fn.runM m x) := by
    intro x P hp hc
    by_cases h : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000
    · rw [show coshf_fn.runM m x = CR.GenCosh.fn.runM m x from hyp_on _ _ _ _ _ _ m h]
      obtain ⟨fx, hv⟩ := near h
      exact hc fx (le_max (by simpa only [hypR, ite_true] using hypR_le true hv))
    · rw [show coshf_fn.runM m x = Inst.coshf_p0.fn.runM m x from hyp_off _ _ _ _ m (not_lt.1 h)]
      exact hp
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · refine cases x (fun y => Fin32 y ∧ |val y - Real.cosh (val x)| ≤
      2 ^ (0 : ℤ) * ulp (Real.cosh (val x))) (p.1 x fx hx) fun _ hb => ?_
    rw [zpow_zero, one_mul]
    exact Mathri.Exp2.isRound_err_ulp_abs (c.1 x fx) hb
  · refine cases x (fun y => y = inf32) (p.2.1 x fx hx) fun _ hb => ?_
    linarith only [hx, le_abs_self (Real.cosh (val x)), hb, lt_max]
  · exact cases x (fun y => ExecFloat.Binary.isNaN y = true) (p.2.2.1 x hx) fun _ _ => c.2.1 x hx
  · exact cases inf32 (fun y => y = inf32) p.2.2.2.1 fun _ _ => c.2.2.1
  · exact cases ninf32 (fun y => y = inf32) p.2.2.2.2 fun _ _ => c.2.2.2

def coshf_p0 : CertifiedCoshf where
  fn := coshf_fn
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.DirTab.coshf_p0"
  sound := by exact Inst.rn (coshf_faithful .nearest)

/-- **Faithful in every rounding mode.** -/
theorem coshf_any (m : IR.Mode) : CoshSpec32 (coshf_p0.fn.runM m) coshf_p0.p := coshf_faithful m

/-! The programs that run these outside round-to-nearest keep their promise in every mode. -/

theorem sinhf_p0_sel_any (m : IR.Mode) :
    SinhSpec32 (GenSinhSel.certified.fn.runAlt sinhf_p0.fn m) 0 :=
  sinhf_alt GenSinhSel.certified sinhf_p0 sinhf_any (by decide) m

theorem sinhf_p2_any (m : IR.Mode) :
    SinhSpec32 (P2.GenSinh.sinhf_p2.fn.runAlt sinhf_p0.fn m) 2 :=
  sinhf_alt P2.GenSinh.sinhf_p2 sinhf_p0 sinhf_any (show (0 : ℤ) ≤ 2 by decide) m

theorem coshf_p0_tab_any (m : IR.Mode) :
    CoshSpec32 (GenCoshTab.certified.fn.runAlt coshf_p0.fn m) 0 :=
  coshf_alt GenCoshTab.certified coshf_p0 coshf_any (by decide) m

theorem coshf_p0_sel_any (m : IR.Mode) :
    CoshSpec32 (GenCoshSel.certified.fn.runAlt coshf_p0.fn m) 0 :=
  coshf_alt GenCoshSel.certified coshf_p0 coshf_any (by decide) m

theorem coshf_p2_any (m : IR.Mode) :
    CoshSpec32 (P2.GenCosh.coshf_p2.fn.runAlt coshf_p0.fn m) 2 :=
  coshf_alt P2.GenCosh.coshf_p2 coshf_p0 coshf_any (show (0 : ℤ) ≤ 2 by decide) m

end Mathri.Sinh.F32.P0.DirTab
