/-
What `mathri_sinhf_p2`, `mathri_sinhf_p0_sel`, `mathri_coshf_p2`, `mathri_coshf_p0_tab` and
`mathri_coshf_p0_sel` with FMA run outside round-to-nearest (`Mathri.Registry.altModes32`): the table
kernels of `mathri_sinhf_cr` and `mathri_coshf_cr` (`Mathri.Sinh.Tab.hypFn`) below 88, correctly rounded in
the caller's mode, and the faithful programs of `Mathri.Sinh.F32.P0.Inst` for what those leave to a slow
program. `_cr` itself does not serve: past the overflow threshold it gives the largest finite number in some
modes, where the promise of `_pN` is an infinity (`inf := true`). Under the axioms of `_cr`, as `Mathri.Sinh.F32.P0.DirInst` without FMA.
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
def sinhf_fn : IR.Fn1 := hypFn SC false Inst.sinhf_p0.fn "mathri_sinhf_p0_any" true

/-- `mathri_coshf_p0` with FMA, a work version. -/
def coshf_fn : IR.Fn1 := hypFn SC true Inst.coshf_p0.fn "mathri_coshf_p0" true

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

/-- Where the program is not in its kernels below 88 or in the overflow. -/
private theorem slow_or {x : Binary32} (h : ¬ (val x ≠ 0 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000)) (h' : ¬ (0x42b2d4fd ≤
      ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000)) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 ∨ 0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∨
      (0x42b00000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b2d4fd) := by
  by_cases h0 : val x = 0
  · by_cases hx : Fin32 x
    · exact .inl (word_zero hx h0)
    · have := mt (fin_iff_word x).2 hx; omega
  · have : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000 := fun hc => h ⟨h0, hc⟩
    omega

private theorem sinhf_faithful (m : IR.Mode) : SinhSpec32 (sinhf_fn.runM m) 0 := by
  have p := Inst.sinhf_p0_any m
  have cases : ∀ x : Binary32, ∀ P : Binary32 → Prop, P (Inst.sinhf_p0.fn.runM m x) →
      (val x ≠ 0 → Fin32 x → |Real.sinh (val x)| ≤ maxR → (∀ y, IsRound m (Real.sinh (val x)) y → P y)) →
      (Fin32 x → val x ≠ 0 → (2 ^ 128 ≤ Real.sinh (val x) → P inf32) ∧
        (Real.sinh (val x) ≤ -2 ^ 128 → P ninf32)) → P (sinhf_fn.runM m x) := by
    intro x P hp hc hb
    by_cases h : val x ≠ 0 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000
    · obtain ⟨fx, hv⟩ := near h.2
      refine hc h.1 fx (le_max ?_) _ ?_
      · simpa only [hypR, Bool.false_eq_true, ite_false] using hypR_le false hv
      · have e := hyp_round CR.GenSinh.ok Mathri.TMD.sinhf_cell m Inst.sinhf_p0.fn
          "mathri_sinhf_p0_any" true h.1 h.2
        simp only [hypR, Bool.false_eq_true, ite_false] at e
        exact e
    by_cases h' : 0x42b2d4fd ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000
    · have fx : Fin32 x := fin_of_magword h'.2
      obtain ⟨b1, b2⟩ := hb fx ((val_word_sign x fx).2.2.1 (by omega))
      rw [show sinhf_fn.runM m x = _ from hyp_end _ _ _ _ _ m (.inr (by omega))]
      rcases Ends.sinh_bigI m (Inst.sinhf_p0.fn.runM m) h'.1 h'.2 with ⟨a, b⟩ | ⟨a, b⟩
      · exact (congrArg P b).mpr (b1 a)
      · exact (congrArg P b).mpr (b2 a)
    · rw [show sinhf_fn.runM m x = Inst.sinhf_p0.fn.runM m x from hyp_slow _ _ _ _ _ m (slow_or h h')]
      exact hp
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x fx hx => ?_, ?_, ?_, fun x hx => ?_,
    fun x fx h0 => ?_⟩
  · refine cases x (fun y => Fin32 y ∧ |val y - Real.sinh (val x)| ≤
      2 ^ (0 : ℤ) * ulp (Real.sinh (val x))) (p.1 x fx hx) (fun _ _ hb y hy => ?_) fun _ _ => ?_
    · rw [zpow_zero, one_mul]; exact Mathri.Exp2.isRound_err_ulp_abs hy hb
    · rw [abs_lt] at hx
      exact ⟨fun h => absurd hx.2 (not_lt.2 h), fun h => absurd hx.1 (not_lt.2 h)⟩
  · refine cases x (fun y => y = inf32) (p.2.1 x fx hx) (fun _ _ hb => ?_)
      fun _ _ => ⟨fun _ => rfl, fun h => ?_⟩
    · linarith only [hx, le_abs_self (Real.sinh (val x)), hb, lt_max]
    · linarith only [hx, h, show (0 : ℝ) < 2 ^ 128 by norm_num]
  · refine cases x (fun y => y = ninf32) (p.2.2.1 x fx hx) (fun _ _ hb => ?_)
      fun _ _ => ⟨fun h => ?_, fun _ => rfl⟩
    · linarith only [hx, neg_le_abs (Real.sinh (val x)), hb, lt_max]
    · linarith only [hx, h, show (0 : ℝ) < 2 ^ 128 by norm_num]
  · exact cases inf32 (fun y => y = inf32) p.2.2.2.1 (fun _ h => absurd h (by decide))
      fun h => absurd h (by decide)
  · exact cases ninf32 (fun y => y = ninf32) p.2.2.2.2.1 (fun _ h => absurd h (by decide))
      fun h => absurd h (by decide)
  · exact cases x (fun y => ExecFloat.Binary.isNaN y = true) (p.2.2.2.2.2.1 x hx)
      (fun _ h => (nan_not_fin hx h).elim) fun h => (nan_not_fin hx h).elim
  · exact cases x (fun y => y = x) (p.2.2.2.2.2.2 x fx h0) (fun h => absurd h0 h) fun _ h => absurd h0 h

def sinhf_p0 : CertifiedSinhf where
  fn := sinhf_fn
  p := 0
  theorem_ := "Mathri.Sinh.F32.P0.DirTab.sinhf_p0"
  sound := by exact Inst.rn (sinhf_faithful .nearest)

/-- **Faithful in every rounding mode.** -/
theorem sinhf_any (m : IR.Mode) : SinhSpec32 (sinhf_p0.fn.runM m) sinhf_p0.p := sinhf_faithful m

private theorem coshf_faithful (m : IR.Mode) : CoshSpec32 (coshf_fn.runM m) 0 := by
  have p := Inst.coshf_p0_any m
  have cases : ∀ x : Binary32, ∀ P : Binary32 → Prop, P (Inst.coshf_p0.fn.runM m x) →
      (Fin32 x → |Real.cosh (val x)| ≤ maxR → (∀ y, IsRound m (Real.cosh (val x)) y → P y)) →
      (Fin32 x → 2 ^ 128 ≤ Real.cosh (val x) → P inf32) → P (coshf_fn.runM m x) := by
    intro x P hp hc hb
    by_cases h : val x ≠ 0 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000
    · obtain ⟨fx, hv⟩ := near h.2
      refine hc fx (le_max ?_) _ ?_
      · simpa only [hypR, ite_true] using hypR_le true hv
      · have e := hyp_round CR.GenCosh.ok Mathri.TMD.coshf_cell m Inst.coshf_p0.fn
          "mathri_coshf_p0" true h.1 h.2
        simp only [hypR, ite_true] at e
        exact e
    by_cases h' : 0x42b2d4fd ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000
    · rw [show coshf_fn.runM m x = _ from hyp_end _ _ _ _ _ m (.inr (by omega))]
      obtain ⟨a, b⟩ := Ends.cosh_bigI m (Inst.coshf_p0.fn.runM m) h'.1 h'.2
      exact (congrArg P b).mpr (hb (fin_of_magword h'.2) a)
    · rw [show coshf_fn.runM m x = Inst.coshf_p0.fn.runM m x from hyp_slow _ _ _ _ _ m (slow_or h h')]
      exact hp
  refine ⟨fun x fx hx => ?_, fun x fx hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · refine cases x (fun y => Fin32 y ∧ |val y - Real.cosh (val x)| ≤
      2 ^ (0 : ℤ) * ulp (Real.cosh (val x))) (p.1 x fx hx) (fun _ hb y hy => ?_)
      fun _ h => absurd hx (not_lt.2 h)
    rw [zpow_zero, one_mul]; exact Mathri.Exp2.isRound_err_ulp_abs hy hb
  · refine cases x (fun y => y = inf32) (p.2.1 x fx hx) (fun _ hb => ?_) fun _ _ => rfl
    linarith only [hx, le_abs_self (Real.cosh (val x)), hb, lt_max]
  · exact cases x (fun y => ExecFloat.Binary.isNaN y = true) (p.2.2.1 x hx)
      (fun h => (nan_not_fin hx h).elim) fun h => (nan_not_fin hx h).elim
  · exact cases inf32 (fun y => y = inf32) p.2.2.2.1 (fun h => absurd h (by decide))
      fun h => absurd h (by decide)
  · exact cases ninf32 (fun y => y = inf32) p.2.2.2.2 (fun h => absurd h (by decide))
      fun h => absurd h (by decide)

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
