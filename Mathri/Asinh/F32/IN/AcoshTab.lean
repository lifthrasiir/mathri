/-
`acoshf_in` with FMA in every rounding mode, by the kernels of `mathri_acoshf_cr` (`Mathri.Asinh.F32.IN.Arm`).
-/
module

public import Mathri.Asinh.F32.IN.Arm
public import Mathri.Asinh.F32.CR.Tab.Acosh
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.Log.F32.CR.LK.Data

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (EnclX)
/-- The ends of `acoshf` in the mode `m`, around `f`. -/
def acInM (m : Mode) (W : List (BitVec 64)) (f : Binary32 → Binary32 × Binary32) (x : Binary32) :
    Binary32 × Binary32 :=
  cutArm 0x40000#32 (acTest (F32.wordOf x)) (acKerM m W (F32.wordOf x) (extM m x)) (f x)
    (cutArm wTl (decide ((F32.wordOf x - 0x41000000#32).toNat < (0x3e800000#32).toNat))
      (lgM m lgW true (extM m x)) (f x) (f x))

/-- The program, with the table `W` and the slow program `g`. -/
def acInFn (W : List (BitVec 64)) (g : Fn1I) (cold name : String) : Fn1I where
  name := name
  body := .note (.rem "acoshf_in: y in binary64 by the kernel of the range of x, and the two floats") <|
    .note (.rem "around it where they surely enclose arcosh x; else the program that decides") <|
    .note (.rem "every input") <|
    .let_ "ux" (.bits (v# 0))
    (cutArmIR 0x40000#32 (.expect (.ult (.isub (.isub (v# 0) (.word 0x3f800000#32)) (.word 1#32))
        (.word 0x017fffff#32)) true)
      (acKerIR W) (g.cold cold (v# 3))
      (cutArmIR wTl (.expect (.ult (.isub (v# 0) (.word 0x41000000#32)) (.word 0x3e800000#32)) true)
        (lgIR lgW true (.ext (v# 1))) (g.cold cold (v# 3)) (g.cold cold (v# 1))))

theorem acInFn_runM (m : Mode) (W : List (BitVec 64)) (g : Fn1I) (cold name : String) (x : Binary32) :
    (acInFn W g cold name).runM m x = acInM m W (g.runM m) x := by
  refine runM_of ?_
  unfold acInFn acInM
  rw [Exp.evalM, Exp.evalM, Exp.evalM, Exp.evalM]
  exact cutArmIR_evalM m _ rfl (acKerIR_evalM m W _ x) (fun _ _ => rfl)
    (cutArmIR_evalM m _ rfl (lgIR_evalM m lgW true _ _) (fun _ _ => rfl) rfl)

/-- The words of `8 ≤ x < ∞`. -/
private theorem ac_range {x : Binary32} (h : (F32.wordOf x - 0x41000000#32).toNat < (0x3e800000#32).toNat) :
    F32.Fin32 x ∧ 8 ≤ F32.val x := by
  have hb := F32.bits32_lt x
  rw [BitVec.toNat_sub, F32.wordOf_toNat, show (0x41000000#32).toNat = 0x41000000 from rfl,
    show (0x3e800000#32).toNat = 0x3e800000 from rfl] at h
  have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
  have h0 := (F32.val_word_sign x hx).1 (by omega)
  have h8 := ge_word hx (c := 0x41000000) (by norm_num) (by omega)
  rw [val8.1, abs_of_nonneg h0] at h8
  exact ⟨hx, h8⟩

/-- **The ends of `acoshf`**, from a slow program that encloses strictly. -/
theorem acInM_spec (m : Mode) {W : List (BitVec 64)} {ts : List (List ℤ)} (hW : acTabOK W ts = true)
    {f : Binary32 → Binary32 × Binary32} {x : Binary32}
    (hf : EnclX (f x).1 (f x).2 (Real.arcosh (F32.val x))) :
    EnclX (acInM m W f x).1 (acInM m W f x).2 (Real.arcosh (F32.val x)) := by
  unfold acInM
  refine cutArm_enclX (ε := 30 / 2 ^ 40) (by decide) (by decide) (by norm_num)
    (by rw [show (0x40000#32).toNat = 0x40000 from rfl]; norm_num) (by norm_num) (fun hc => ?_) hf
    (fun _ => cutArm_enclX (ε := 33 / 2 ^ 43) (by decide) (by decide) (by norm_num)
      (by rw [show wTl.toNat = 0x9000 from rfl]; norm_num) (by norm_num) (fun hc => ?_) hf fun _ => hf)
  · obtain ⟨a1, a2, fr, r1, r2⟩ := acKerM_spec m hW hc
    set r := acKerM m W (F32.wordOf x) (extM m x)
    have r0 : 1 / 2 ^ 15 ≤ val r := by linarith only [r2, a1]
    have ar : |val r| = val r := abs_of_pos (lt_of_lt_of_le (by norm_num) r0)
    refine ⟨fr, by rw [ar]; exact le_trans (by norm_num) r0, by rw [ar]; linarith only [r1, a1, a2], ?_⟩
    rw [ar, abs_le]
    constructor <;> linarith only [r1, r2, a1]
  · obtain ⟨hx, h8⟩ := ac_range (of_decide_eq_true hc)
    obtain ⟨fX, vX⟩ := extM_spec m hx
    have hg := arcosh_large (x := F32.val x) (by linarith only [h8])
    have hg1 : 1 ≤ Real.arcosh (F32.val x) := by
      refine (log8 h8).trans ?_
      unfold Real.arcosh
      exact Real.log_le_log (by linarith only [h8]) (by linarith only [Real.sqrt_nonneg (F32.val x ^ 2 - 1)])
    have e := lg_ends m Mathri.Log.F32.CR.LK.Data.ok true fX hx vX (by rw [vX]; exact h8)
      (by rw [vX]; simpa only [ite_true] using hg) hg1
    obtain ⟨k1, k2, k3⟩ := log_ok hg1 e
    have ar : |val (lgM m lgW true (extM m x))| = val (lgM m lgW true (extM m x)) :=
      abs_of_pos (by linarith only [k1])
    rw [ar]
    exact ⟨e.1, le_trans (by norm_num) k1, k2, k3⟩

/-- Off `(1, ∞)` the ends are `f`'s. -/
theorem acInM_else (m : Mode) (W : List (BitVec 64)) (f : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ 1 < F32.val x)) : acInM m W f x = f x := by
  refine (cutArm_false fun ht => h ?_).trans (cutArm_false fun ht => h ?_)
  · unfold acTest at ht
    obtain ⟨hx, x1, -⟩ := cellC_spec m (of_decide_eq_true ht)
    exact ⟨hx, x1⟩
  · obtain ⟨hx, x1⟩ := ac_range (of_decide_eq_true ht)
    exact ⟨hx, by linarith only [x1]⟩

end Mathri.Asinh.Tab
