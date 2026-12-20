/-
`mathri_atan2pif_p0`, the faithful binary32 `atan2pi` (no axiom): the general case of
`Mathri.Atanpi.a2pGenIRA` on the core of `Mathri.Atan.F32.Data` gives `r` within `12·2^-53·G` of
the magnitude `G` of `atan2(y, x)`, and the tail rounds `s = r·RN(1/π)`, within `16·2^-53·G/π` of
`G/π` (`Mathri.Atanpi.fast_spec`), to binary32. The program has no FMA.
-/
module

public import Mathri.Atanpi.F32.Atan2Body
public import Mathri.Atanpi.F32.Atan2Shell
public import Mathri.Atanpi.F32.CR.Ker
public import Mathri.Atanpi.Atan2Spec
public import Mathri.Atan.F32.Data
import Mathri.Atanpi.F32.Atan2ShellSpec
import Mathri.Atanpi.F32.Atan2Fast
import Mathri.Atan2.F32.Spec
import Mathri.F32.LastRnd
import Mathri.F32.Word
import Mathri.Sin.F32.P0.CW
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf)
open Mathri.Atan (AtWords AtInst atB)
open Mathri.Atan2 (a2fG a2fF quot_spec TailCtx)

set_option exponentiation.threshold 2000

/-- The tail of `atan2pif_p0`: `RN32(r·RN(1/π))`. -/
def a2pTailP0 (r _a _b : Binary64) (_xpos _inv : Bool) : BitVec 32 :=
  BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (r * f64w wAtpInvPi)))

/-- The tail as a program, in the context `[r, a, b, xpos, inv, …]`. -/
def a2pTailP0IR {Γ : List Ty} : Exp (TailCtx Γ) .u32 :=
  .bits (.rnd (.mul64 (v# 0) (.f64 wAtpInvPi)))

/-- `atan2pif_p0` with the core `W`. -/
def atan2pifP0Fn (W : AtWords) (name : String) : Fn2 :=
  ⟨name, atan2pfIR (a2pGenIRA W a2pTailP0IR)⟩

theorem atan2pifP0Fn_run (W : AtWords) (name : String) (y x : Binary32) :
    (atan2pifP0Fn W name).run y x = atan2pfG (a2pGenA W a2pTailP0) y x := by
  unfold Fn2.run atan2pifP0Fn Exp.eval
  rw [atan2pfIR_eval _ (genF := a2pGenA W a2pTailP0)
    (fun ux ax ay ρ => a2pGenIRA_eval _ W (fun r a b xp iv ρ => rfl) ux ax ay ρ)]

/-- **`atan2pif_p0` is faithful.** -/
theorem atan2pfG_p0 {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) :
    Atan2piSpec32 (atan2pfG (a2pGenA W a2pTailP0)) 0 := by
  refine ⟨fun y x hy hx hy0 hx0 => ?_, atan2pfG_ends _⟩
  obtain ⟨a, b, xpos, inv, -, -, -, fa, fb, ga, -, ha0, hab, hb1, hG, hgen⟩ :=
    a2pGen_setup W a2pTailP0 hx hy hx0 hy0
  obtain ⟨r, rf, re, hbody⟩ := a2pBody_cases hI a2pTailP0 fa fb ga ha0 hb1 hab xpos inv
  have hb0 : 0 < val b := lt_of_lt_of_le ha0 hab
  obtain ⟨-, -, -, -, hQlo, hQ1⟩ := quot_spec fa fb ga ha0 hb0 hb1 hab
  have hQ0 : 0 < val a / val b := lt_of_lt_of_le (by norm_num) hQlo
  -- the range of `G`
  have hG0 : 1 / 2 ^ 302 ≤ a2fG xpos inv (val a / val b) ∧ a2fG xpos inv (val a / val b) ≤ 4 := by
    have hφ0 : 0 ≤ arctan (val a / val b) := arctan_nonneg.2 hQ0.le
    have hφ1 : arctan (val a / val b) ≤ π / 4 := Mathri.Real.arctan_le_pi_div_four hQ1
    have hφh : val a / val b / 2 ≤ arctan (val a / val b) := by
      refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan hQ0.le)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      nlinarith only [hQ0, hQ1]
    have hp3 := pi_gt_three
    have hp4 := pi_lt_four
    unfold a2fG
    cases xpos <;> cases inv
    · simp only [Bool.false_eq_true, ite_false]
      constructor <;> linarith only [hφ0, hφ1, hp3, hp4]
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      constructor <;> linarith only [hφ0, hφ1, hp3, hp4]
    · simp only [Bool.false_eq_true, ite_false, ite_true]
      constructor <;> linarith only [hφh, hQlo, hφ1, hp4]
    · simp only [ite_true]
      constructor <;> linarith only [hφ0, hφ1, hp3, hp4]
  obtain ⟨sf, hv0, hv2, se⟩ := fast_spec rf hG0.1 hG0.2 re
  set v := a2fG xpos inv (val a / val b) * (1 / π) with hvd
  have hv0' : 0 < v := lt_of_lt_of_le (by norm_num) hv0
  have hs3 : |val (r * f64w wAtpInvPi)| ≤ 16777215 * 2 ^ (104 : ℤ) := by
    have := (abs_le.1 se).2
    rw [abs_le]; constructor <;> norm_num <;> nlinarith only [this, (abs_le.1 se).1, hv2, hv0']
  have hb' : |val (r * f64w wAtpInvPi) - v| ≤ 2 ^ (-25 : ℤ) * |v| := by
    rw [abs_of_pos hv0']
    refine se.trans ?_
    have : (16 : ℝ) / 2 ^ 53 ≤ 2 ^ (-25 : ℤ) := by norm_num
    exact mul_le_mul_of_nonneg_right this hv0'.le
  obtain ⟨zf, ze⟩ := F32.rndF_near.faithful sf hs3 hb'
  have hz : a2pGenA W a2pTailP0 (wordOf x) (wordOf x &&& 0x7fffffff#32) (wordOf y &&& 0x7fffffff#32) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (r * f64w wAtpInvPi))) := by
    rw [hgen, hbody]; rfl
  rw [atan2pfG_gen _ hy hx hy0 hx0 hz, F32.sgnOr_eq]
  have hs : atan2piR (F32.val y) (F32.val x) =
      (if ExecFloat.Binary.toNatBits y < 2 ^ 31 then 1 else -1) * v := by
    unfold atan2piR; rw [Mathri.Atan2.atan2R_sgn hy hy0 hx0, hvd, hG]; ring
  rw [hs, zpow_zero, one_mul]
  split_ifs
  · rw [one_mul]; exact ⟨zf, ze⟩
  · refine ⟨F32.neg_fin zf, ?_⟩
    rw [F32.val_neg zf, neg_one_mul, Mathri.Sin.ulp_neg,
      show -F32.val (rndF (r * f64w wAtpInvPi)) - -v = -(F32.val (rndF (r * f64w wAtpInvPi)) - v) by ring,
      abs_neg]
    exact ze

end Mathri.Atanpi

namespace Mathri.Atanpi.F32.P0.Atan2Gen

open Mathri.Atanpi Mathri.Atan.F32.Data

/-- `mathri_atan2pif_p0`. -/
def p0 : CertifiedAtan2pif where
  fn := atan2pifP0Fn W "mathri_atan2pif_p0"
  p := 0
  theorem_ := "Mathri.Atanpi.F32.P0.Atan2Gen.p0"
  sound := by
    have h : (atan2pifP0Fn W "mathri_atan2pif_p0").run = atan2pfG (a2pGenA W a2pTailP0) :=
      funext fun y => funext fun x => atan2pifP0Fn_run W _ y x
    rw [h]
    exact atan2pfG_p0 inst

end Mathri.Atanpi.F32.P0.Atan2Gen
