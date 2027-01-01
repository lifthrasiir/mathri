/-
`asinhf_in` and `atanhf_in` with FMA for the SPMD versions, in every rounding mode: a vector evaluates every arm
that one of its lanes takes, so here `asinhf` has one logarithm from 8 up, with the correction, and `atanhf` a
quotient and one row of the table in place of two rows. The rest is that of the scalar programs
(`Mathri.Asinh.F32.IN.AsinhTab`, `AtanhTab`).
-/
module

public import Mathri.Asinh.F32.IN.AsinhTab
public import Mathri.Asinh.F32.IN.AtanhTab
import Mathri.Asinh.F32.IN.AsinhKer
import Mathri.F32.Class
import Mathri.Log.F32.CR.LK.Err

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log.LK (Words OK lkKerM lkKerIR lkKerIR_evalM lkKerM_spec)
open Mathri.F32 (EnclX tinyBelowF tinyAboveF)

/-! ## `asinhf` -/

/-- The ends of `asinhf` in the mode `m`, around `f`. -/
def asInVM (m : Mode) (W : List (BitVec 64)) (f : Binary32 → Binary32 × Binary32) (x : Binary32) :
    Binary32 × Binary32 :=
  let ax := F32.wordOf x &&& 0x7fffffff#32
  cutArm 0x10000#32 (decide ((ax - 0x3d800000#32).toNat < (0x03800000#32).toNat)) (asKerM m W ax (extM m x)) (f x)
    (cutArm 0x4000#32 (decide ((ax - 0x39800000#32).toNat < (0x04000000#32).toNat))
      (oddM m 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7 (extM m x)) (f x)
      (cutArm wTl (decide ((ax - 0x41000000#32).toNat < (0x3e800000#32).toNat)) (asLg m x) (f x) (f x)))

/-- The program, with the table `W` and the slow program `g`. -/
def asInVFn (W : List (BitVec 64)) (g : Fn1I) (cold name : String) : Fn1I where
  name := name
  body := .note (.rem "asinhf_in: y in binary64 by the kernel of the range of |x|, and the two floats") <|
    .note (.rem "around it where they surely enclose arsinh x; else the program that decides") <|
    .note (.rem "every input") <|
    .let_ "ux" (.bits (v# 0))
    (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (cutArmIR 0x10000#32 (.expect (.ult (.isub (v# 0) (.word 0x3d800000#32)) (.word 0x03800000#32)) true)
      (asKerIR W) (g.cold cold (v# 4))
      (cutArmIR 0x4000#32 (.ult (.isub (v# 0) (.word 0x39800000#32)) (.word 0x04000000#32))
        (oddIR 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7 (v# 2))
        (g.cold cold (v# 4))
        (.ite (.ult (v# 0) (.word 0x39800000#32)) tinyBelow2IR
          (cutArmIR wTl (.ult (.isub (v# 0) (.word 0x41000000#32)) (.word 0x3e800000#32))
            (flipIR (lgIR lgW false (.ext (.ofBits (v# 0)))) (.ext (v# 2))) (g.cold cold (v# 4))
            (g.cold cold (v# 2)))))))

theorem asInVFn_runM (m : Mode) (W : List (BitVec 64)) {g : Fn1I} (hg : Tiny32 tinyBelowF (g.runM m))
    (cold name : String) (x : Binary32) : (asInVFn W g cold name).runM m x = asInVM m W (g.runM m) x := by
  refine runM_of ?_
  unfold asInVFn asInVM
  rw [Exp.evalM, Exp.evalM, Exp.evalM, Exp.evalM, Exp.evalM]
  refine cutArmIR_evalM m _ rfl (asKerIR_evalM m W _ _ x) (fun _ _ => rfl)
    (cutArmIR_evalM m _ rfl (by simp only [oddIR, Exp.evalM, Env.get]; rfl) (fun _ _ => rfl) ?_)
  rw [Exp.evalM]
  by_cases h : (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
  · refine (ite_eq_left (decide_eq_true h)).trans ?_
    rw [cutArm_false fun hc => ?_, hg x h]
    · exact tinyBelow2IR_evalM m (F32.wordOf x) x
    · have h2 := of_decide_eq_true hc
      rw [BitVec.toNat_sub, show (0x41000000#32).toNat = 0x41000000 from rfl,
        show (0x3e800000#32).toNat = 0x3e800000 from rfl] at h2
      rw [show (0x39800000#32).toNat = 0x39800000 from rfl] at h
      omega
  · refine (ite_eq_right fun hc => h (of_decide_eq_true hc)).trans ?_
    refine cutArmIR_evalM m _ rfl ?_ (fun _ _ => rfl) rfl
    simp only [flipIR, Exp.evalM, Env.get, lgIR_evalM]
    rfl

/-- **The ends of `asinhf`**, from a slow program that encloses strictly. -/
theorem asInVM_spec (m : Mode) {W : List (BitVec 64)} {t0 : List ℤ} {ts : List (List ℤ)}
    (hW : asTabOK W t0 ts = true) {f : Binary32 → Binary32 × Binary32} {x : Binary32} (hx : F32.Fin32 x)
    (hf : EnclX (f x).1 (f x).2 (Real.arsinh (F32.val x))) :
    EnclX (asInVM m W f x).1 (asInVM m W f x).2 (Real.arsinh (F32.val x)) := by
  unfold asInVM
  refine cutArm_enclX (ε := 25 / 2 ^ 42) (by decide) (by decide) (by norm_num)
    (by rw [show (0x10000#32).toNat = 0x10000 from rfl]; norm_num) (by norm_num) (fun hc => ?_) hf
    (fun _ => cutArm_enclX (ε := 1 / 2 ^ 39) (by decide) (by decide) (by norm_num)
      (by rw [show (0x4000#32).toNat = 0x4000 from rfl]; norm_num) (by norm_num) (fun hc => ?_) hf
      (fun _ => cutArm_enclX (ε := 33 / 2 ^ 43) (by decide) (by decide) (by norm_num)
        (by rw [show wTl.toNat = 0x9000 from rfl]; norm_num) (by norm_num) (fun hc => ?_) hf fun _ => hf))
  · exact asKer_ok m hW hx (of_decide_eq_true hc)
  · exact asOdd_ok m hx (of_decide_eq_true hc)
  · exact asLg_spec m hx (range_word (a := 0x41000000) (b := 0x3e800000) (by norm_num) (by norm_num)
      (of_decide_eq_true hc)).1

/-- On the zeros, the infinities and NaN the ends are `f`'s. -/
theorem asInVM_else (m : Mode) (W : List (BitVec 64)) (f : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ F32.val x ≠ 0)) : asInVM m W f x = f x := by
  refine (cutArm_false fun hc => h ?_).trans ((cutArm_false fun hc => h ?_).trans (cutArm_false fun hc => h ?_))
  · exact range_ne (a := 0x3d800000) (b := 0x03800000) (by norm_num) (by norm_num) (of_decide_eq_true hc)
  · exact range_ne (a := 0x39800000) (b := 0x04000000) (by norm_num) (by norm_num) (of_decide_eq_true hc)
  · exact range_ne (a := 0x41000000) (b := 0x3e800000) (by norm_num) (by norm_num) (of_decide_eq_true hc)

/-! ## `atanhf` -/

/-- The ends of `atanhf` in the mode `m`, around `f`. -/
def atInVM (m : Mode) (W : Words) (f : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  atArms m 0x120000#32 (lkKerM m W (atArg m x)) f x

/-- The kernel's program. -/
def atQIR (W : Words) : Exp [.u32, .f32] .f64 :=
  lkKerIR W (.let_ "xd" (.ext (v# 1)) (.div64 (.add64 (.f64 wOne64) (v# 0)) (.sub64 (.f64 wOne64) (v# 0))))

/-- The program, with the words `W` of the kernel and the slow program `g`. -/
def atInVFn (W : Words) (g : Fn1I) (cold name : String) : Fn1I := atInOf 0x120000#32 (atQIR W) g cold name

theorem atInVFn_runM (m : Mode) (W : Words) {g : Fn1I} (hg : Tiny32 tinyAboveF (g.runM m)) (cold name : String)
    (x : Binary32) : (atInVFn W g cold name).runM m x = atInVM m W (g.runM m) x :=
  atInOf_runM m (K := fun x => lkKerM m W (atArg m x))
    (fun x => by unfold atQIR; rw [lkKerIR_evalM]; rfl) hg cold name x

/-- **The ends of `atanhf`**, from a slow program that encloses strictly. -/
theorem atInVM_spec (m : Mode) {W : Words} (h : OK (1 / 2) W) {f : Binary32 → Binary32 × Binary32} {x : Binary32}
    (hx : F32.Fin32 x) (hf : EnclX (f x).1 (f x).2 (Real.artanh (F32.val x))) :
    EnclX (atInVM m W f x).1 (atInVM m W f x).2 (Real.artanh (F32.val x)) := by
  unfold atInVM atArms
  refine cutArm_enclX (ε := 1 / 2 ^ 33 + 1 / 2 ^ 37) (by decide) (by decide) (by norm_num)
    (by rw [show (0x120000#32).toNat = 0x120000 from rfl]; norm_num) (by norm_num) (fun hc => ?_) hf
    (fun _ => cutArm_enclX (ε := 1 / 2 ^ 44) (by decide) (by decide) (by norm_num)
      (by rw [show (0x400#32).toNat = 0x400 from rfl]; norm_num) (by norm_num) (fun hc => ?_) hf fun _ => hf)
  · obtain ⟨-, h1, -⟩ := atTest_spec hc
    obtain ⟨fv, v1, v2, hv⟩ := atArg_spec m hx h1
    have a1 : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 / 2 ^ 27 := by
      rw [show (1 : ℝ) / 2 ^ 27 = 2 ^ (-27 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have a2 : (2 : ℝ) ^ 27 < 2 ^ (129 : ℤ) := by norm_num
    obtain ⟨fr, hb, k1, k2⟩ := lkKerM_spec m h fv (a1.trans v1) (v2.trans_lt a2)
    have hY := atTest_ge hc
    obtain ⟨w1, w2⟩ := abs_le.1 hv
    have e3 : |val (lkKerM m W (atArg m x)) - Real.artanh (F32.val x)| ≤ 1 / 2 ^ 38 := by
      rw [abs_le]; constructor <;> linarith only [w1, w2, k1, k2]
    have t1 := abs_sub_abs_le_abs_sub (Real.artanh (F32.val x)) (val (lkKerM m W (atArg m x)))
    rw [abs_sub_comm] at t1
    exact ⟨fr, by linarith only [t1, e3, hY], hb.trans (by norm_num), by linarith only [t1, e3, hY]⟩
  · exact atOdd_ok m hx (of_decide_eq_true hc)

/-- On the zeros and for `|x| ≥ 1`, infinities and NaN the ends are `f`'s. -/
theorem atInVM_else (m : Mode) (W : Words) (f : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ |F32.val x| < 1 ∧ F32.val x ≠ 0)) : atInVM m W f x = f x := atArms_else _ _ _ f h

end Mathri.Asinh.Tab
