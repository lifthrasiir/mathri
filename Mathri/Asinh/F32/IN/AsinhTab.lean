/-
`asinhf_in` with FMA in every rounding mode, by the kernels of `mathri_asinhf_cr` (`Mathri.Asinh.F32.IN.Arm`).
-/
module

public import Mathri.Asinh.F32.IN.Arm
public import Mathri.Asinh.F32.IN.AsinhFar
import Mathri.Asinh.F32.IN.AsinhKer
public import Mathri.Asinh.F32.CR.Tab.Asinh
public import Mathri.Asinh.F32.IN.TinyEnds
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F64.Mode
import Mathri.F64.Scale
import Mathri.Log.F32.CR.LK.Data

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (truncF trunc_enclX EnclX tinyBelowF)
/-- The ends of `asinhf` in the mode `m`, around `f`. -/
def asInM (m : Mode) (W : List (BitVec 64)) (f : Binary32 → Binary32 × Binary32) (x : Binary32) :
    Binary32 × Binary32 :=
  let ax := F32.wordOf x &&& 0x7fffffff#32
  cutArm 0x10000#32 (decide ((ax - 0x3d800000#32).toNat < (0x03800000#32).toNat)) (asKerM m W ax (extM m x)) (f x)
    (cutArm 0x4000#32 (decide ((ax - 0x39800000#32).toNat < (0x04000000#32).toNat))
      (oddM m 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7 (extM m x)) (f x)
      (cutArm wTl (decide ((ax - 0x41000000#32).toNat < (0x09800000#32).toNat)) (asLg m x) (f x) (asFar m f x)))

/-- The program, with the table `W` and the slow program `g`. -/
def asInFn (W : List (BitVec 64)) (g : Fn1I) (cold name : String) : Fn1I where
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
        (cutArmIR wTl (.ult (.isub (v# 0) (.word 0x41000000#32)) (.word 0x09800000#32))
          (flipIR (lgIR lgW false (.ext (.ofBits (v# 0)))) (.ext (v# 2))) (g.cold cold (v# 4)) (asFarIR g cold)))))

theorem asInFn_runM (m : Mode) (W : List (BitVec 64)) {g : Fn1I} (hg : Tiny32 tinyBelowF (g.runM m))
    (cold name : String) (x : Binary32) : (asInFn W g cold name).runM m x = asInM m W (g.runM m) x := by
  refine runM_of ?_
  unfold asInFn asInM
  rw [Exp.evalM, Exp.evalM, Exp.evalM, Exp.evalM, Exp.evalM]
  refine cutArmIR_evalM m _ rfl (asKerIR_evalM m W _ _ x) (fun _ _ => rfl)
    (cutArmIR_evalM m _ rfl (by simp only [oddIR, Exp.evalM, Env.get]; rfl) (fun _ _ => rfl)
      (cutArmIR_evalM m _ rfl ?_ (fun _ _ => rfl) (asFarIR_evalM m hg cold x)))
  simp only [flipIR, Exp.evalM, Env.get, lgIR_evalM]
  rfl

private theorem asLog {x : Binary32} (h0 : 0 < abs (F32.val x)) (h8 : 8 ≤ |F32.val x|) :
    1 ≤ Real.arsinh |F32.val x| := by
  refine (log8 h8).trans ?_
  unfold Real.arsinh
  exact Real.log_le_log h0 (by linarith only [Real.sqrt_nonneg (1 + |F32.val x| ^ 2)])

/-- The logarithm's kernels for `|x| ≥ 8`. -/
theorem asLg_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h : 0x41000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    Fin64 (asLg m x) ∧ 1 / 2 ^ 20 ≤ |val (asLg m x)| ∧ |val (asLg m x)| ≤ 200 ∧
      |val (asLg m x) - Real.arsinh (F32.val x)| ≤ 33 / 2 ^ 43 * |val (asLg m x)| := by
  have hv8 := ge_word hx (by norm_num) h
  rw [val8.1] at hv8
  have p0 : 0 < |F32.val x| := by linarith only [hv8]
  have ex : (ExecFloat.Binary.ofNatBits (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32) =
      ExecFloat.Binary.abs x := by
    rw [F32.ax_toNat, ← F32.toNatBits_abs32, ExecFloat.Binary.ofNatBits_toNatBits]
  have hax := F32.abs_fin hx
  obtain ⟨fX, vX⟩ := extM_spec m hax
  have vX' : val (extM m (ExecFloat.Binary.abs x)) = |F32.val x| := by rw [vX, F32.val_abs hx]
  have hg := arsinh_large p0
  have hg1 := asLog p0 hv8
  have e := lg_ends m Mathri.Log.F32.CR.LK.Data.ok false fX hax vX
      (by rw [vX']; exact hv8) (by rw [vX']; simpa only [Bool.false_eq_true, ite_false] using hg) hg1
  unfold asLg
  rw [ex]
  obtain ⟨k1, k2, k3⟩ := log_ok hg1 e
  exact sgn_ok (extM_spec m hx).1 (extM_spec m hx).2 e.1 k1 k2 k3

private theorem asLh_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h : 0x4a800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    Fin64 (asLh m x) ∧ 1 / 2 ^ 20 ≤ |val (asLh m x)| ∧ |val (asLh m x)| ≤ 200 ∧
      |val (asLh m x) - Real.arsinh (F32.val x)| ≤ 33 / 2 ^ 43 * |val (asLh m x)| := by
  have hv22 := ge_word hx (by norm_num) h
  rw [val8.2] at hv22
  have p0 : 0 < |F32.val x| := lt_of_lt_of_le (by norm_num) hv22
  obtain ⟨fY, vY⟩ := extM_spec m hx
  obtain ⟨fa, -, a1, a2⟩ := sp64_abs fY (by rw [word_ext m hx (by omega)]; omega)
  have va : val (ExecFloat.Binary.ofNatBits (absW (extM m x)).toNat : Binary64) = |F32.val x| := by
    rw [← vY]; exact a1.trans a2.symm
  have hg := arsinh_large p0
  have hg1 := asLog p0 (le_trans (by norm_num) hv22)
  have e := lh_ends m Mathri.Log.F32.CR.LK.Data.ok fa (F32.abs_fin hx) (va.trans (F32.val_abs hx).symm)
      (by rw [va]; exact hv22) (by rw [va]; exact hg) hg1
  unfold asLh
  obtain ⟨k1, k2, k3⟩ := log_ok hg1 e
  exact sgn_ok fY vY e.1 k1 k2 k3

/-- **The ends of `asinhf`**, from a slow program that encloses strictly. -/
theorem asInM_spec (m : Mode) {W : List (BitVec 64)} {t0 : List ℤ} {ts : List (List ℤ)}
    (hW : asTabOK W t0 ts = true) {f : Binary32 → Binary32 × Binary32} {x : Binary32} (hx : F32.Fin32 x)
    (hf : EnclX (f x).1 (f x).2 (Real.arsinh (F32.val x))) :
    EnclX (asInM m W f x).1 (asInM m W f x).2 (Real.arsinh (F32.val x)) := by
  unfold asInM
  refine cutArm_enclX (ε := 25 / 2 ^ 42) (by decide) (by decide) (by norm_num)
    (by rw [show (0x10000#32).toNat = 0x10000 from rfl]; norm_num) (by norm_num) (fun hc => ?_) hf
    (fun n1 => cutArm_enclX (ε := 1 / 2 ^ 39) (by decide) (by decide) (by norm_num)
      (by rw [show (0x4000#32).toNat = 0x4000 from rfl]; norm_num) (by norm_num) (fun hc => ?_) hf
      (fun n2 => cutArm_enclX (ε := 33 / 2 ^ 43) (by decide) (by decide) (by norm_num)
        (by rw [show wTl.toNat = 0x9000 from rfl]; norm_num) (by norm_num) (fun hc => ?_) hf fun n3 => ?_))
  · exact asKer_ok m hW hx (of_decide_eq_true hc)
  · exact asOdd_ok m hx (of_decide_eq_true hc)
  · exact asLg_spec m hx (range_word (a := 0x41000000) (b := 0x09800000) (by norm_num) (by norm_num)
      (of_decide_eq_true hc)).1
  · unfold asFar
    split_ifs with h1 h2
    · exact hf
    · have h3 : 0x4a800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
        rw [BitVec.toNat_sub, F32.ax_toNat, show (1#32).toNat = 1 from rfl,
          show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl] at h1
        rw [F32.ax_toNat, show (0x39800000#32).toNat = 0x39800000 from rfl] at h2
        rw [decide_eq_true_eq, BitVec.toNat_sub, F32.ax_toNat] at n1 n2 n3
        have e : (0x3d800000#32).toNat = 0x3d800000 ∧ (0x03800000#32).toNat = 0x03800000 ∧
          (0x39800000#32).toNat = 0x39800000 ∧ (0x04000000#32).toNat = 0x04000000 ∧
          (0x41000000#32).toNat = 0x41000000 ∧ (0x09800000#32).toNat = 0x09800000 := by decide
        have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
        rw [e.1, e.2.1] at n1
        rw [e.2.2.1, e.2.2.2.1] at n2
        rw [e.2.2.2.2.1, e.2.2.2.2.2] at n3
        omega
      obtain ⟨a1, a2, a3, a4⟩ := asLh_spec m hx h3
      refine trunc_enclX (ε := 33 / 2 ^ 43) (by decide) (by decide) a1 (le_trans ?_ a2) (a3.trans (by norm_num))
        (by norm_num) (by rw [show wTl.toNat = 0x9000 from rfl]; norm_num) (by norm_num) a4 hf
      rw [show (1 : ℝ) / 2 ^ 20 = 2 ^ (-20 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · exact hf

/-- On the zeros, the infinities and NaN the ends are `f`'s. -/
theorem asInM_else (m : Mode) (W : List (BitVec 64)) (f : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ F32.val x ≠ 0)) : asInM m W f x = f x := by
  refine (cutArm_false fun hc => h ?_).trans ((cutArm_false fun hc => h ?_).trans
    ((cutArm_false fun hc => h ?_).trans ?_))
  · exact range_ne (a := 0x3d800000) (b := 0x03800000) (by norm_num) (by norm_num) (of_decide_eq_true hc)
  · exact range_ne (a := 0x39800000) (b := 0x04000000) (by norm_num) (by norm_num) (of_decide_eq_true hc)
  · exact range_ne (a := 0x41000000) (b := 0x09800000) (by norm_num) (by norm_num) (of_decide_eq_true hc)
  · unfold asFar
    refine ite_eq_right fun h1 => h ?_
    rw [BitVec.toNat_sub, F32.ax_toNat, show (1#32).toNat = 1 from rfl,
      show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl] at h1
    have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
    have hx : F32.Fin32 x := (F32.fin_iff_word x).2 (by omega)
    exact ⟨hx, (F32.val_word_sign x hx).2.2.1 (by omega)⟩

end Mathri.Asinh.Tab
