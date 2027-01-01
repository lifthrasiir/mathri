/-
`atanhf_in` with FMA in every rounding mode, by the kernels of `mathri_atanhf_cr_diff` (`Mathri.Asinh.F32.IN.Arm`).
-/
module

public import Mathri.Asinh.F32.CR.Tab.Atanh
public import Mathri.Asinh.F32.IN.Arm
public import Mathri.Asinh.F32.IN.TinyEnds
import Mathri.Asinh.HalfReal
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F64.Mode

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log.LK (Words OK)
open Mathri.F32 (EnclX tinyAboveF)

/-- `log(1 + x)/2 - log(1 - x)/2`. -/
def atMid (m : Mode) (W : Words) (x : Binary32) : Binary64 :=
  let v := add64M m (f64w wOne64) (extM m x)
  let w := sub64M m (f64w wOne64) (extM m x)
  add64M m (dfT m W v w) (dfQ m W v w)

/-- The arms of `atanhf`, with the kernel's value `y` from `2^-5` up and the margin `T`. -/
def atArms (m : Mode) (T : BitVec 32) (y : Binary64) (f : Binary32 → Binary32 × Binary32) (x : Binary32) :
    Binary32 × Binary32 :=
  cutArm T (atTest x) y (f x)
    (cutArm 0x400#32 (decide (((F32.wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x03800000#32).toNat))
      (oddM m 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c (extM m x)) (f x) (f x))

/-- The ends of `atanhf` in the mode `m`, around `f`. -/
def atInM (m : Mode) (W : Words) (f : Binary32 → Binary32 × Binary32) (x : Binary32) : Binary32 × Binary32 :=
  atArms m 0x100000#32 (atMid m W x) f x

/-- The program of the arms, with the kernel `k` and the slow program `g`. -/
def atInOf (T : BitVec 32) (k : Exp [.u32, .f32] .f64) (g : Fn1I) (cold name : String) : Fn1I where
  name := name
  body := .note (.rem "atanhf_in: y in binary64 by the kernel of the range of |x|, and the two floats") <|
    .note (.rem "around it where they surely enclose artanh x; else the program that decides") <|
    .note (.rem "every input") <|
    .let_ "ux" (.bits (v# 0))
    (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x397fffff#32)) false)
      (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32)) tinyAbove1IR)
    (cutArmIR T (.expect atTestIR true) k (g.cold cold (v# 3))
      (cutArmIR 0x400#32 (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x03800000#32))
        (oddIR 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c (v# 1))
        (g.cold cold (v# 3))
        (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 1#32))
          (.tcons (.ofBits (v# 0)) (.tcons (.ofBits (v# 0)) .tnil)) (g.cold cold (v# 1))))))

/-- The program, with the words `W` of the kernel. -/
def atInFn (W : Words) (g : Fn1I) (cold name : String) : Fn1I :=
  atInOf 0x100000#32 (dfKerIR W (.add64 (v# 1) (v# 0))) g cold name

/-- On the tiny inputs the ends are `f`'s. -/
private theorem atArms_tiny (m : Mode) (T : BitVec 32) (y : Binary64) (f : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : (F32.wordOf x &&& 0x7fffffff#32).toNat < 0x39800000) : atArms m T y f x = f x := by
  have key : ∀ a b : ℕ, 0x39800000 ≤ a → a + b ≤ 2 ^ 31 → a < 2 ^ 32 →
      ¬ ((F32.wordOf x &&& 0x7fffffff#32) - BitVec.ofNat 32 a).toNat < b := fun a b h1 h2 h3 h4 => by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h3] at h4; omega
  refine (cutArm_false fun hc => ?_).trans (cutArm_false fun hc => ?_)
  · exact key 0x3d000000 0x02800000 (by norm_num) (by norm_num) (by norm_num) (of_decide_eq_true hc)
  · exact key 0x39800000 0x03800000 (by norm_num) (by norm_num) (by norm_num) (of_decide_eq_true hc)

theorem atInOf_runM (m : Mode) {T : BitVec 32} {k : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hk : ∀ x, k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (F32.wordOf x) (.cons x .nil)) = K x)
    {g : Fn1I} (hg : Tiny32 tinyAboveF (g.runM m)) (cold name : String)
    (x : Binary32) : (atInOf T k g cold name).runM m x = atArms m T (K x) (g.runM m) x := by
  refine runM_of ?_
  have hD : ((F32.wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x397fffff#32).toNat ↔
      (F32.wordOf x &&& 0x7fffffff#32).toNat < 0x39800000 ∧ ¬ (F32.wordOf x &&& 0x7fffffff#32).toNat < 1 := by
    have h1 := (F32.wordOf x &&& 0x7fffffff#32).isLt
    rw [BitVec.toNat_sub, show (1#32).toNat = 1 from rfl, show (0x397fffff#32).toNat = 0x397fffff from rfl]
    constructor
    · intro h; constructor <;> omega
    · intro h; have := h.1; have := h.2; omega
  unfold atInOf
  rw [Exp.evalM, Exp.evalM, Exp.evalM, Exp.evalM, Exp.evalM]
  by_cases h : ((F32.wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x397fffff#32).toNat
  · refine (ite_eq_left (decide_eq_true h)).trans ?_
    obtain ⟨h1, h2⟩ := hD.1 h
    rw [atArms_tiny m T _ _ h1, hg x h1]
    exact tinyAbove1IR_evalM m h2 x
  · refine (ite_eq_right fun hc => h (of_decide_eq_true hc)).trans ?_
    unfold atArms
    refine cutArmIR_evalM m _ rfl (hk x) (fun _ _ => rfl)
      (cutArmIR_evalM m _ rfl (by simp only [oddIR, Exp.evalM, Env.get]; rfl) (fun _ _ => rfl) ?_)
    rw [Exp.evalM]
    by_cases h0 : (F32.wordOf x &&& 0x7fffffff#32).toNat < (1#32).toNat
    · refine (ite_eq_left (decide_eq_true h0)).trans ?_
      rw [hg x (by rw [show (1#32).toNat = 1 from rfl] at h0; omega)]
      unfold tinyAboveF
      rw [ite_eq_left h0]; rfl
    · exact ite_eq_right fun hc => h0 (of_decide_eq_true hc)

theorem atInFn_runM (m : Mode) (W : Words) {g : Fn1I} (hg : Tiny32 tinyAboveF (g.runM m)) (cold name : String)
    (x : Binary32) : (atInFn W g cold name).runM m x = atInM m W (g.runM m) x :=
  atInOf_runM m (K := atMid m W) (fun x => by
    simp only [dfKerIR, Exp.evalM, Env.get, argIR_evalM, tabIR_evalM, polyIR_evalM]; rfl) hg cold name x

/-- The small arguments' kernel. -/
theorem atOdd_ok (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hc : ((F32.wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x03800000#32).toNat) :
    Fin64 (oddM m 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c (extM m x)) ∧
      1 / 2 ^ 20 ≤ |val (oddM m 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c (extM m x))| ∧
      |val (oddM m 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c (extM m x))| ≤ 200 ∧
      |val (oddM m 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c (extM m x)) -
        Real.artanh (F32.val x)| ≤ 1 / 2 ^ 44 *
        |val (oddM m 0x3fd5555555555555 0x3fc999999999999a 0x3fc2492492492492 0x3fbc71c71c71c71c (extM m x))| := by
  obtain ⟨lx, ux, hF, hP⟩ := at_small hx hc
  obtain ⟨fr, r1, r2, hv⟩ := oddM_near m (q1 := 1 / 3) (q2 := 1 / 5) (q3 := 1 / 7) (q4 := 1 / 9)
    (c1 := 0x3fd5555555555555) (c2 := 0x3fc999999999999a) (c3 := 0x3fc2492492492492)
    (c4 := 0x3fbc71c71c71c71c)
    (e := 1 / 2 ^ 44) (F := Real.artanh) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) hx lx ux hF hP
  have := small_ok r1 hv
  push_cast at this
  exact ⟨fr, le_trans (by norm_num) r1, r2.trans (by norm_num), this⟩

/-- **The ends of `atanhf`**, from a slow program that encloses strictly. -/
theorem atInM_spec (m : Mode) {W : Words} (h : OK (1 / 2) W) {f : Binary32 → Binary32 × Binary32} {x : Binary32}
    (hx : F32.Fin32 x) (hf : EnclX (f x).1 (f x).2 (Real.artanh (F32.val x))) :
    EnclX (atInM m W f x).1 (atInM m W f x).2 (Real.artanh (F32.val x)) := by
  unfold atInM atArms
  refine cutArm_enclX (ε := 1 / 10 ^ 10) (by decide) (by decide) (by norm_num)
    (by rw [show (0x100000#32).toNat = 0x100000 from rfl]; norm_num) (by norm_num) (fun hc => ?_) hf
    (fun _ => cutArm_enclX (ε := 1 / 2 ^ 44) (by decide) (by decide) (by norm_num)
      (by rw [show (0x400#32).toNat = 0x400 from rfl]; norm_num) (by norm_num) (fun hc => ?_) hf fun _ => hf)
  · obtain ⟨-, h1, -⟩ := atTest_spec hc
    have h5 := atTest_big hc
    have hY := atTest_ge hc
    obtain ⟨⟨fv, vv⟩, fw, vw⟩ := one_pm_exact m hx (le_trans (by norm_num) h5)
      (h1.trans (by norm_num))
    obtain ⟨x1, x2⟩ := abs_le.1 h1
    have a1 : (2 : ℝ) ^ (-150 : ℤ) ≤ 1 / 2 ^ 24 := by
      rw [zpow_neg, one_div]; exact inv_anti₀ (by norm_num) (by norm_num)
    have a2 : (2 : ℝ) < 2 ^ (129 : ℤ) := by norm_num
    have hl := artanh_eq_logs (x := F32.val x) (by linarith only [x1]) (by linarith only [x2])
    obtain ⟨fm, em⟩ := df_mid m h fv (by rw [vv]; exact a1.trans (by linarith only [x1]))
      (by rw [vv]; exact lt_of_le_of_lt (by linarith only [x2]) a2) fw
      (by rw [vw]; exact a1.trans (by linarith only [x2]))
      (by rw [vw]; exact lt_of_le_of_lt (by linarith only [x1]) a2)
    rw [vv, vw, show 1 / 2 * Real.log (1 + F32.val x) - 1 / 2 * Real.log (1 - F32.val x) =
      Real.artanh (F32.val x) by rw [hl]; ring] at em
    change |val (atMid m W x) - _| ≤ _ at em
    have t1 := abs_sub_abs_le_abs_sub (Real.artanh (F32.val x)) (val (atMid m W x))
    have t2 := abs_sub_abs_le_abs_sub (val (atMid m W x)) (Real.artanh (F32.val x))
    rw [abs_sub_comm] at t1
    have hb : |Real.artanh (F32.val x)| ≤ 100 := by
      have p1 : 1 / 2 ^ 24 ≤ 1 - F32.val x := by linarith only [x2]
      have p2 : 1 / 2 ^ 24 ≤ 1 + F32.val x := by linarith only [x1]
      have b : ∀ {y : ℝ}, 1 / 2 ^ 24 ≤ y → y ≤ 2 → |Real.log y| ≤ 24 := by
        intro y h1 h2
        have hp : 0 < y := lt_of_lt_of_le (by norm_num) h1
        have l2 := Real.log_two_lt_d9
        have l0 := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
        have c1 := Real.log_le_log (by norm_num) h1
        have c2 := Real.log_le_log hp h2
        rw [one_div, Real.log_inv, Real.log_pow] at c1
        push_cast at c1
        norm_num at l2
        rw [abs_le]; constructor <;> linarith only [c1, c2, l2, l0]
      have q1 := abs_le.1 (b p1 (by linarith only [x1]))
      have q2 := abs_le.1 (b p2 (by linarith only [x2]))
      rw [hl, abs_le]
      constructor <;> linarith only [q1.1, q1.2, q2.1, q2.2]
    exact ⟨fm, by linarith only [t1, em, hY], by linarith only [t2, em, hb], by linarith only [t1, em, hY]⟩
  · exact atOdd_ok m hx (of_decide_eq_true hc)

/-- On the zeros and for `|x| ≥ 1`, infinities and NaN the ends are `f`'s. -/
theorem atArms_else (m : Mode) (T : BitVec 32) (y : Binary64) (f : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ |F32.val x| < 1 ∧ F32.val x ≠ 0)) : atArms m T y f x = f x := by
  refine (cutArm_false fun hc => h ?_).trans (cutArm_false fun hc => h ?_)
  swap
  · obtain ⟨hx, h0⟩ := range_ne (a := 0x39800000) (b := 0x03800000) (by norm_num) (by norm_num)
      (of_decide_eq_true hc)
    exact ⟨hx, (at_small hx (of_decide_eq_true hc)).2.1.trans_lt (by norm_num), h0⟩
  · obtain ⟨a, b, c⟩ := atTest_spec hc
    exact ⟨a, b.trans_lt (by norm_num), c⟩

theorem atInM_else (m : Mode) (W : Words) (f : Binary32 → Binary32 × Binary32) {x : Binary32}
    (h : ¬ (F32.Fin32 x ∧ |F32.val x| < 1 ∧ F32.val x ≠ 0)) : atInM m W f x = f x := atArms_else _ _ _ f h

end Mathri.Asinh.Tab
