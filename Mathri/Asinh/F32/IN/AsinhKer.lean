/-
The values of the kernels of `mathri_asinhf_cr` below 8 as `Mathri.Asinh.F32.IN.Arm` takes them.
-/
module

public import Mathri.Asinh.F32.CR.Tab.Asinh
import Mathri.Asinh.F32.IN.Arm

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The cells' kernel. -/
theorem asKer_ok (m : Mode) {W : List (BitVec 64)} {t0 : List ℤ} {ts : List (List ℤ)}
    (hW : asTabOK W t0 ts = true) {x : Binary32} (hx : F32.Fin32 x)
    (hc : ((F32.wordOf x &&& 0x7fffffff#32) - 0x3d800000#32).toNat < (0x03800000#32).toNat) :
    Fin64 (asKerM m W (F32.wordOf x &&& 0x7fffffff#32) (extM m x)) ∧
      1 / 2 ^ 20 ≤ |val (asKerM m W (F32.wordOf x &&& 0x7fffffff#32) (extM m x))| ∧
      |val (asKerM m W (F32.wordOf x &&& 0x7fffffff#32) (extM m x))| ≤ 200 ∧
      |val (asKerM m W (F32.wordOf x &&& 0x7fffffff#32) (extM m x)) - Real.arsinh (F32.val x)| ≤
        25 / 2 ^ 42 * |val (asKerM m W (F32.wordOf x &&& 0x7fffffff#32) (extM m x))| := by
  obtain ⟨y1, y4, fr, g, σ, hσ, hxσ, vr, g1, g2⟩ := asKerM_spec m hW hx hc
  set r := asKerM m W (F32.wordOf x &&& 0x7fffffff#32) (extM m x)
  set y := Real.arsinh |F32.val x|
  have gp : 1 / 128 ≤ g := by linarith only [g2, y1]
  have g0 : 0 < g := by linarith only [gp]
  have hy : Real.arsinh (F32.val x) = σ * y := by
    rcases hσ with rfl | rfl
    · rw [one_mul] at hxσ ⊢; exact congrArg Real.arsinh hxσ
    · rw [neg_one_mul] at hxσ ⊢
      rw [show F32.val x = -|F32.val x| from hxσ, Real.arsinh_neg]
  have aσ : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have ar : |val r| = g := by rw [vr, abs_mul, aσ, one_mul, abs_of_pos g0]
  refine ⟨fr, by rw [ar]; exact le_trans (by norm_num) gp, by rw [ar]; linarith only [g1, y4, y1], ?_⟩
  rw [ar, hy, vr, ← mul_sub, abs_mul, aσ, one_mul, abs_le]
  constructor <;> linarith only [g1, g2, y1]

/-- The small arguments' kernel. -/
theorem asOdd_ok (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hc : ((F32.wordOf x &&& 0x7fffffff#32) - 0x39800000#32).toNat < (0x04000000#32).toNat) :
    Fin64 (oddM m 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7 (extM m x)) ∧
      1 / 2 ^ 20 ≤ |val (oddM m 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7 (extM m x))| ∧
      |val (oddM m 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7 (extM m x))| ≤ 200 ∧
      |val (oddM m 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7 (extM m x)) -
        Real.arsinh (F32.val x)| ≤ 1 / 2 ^ 39 *
        |val (oddM m 0xbfc5555555555555 0x3fb3333333333333 0xbfa6db6db6db6db7 0x3f9f1c71c71c71c7 (extM m x))| := by
  obtain ⟨lx, ux, hF, hP⟩ := as_small hx hc
  obtain ⟨fr, r1, r2, hv⟩ := oddM_near m (q1 := -1 / 6) (q2 := 3 / 40) (q3 := -5 / 112) (q4 := 35 / 1152)
    (c1 := 0xbfc5555555555555) (c2 := 0x3fb3333333333333) (c3 := 0xbfa6db6db6db6db7)
    (c4 := 0x3f9f1c71c71c71c7)
    (e := 1 / 2 ^ 39) (F := Real.arsinh) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by norm_num) hx lx ux hF hP
  have := small_ok r1 hv
  push_cast at this
  exact ⟨fr, le_trans (by norm_num) r1, r2.trans (by norm_num), this⟩

end Mathri.Asinh.Tab
