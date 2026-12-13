/-
The binary32 `asinh`, `acosh` and `atanh` kernels in any rounding mode (`asinhKerM` and the like):
within `2^-28` of the function, relatively, on the inputs that reach them (`|x| ≥ 2^-12` for
`asinh` and `atanh`, which return `x` below; `x ≥ 1` for `acosh`, exactly `0` at `x = 1`). The
argument is within a few `2^-52` (`asinhArgM_spec` and the like), `L` within `2^-30` (`lpM_spec`).
-/
import Mathri.Asinh.F32.AnyMode.Lp
import Mathri.Asinh.F32.AnyMode.ArgCosh
import Mathri.Asinh.F32.AnyMode.ArgTanh
import Mathri.Asinh.F32.Core

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp2 (f64w)
open Mathri.Atan (wordOf ofNatBits_abs32)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-- A kernel `ker` on the word `wd x`, within `2^-28` of `F x ≥ 0` on the inputs `dom`, and far
below the overflow threshold. -/
def KerMOK (ker : BitVec 32 → Binary64) (wd : Binary32 → BitVec 32) (F : Binary32 → ℝ)
    (dom : Binary32 → Prop) : Prop :=
  ∀ x : Binary32, F32.Fin32 x → dom x →
    Fin64 (ker (wd x)) ∧ 0 ≤ F x ∧ |val (ker (wd x)) - F x| ≤ F x / 2 ^ 28 ∧
      val (ker (wd x)) ≤ 2 ^ 7

/-- `L` within `2^-30` of `log(1 + u)`, itself within `c·2^-52` of `F`. -/
theorem combM {y L F c : ℝ} (hc : 0 < c) (hc5 : c ≤ 5) (h1 : |y - L| ≤ L / 2 ^ 30)
    (h2 : |L - F| ≤ c / 2 ^ 52 * F) (hL : L ≤ 100) :
    0 ≤ F ∧ |y - F| ≤ F / 2 ^ 28 ∧ y ≤ 2 ^ 7 := by
  have hF : 0 ≤ F := by
    by_contra h
    have := abs_nonneg (L - F)
    have : c / 2 ^ 52 * F < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith only [h])
    linarith
  have e : c / 2 ^ 52 * F ≤ 5 / 2 ^ 52 * F := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hc5 (by norm_num)) hF
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  refine ⟨hF, ?_, by linarith only [a2, hL]⟩
  rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, e, hF]

theorem asinhKerM_ok (m : Mode) (hD : DivMOK) (hQ : SqrtMOK) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    KerMOK (asinhKerM m W) (fun x => wordOf x &&& 0x7fffffff#32)
      (fun x => Real.arsinh |F32.val x|) (fun x => 1 / 2 ^ 12 ≤ |F32.val x|) := by
  intro x hx ht
  obtain ⟨fa, va⟩ := extM_spec m (F32.abs_fin hx)
  rw [F32.val_abs hx] at va
  have r2 := F32.abs_val_lt x hx
  rw [show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num, ← va] at r2
  simp only [asinhKerM, Exp2.add64M, Exp2.mul64M]
  rw [ofNatBits_abs32, ← va]
  obtain ⟨fw, w0, w1, ew⟩ := asinhArgM_spec m hD hQ fa (by rw [va]; exact ht) r2
  generalize ExecFloat.Binary.add (extM m (ExecFloat.Binary.abs x)) (ExecFloat.Binary.div
    (ExecFloat.Binary.mul (extM m (ExecFloat.Binary.abs x)) (extM m (ExecFloat.Binary.abs x)) m)
    (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.sqrt (ExecFloat.Binary.add (f64w wOne)
      (ExecFloat.Binary.mul (extM m (ExecFloat.Binary.abs x)) (extM m (ExecFloat.Binary.abs x)) m)
        m) m) m) m) m = w at fw w0 w1 ew ⊢
  obtain ⟨fy, ey⟩ := lpM_spec m hD hI hP fw w0 w1
  have hw0 : (0 : ℝ) ≤ val w := le_trans (by positivity) w0
  obtain ⟨hF, e, hy⟩ := combM (by norm_num) (by norm_num) ey ew (log_le_100 hw0 w1)
  exact ⟨fy, hF, e, hy⟩

theorem atanhKerM_ok (m : Mode) (hD : DivMOK) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    KerMOK (atanhKerM m W) (fun x => wordOf x &&& 0x7fffffff#32)
      (fun x => Real.artanh |F32.val x|)
      (fun x => 1 / 2 ^ 12 ≤ |F32.val x| ∧ |F32.val x| < 1) := by
  rintro x hx ⟨ht, h1⟩
  obtain ⟨fa, va⟩ := extM_spec m (F32.abs_fin hx)
  rw [F32.val_abs hx] at va
  simp only [atanhKerM, Exp2.add64M, Exp2.sub64M, Exp2.mul64M]
  rw [ofNatBits_abs32, ← va]
  obtain ⟨fw, w0, w1, ew⟩ := atanhArgM_spec m hD fa (by rw [va]; exact ht) (by rw [va]; exact h1)
  generalize ExecFloat.Binary.div (ExecFloat.Binary.add (extM m (ExecFloat.Binary.abs x))
    (extM m (ExecFloat.Binary.abs x)) m) (ExecFloat.Binary.sub (f64w wOne)
      (extM m (ExecFloat.Binary.abs x)) m) m = w at fw w0 w1 ew ⊢
  obtain ⟨fy, ey⟩ := lpM_spec m hD hI hP fw w0 w1
  have hw0 : (0 : ℝ) ≤ val w := le_trans (by positivity) w0
  obtain ⟨hF, e, hy⟩ := combM (by norm_num) (by norm_num) ey ew (log_le_100 hw0 w1)
  generalize lpM m W w = y at fy e hy ⊢
  -- `y·0.5` is exact
  obtain ⟨fh, vh⟩ := Mathri.Sinh.half_spec
  have hy0 : 1 / 2 ^ 15 ≤ val y := by
    have hl := log1p_ge14 w0
    obtain ⟨b1, -⟩ := abs_le.1 e
    obtain ⟨-, c2⟩ := abs_le.1 ew
    linarith only [hl, b1, c2, hF]
  obtain ⟨fm, vm⟩ := mulM_spec m fy fh (by
    rw [vh, abs_mul, abs_of_nonneg (by linarith only [hy0])]; norm_num; linarith only [hy])
  have g : Model.roundAt fmt (val y * val (f64w Mathri.Sinh.wHalf)) m = val y / 2 := by
    rw [vh, roundAtM_of_onGrid m (onGrid_half' (onGrid_val fy) (by
      rw [abs_of_nonneg (by linarith only [hy0])]
      exact le_trans (by norm_num) hy0))]
    ring
  rw [g] at vm
  rw [vm]
  have hat := Real.artanh_nonneg (x := val (extM m (ExecFloat.Binary.abs x)))
  refine ⟨fm, by linarith only [hF], ?_, by linarith only [hy]⟩
  rw [show val y / 2 - Real.artanh (val (extM m (ExecFloat.Binary.abs x))) =
    (val y - 2 * Real.artanh (val (extM m (ExecFloat.Binary.abs x)))) / 2 by ring, abs_div,
    abs_two]
  linarith only [e]

theorem acoshKerM_ok (m : Mode) (hD : DivMOK) (hQ : SqrtMOK) {W : L64Words}
    {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ} (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    KerMOK (acoshKerM m W) wordOf (fun x => Real.arcosh (F32.val x)) (fun x => 1 ≤ F32.val x) := by
  intro x hx h1
  obtain ⟨fa, va⟩ := extM_spec m hx
  simp only [acoshKerM, Exp2.add64M, Exp2.sub64M, Exp2.mul64M]
  rw [show (ExecFloat.Binary.ofNatBits (wordOf x).toNat : Binary32) = x by
    rw [Mathri.Atan.wordOf_toNat]; exact ExecFloat.Binary.ofNatBits_toNatBits x, ← va]
  rcases eq_or_lt_of_le h1 with e1 | e1
  · obtain ⟨fw, vw⟩ := acoshArgM_one m hQ fa (by rw [va]; exact e1.symm)
    obtain ⟨fy, vy⟩ := lpM_zero m hD hI hP fw vw
    rw [vy, va, ← e1, Real.arcosh_zero]
    exact ⟨fy, le_refl _, by norm_num, by norm_num⟩
  have r2 := F32.abs_val_lt x hx
  rw [show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num, abs_of_nonneg (by linarith only [h1]),
    ← va] at r2
  -- a binary32 above `1` is at least `1 + 2^-23`
  have hx23 : 1 + 1 / 2 ^ 23 ≤ val (extM m x) := by
    rw [va]
    obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 0
      (by rw [abs_of_pos (by linarith only [h1])]; norm_num; exact h1)
    rw [show (2 : ℝ) ^ ((0 : ℤ) - 23) = 1 / 8388608 by norm_num] at hn
    have hn1 : (8388608 : ℝ) < n := by linarith only [hn, e1]
    have hn2 : (8388608 : ℤ) < n := by exact_mod_cast hn1
    have hn3 : (8388609 : ℝ) ≤ n := by exact_mod_cast (show (8388609 : ℤ) ≤ n by omega)
    linarith only [hn, hn3]
  obtain ⟨fw, w0, w1, ew⟩ := acoshArgM_spec m hQ fa hx23 r2
  generalize ExecFloat.Binary.add (ExecFloat.Binary.sub (extM m x) (f64w wOne) m)
    (ExecFloat.Binary.sqrt (ExecFloat.Binary.mul (ExecFloat.Binary.sub (extM m x) (f64w wOne) m)
      (ExecFloat.Binary.add (ExecFloat.Binary.sub (extM m x) (f64w wOne) m) (f64w wTwo) m) m) m)
    m = w at fw w0 w1 ew ⊢
  obtain ⟨fy, ey⟩ := lpM_spec m hD hI hP fw w0 w1
  have hw0 : (0 : ℝ) ≤ val w := le_trans (by positivity) w0
  obtain ⟨hF, e, hy⟩ := combM (by norm_num) (by norm_num) ey ew (log_le_100 hw0 w1)
  exact ⟨fy, hF, e, hy⟩

end Mathri.Asinh
