/-
The binary32 `asinh`, `acosh` and `atanh` kernels in any rounding mode around any binary64 `log2`
kernel `K` of `LKerOK` (`asinhKerGM`, `acoshKerGM`, `atanhKerGM`: the models of
`Mathri.Asinh.F32.AnyMode` with the kernel a parameter), with the same bounds (`KerMOK`: within
`2^-28` of the function, `asinhKerGM_ok` and the like).
-/
module

public import Mathri.Asinh.F32.P0.Lp
public import Mathri.Asinh.F32.AnyMode.Kernel
import Mathri.Asinh.F32.AnyMode.ArgCosh
import Mathri.Asinh.F32.AnyMode.ArgTanh
import Mathri.Asinh.F32.AnyMode.Lp
import Mathri.Asinh.F32.Core
import Mathri.Asinh.F32.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)
open Mathri.IR (Mode)

open Mathri.Atan (ofNatBits_abs32)

set_option exponentiation.threshold 2000

/-! ## The models -/

/-- `asinh a` on `ax` in the mode `m`. -/
def asinhKerGM (m : Mode) (K : Binary64 → Binary64 → Binary64 × Binary64) (ax : BitVec 32) :
    Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  let a2 := mul64M m a a
  lpGM m K (add64M m a (ExecFloat.Binary.div a2
    (add64M m (f64w wOne) (ExecFloat.Binary.sqrt (add64M m (f64w wOne) a2) m)) m))

/-- `acosh x` on `ux` in the mode `m`. -/
def acoshKerGM (m : Mode) (K : Binary64 → Binary64 → Binary64 × Binary64) (ux : BitVec 32) :
    Binary64 :=
  let t := sub64M m (extM m (ExecFloat.Binary.ofNatBits ux.toNat)) (f64w wOne)
  lpGM m K (add64M m t (ExecFloat.Binary.sqrt (mul64M m t (add64M m t (f64w wTwo))) m))

/-- `atanh a` on `ax` in the mode `m`. -/
def atanhKerGM (m : Mode) (K : Binary64 → Binary64 → Binary64 × Binary64) (ax : BitVec 32) :
    Binary64 :=
  let a := extM m (ExecFloat.Binary.ofNatBits ax.toNat)
  mul64M m (lpGM m K (ExecFloat.Binary.div (add64M m a a) (sub64M m (f64w wOne) a) m))
    (f64w Mathri.Sinh.wHalf)

/-! ## The kernels -/

set_option maxRecDepth 8000

/-- `L` within `2^-30` of `log(1 + u)`, itself within `c·2^-52` of `F`. -/
private theorem combM {y L F c : ℝ} (hc : 0 < c) (hc5 : c ≤ 5) (h1 : |y - L| ≤ L / 2 ^ 30)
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

theorem asinhKerGM_ok (m : Mode) {K : Binary64 → Binary64 → Binary64 × Binary64}
    (hK : LKerOK K) :
    KerMOK (asinhKerGM m K) (fun x => wordOf x &&& 0x7fffffff#32)
      (fun x => Real.arsinh |F32.val x|) (fun x => 1 / 2 ^ 12 ≤ |F32.val x|) := by
  intro x hx ht
  obtain ⟨fa, va⟩ := extM_spec m (F32.abs_fin hx)
  rw [F32.val_abs hx] at va
  have r2 := F32.abs_val_lt x hx
  rw [show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num, ← va] at r2
  simp only [asinhKerGM, add64M, mul64M]
  rw [ofNatBits_abs32, ← va]
  obtain ⟨fw, w0, w1, ew⟩ := asinhArgM_spec m fa (by rw [va]; exact ht) r2
  generalize ExecFloat.Binary.add (extM m (ExecFloat.Binary.abs x)) (ExecFloat.Binary.div
    (ExecFloat.Binary.mul (extM m (ExecFloat.Binary.abs x)) (extM m (ExecFloat.Binary.abs x)) m)
    (ExecFloat.Binary.add (f64w wOne) (ExecFloat.Binary.sqrt (ExecFloat.Binary.add (f64w wOne)
      (ExecFloat.Binary.mul (extM m (ExecFloat.Binary.abs x)) (extM m (ExecFloat.Binary.abs x)) m)
        m) m) m) m) m = w at fw w0 w1 ew ⊢
  obtain ⟨fy, ey⟩ := lpGM_spec m hK fw w0 w1
  have hw0 : (0 : ℝ) ≤ val w := le_trans (by positivity) w0
  obtain ⟨hF, e, hy⟩ := combM (by norm_num) (by norm_num) ey ew (log_le_100 hw0 w1)
  exact ⟨fy, hF, e, hy⟩

theorem atanhKerGM_ok (m : Mode) {K : Binary64 → Binary64 → Binary64 × Binary64}
    (hK : LKerOK K) :
    KerMOK (atanhKerGM m K) (fun x => wordOf x &&& 0x7fffffff#32)
      (fun x => Real.artanh |F32.val x|)
      (fun x => 1 / 2 ^ 12 ≤ |F32.val x| ∧ |F32.val x| < 1) := by
  rintro x hx ⟨ht, h1⟩
  obtain ⟨fa, va⟩ := extM_spec m (F32.abs_fin hx)
  rw [F32.val_abs hx] at va
  simp only [atanhKerGM, add64M, sub64M, mul64M]
  rw [ofNatBits_abs32, ← va]
  obtain ⟨fw, w0, w1, ew⟩ := atanhArgM_spec m fa (by rw [va]; exact ht) (by rw [va]; exact h1)
  generalize ExecFloat.Binary.div (ExecFloat.Binary.add (extM m (ExecFloat.Binary.abs x))
    (extM m (ExecFloat.Binary.abs x)) m) (ExecFloat.Binary.sub (f64w wOne)
      (extM m (ExecFloat.Binary.abs x)) m) m = w at fw w0 w1 ew ⊢
  obtain ⟨fy, ey⟩ := lpGM_spec m hK fw w0 w1
  have hw0 : (0 : ℝ) ≤ val w := le_trans (by positivity) w0
  obtain ⟨hF, e, hy⟩ := combM (by norm_num) (by norm_num) ey ew (log_le_100 hw0 w1)
  generalize lpGM m K w = y at fy e hy ⊢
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

theorem acoshKerGM_ok (m : Mode) {K : Binary64 → Binary64 → Binary64 × Binary64}
    (hK : LKerOK K) :
    KerMOK (acoshKerGM m K) wordOf (fun x => Real.arcosh (F32.val x)) (fun x => 1 ≤ F32.val x) := by
  intro x hx h1
  obtain ⟨fa, va⟩ := extM_spec m hx
  simp only [acoshKerGM, add64M, sub64M, mul64M]
  rw [show (ExecFloat.Binary.ofNatBits (wordOf x).toNat : Binary32) = x by
    rw [Mathri.F32.wordOf_toNat]; exact ExecFloat.Binary.ofNatBits_toNatBits x, ← va]
  rcases eq_or_lt_of_le h1 with e1 | e1
  · obtain ⟨fw, vw⟩ := acoshArgM_one m fa (by rw [va]; exact e1.symm)
    obtain ⟨fy, vy⟩ := lpGM_zero m hK fw vw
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
  obtain ⟨fw, w0, w1, ew⟩ := acoshArgM_spec m fa hx23 r2
  generalize ExecFloat.Binary.add (ExecFloat.Binary.sub (extM m x) (f64w wOne) m)
    (ExecFloat.Binary.sqrt (ExecFloat.Binary.mul (ExecFloat.Binary.sub (extM m x) (f64w wOne) m)
      (ExecFloat.Binary.add (ExecFloat.Binary.sub (extM m x) (f64w wOne) m) (f64w wTwo) m) m) m)
    m = w at fw w0 w1 ew ⊢
  obtain ⟨fy, ey⟩ := lpGM_spec m hK fw w0 w1
  have hw0 : (0 : ℝ) ≤ val w := le_trans (by positivity) w0
  obtain ⟨hF, e, hy⟩ := combM (by norm_num) (by norm_num) ey ew (log_le_100 hw0 w1)
  exact ⟨fy, hF, e, hy⟩

end Mathri.Asinh
