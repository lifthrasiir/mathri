/-
The binary32 `asinh`, `acosh` and `atanh` kernels of `Mathri.Asinh.F32.Fn` within `16·2^-53` of
the functions, relatively (`asinhKer_ok`, `acoshKer_ok`, `atanhKer_ok`, in the form `KerOK` the
shells of `Mathri.Asinh.F32.Spec` take): the argument `w` puts `log(1 + w)` within `4`, `6` and
`3·2^-53` of the function (`Red`), and `L(w)` is within `8·2^-53` of `log(1 + w)` (`Kernel`).
-/
module

public import Mathri.Asinh.F32.Spec
public import Mathri.Asinh.F32.Kernel
public import Mathri.Asinh.F32.Red

@[expose] public section

namespace Mathri.Asinh

set_option maxRecDepth 10000
set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats Mathri.Log2 Mathri.Exp2
open Mathri.F32 (ax_toNat ofW wordOf wordOf_toNat)
open Mathri.Atan (ofW_spec)

/-- The two errors together. -/
private theorem comb {y L F c : ℝ} (hc : 0 < c) (hc7 : c ≤ 7) (h1 : |y - L| ≤ 8 / 2 ^ 53 * L)
    (h2 : |L - F| ≤ c / 2 ^ 53 * F) (hL : L ≤ 100) :
    0 ≤ F ∧ |y - F| ≤ 16 / 2 ^ 53 * F ∧ y ≤ 2 ^ 7 := by
  have hF : 0 ≤ F := by
    by_contra h
    have := abs_nonneg (L - F)
    have : c / 2 ^ 53 * F < 0 := mul_neg_of_pos_of_neg (by positivity) (by linarith only [h])
    linarith
  obtain ⟨a1, a2⟩ := abs_le.1 h1
  obtain ⟨b1, b2⟩ := abs_le.1 h2
  have hLF : L ≤ (1 + 7 / 2 ^ 53) * F := by
    have : c / 2 ^ 53 * F ≤ 7 / 2 ^ 53 * F := by
      apply mul_le_mul_of_nonneg_right _ hF; linarith only [hc7]
    linarith only [b2, this]
  have hc' : c / 2 ^ 53 * F ≤ 7 / 2 ^ 53 * F := by
    apply mul_le_mul_of_nonneg_right _ hF; linarith only [hc7]
  refine ⟨hF, ?_, by linarith only [a2, hL]⟩
  rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2, hLF, hc', hF]

/-- `log(1 + w) ≤ 100` for `w ≤ 2^130`. -/
theorem log_le_100 {w : ℝ} (h0 : 0 ≤ w) (h : w ≤ 2 ^ 130) : Real.log (1 + w) ≤ 100 := by
  have h1 : Real.log (1 + w) ≤ Real.log (2 ^ 131) :=
    Real.log_le_log (by linarith only [h0]) (by linarith only [h])
  rw [Real.log_pow] at h1
  have := Real.log_two_lt_d9
  push_cast at h1; linarith only [h1, this]

/-- `log(1 + w) ≥ 0` for `w ≥ 0`. -/
private theorem log1p_nonneg {w : ℝ} (h0 : 0 ≤ w) : 0 ≤ Real.log (1 + w) :=
  Real.log_nonneg (by linarith only [h0])

/-- A binary32 `x ≠ 0` is at least `2^-149` in magnitude, and below `2^128`. -/
private theorem f32_range {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    1 / 2 ^ 149 ≤ |F32.val x| ∧ |F32.val x| < 2 ^ 128 := by
  have h1 := Mathri.Sinh.f32_min hx h0
  have h2 := F32.abs_val_lt x hx
  refine ⟨by rw [show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℤ) by norm_num]; exact h1, ?_⟩
  rw [show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num] at h2; exact h2

/-! ## asinh -/

theorem asinhKer_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    KerOK (asinhKerF W) (fun x => wordOf x &&& 0x7fffffff#32)
      (fun x => Real.arsinh |F32.val x|) (fun x => F32.val x ≠ 0) := by
  intro x hx h0
  obtain ⟨fa, va⟩ := ofW_spec hx
  obtain ⟨r1, r2⟩ := f32_range hx h0
  rw [← va] at r1 r2
  have hr := asinhArg_spec fa r1 r2
  dsimp only at hr
  obtain ⟨fw, w0, w1, ew⟩ := hr
  obtain ⟨fy, ey⟩ := lpF_spec hI hP fw w0 w1
  have hw0 : (0 : ℝ) ≤ val _ := le_trans (by positivity) w0
  obtain ⟨hF, e, hy⟩ := comb (by norm_num) (by norm_num) ey ew (log_le_100 hw0 w1)
  simp only [asinhKerF]
  rw [← va]
  exact ⟨fy, hF, e, hy⟩

/-! ## atanh -/

/-- Half a grid point of at least `2^-1000` is a grid point. -/
theorem onGrid_half' {v : ℝ} (hv : OnGrid v) (hE : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v|) :
    OnGrid (v * (1 / 2)) := by
  obtain ⟨m, e, rfl, hm, he⟩ := hv
  have he' : -1060 ≤ e := by
    by_contra h
    have h1 : (2 : ℝ) ^ e ≤ 2 ^ (-1061 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : |(m : ℝ)| < 2 ^ 53 := by exact_mod_cast hm
    rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)] at hE
    have h3a := mul_le_mul_of_nonneg_left h1 (abs_nonneg (m : ℝ))
    have h3b := mul_lt_mul_of_pos_right h2 (zpow_pos (by norm_num : (0 : ℝ) < 2) (-1061))
    have h4 : (2 : ℝ) ^ 53 * 2 ^ (-1061 : ℤ) = 2 ^ (-1008 : ℤ) := by
      rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]; norm_num
    have h5 : (2 : ℝ) ^ (-1008 : ℤ) ≤ 2 ^ (-1000 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  refine ⟨m, e - 1, ?_, hm, by omega⟩
  rw [zpow_sub₀ (by norm_num), zpow_one]; ring

/-- `s·0.5` is exact for `2^-1000 ≤ |s| ≤ 2^200`. -/
private theorem half_exact' {s : Binary64} (hs : Fin64 s) (h1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val s|)
    (h2 : |val s| ≤ 2 ^ 200) :
    Fin64 (s * f64w Mathri.Sinh.wHalf) ∧ val (s * f64w Mathri.Sinh.wHalf) = val s / 2 := by
  obtain ⟨hf, hv⟩ := Mathri.Sinh.half_spec
  have hm : Fin64 (s * f64w Mathri.Sinh.wHalf) := mul_fin hs hf (by
    rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have : (2 : ℝ) ^ (200 : ℕ) ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [h2, this])
  refine ⟨hm, ?_⟩
  rw [mul_exact hm (by rw [hv]; exact onGrid_half' (onGrid_val hs) h1), hv]; ring

theorem atanhKer_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    KerOK (atanhKerF W) (fun x => wordOf x &&& 0x7fffffff#32)
      (fun x => Real.artanh |F32.val x|) (fun x => F32.val x ≠ 0 ∧ |F32.val x| < 1) := by
  rintro x hx ⟨h0, h1⟩
  obtain ⟨fa, va⟩ := ofW_spec hx
  obtain ⟨r1, -⟩ := f32_range hx h0
  rw [← va] at r1 h1
  simp only [atanhKerF]
  rw [← va]
  set a := ofW (wordOf x &&& 0x7fffffff#32)
  have hr := atanhArg_spec fa r1 h1
  dsimp only at hr
  set w := (a + a) / (f64w wOne - a)
  obtain ⟨fw, w0, w1, ew⟩ := hr
  obtain ⟨fy, ey⟩ := lpF_spec hI hP fw w0 w1
  have hw0 : (0 : ℝ) ≤ val w := le_trans (by positivity) w0
  obtain ⟨hF, e, hy⟩ := comb (by norm_num) (by norm_num) ey ew (log_le_100 hw0 w1)
  have hL := log1p_tiny w0
  obtain ⟨e1, e2⟩ := abs_le.1 ey
  have hlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val (lpF W w)| := by
    rw [show (2 : ℝ) ^ (-1000 : ℤ) = 1 / 2 ^ 1000 by norm_num]
    refine le_trans ?_ (le_abs_self _)
    linarith only [e1, hL]
  have hhi : |val (lpF W w)| ≤ 2 ^ 200 := by
    rw [abs_le]; constructor <;> linarith only [e1, e2, hL, log_le_100 hw0 w1]
  obtain ⟨fh, vh⟩ := half_exact' fy hlo hhi
  refine ⟨fh, by linarith only [hF], ?_, by rw [vh]; linarith only [hy]⟩
  rw [vh]
  have : |val (lpF W w) / 2 - Real.artanh (val a)| =
      |val (lpF W w) - 2 * Real.artanh (val a)| / 2 := by
    rw [← abs_two, ← abs_div, abs_two]; congr 1; ring
  rw [this]; linarith only [e]

/-! ## acosh -/

/-- The word of a binary32 `x ≥ 0` is its own magnitude's. -/
private theorem word_pos {x : Binary32} (hp : ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    wordOf x = wordOf x &&& 0x7fffffff#32 := by
  apply BitVec.eq_of_toNat_eq
  rw [ax_toNat, wordOf_toNat, Nat.mod_eq_of_lt hp]

theorem acoshKer_ok {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) :
    KerOK (acoshKerF W) wordOf (fun x => Real.arcosh (F32.val x)) (fun x => 1 ≤ F32.val x) := by
  intro x hx h1
  have hp : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc; have := (F32.val_word_sign x hx).2.1 (by omega); linarith only [this, h1]
  obtain ⟨fa, va⟩ := ofW_spec hx
  rw [← word_pos hp] at fa va
  rw [abs_of_nonneg (by linarith only [h1])] at va
  simp only [acoshKerF]
  rw [← va]
  rcases eq_or_lt_of_le h1 with e1 | e1
  · obtain ⟨fw, vw⟩ := acoshArg_one fa (by rw [va]; exact e1.symm)
    dsimp only at fw vw
    obtain ⟨fy, vy⟩ := lpF_zero hI hP fw vw
    rw [vy, va, ← e1, Real.arcosh_zero]
    exact ⟨fy, le_refl _, by norm_num, by norm_num⟩
  have r2 := F32.abs_val_lt x hx
  rw [show (2 : ℝ) ^ (128 : ℤ) = 2 ^ 128 by norm_num, abs_of_nonneg (by linarith only [h1]),
    ← va] at r2
  have hr := acoshArg_spec fa (by rw [va]; exact e1) r2
  dsimp only at hr
  obtain ⟨fw, w0, w1, ew⟩ := hr
  obtain ⟨fy, ey⟩ := lpF_spec hI hP fw w0 w1
  have hw0 : (0 : ℝ) ≤ val _ := le_trans (by positivity) w0
  obtain ⟨hF, e, hy⟩ := comb (by norm_num) (by norm_num) ey ew (log_le_100 hw0 w1)
  exact ⟨fy, hF, e, hy⟩

end Mathri.Asinh
