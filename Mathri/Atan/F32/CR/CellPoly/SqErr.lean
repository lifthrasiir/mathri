/-
The error of the kernels of `mathri_asinf_cr` and `mathri_acosf_cr` on the square-root reduction
(`Mathri.Atan.asqAsinKerM`, `Mathri.Atan.asqAcosKerM`) in any mode `m`: on `2^-12 ≤ |x| < 1`
(`asinf`) and `0 < |x| < 1` (`acosf`), within `2^-49·|f(x)|` of `f(x)`, the margin of the axioms
`Mathri.TMD.asinf_cell` and `Mathri.TMD.acosf_cell`.

With `a = |x|`, `w` is exact (`a·a`, or `(1 - a)/2` for `a ≥ 1/2`), `u = a` or `√w` within one
rounding, and `asq_core` bounds the rest (`asqKer_err`). Each of the four `(K, C)` then gives
`f(x)` (`Mathri.Atan.F32.CR.CellPoly.SqAcc`) through `arcsin a = π/2 - 2·arcsin √((1 - a)/2)` and
`arccos a = π/2 - arcsin a`.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.SqCore
public import Mathri.F32.Grid
import Mathri.F64.ModeSqrt

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  Mathri.Atan.F64.P0.SqData Mathri.Sinh _root_.Real
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `Z ≤ arcsin Z ≤ (21/20)·Z` on `[0, 1/2]`. -/
theorem asq_arcsin_bounds {Z : ℝ} (h0 : 0 ≤ Z) (h1 : Z ≤ 1 / 2) :
    Z ≤ arcsin Z ∧ arcsin Z ≤ 21 / 20 * Z := by
  constructor
  · have hs := sin_le (arcsin_nonneg.2 h0)
    rwa [sin_arcsin (by linarith only [h0]) (by linarith only [h1])] at hs
  · have ha := sq_approx (z := Z) (by rw [abs_of_nonneg h0]; exact h1)
    have hw0 : 0 ≤ Z ^ 2 := sq_nonneg _
    have hw1 : Z ^ 2 ≤ 1 / 4 := by nlinarith only [h0, h1]
    have hP := sqP_le hw0 hw1
    have hZ3 : |Z ^ 3 * hb sqP (Z ^ 2)| ≤ Z * (1 / 4) * (19 / 100) := by
      rw [abs_mul, abs_of_nonneg (pow_nonneg h0 3), show Z ^ 3 = Z * Z ^ 2 by ring]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hw1 h0) hP (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg h0] at ha
    have e1 := abs_le.1 ha
    have e2 := abs_le.1 hZ3
    linarith only [e1.2, e2.2, h0]

private theorem asq_half : Fin64 (f64w wAsqHalf) ∧ val (f64w wAsqHalf) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wAsqHalf) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

private theorem asq_mhalf : Fin64 (f64w wAsqMHalf) ∧ val (f64w wAsqMHalf) = -1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wAsqMHalf) (q := -1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

theorem asq_one : Fin64 (f64w wAsqOne) ∧ val (f64w wAsqOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wAsqOne) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

theorem asq_mone : Fin64 (f64w wAsqMOne) ∧ val (f64w wAsqMOne) = -1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wAsqMOne) (q := -1) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

theorem asq_two : Fin64 (f64w wAsqTwo) ∧ val (f64w wAsqTwo) = 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wAsqTwo) (q := 2) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

theorem asq_mtwo : Fin64 (f64w wAsqMTwo) ∧ val (f64w wAsqMTwo) = -2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wAsqMTwo) (q := -2) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

theorem asq_zero : Fin64 (f64w wAsqZero) ∧ val (f64w wAsqZero) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := wAsqZero) (q := 0) (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

theorem asq_mpi2 : Fin64 (f64w wAsqMPi2) ∧
    val (f64w wAsqMPi2) = -(884279719003555 / 562949953421312) := by
  obtain ⟨f, v⟩ := of_decodes (w := wAsqMPi2) (q := -(884279719003555 / 562949953421312))
    (by decide +kernel)
  exact ⟨f, by rw [v]; push_cast; ring⟩

/-- `|RN(π/2) - π/2| ≤ 10^-16`. -/
theorem asq_pi2_err : |(884279719003555 / 562949953421312 : ℝ) - π / 2| ≤ 1 / 10 ^ 16 := by
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  rw [abs_le]; constructor <;> linarith only [p1, p2]

/-- `|RN(π) - π| ≤ 2·10^-16`. -/
theorem asq_pi_err : |(884279719003555 / 281474976710656 : ℝ) - π| ≤ 2 / 10 ^ 16 := by
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  rw [abs_le]; constructor <;> linarith only [p1, p2]

/-- `a·a` is exact for a binary32 `a`. -/
private theorem asq_sq_grid {a : ℝ} (hg : F32.OnGrid a) : OnGrid (a * a) := by
  obtain ⟨n, e, hne, hn, he⟩ := hg
  refine ⟨n * n, 2 * e, ?_, ?_, by omega⟩
  · rw [hne, two_mul, zpow_add₀ (by norm_num)]; push_cast; ring
  · rw [abs_mul]
    have := mul_lt_mul'' hn hn (abs_nonneg n) (abs_nonneg n)
    have h : (2 : ℤ) ^ 24 * 2 ^ 24 ≤ 2 ^ 53 := by norm_num
    linarith only [this, h]

/-- `(1 - a)/2` is exact for a binary32 `a` of `[1/2, 1)`, and at least `2^-25`. -/
private theorem asq_half_grid {a : ℝ} (hg : F32.OnGrid a) (h0 : 1 / 2 ≤ a) (h1 : a < 1) :
    OnGrid (a * (-1 / 2) + 1 / 2) ∧ 1 / 2 ^ 25 ≤ (1 - a) / 2 := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le hg (-1)
    (by rw [abs_of_pos (by linarith only [h0])]; norm_num; linarith only [h0])
  have hp : (2 : ℝ) ^ ((-1 : ℤ) - 23) = 1 / 2 ^ 24 := by norm_num
  rw [hp] at hn
  have hn1 : (n : ℝ) < 2 ^ 24 := by
    have : (n : ℝ) = a * 2 ^ 24 := by rw [hn]; ring
    rw [this]; linarith only [h1]
  have hn0 : (0 : ℝ) ≤ n := by
    have : (n : ℝ) = a * 2 ^ 24 := by rw [hn]; ring
    rw [this]; linarith only [h0]
  have hi1 : n < 2 ^ 24 := by exact_mod_cast hn1
  have hi0 : 0 ≤ n := by exact_mod_cast hn0
  have hi2 : n ≤ 2 ^ 24 - 1 := by omega
  have hr2 : (n : ℝ) ≤ 2 ^ 24 - 1 := by exact_mod_cast hi2
  refine ⟨⟨2 ^ 24 - n, -25, ?_, ?_, by norm_num⟩, ?_⟩
  · rw [hn]; push_cast; norm_num; ring
  · rw [abs_of_pos (by omega)]; omega
  · rw [hn]; have : (1 : ℝ) / 2 ^ 25 = (1 - (2 ^ 24 - 1) / 2 ^ 24) / 2 := by norm_num
    rw [this]
    have : (n : ℝ) * (1 / 2 ^ 24) ≤ (2 ^ 24 - 1) / 2 ^ 24 := by
      rw [div_eq_mul_one_div ((2 : ℝ) ^ 24 - 1)]
      exact mul_le_mul_of_nonneg_right hr2 (by norm_num)
    linarith only [this]

private theorem asq_fin_arith {V P Q V' η : ℝ} (hη : 2 * η ≤ 1 / 2 ^ 1000) (hV0 : 0 ≤ V)
    (hP : 0 ≤ P) (hQ : Q ≤ 2 * η) (_hQ0 : 0 ≤ Q)
    (hV' : (2 + 1 / 2 ^ 50) / 2 ^ 52 * V' ≤
      (2 + 1 / 2 ^ 50) / 2 ^ 52 * (V + (1 / 2 ^ 52 * P + 2 * Q))) :
    (2 + 1 / 2 ^ 50) / 2 ^ 52 * V' +
        ((108 / 100 / 2 ^ 52 * (1 + 1 / 2 ^ 52) + 21 / 20 / 2 ^ 52 + 1 / 2 ^ 56) * P +
          (108 / 100 / 2 ^ 52 * 2 + 21 / 20 * 2) * Q) +
      1 / 2 ^ 190 ≤ 21 / 10 / 2 ^ 52 * V + 22 / 10 / 2 ^ 52 * P + 1 / 2 ^ 180 := by
  linarith only [hV', hV0, hP, hQ, hη]

variable (nf : Bool)

/-- A binary32 input times −1/2 is on the binary64 grid. -/
private theorem asq_half_input {a : ℝ} (hg : F32.OnGrid a) : OnGrid (a * (-1 / 2)) := by
  obtain ⟨n, e, hn, hm, he⟩ := hg
  refine ⟨-n, e - 1, ?_, ?_, by omega⟩
  · rw [hn, zpow_sub₀ (by norm_num)]
    push_cast
    ring
  · rw [abs_neg]; exact hm.trans_le (by norm_num)

/-- **The kernel** on the magnitude word `ax` of `a`, with `K = ±1, ±2` and `|C| ≤ 4`:
within `(2.1·|K·Z + C| + 2.2·|K|·Z)·2^-52` of `K·arcsin Z + C`, `Z = a` below `1/2` and
`√((1 - a)/2)` above (then `Z ≥ 2^-13`). -/
theorem asqKer_err (m : Mode) {K C : Binary64} {ax : BitVec 32}
    (fK : Fin64 K) (hK : val K = 1 ∨ val K = -1 ∨ val K = 2 ∨ val K = -2) (fC : Fin64 C)
    (hC : |val C| ≤ 4) (fX : F32.Fin32 (ExecFloat.Binary.ofNatBits ax.toNat : Binary32))
    {a : ℝ} (hX : F32.val (ExecFloat.Binary.ofNatBits ax.toNat : Binary32) = a)
    (ha0 : 0 < a) (ha1 : a < 1) (hlo : asqLo ax = true ↔ a < 1 / 2) {Z : ℝ}
    (hZ : (a < 1 / 2 ∧ Z = a) ∨ (1 / 2 ≤ a ∧ Z = √((1 - a) / 2))) :
    Fin64 (asqKerM nf m K C ax) ∧
      |val (asqKerM nf m K C ax) - (val K * arcsin Z + val C)| ≤
        (21 / 10 * |val K * Z + val C| + 22 / 10 * |val K| * Z) / 2 ^ 52 + 1 / 2 ^ 180 := by
  obtain ⟨fa, va⟩ := extM_spec m fX
  rw [hX] at va
  have hg : F32.OnGrid a := hX ▸ F32.onGrid_val fX
  have hk : |val K| ≤ 2 := by rcases hK with h | h | h | h <;> rw [h] <;> norm_num
  have hk0 : 0 ≤ |val K| := abs_nonneg _
  unfold asqKerM
  dsimp only
  set A := extM m (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  set k := val K
  set c := val C
  rcases hZ with ⟨hl, rfl⟩ | ⟨hh, hZ⟩
  · rw [ite_eq_left (hlo.2 hl), ite_eq_left (hlo.2 hl)]
    have hr : |val A * val A| ≤ 2 ^ (1023 : ℤ) := by
      rw [va, abs_of_pos (mul_pos ha0 ha0)]
      have : Z * Z ≤ 1 := by nlinarith only [ha0, ha1]
      exact this.trans (by norm_num)
    obtain ⟨fw, vw⟩ := mulM_exact m fa fa hr (by rw [va]; exact asq_sq_grid hg)
    rw [va] at vw
    have hZ0 := ha0.le
    obtain ⟨fy, ey⟩ := asq_core nf m fK fC fa fw hK (by rw [vw]; positivity)
      (by rw [vw]; nlinarith only [ha0, hl])
      (by rw [vw, Real.sqrt_mul_self hZ0]) (by rw [va, sub_self, abs_zero])
      (by rw [va, abs_of_pos ha0]) (le_of_lt (lt_trans hl (by norm_num))) hC
    refine ⟨fy, ey.trans ?_⟩
    rw [va]
    have hV := abs_nonneg (k * Z + c)
    have hkZ : 0 ≤ |k| * Z := mul_nonneg hk0 hZ0
    have e : |k| * (108 / 100 / 2 ^ 52 * Z + 21 / 20 * 0 + Z / 2 ^ 56) =
        (108 / 100 / 2 ^ 52 + 1 / 2 ^ 56) * (|k| * Z) := by ring
    rw [e]
    have e2 : (21 / 10 * |k * Z + c| + 22 / 10 * |k| * Z) / 2 ^ 52 =
        21 / 10 / 2 ^ 52 * |k * Z + c| + 22 / 10 / 2 ^ 52 * (|k| * Z) := by ring
    rw [e2]
    linarith only [hV, hkZ]
  · have hnl : ¬ asqLo ax = true := fun h => absurd (hlo.1 h) (not_lt.2 hh)
    rw [ite_eq_right hnl, ite_eq_right hnl]
    obtain ⟨fh, vh⟩ := asq_half
    obtain ⟨fmh, vmh⟩ := asq_mhalf
    obtain ⟨hgw, hw25⟩ := asq_half_grid hg hh ha1
    have hr : |val A * val (f64w wAsqMHalf) + val (f64w wAsqHalf)| ≤ 2 ^ (1023 : ℤ) := by
      rw [va, vmh, vh, abs_of_nonneg (by linarith only [ha1])]
      exact (by linarith only [ha0] : a * (-1 / 2) + 1 / 2 ≤ 1).trans (by norm_num)
    set W := asqMA nf m A (f64w wAsqMHalf) (f64w wAsqHalf)
    have hw : Fin64 W ∧ val W = a * (-1 / 2) + 1 / 2 := by
      unfold W
      cases nf
      · obtain ⟨fw, vw⟩ := asq_fmaSpec m fa fmh fh hr
        rw [va, vmh, vh, roundAtM_of_onGrid m hgw] at vw
        exact ⟨fw, vw⟩
      obtain ⟨fp, vp⟩ := mulM_exact m fa fmh (by
        rw [va, vmh, abs_mul, abs_of_pos ha0, abs_of_neg (by norm_num : (-1 : ℝ) / 2 < 0)]
        exact (by linarith only [ha1] : a * -(-1 / 2) ≤ 1).trans (by norm_num))
        (by rw [va, vmh]; exact asq_half_input hg)
      obtain ⟨fw, vw⟩ := addM_spec m fp fh (by rw [vp]; exact hr)
      rw [vp, va, vmh, vh, roundAtM_of_onGrid m hgw] at vw
      exact ⟨fw, vw⟩
    obtain ⟨fw, vw⟩ := hw
    have vw' : val W = (1 - a) / 2 := by rw [vw]; ring
    have hw0 : 0 ≤ val W := by rw [vw']; linarith only [ha1]
    have hw1 : val W ≤ 1 / 4 := by rw [vw']; linarith only [hh]
    obtain ⟨fs, es⟩ := sqrtM_err m fw hw0
    rw [vw', ← hZ] at es
    have hZ0 : 0 ≤ Z := by rw [hZ]; exact Real.sqrt_nonneg _
    have hZ2 : Z ^ 2 = (1 - a) / 2 := by rw [hZ]; exact Real.sq_sqrt (by linarith only [ha1])
    have hZ1 : Z ≤ 1 / 2 := by nlinarith only [hZ0, hZ2, hh]
    have hZ13 : 1 / 2 ^ 13 ≤ Z := by nlinarith only [hZ0, hZ2, hw25]
    have hu2 : 2 * u = 1 / 2 ^ 52 := by norm_num
    have hη : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
    have hη0 : 0 ≤ η := by positivity
    rw [abs_of_nonneg hZ0, hu2] at es
    have hU : |val (ExecFloat.Binary.sqrt W m)| ≤ Z + (1 / 2 ^ 52 * Z + 2 * η) := by
      have := abs_le_of_sub es; rw [abs_of_nonneg hZ0] at this; linarith only [this]
    obtain ⟨fy, ey⟩ := asq_core nf m fK fC fs fw hK hw0 hw1 (by rw [vw', ← hZ]) es hU
      (by linarith only [hZ1, hη]) hC
    refine ⟨fy, ey.trans ?_⟩
    generalize val (ExecFloat.Binary.sqrt W m) = sv at es ⊢
    rw [show val K * sv + val C = k * sv + c from rfl]
    -- `|K·s + C| ≤ |K·Z + C| + |K|·|s - Z|`
    have hV : |k * sv + c| ≤ |k * Z + c| + |k| * (1 / 2 ^ 52 * Z + 2 * η) := by
      have e : k * sv + c = (k * Z + c) + k * (sv - Z) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul]
      exact add_le_add_right (mul_le_mul_of_nonneg_left es hk0) _
    have hV0 := abs_nonneg (k * Z + c)
    have hkZ : 0 ≤ |k| * Z := mul_nonneg hk0 hZ0
    have hkη : |k| * η ≤ 2 * η := mul_le_mul_of_nonneg_right hk hη0
    have hkη0 : 0 ≤ |k| * η := mul_nonneg hk0 hη0
    have e2 : (21 / 10 * |k * Z + c| + 22 / 10 * |k| * Z) / 2 ^ 52 =
        21 / 10 / 2 ^ 52 * |k * Z + c| + 22 / 10 / 2 ^ 52 * (|k| * Z) := by ring
    have e3 : |k| * (108 / 100 / 2 ^ 52 * (Z + (1 / 2 ^ 52 * Z + 2 * η)) +
        21 / 20 * (1 / 2 ^ 52 * Z + 2 * η) + Z / 2 ^ 56) =
        (108 / 100 / 2 ^ 52 * (1 + 1 / 2 ^ 52) + 21 / 20 / 2 ^ 52 + 1 / 2 ^ 56) * (|k| * Z) +
          (108 / 100 / 2 ^ 52 * 2 + 21 / 20 * 2) * (|k| * η) := by ring
    have e4 : |k| * (1 / 2 ^ 52 * Z + 2 * η) = 1 / 2 ^ 52 * (|k| * Z) + 2 * (|k| * η) := by ring
    rw [e4] at hV
    rw [e2, e3]
    have hV' : (2 + 1 / 2 ^ 50) / 2 ^ 52 * |k * sv + c| ≤
        (2 + 1 / 2 ^ 50) / 2 ^ 52 * (|k * Z + c| + (1 / 2 ^ 52 * (|k| * Z) + 2 * (|k| * η))) :=
      mul_le_mul_of_nonneg_left hV (by positivity)
    exact asq_fin_arith hη hV0 hkZ hkη hkη0 hV'

/-- `Z ≥ 2^-13` above `1/2`. -/
theorem asq_Z_lb {a : ℝ} (hg : F32.OnGrid a) (hh : 1 / 2 ≤ a) (ha1 : a < 1) :
    1 / 2 ^ 13 ≤ √((1 - a) / 2) := by
  have hw25 := (asq_half_grid hg hh ha1).2
  have hZ0 := Real.sqrt_nonneg ((1 - a) / 2)
  have hZ2 : √((1 - a) / 2) ^ 2 = (1 - a) / 2 := Real.sq_sqrt (by linarith only [ha1])
  nlinarith only [hZ0, hZ2, hw25]

end Mathri.Atan
