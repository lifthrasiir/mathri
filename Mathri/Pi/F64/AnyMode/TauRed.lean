/-
The reduction of `Mathri.Pi.F64.AnyMode.TauKernel`, in any rounding mode: `tauArg` is that of
`Mathri.Pi.F64.AnyMode.Red` with FMA, `x = K/128 + r`, without polynomials, and `tauArg_spec` also says how close `r0`
is to `r` and `rh` to `π·r`.
-/
module

public import Mathri.Pi.F64.AnyMode.Red
import all Mathri.Pi.F64.AnyMode.Red
import Mathri.Sin.F64.AnyMode.Kernel
import Mathri.F64.Bits
import Mathri.F64.Class

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `(k, r0, rh, rl)`: `x = k/128 + r`, `r0 = RM(r)` and `rh + rl ≈ π·r`. -/
noncomputable def tauArg (m : Mode) (x : Binary64) : BitVec 32 × Binary64 × Binary64 × Binary64 :=
  let kf := near36K m (piS m true x)
  let r0 := piR0 m true kf x
  let rh := piRh m r0
  ((near36B (piS m true x) >>> 16).setWidth 32, r0, rh, piRl m true r0 (piRlo m true kf x r0) rh)

/-- **The reduction**, for `x = 0` or `2^-60 ≤ |x| < 2^27`. -/
theorem tauArg_spec (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hlo : val x = 0 ∨ 1 / 2 ^ 60 ≤ |val x|) (hhi : |val x| < 2 ^ 27) :
    ∃ (K : ℤ) (r : ℝ), ((tauArg m x).1.toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32 ∧ val x = K / 128 + r ∧
      |r| ≤ 1 / 256 + 1 / 2 ^ 22 ∧ Fin64 (tauArg m x).2.1 ∧ (val (tauArg m x).2.1 = 0 ↔ r = 0) ∧
      |val (tauArg m x).2.1 - r| ≤ 1 / 4503599627370496 * |r| + 1 / 2 ^ 200 ∧
      Fin64 (tauArg m x).2.2.1 ∧ Fin64 (tauArg m x).2.2.2 ∧
      (val (tauArg m x).2.2.1 = 0 ∨ 1 / 2 ^ 200 ≤ |val (tauArg m x).2.2.1|) ∧
      |val (tauArg m x).2.2.1 - Real.pi * r| ≤
        219 / 100 * (1 / 4503599627370496) * |Real.pi * r| + 1 / 2 ^ 180 ∧
      |val (tauArg m x).2.2.1 + val (tauArg m x).2.2.2 - Real.pi * r| ≤
        1 / 2 ^ 96 * |Real.pi * r| + 1 / 2 ^ 180 := by
  obtain ⟨⟨f1, v1⟩, -⟩ := w_vals
  obtain ⟨fsh, vsh⟩ := wSh36_val
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := two64_le
  have hp : |val x * 128| ≤ 2 ^ 35 - 1 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)]; linarith only [hhi]
  have es : val x * val (ExecFloat.Binary.ofNatBits wAn128 : Binary64) +
      val (ExecFloat.Binary.ofNatBits wSh36 : Binary64) = val x * 128 + 103079215104 := by
    rw [v1, vsh]
  have g128 : OnGrid (val x * val (ExecFloat.Binary.ofNatBits wAn128 : Binary64)) := by
    obtain ⟨M, e, hM, hMb, he⟩ := onGrid_val hx
    exact ⟨M, e + 7, by
      rw [v1, hM, zpow_add₀ (by norm_num), show (2 : ℝ) ^ (7 : ℤ) = 128 by norm_num]; ring,
      hMb, by omega⟩
  have big' : (2 : ℝ) ^ 37 ≤ 2 ^ 64 := by norm_num
  obtain ⟨fs, vs⟩ := pi_maM m true hx f1 fsh g128 (by rw [v1]; linarith only [hp, big']) (by
    rw [es]; refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 103079215104)]; linarith only [hp, big'])
  rw [es] at vs
  obtain ⟨K, hK, fk, vk, hKp, -⟩ := near36_spec m fs hp vs
  change Fin64 (near36K m (piS m true x)) at fk
  change val (near36K m (piS m true x)) = K at vk
  have hr : |val x - K / 128| ≤ 1 / 256 + 1 / 2 ^ 22 := by
    have h := abs_le.1 hKp
    rw [abs_le]; constructor <;> linarith only [h.1, h.2]
  have hhi' : |val x| ≤ 2 ^ 28 := hhi.le.trans (by norm_num)
  obtain ⟨f0, v0, fl, lb, ls⟩ := pi_r_spec m true hx hhi' fk vk hr
  refine ⟨K, val x - K / 128, ?_, by ring, hr, ?_⟩
  · change (((near36B (piS m true x) >>> 16).setWidth 32).toNat : ℤ) % 2 ^ 32 = _
    have e : ((near36B (piS m true x) >>> 16).toNat : ℤ) % 2 ^ 32 = K % 2 ^ 32 := hK
    rw [BitVec.toNat_setWidth]; omega
  set r0 := piR0 m true (near36K m (piS m true x)) x with hr0
  set r := val x - (K : ℝ) / 128 with hrd
  have ar := abs_nonneg r
  have er := Mathri.Sin.weakenM (roundAtM_err m r)
  rw [← v0] at er
  have r0b : |val r0| ≤ (1 + 1 / 2 ^ 50) * |r| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub er
    linarith only [this, ar]
  have rlow : r = 0 ∨ 1 / 2 ^ 112 ≤ |r| := pi_r_low (onGrid_val hx) hlo
  have r0low : r ≠ 0 → 1 / 2 ^ 113 ≤ |val r0| := by
    intro h
    have h1 := rlow.resolve_left h
    have := abs_sub_abs_le_abs_sub r (val r0)
    rw [abs_sub_comm r (val r0)] at this
    linarith only [this, er, h1]
  have r00 : r = 0 → val r0 = 0 := by
    intro h; rw [v0, h, roundAtM_of_onGrid m onGrid_zero]
  have h00 : val r0 = 0 ∨ 1 / 2 ^ 200 ≤ |val r0| := by
    by_cases h : r = 0
    · exact .inl (r00 h)
    · exact .inr (le_trans (by norm_num) (r0low h))
  obtain ⟨fh, fr, vh, rb, hs⟩ := pi_h_spec m true f0 fl h00 hr r0b lb ls
  have eh := Mathri.Sin.weakenM (roundAtM_err m (val r0 * (884279719003555 / 2 ^ 48)))
  rw [← vh] at eh
  have hpi3 := Real.pi_gt_three
  have hpa : |Real.pi * r| = Real.pi * |r| := by rw [abs_mul, abs_of_pos Real.pi_pos]
  have hpr : 3 * |r| ≤ Real.pi * |r| := mul_le_mul_of_nonneg_right hpi3.le ar
  refine ⟨f0, ⟨fun h => ?_, r00⟩, er, fh, fr, ?_, ?_, ?_⟩
  · change val r0 = 0 at h
    by_contra h0
    have := r0low h0
    rw [h, abs_zero] at this; norm_num at this
  · by_cases h : r = 0
    · left
      change val (piRh m r0) = 0
      rw [vh, r00 h, zero_mul, roundAtM_of_onGrid m onGrid_zero]
    right
    have h1 := r0low h
    have p : 1 / 2 ^ 113 * 3 ≤ |val r0 * (884279719003555 / 2 ^ 48)| := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 884279719003555 / 2 ^ 48)]
      exact mul_le_mul h1 (by norm_num) (by norm_num) (abs_nonneg _)
    have := abs_sub_abs_le_abs_sub (val r0 * (884279719003555 / 2 ^ 48)) (val (piRh m r0))
    rw [abs_sub_comm (val r0 * (884279719003555 / 2 ^ 48)) (val (piRh m r0))] at this
    change 1 / 2 ^ 200 ≤ |val (piRh m r0)|
    linarith only [this, eh, p]
  · change |val (piRh m r0) - Real.pi * r| ≤ _
    have sp := pi_split
    have hH : |(884279719003555 / 2 ^ 48 : ℝ) - Real.pi| ≤ 176 / 1000 * (1 / 4503599627370496) * Real.pi := by
      have a := abs_le.1 sp
      have b : (4967757600021511 / 2 ^ 105 : ℝ) ≤ 552 / 1000 * (1 / 4503599627370496) := by norm_num
      have c : (0 : ℝ) ≤ 4967757600021511 / 2 ^ 105 := by positivity
      have d := Real.pi_gt_d4
      rw [abs_le]; constructor <;> linarith only [a.1, a.2, b, c, d]
    have k1 : |val r0 * (884279719003555 / 2 ^ 48 - Real.pi)| ≤
        ((1 + 1 / 2 ^ 50) * |r| + 1 / 2 ^ 200) * (176 / 1000 * (1 / 4503599627370496) * Real.pi) := by
      rw [abs_mul]; exact mul_le_mul r0b hH (abs_nonneg _) (by positivity)
    have k2 : |(val r0 - r) * Real.pi| ≤ (1 / 4503599627370496 * |r| + 1 / 2 ^ 200) * Real.pi := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_le_mul_of_nonneg_right er Real.pi_pos.le
    have k3 : |val r0 * (884279719003555 / 2 ^ 48)| ≤ (1 + 1 / 2 ^ 48) * (Real.pi * |r|) + 1 / 2 ^ 190 := by
      have h1 : |(884279719003555 / 2 ^ 48 : ℝ)| ≤ Real.pi * (1 + 1 / 2 ^ 50) := by
        have := abs_le.1 hH
        rw [abs_of_pos (by positivity)]; linarith only [this.2, Real.pi_pos]
      rw [abs_mul]
      refine (mul_le_mul r0b h1 (abs_nonneg _) (by positivity)).trans ?_
      have h2 : 0 ≤ Real.pi * |r| := by positivity
      linarith only [h2, Real.pi_lt_d4]
    rw [hpa, show val (piRh m r0) - Real.pi * r = (val (piRh m r0) - val r0 * (884279719003555 / 2 ^ 48)) +
      val r0 * (884279719003555 / 2 ^ 48 - Real.pi) + (val r0 - r) * Real.pi by ring]
    have h2 : 0 ≤ Real.pi * |r| := by positivity
    have t1 := abs_add_le (val (piRh m r0) - val r0 * (884279719003555 / 2 ^ 48))
      (val r0 * (884279719003555 / 2 ^ 48 - Real.pi))
    refine (abs_add_le _ _).trans ?_
    linarith only [t1, eh, k1, k2, k3, h2, Real.pi_lt_d4]
  · refine hs.trans ?_
    rw [hpa]
    have : (1 : ℝ) / 2 ^ 190 ≤ 1 / 2 ^ 180 := by norm_num
    linarith only [hpr, this, ar]

end Mathri.Pi
