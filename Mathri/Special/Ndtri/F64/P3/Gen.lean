/-
`mathri_ndtri_p3`: the binary64 `Φ⁻¹` within 8 ulp, with no axiom and no FMA (the same program in
both ladders), on the kernels of `erfinv` (`Mathri.Special.Erfinv.F64.Tail`): `Φ⁻¹ x = -√2·erfc⁻¹ (2x)`.
Below `1/4` it is the tail of `2x`, up to `3/4` the center of `2x - 1`, above the tail of `2 - 2x`,
all of them exact, times `±√2`.
-/
module

public import Mathri.Special.Erfcinv.F64.P2.Gen
public import Mathri.Special.Ndtri.Promise
import Mathri.F64.Err
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Special.Ndtri.F64.P3.Gen

open Mathri.IR Mathri.Special.Erfinv Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Special.Erfcinv.F64.P2.Gen (wTwo)

set_option exponentiation.threshold 2000

/-- `RN(√2)` and its opposite. -/
def wR2 : ℕ := 0x3ff6a09e667f3bcd
def wMR2 : ℕ := 0xbff6a09e667f3bcd

theorem cuts : Cuts 0x3fd0000000000000 0x3fe8000000000000 0x3ff0000000000000 (1 / 4) (3 / 4) 1 :=
  ⟨by norm_num, by norm_num, by norm_num, by norm_num, by unfold wordAbs; norm_num,
    by unfold wordAbs; norm_num, by unfold wordAbs; norm_num⟩

def low (x : Binary64) : Binary64 := f64w wMR2 * tail (f64w wTwo * x)
def mid (x : Binary64) : Binary64 := f64w wR2 * cen (f64w wTwo * x - f64w wOne64)
def up (x : Binary64) : Binary64 := f64w wR2 * tail (f64w wTwo - f64w wTwo * x)

/-- The model. -/
def F : Binary64 → Binary64 := invF 0x3fd0000000000000 0x3fe8000000000000 0x3ff0000000000000
  0xfff0000000000000 0x7ff0000000000000 low mid up

/-! ## `Φ⁻¹` from `erf⁻¹` -/

theorem ndtri_eq {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ndtri p = √2 * erfInv (2 * p - 1) := by
  have h2 : √2 ≠ 0 := (Real.sqrt_pos.2 (by norm_num)).ne'
  have h := ndtri_ndtr (√2 * erfInv (2 * p - 1))
  rw [ndtr_eq_erf, mul_div_cancel_left₀ _ h2,
    erf_erfInv (abs_lt.2 ⟨by linarith only [h0], by linarith only [h1]⟩)] at h
  rw [← h]; congr 1; ring

theorem ndtri_eq_low {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ndtri p = -√2 * erfcInv (2 * p) := by
  rw [ndtri_eq h0 h1]
  unfold erfcInv
  rw [show 1 - 2 * p = -(2 * p - 1) by ring,
    erfInv_neg (abs_lt.2 ⟨by linarith only [h0], by linarith only [h1]⟩)]
  ring

theorem ndtri_eq_up {p : ℝ} (h0 : 0 < p) (h1 : p < 1) : ndtri p = √2 * erfcInv (2 - 2 * p) := by
  rw [ndtri_eq h0 h1]; unfold erfcInv; congr 2; ring

/-! ## The product by `√2` -/

/-- A product by `RN(±√2)`: from `3.95·u` relatively and `2^-1075` to `6.2·u` and `3.1·2^-1075`. -/
theorem mul_r2 {w : ℕ} {σ : ℝ} (hσ : |σ| = 1) {q : ℚ} (hw : decodes w q = true)
    (hq : |(q : ℝ) - σ * √2| ≤ u) {r : Binary64} {y : ℝ} (fr : Fin64 r) (hy : |y| ≤ 33)
    (h : |val r - y| ≤ 395 / 100 * u * |y| + η) :
    Fin64 (f64w w * r) ∧ |val (f64w w * r) - σ * √2 * y| ≤ 62 / 10 * u * |σ * √2 * y| + 31 / 10 * η := by
  obtain ⟨fw, vw⟩ := of_decodes hw
  have r0 : (14 / 10 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have r1 : √2 ≤ (15 / 10 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hu : u ≤ 1 / 2 ^ 50 := by rw [u_eq]; norm_num
  have hu0 : 0 ≤ u := by positivity
  have hη0 : 0 ≤ η := by positivity
  have hs : |σ * √2| = √2 := by rw [abs_mul, hσ, one_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  have hη1 := η_le
  have hy0 := abs_nonneg y
  have huy : u * |y| ≤ 1 / 2 ^ 50 * |y| := mul_le_mul_of_nonneg_right hu hy0
  have hr : |val r| ≤ 40 := by
    have := abs_sub_abs_le_abs_sub (val r) y
    linarith only [this, h, huy, hy, hη1, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1)]
  have hq2 : |(q : ℝ)| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (q : ℝ) (σ * √2)
    rw [hs] at this; linarith only [this, hq.trans hu, r1, (by norm_num : (1 : ℝ) / 2 ^ 50 ≤ 1 / 2)]
  obtain ⟨fm, em, -⟩ := rn_mul fw fr (A := 2) (B := 40) (by rw [vw]; exact hq2) hr (by norm_num)
  refine ⟨fm, ?_⟩
  rw [vw] at em
  set Y := σ * √2 * y with hY
  have hYa : |Y| = √2 * |y| := by rw [hY, abs_mul, hs]
  have r2n : 0 ≤ √2 := Real.sqrt_nonneg _
  generalize u = U at *
  generalize η = H at *
  -- before the rounding
  have hd : |(q : ℝ) * val r - Y| ≤ 5 * U * |Y| + 2 * H := by
    have e : (q : ℝ) * val r - Y = q * (val r - y) + (q - σ * √2) * y := by rw [hY]; ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, hYa]
    have a1 : |(q : ℝ)| ≤ √2 + U := by
      have := abs_sub_abs_le_abs_sub (q : ℝ) (σ * √2)
      rw [hs] at this; linarith only [this, hq]
    have a2 := mul_le_mul a1 h (abs_nonneg _) (by linarith only [r0, hu0])
    have a3 := mul_le_mul_of_nonneg_right hq hy0
    have p0 : 0 ≤ U * |y| := mul_nonneg hu0 hy0
    have a4 : U * (U * |y|) ≤ 1 / 2 ^ 50 * (U * |y|) := mul_le_mul_of_nonneg_right hu p0
    have a5 : U * H ≤ 1 / 2 ^ 50 * H := mul_le_mul_of_nonneg_right hu hη0
    have a6 : √2 * H ≤ 15 / 10 * H := mul_le_mul_of_nonneg_right r1 hη0
    have a7 : 14 / 10 * (U * |y|) ≤ √2 * (U * |y|) := mul_le_mul_of_nonneg_right r0 p0
    have e2 : (√2 + U) * (395 / 100 * U * |y| + H) = 395 / 100 * (√2 * (U * |y|)) +
        395 / 100 * (U * (U * |y|)) + √2 * H + U * H := by ring
    rw [e2] at a2
    have e3 : 5 * U * (√2 * |y|) = 5 * (√2 * (U * |y|)) := by ring
    rw [e3]
    linarith only [a2, a3, a4, a5, a6, a7, p0, hη0]
  have hf := err_rnd hu0 em hd
  have p1 : 0 ≤ U * |Y| := mul_nonneg hu0 (abs_nonneg _)
  have b3 : U * (U * |Y|) ≤ 1 / 2 ^ 50 * (U * |Y|) := mul_le_mul_of_nonneg_right hu p1
  have b4 : U * H ≤ 1 / 2 ^ 50 * H := mul_le_mul_of_nonneg_right hu hη0
  have e4 : U * (|Y| + (5 * U * |Y| + 2 * H)) = U * |Y| + 5 * (U * (U * |Y|)) + 2 * (U * H) := by ring
  rw [e4] at hf
  linarith only [hf, b3, b4, p1, hη0]

theorem r2_err : |((6369051672525773 / 4503599627370496 : ℚ) : ℝ) - 1 * √2| ≤ u := by
  rw [u_eq, one_mul]; push_cast
  have h1 : (6369051672525772 / 4503599627370496 + 1 / 2 / 4503599627370496 : ℝ) ≤ √2 :=
    Real.le_sqrt_of_sq_le (by norm_num)
  have h2 : √2 ≤ (6369051672525773 / 4503599627370496 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [abs_le]; constructor <;> linarith only [h1, h2]

theorem mr2_err : |((-6369051672525773 / 4503599627370496 : ℚ) : ℝ) - -1 * √2| ≤ u := by
  have := r2_err
  rw [← abs_neg] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; push_cast; ring

/-! ## The function -/

/-- `2x` is exact. -/
theorem two_mul_ok {x : Binary64} (fx : Fin64 x) (h : |val x| ≤ 1) :
    Fin64 (f64w wTwo * x) ∧ val (f64w wTwo * x) = 2 * val x := by
  obtain ⟨f2, v2⟩ := of_decodes (w := wTwo) (q := 2) (by decide +kernel)
  push_cast at v2
  obtain ⟨fm, -, -⟩ := rn_mul f2 fx (A := 2) (B := 1) (by rw [v2]; norm_num) h (by norm_num)
  refine ⟨fm, ?_⟩
  rw [mul_exact fm, v2]
  obtain ⟨m, e, hme, hm, he⟩ := onGrid_val fx
  rw [v2, hme]
  exact ⟨m, e + 1, by rw [zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩

theorem F_err {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x < 1) :
    Fin64 (F x) ∧ |val (F x) - ndtri (val x)| ≤ 62 / 10 * u * |ndtri (val x)| + 31 / 10 * η := by
  obtain ⟨f2, v2⟩ := two_mul_ok fx (by rw [abs_of_pos h0]; exact h1.le)
  refine invF_dom cuts fx h0 h1 (fun r => Fin64 r ∧ |val r - ndtri (val x)| ≤
    62 / 10 * u * |ndtri (val x)| + 31 / 10 * η) (fun h => ?_) (fun h h' => ?_) (fun h => ?_)
  · obtain ⟨f3, hy, hy1, e3⟩ := tail_err f2 (by rw [v2]; linarith only [h0]) (by rw [v2]; linarith only [h])
    rw [v2] at hy hy1 e3
    have ha : |erfcInv (2 * val x)| = erfcInv (2 * val x) := abs_of_pos (by linarith only [hy])
    rw [ndtri_eq_low h0 h1, show -√2 = -1 * √2 by ring]
    exact mul_r2 (by norm_num) (by decide +kernel) mr2_err f3 (by rw [ha]; exact hy1)
      (by rw [ha]; exact e3.trans (le_add_of_nonneg_right (by positivity)))
  · obtain ⟨f3, v3⟩ := Erfcinv.F64.P2.Gen.sub_ok (w := wOne64) (k := 1)
      (by decide +kernel) f2 (by rw [v2]; linarith only [h])
      (by rw [v2]; push_cast; rw [abs_le]; constructor <;> linarith only [h, h'])
    -- `2x - 1 = -(1 - 2x)`
    obtain ⟨fo, vo⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
    push_cast at v3 vo
    have hf : Fin64 (f64w wTwo * x - f64w wOne64) := sub_fin f2 fo (by
      rw [v2, vo]
      have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
      rw [abs_le]; constructor <;> linarith only [h, h', this])
    have hv : val (f64w wTwo * x - f64w wOne64) = 2 * val x - 1 := by
      rw [sub_exact hf, v2, vo]
      rw [v2, vo]
      have := onGrid_neg (onGrid_val f3)
      rw [v3, v2] at this
      rwa [neg_sub] at this
    have hb : |2 * val x - 1| ≤ 1 / 2 := by rw [abs_le]; constructor <;> linarith only [h, h']
    obtain ⟨f4, e4⟩ := cen_err hf (by rw [hv]; exact hb)
    rw [hv] at e4
    rw [ndtri_eq h0 h1, show √2 = 1 * √2 by ring]
    refine mul_r2 (by norm_num) (by decide +kernel) r2_err f4
      ((erfInv_abs_lt hb).trans (by norm_num)) (e4.trans ?_)
    have : 0 ≤ u * |erfInv (2 * val x - 1)| := by positivity
    generalize u = U at this ⊢
    linarith only [this]
  · obtain ⟨f3, v3⟩ := Erfcinv.F64.P2.Gen.sub_ok (w := wTwo) (k := 2)
      (by decide +kernel) f2 (by rw [v2]; linarith only [h])
      (by rw [v2]; push_cast; rw [abs_le]; constructor <;> linarith only [h, h1])
    push_cast at v3
    rw [v2] at v3
    obtain ⟨f4, hy, hy1, e4⟩ := tail_err f3 (by rw [v3]; linarith only [h1]) (by rw [v3]; linarith only [h])
    rw [v3] at hy hy1 e4
    have ha : |erfcInv (2 - 2 * val x)| = erfcInv (2 - 2 * val x) := abs_of_pos (by linarith only [hy])
    rw [ndtri_eq_up h0 h1, show √2 = 1 * √2 by ring]
    exact mul_r2 (by norm_num) (by decide +kernel) r2_err f4 (by rw [ha]; exact hy1)
      (by rw [ha]; exact e4.trans (le_add_of_nonneg_right (by positivity)))

theorem F_close {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x < 1) :
    Fin64 (F x) ∧ |val (F x) - ndtri (val x)| ≤ 2 ^ (3 : ℤ) * ulp (ndtri (val x)) := by
  obtain ⟨f, e⟩ := F_err fx h0 h1
  refine ⟨f, ?_⟩
  have b1 := ulp_ge_u (ndtri (val x))
  have b2 : 2 * η ≤ ulp (ndtri (val x)) := by
    have := ulp64_ge_min (ndtri (val x))
    rwa [show (2 : ℝ) ^ (-1074 : ℤ) = 2 * 2 ^ (-1075 : ℤ) by
      rw [← zpow_one_add₀ (by norm_num)]; norm_num] at this
  have b3 : 0 ≤ u * |ndtri (val x)| := by positivity
  rw [show (2 : ℝ) ^ (3 : ℤ) = 8 by norm_num]
  generalize u = U at *
  generalize η = H at *
  linarith only [e, b1, b2, b3]

theorem ndtri_abs_le {x : Binary64} (fx : Fin64 x) (h0 : 0 < val x) (h1 : val x < 1) :
    |ndtri (val x)| ≤ 100 := by
  obtain ⟨f2, v2⟩ := two_mul_ok fx (by rw [abs_of_pos h0]; exact h1.le)
  have h := erfcInv_abs_le f2 (by rw [v2]; linarith only [h0]) (by rw [v2]; linarith only [h1])
  rw [v2] at h
  have r1 : √2 ≤ (15 / 10 : ℝ) := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  rw [ndtri_eq_low h0 h1, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _)]
  have := mul_le_mul r1 h (abs_nonneg _) (by norm_num)
  linarith only [this]

theorem F_ends : NdtriEnds64 F := by
  obtain ⟨a, b, c, d, e, f⟩ := invF_ends (z := 0xfff0000000000000) (o := 0x7ff0000000000000)
    (tl := low) (mid := mid) (tr := up) cuts
  refine ⟨fun x fx h => ?_, a, b, c, d, e, f⟩
  refine invF_dom cuts fx (by rw [h]; norm_num) (by rw [h]; norm_num)
    (fun r => r = ExecFloat.Binary.ofNatBits 0) (fun h' => ?_) (fun _ _ => ?_) (fun h' => ?_)
  · rw [h] at h'; norm_num at h'
  · have hx : x = f64w 0x3fe0000000000000 := eq_half fx h
    rw [hx]; unfold mid
    have h0 : f64w wTwo * f64w 0x3fe0000000000000 - f64w wOne64 = d64 0 := by
      apply Formats.BinaryInterchange.Configured.Family.toModel_injective; decide +kernel
    rw [h0, cen_zero (by decide +kernel)
      ((of_decodes (w := 0) (q := 0) (by decide +kernel)).2.trans (by norm_num))]
    apply Formats.BinaryInterchange.Configured.Family.toModel_injective; decide +kernel
  · rw [h] at h'; norm_num at h'

/-- The program's term. -/
def body : Exp [.f64] .f64 := invIR 0x3fd0000000000000 0x3fe8000000000000 0x3ff0000000000000
  0xfff0000000000000 0x7ff0000000000000
  (.mul64 (.f64 wMR2) (tailIR Erfinv.F64.Data.T logIR (.mul64 (.f64 wTwo) (v# 1))))
  (.mul64 (.f64 wR2) (cenIR Erfinv.F64.Data.Z (.sub64 (.mul64 (.f64 wTwo) (v# 1)) (.f64 wOne64))))
  (.mul64 (.f64 wR2) (tailIR Erfinv.F64.Data.T logIR (.sub64 (.f64 wTwo) (.mul64 (.f64 wTwo) (v# 1)))))

theorem run_eq (x : Binary64) : (⟨"mathri_ndtri_p3", body⟩ : Fn1D).run x = F x := by
  refine invIR_eval (tl' := low) (mid' := mid) (tr' := up) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (fun _ _ => rfl) ?_ (fun _ _ => rfl) x
  intro _ x
  exact congrArg (fun y : Binary64 => f64w wR2 * y)
    (cenBody_eval Erfinv.F64.Data.Z _ (f64w wTwo * x - f64w wOne64))

/-- `mathri_ndtri_p3`. -/
def p3 : CertifiedNdtri where
  fn := ⟨"mathri_ndtri_p3", body⟩
  p := 3
  theorem_ := "Mathri.Special.Ndtri.F64.P3.Gen.p3"
  sound := by
    rw [show (⟨"mathri_ndtri_p3", body⟩ : Fn1D).run = F from funext run_eq]
    exact ⟨fun _ fx h0 h1 => F_close fx h0 h1, F_ends⟩

end Mathri.Special.Ndtri.F64.P3.Gen
