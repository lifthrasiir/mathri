/-
Binary32 steps for `asinhf_p2`, `acoshf_p2` and `atanhf_p2` (`Mathri.Asinh.F32.P2.Fn`).

* `div_fin32`, `div_val32`: the binary32 quotient.
* `rel32`: above `2^-100`, a rounding is relative within `vr = 2^-24 + 2^-50`.
* `rel_bounds32`, `rn_step32`, `sqrt_step32`, `div_step32`: relative errors `k·v` through the
  operations, for `v ≤ 2^-23` (`Mathri.Asinh.rn_step` and the like, binary32's unit).
* `log_step32`: a relative error `δ` of `w ≈ U` moves `log(1 + w)` by at most
  `δ·(1 + 2δ)·U/(1 + U)`, and `U/(1 + U) ≤ (2 + U)/(2 + 2U)·log(1 + U)` (`frac_le_log`).
* `f2s32`: Fast2Sum, `small - (s - big) = big + small - s` exactly for `0 ≤ small ≤ big`;
  `f2s1`: `u - (v - 1) = 1 + u - v` exactly for `v = RN(1 + u) ≤ 2^24`.
* `word_of_val`: the word of a binary32 value in `[1, 2^126)`.
-/
module

public import Mathri.F32.EFT
public import Mathri.F32.Cmp
public import Mathri.F32.Sign
public import Mathri.Asinh.F32.P2.KerReal

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Division -/

theorem div_fin32 {a b : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (127 : ℤ)) : Fin32 (a / b) := by
  unfold Fin32 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb ?_ (hr.trans big_le_posMax)
  cases hz : (ExecFloat.Binary.toModel b).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hb0

theorem div_val32 {a b : Binary32} (hb : Fin32 b) (h : Fin32 (a / b)) :
    val (a / b) = Model.roundAt fmt (val a / val b) := by
  have h' : (Model.div (ExecFloat.Binary.toModel a) (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin32 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hDiv] at h
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_hDiv]
  exact Model.toReal_div_eq_roundAt _ _ fmt_ieee hb h'

/-! ## Relative roundings -/

/-- The relative bound of one rounding above `2^-100`. -/
noncomputable def vr : ℝ := 1 / 2 ^ 24 + 1 / 2 ^ 50

theorem vr_eq : vr = 1 / 2 ^ 24 + 1 / 2 ^ 50 := rfl
theorem vr_nonneg : (0 : ℝ) ≤ vr := by rw [vr_eq]; norm_num
theorem vr_le : vr ≤ 1 / 2 ^ 23 := by rw [vr_eq]; norm_num

theorem rel32 {z : ℝ} (hz : 1 / 2 ^ 100 ≤ |z|) : |Model.roundAt fmt z - z| ≤ vr * |z| := by
  have h := round_err z
  rw [u_eq, η_eq] at h
  have : (1 : ℝ) / 1427247692705959881058285969449495136382746624 ≤ 1 / 2 ^ 50 * |z| := by
    have : (1 : ℝ) / 1427247692705959881058285969449495136382746624 ≤ 1 / 2 ^ 50 * (1 / 2 ^ 100) := by
      norm_num
    linarith [mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 50)]
  have e : (1 : ℝ) / 16777216 = 1 / 2 ^ 24 := by norm_num
  rw [e] at h
  rw [vr_eq]
  linarith

theorem rel32' {z : ℝ} (hz : 1 / 2 ^ 100 ≤ z) : |Model.roundAt fmt z - z| ≤ vr * |z| :=
  rel32 (hz.trans (le_abs_self z))

section Rel

variable {v : ℝ}

theorem rel_bounds32 {z Z k : ℝ} (hZ : 0 ≤ Z) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2 ^ 23) (hk : k ≤ 16)
    (h : |z - Z| ≤ k * v * Z) : Z / 2 ≤ z ∧ z ≤ (1 + 1 / 2 ^ 19) * Z := by
  have hkv : k * v ≤ 16 * (1 / 2 ^ 23) := by
    rcases le_or_gt 0 k with hk0 | hk0
    · exact mul_le_mul hk hv hv0 (by norm_num)
    · nlinarith
  have h2 : k * v * Z ≤ 16 * (1 / 2 ^ 23) * Z := mul_le_mul_of_nonneg_right hkv hZ
  obtain ⟨h3, h4⟩ := abs_le.1 h
  constructor <;> linarith only [h2, h3, h4, hZ]

/-- One rounding after a relative error `k·v`. -/
theorem rn_step32 {z Z y k k' : ℝ} (hZ : 0 ≤ Z) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2 ^ 23) (hk : k ≤ 16)
    (hkk : k + 1 + 1 / 2 ^ 18 ≤ k') (hz : |z - Z| ≤ k * v * Z)
    (hy : |y - z| ≤ v * |z|) : |y - Z| ≤ k' * v * Z := by
  obtain ⟨hz1, hz2⟩ := rel_bounds32 hZ hv0 hv hk hz
  have e1 : v * |z| ≤ v * ((1 + 1 / 2 ^ 19) * Z) :=
    mul_le_mul_of_nonneg_left (by rw [abs_of_nonneg (by linarith only [hz1, hZ])]; exact hz2) hv0
  have e2 : (k + 1 + 1 / 2 ^ 19) * (v * Z) ≤ k' * (v * Z) :=
    mul_le_mul_of_nonneg_right (by linarith only [hkk]) (mul_nonneg hv0 hZ)
  have e3 := abs_sub_le y z Z
  linarith only [e1, e2, e3, hy, hz]

/-- A square root halves a relative error. -/
theorem sqrt_step32 {s S k k' : ℝ} (hS : 0 ≤ S) (hv0 : 0 ≤ v) (hv : v ≤ 1 / 2 ^ 23) (hk0 : 0 ≤ k)
    (hk : k ≤ 16) (hkk : k / 2 + 1 / 2 ^ 16 ≤ k') (hs : |s - S| ≤ k * v * S) :
    |√s - √S| ≤ k' * v * √S := by
  have hc : k * v ≤ 16 * (1 / 2 ^ 23) := mul_le_mul hk hv hv0 (by norm_num)
  have hc0 : 0 ≤ k * v := mul_nonneg hk0 hv0
  obtain ⟨h1, h2⟩ := abs_le.1 hs
  have hs0 : (1 - k * v) * S ≤ s := by linarith only [h1]
  have hs0' : 0 ≤ s := le_trans (mul_nonneg (by linarith only [hc]) hS) hs0
  have hB0 : 0 ≤ √S := Real.sqrt_nonneg _
  have hA0 : 0 ≤ √s := Real.sqrt_nonneg _
  have hBB : √S * √S = S := Real.mul_self_sqrt hS
  have hAA : √s * √s = s := Real.mul_self_sqrt hs0'
  have hA : (1 - k * v) * √S ≤ √s := by
    refine le_trans (le_abs_self _) (Real.abs_le_sqrt ?_)
    have e : (1 - k * v) * ((1 - k * v) * S) ≤ 1 * ((1 - k * v) * S) :=
      mul_le_mul_of_nonneg_right (by linarith only [hc0]) (mul_nonneg (by linarith only [hc]) hS)
    calc ((1 - k * v) * √S) ^ 2 = (1 - k * v) * ((1 - k * v) * (√S * √S)) := by ring
      _ ≤ s := by rw [hBB]; linarith only [e, hs0]
  set E := |√s - √S| with hE
  have key : E * (√s + √S) = |s - S| := by
    have e : (√s - √S) * (√s + √S) = s - S := by linear_combination hAA - hBB
    rw [hE, ← abs_of_nonneg (add_nonneg hA0 hB0), ← abs_mul, e]
  have hE1 : E * (2 - k * v) ≤ k * v * √S := by
    rcases hB0.lt_or_eq with hBp | hB
    · have e1 : E * ((2 - k * v) * √S) ≤ E * (√s + √S) :=
        mul_le_mul_of_nonneg_left (by linarith only [hA]) (abs_nonneg _)
      have e2 : k * v * √S * √S = k * v * S := by rw [mul_assoc, hBB]
      have e3 : E * (2 - k * v) * √S ≤ k * v * √S * √S := by linarith only [e1, e2, key, hs]
      exact le_of_mul_le_mul_right e3 hBp
    · have hS0 : S = 0 := by rw [← hBB, ← hB]; ring
      rw [hS0] at hs
      have hs00 : s = 0 := by simpa using hs
      rw [hE, hs00, hS0, Real.sqrt_zero]; simp
  have hEc : E ≤ k * v * √S := by
    have : E * 1 ≤ E * (2 - k * v) :=
      mul_le_mul_of_nonneg_left (by linarith only [hc]) (abs_nonneg _)
    linarith only [this, hE1]
  have e4 : E * (k * v) ≤ k * v * √S * (k * v) := mul_le_mul_of_nonneg_right hEc hc0
  have e5 : k * v * √S * (k * v) ≤ k * v * √S * (16 * (1 / 2 ^ 23)) :=
    mul_le_mul_of_nonneg_left hc (mul_nonneg hc0 hB0)
  have e6 : k * (v * √S) ≤ 16 * (v * √S) := mul_le_mul_of_nonneg_right hk (mul_nonneg hv0 hB0)
  have e7 : (k / 2 + 1 / 2 ^ 16) * (v * √S) ≤ k' * (v * √S) :=
    mul_le_mul_of_nonneg_right hkk (mul_nonneg hv0 hB0)
  linarith only [hE1, e4, e5, e6, e7, mul_nonneg hv0 hB0]

/-- A quotient of two values with relative errors `k₁·v` and `k₂·v`. -/
theorem div_step32 {p P d D k1 k2 k' : ℝ} (hP : 0 ≤ P) (hD : 0 < D) (hv0 : 0 ≤ v)
    (hv : v ≤ 1 / 2 ^ 23) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk2' : k2 ≤ 16) (hk' : k' ≤ 16)
    (hkk : k1 + k2 + 1 / 2 ^ 14 ≤ k') (hp : |p - P| ≤ k1 * v * P) (hd : |d - D| ≤ k2 * v * D) :
    |p / d - P / D| ≤ k' * v * (P / D) := by
  obtain ⟨hd1, -⟩ := rel_bounds32 hD.le hv0 hv hk2' hd
  have hd0 : 0 < d := by linarith only [hd1, hD]
  have hQ0 : 0 ≤ P / D := div_nonneg hP hD.le
  have hQD : P / D * D = P := div_mul_cancel₀ P hD.ne'
  have hsplit : p / d - P / D = ((p - P) - P / D * (d - D)) / d := by
    field_simp; ring
  have e1 : |P / D * (d - D)| ≤ k2 * v * P := by
    rw [abs_mul, abs_of_nonneg hQ0]
    calc P / D * |d - D| ≤ P / D * (k2 * v * D) := mul_le_mul_of_nonneg_left hd hQ0
      _ = k2 * v * (P / D * D) := by ring
      _ = k2 * v * P := by rw [hQD]
  have e2 := abs_sub (p - P) (P / D * (d - D))
  rw [hsplit, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
  obtain ⟨hd2, -⟩ := abs_le.1 hd
  have hk'0 : 0 ≤ k' := by linarith only [hk1, hk2, hkk]
  have e3 : k' * v * (P / D) * (D - k2 * v * D) ≤ k' * v * (P / D) * d :=
    mul_le_mul_of_nonneg_left (by linarith only [hd2]) (mul_nonneg (mul_nonneg hk'0 hv0) hQ0)
  have e4 : k' * v * (P / D) * (D - k2 * v * D) = k' * v * P - k' * k2 * v * v * P := by
    have : k' * v * (P / D) * (D - k2 * v * D)
        = k' * v * (P / D * D) - k' * k2 * v * v * (P / D * D) := by ring
    rw [this, hQD]
  have e5 : k' * k2 ≤ 16 * 16 := mul_le_mul hk' hk2' hk2 (by norm_num)
  have e6 : k' * k2 * v ≤ 16 * 16 * (1 / 2 ^ 23) := mul_le_mul e5 hv hv0 (by norm_num)
  have e7 : k' * k2 * v * (v * P) ≤ 16 * 16 * (1 / 2 ^ 23) * (v * P) :=
    mul_le_mul_of_nonneg_right e6 (mul_nonneg hv0 hP)
  have e8 : (k1 + k2 + 1 / 2 ^ 14) * (v * P) ≤ k' * (v * P) :=
    mul_le_mul_of_nonneg_right hkk (mul_nonneg hv0 hP)
  linarith only [e1, e2, e3, e4, e7, e8, hp, mul_nonneg hv0 hP]

end Rel

/-- `U/(1 + U) ≤ (2 + U)/(2 + 2U)·log(1 + U)` for `U ≥ 0`. -/
theorem frac_le_log {U : ℝ} (hU : 0 ≤ U) :
    U / (1 + U) ≤ (2 + U) / (2 + 2 * U) * Real.log (1 + U) := by
  have h := log_one_add_ge hU
  have e : U / (1 + U) = (2 + U) / (2 + 2 * U) * (2 * U / (2 + U)) := by
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

/-- A relative error `δ` of `w ≈ U` is an error `δ·(1 + 2δ)·U/(1 + U)` of `log(1 + w)`. -/
theorem log_step32 {w U δ : ℝ} (hU : 0 < U) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (h : |w - U| ≤ δ * U) :
    |Real.log (1 + w) - Real.log (1 + U)| ≤ δ * (1 + 2 * δ) * (U / (1 + U)) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hδU : δ * U ≤ U / 4 := by
    have := mul_le_mul_of_nonneg_right hδ hU.le; linarith only [this]
  have hw : 0 < 1 + w := by linarith only [h1, hδU, hU]
  have hU1 : 0 < 1 + U := by linarith only [hU]
  have hm0 : 0 ≤ U / (1 + U) := div_nonneg hU.le hU1.le
  rw [abs_le]; constructor
  · have e1 := Real.log_le_sub_one_of_pos (div_pos hU1 hw)
    rw [Real.log_div hU1.ne' hw.ne'] at e1
    have e2 : (1 + U) / (1 + w) - 1 = (U - w) / (1 + w) := by field_simp; ring
    have e3 : (U - w) / (1 + w) ≤ δ * (1 + 2 * δ) * (U / (1 + U)) := by
      rw [div_le_iff₀ hw]
      have f1 : 2 * δ * (U - δ * U) ≤ 2 * δ * w := mul_le_mul_of_nonneg_left (by linarith only [h1])
        (by linarith only [hδ0])
      have f2 : δ * (δ * U) ≤ δ * (U / 4) := mul_le_mul_of_nonneg_left hδU hδ0
      have f3 : 1 + U ≤ (1 + 2 * δ) * (1 + w) := by
        nlinarith only [f1, f2, h1, hδ0, hU]
      have f4 : δ * U * (1 + U) ≤ δ * U * ((1 + 2 * δ) * (1 + w)) :=
        mul_le_mul_of_nonneg_left f3 (mul_nonneg hδ0 hU.le)
      have f5 : δ * (1 + 2 * δ) * (U / (1 + U)) * (1 + w) * (1 + U)
          = δ * U * ((1 + 2 * δ) * (1 + w)) := by field_simp
      have f6 : U - w ≤ δ * U := by linarith only [h1]
      have f7 : 0 < 1 + U := hU1
      by_contra hc; push Not at hc
      have := mul_lt_mul_of_pos_right hc f7
      nlinarith only [this, f4, f5, f6, f7]
    linarith only [e1, e2, e3]
  · have e1 := Real.log_le_sub_one_of_pos (div_pos hw hU1)
    rw [Real.log_div hw.ne' hU1.ne'] at e1
    have e2 : (1 + w) / (1 + U) - 1 = (w - U) / (1 + U) := by field_simp; ring
    have e3 : (w - U) / (1 + U) ≤ δ * (U / (1 + U)) := by
      rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h2 hU1.le
    have e4 : δ * 1 * (U / (1 + U)) ≤ δ * (1 + 2 * δ) * (U / (1 + U)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith only [hδ0]) hδ0) hm0
    linarith only [e1, e2, e3, e4]

/-! ## Exact sums -/

theorem onGrid_two_mul32 {v : ℝ} (h : OnGrid v) : OnGrid (2 * v) := by
  obtain ⟨m, e, rfl, hm, he⟩ := h
  exact ⟨m, e + 1, by rw [zpow_add_one₀ (by norm_num)]; ring, hm, by omega⟩

theorem sterbenz32 {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) (h1 : a ≤ 2 * b) (h2 : b ≤ 2 * a) :
    Model.roundAt fmt (a - b) = a - b :=
  Model.roundAt_sub_eq_of_sterbenz fmt ((onGrid_iff _).2 ha) ((onGrid_iff _).2 hb) h1 h2

/-- **Fast2Sum**, the error term: `small - (s - big)` with `s = RN(big + small)`. -/
theorem f2s32 {big small s : Binary32} (fb : Fin32 big) (fsm : Fin32 small) (fs : Fin32 s)
    (hs : val s = Model.roundAt fmt (val big + val small)) (h0 : 0 ≤ val small)
    (hle : val small ≤ val big) (hB : val big ≤ 2 ^ (100 : ℤ)) :
    Fin32 (s - big) ∧ val (s - big) = val s - val big ∧
      Fin32 (small - (s - big)) ∧ val (small - (s - big)) = val big + val small - val s := by
  have T0 : (0 : ℝ) < 2 ^ (100 : ℤ) := two_zpow_pos _
  have e2 : 4 * (2 : ℝ) ^ (100 : ℤ) ≤ 2 ^ (127 : ℤ) := by
    rw [show (127 : ℤ) = 100 + 27 by norm_num, zpow_add₀ (by norm_num)]
    have : (4 : ℝ) ≤ 2 ^ (27 : ℤ) := by norm_num
    nlinarith
  have gb := onGrid_val fb
  have gs := onGrid_val fsm
  have hb0 : 0 ≤ val big := h0.trans hle
  have hsb : val big ≤ val s :=
    calc val big = Model.roundAt fmt (val big) := (roundAt_of_onGrid gb).symm
      _ ≤ Model.roundAt fmt (val big + val small) := Model.roundAt_mono fmt (by linarith only [h0])
      _ = val s := hs.symm
  have hs2 : val s ≤ 2 * val big :=
    calc val s = Model.roundAt fmt (val big + val small) := hs
      _ ≤ Model.roundAt fmt (2 * val big) := Model.roundAt_mono fmt (by linarith only [hle])
      _ = 2 * val big := roundAt_of_onGrid (onGrid_two_mul32 gb)
  have hd1 : Model.roundAt fmt (val s - val big) = val s - val big :=
    sterbenz32 (onGrid_val fs) gb hs2 (by linarith only [hsb, hb0])
  have f1 : Fin32 (s - big) := sub_fin fs fb (by
    rw [abs_of_nonneg (by linarith only [hsb])]
    linarith only [hs2, hb0, hB, e2, T0])
  have v1 : val (s - big) = val s - val big := by rw [sub_val f1, hd1]
  have hg : OnGrid (val small - val (s - big)) := by
    rw [v1, show val small - (val s - val big) = val big + val small - val s by ring, hs]
    exact add_err_onGrid gb gs
  have f2 : Fin32 (small - (s - big)) := sub_fin fsm f1 (by
    rw [v1, abs_le]
    constructor <;> linarith only [hs2, hsb, hb0, h0, hle, hB, e2, T0])
  exact ⟨f1, v1, f2, by rw [sub_exact f2 hg, v1]; ring⟩

/-- `v - 1` is a binary32 value for a binary32 `1 ≤ v ≤ 2^24`. -/
theorem a2_sub_one_onGrid {v : ℝ} (hg : OnGrid v) (h1 : 1 ≤ v) (h2 : v ≤ 2 ^ 24) : OnGrid (v - 1) := by
  obtain ⟨m, e, rfl, hm, he⟩ := hg
  rcases le_or_gt e 0 with he0 | he0
  · -- `v = m·2^e`, `1 = 2^(-e)·2^e`
    have hp : (2 : ℝ) ^ e * ((2 : ℤ) ^ (-e).toNat : ℤ) = 1 := by
      push_cast
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (by omega)]
      simp
    refine ⟨m - 2 ^ (-e).toNat, e, ?_, ?_, he⟩
    · push_cast at hp ⊢; linarith only [hp]
    · have hpos : (0 : ℝ) < 2 ^ e := two_zpow_pos e
      have hm1 : ((2 : ℤ) ^ (-e).toNat : ℤ) ≤ m := by
        have : ((2 : ℤ) ^ (-e).toNat : ℝ) * 2 ^ e ≤ (m : ℝ) * 2 ^ e := by
          push_cast at hp ⊢; linarith only [hp, h1]
        exact_mod_cast le_of_mul_le_mul_right this hpos
      have h0 : (0 : ℤ) < 2 ^ (-e).toNat := by positivity
      rw [abs_lt] at hm ⊢
      constructor <;> omega
  · -- an integer
    have hint : ∃ n : ℤ, (m : ℝ) * 2 ^ e = n := by
      refine ⟨m * 2 ^ e.toNat, ?_⟩
      push_cast; rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
    obtain ⟨n, hn⟩ := hint
    rw [hn] at h1 h2 ⊢
    refine ⟨n - 1, 0, by push_cast; ring, ?_, by norm_num⟩
    have a1 : (1 : ℤ) ≤ n := by exact_mod_cast h1
    have a2 : n ≤ 2 ^ 24 := by exact_mod_cast h2
    rw [abs_lt]; constructor <;> omega

/-- **`vl = u - (vh - 1)`**: exactly `1 + u - vh`, for `vh = RN(1 + u) ≤ 2^24`, `u ≥ 0`. -/
theorem f2s1 {uu vh one : Binary32} (fu : Fin32 uu) (fv : Fin32 vh) (fo : Fin32 one)
    (vo : val one = 1) (hv : val vh = Model.roundAt fmt (1 + val uu)) (h0 : 0 ≤ val uu)
    (h24 : val vh ≤ 2 ^ 24) :
    Fin32 (vh - one) ∧ val (vh - one) = val vh - 1 ∧
      Fin32 (uu - (vh - one)) ∧ val (uu - (vh - one)) = 1 + val uu - val vh := by
  have hv1 : 1 ≤ val vh := by
    rw [hv]
    calc (1 : ℝ) = Model.roundAt fmt 1 := by simp
      _ ≤ _ := Model.roundAt_mono fmt (by linarith only [h0])
  have T : (2 : ℝ) ^ 24 ≤ 2 ^ (127 : ℤ) := by norm_num
  have f1 : Fin32 (vh - one) := sub_fin fv fo (by
    rw [vo, abs_of_nonneg (by linarith only [hv1])]; linarith only [h24, T])
  have v1 : val (vh - one) = val vh - 1 := by
    rw [sub_exact f1 (by rw [vo]; exact a2_sub_one_onGrid (onGrid_val fv) hv1 h24), vo]
  have hg : OnGrid (val uu - val (vh - one)) := by
    rw [v1, show val uu - (val vh - 1) = 1 + val uu - val vh by ring, hv]
    exact add_err_onGrid (by simpa using onGrid_of_int 1 0 (by norm_num) (by norm_num))
      (onGrid_val fu)
  have hu : val uu ≤ 2 ^ 25 := by
    have := round_err (1 + val uu)
    rw [← hv, u_eq, η_eq, abs_of_nonneg (by linarith only [h0] : (0 : ℝ) ≤ 1 + val uu)] at this
    have := (abs_le.1 this).1
    nlinarith only [this, h24, h0]
  have f2 : Fin32 (uu - (vh - one)) := sub_fin fu f1 (by
    rw [v1, abs_le]; constructor <;> linarith only [hu, h0, hv1, h24, T,
      (by norm_num : (2 : ℝ) ^ 25 ≤ 2 ^ (127 : ℤ))])
  exact ⟨f1, v1, f2, by rw [sub_exact f2 hg, v1]; ring⟩

/-! ## Words -/

theorem wordAbs32_one : Mathri.F32.wordAbs32 0x3f800000 = 1 := by
  unfold Mathri.F32.wordAbs32; norm_num

theorem wordAbs32_126 : Mathri.F32.wordAbs32 0x7e800000 = 2 ^ (126 : ℤ) := by
  unfold Mathri.F32.wordAbs32; norm_num

/-- The word of a binary32 value in `[1, 2^126)`. -/
theorem word_of_val {x : Binary32} (hx : Fin32 x) (h1 : 1 ≤ val x) (h2 : val x < 2 ^ (126 : ℤ)) :
    0x3f800000 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7e800000 := by
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra hc
    have := (val_word_sign x hx).2.1 (by omega)
    linarith only [this, h1]
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x :=
    Nat.mod_eq_of_lt hs
  have hax : |val x| = val x := abs_of_pos (by linarith only [h1])
  obtain ⟨c1, -, -⟩ := word_cmp32 hx (c := 0x3f800000) (by norm_num)
  obtain ⟨-, c2, c3⟩ := word_cmp32 hx (c := 0x7e800000) (by norm_num)
  rw [hm, hax, wordAbs32_one] at c1
  rw [hm, hax, wordAbs32_126] at c2 c3
  constructor
  · by_contra hc; exact absurd (c1 (by omega)) (not_lt.2 h1)
  · by_contra hc
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0x7e800000 ∨
        0x7e800000 < ExecFloat.Binary.toNatBits x) with h | h
    · exact absurd (c2 h) (ne_of_lt h2)
    · exact absurd (c3 h) (not_lt.2 h2.le)

end Mathri.Asinh
