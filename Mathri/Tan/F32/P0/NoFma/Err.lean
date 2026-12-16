/-
The quotient of the FMA-free `mathri_tanf_p0` at a reduction, in any rounding mode `m`
(`nfQM_spec`). From `x·128/π = K + T` (`t` within `4u·|T| + δ` of `T`, `i ≡ K mod 256`), write
`K + 32 = 64·q + r` with `0 ≤ r < 64` and `j = r - 32`: then `x = q·π/2 + π·Y/128` with `Y = j + T`.

* `y = j + t` is within `11u·|Y| + 2δ + 2η` of `Y` (`nfY_spec`), and `|y| ≤ 2081/64`.
* The polynomials (`Mathri.Tan.nfSin_spec`, `nfCos_spec`) and the move from `y` to `Y` put `s`
  within `15·2^-31·|sin(π·Y/128)| + η'` of `sin(π·Y/128)`, and `c` likewise of the cosine
  (`nf_sinY`, `nf_cosY`), with `η' ≥ 3·(π/128)·δ + 2^-189` as in `Mathri.Tan.tfQGM_spec`.
* For even `q` the numerator and denominator are `s` and `c`, for odd `q` they are `-c` and `s`:
  `±sin x` and `±cos x` with the same sign. The division in `m` then puts the quotient within
  `2^-26·|tan x| + 2·η'·(1 + |tan x|)/|cos x|` of `tan x` (`nf_realM`).
-/
module

public import Mathri.Tan.F32.P0.NoFma.Core
import Mathri.F64.ModeDiv
import Mathri.Tan.F32.P0.NoFma.PolyErr

@[expose] public section

namespace Mathri.Tan

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-! ## The quotient on real numbers -/

set_option maxHeartbeats 1000000 in
/-- **The quotient's error** in any mode, on real numbers, with the relative errors `15·2^-31`. -/
private theorem nf_realM {S C s c q η : ℝ} (hSlo : 1 / 2 ^ 61 ≤ |S|) (hC0 : 0 < |C|)
    (hη0 : 0 ≤ η) (hηC : η ≤ 1 / 2 ^ 20 * |C|)
    (hs : |s - S| ≤ 15 / 2 ^ 31 * |S| + η) (hc : |c - C| ≤ 15 / 2 ^ 31 * |C| + η)
    (hq : |q - s / c| ≤ 1 / 4503599627370496 * |s / c|) :
    c ≠ 0 ∧ |q - S / C| ≤ 1 / 2 ^ 26 * |S / C| + 2 * (η * (1 + |S / C|) / |C|) := by
  set a := |S| with ha
  set k := |C| with hk
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hSlo
  have hCne : C ≠ 0 := abs_pos.1 hC0
  have hc1 : (1 - 1 / 2 ^ 19) * k ≤ |c| := by
    have := abs_sub_abs_le_abs_sub C c; rw [abs_sub_comm] at this
    have h15 : 15 / 2 ^ 31 * k ≤ 1 / 2 ^ 20 * k := mul_le_mul_of_nonneg_right (by norm_num) hC0.le
    linarith only [this, hc, hηC, hC0, h15]
  have hcpos : 0 < |c| := lt_of_lt_of_le (by positivity) hc1
  have hcne : c ≠ 0 := abs_pos.1 hcpos
  refine ⟨hcne, ?_⟩
  set T := |S / C| with hT
  have hTe : T = a / k := abs_div S C
  have hTk : T * k = a := by rw [hTe]; field_simp
  have hT0 : 0 < T := by rw [hTe]; positivity
  set A := η * (1 + T) / k with hA
  have hA0 : 0 ≤ A := by positivity
  set D := s / c - S / C with hD
  set N := 30 / 2 ^ 31 * (a * k) + η * (a + k) with hN
  have hnum : |(s - S) * C - S * (c - C)| ≤ N := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h1 := mul_le_mul_of_nonneg_right hs hC0.le
    have h2 := mul_le_mul_of_nonneg_left hc ha0.le
    rw [hN]; linarith only [h1, h2]
  have hDe : D * (c * C) = (s - S) * C - S * (c - C) := by
    rw [hD]; field_simp; ring
  have hDc : |D| * (|c| * k) ≤ N := by
    rw [← abs_mul, ← abs_mul, hDe]; exact hnum
  have hNe : N = (30 / 2 ^ 31 * T + A) * (k * k) := by
    rw [hN, hA, ← hTk]; field_simp; ring
  have hD1 : |D| * (1 - 1 / 2 ^ 19) ≤ 30 / 2 ^ 31 * T + A := by
    have hkk : 0 < k * k := by positivity
    have h3 : |D| * ((1 - 1 / 2 ^ 19) * k * k) ≤ |D| * (|c| * k) := by
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      exact mul_le_mul_of_nonneg_right hc1 hC0.le
    have h4 : |D| * (1 - 1 / 2 ^ 19) * (k * k) ≤ (30 / 2 ^ 31 * T + A) * (k * k) := by
      rw [← hNe]; linarith only [h3, hDc]
    exact le_of_mul_le_mul_right h4 hkk
  have hD2 : |D| ≤ (1 + 1 / 2 ^ 18) * (30 / 2 ^ 31 * T + A) := by
    have := abs_nonneg D
    have h5 : (1 + 1 / 2 ^ 18) * (|D| * (1 - 1 / 2 ^ 19)) ≤
        (1 + 1 / 2 ^ 18) * (30 / 2 ^ 31 * T + A) := mul_le_mul_of_nonneg_left hD1 (by norm_num)
    linarith only [h5, this]
  have hsc : |s / c| ≤ T + |D| := by
    have : s / c = S / C + D := by rw [hD]; ring
    rw [this]; exact abs_add_le _ _
  have e : q - S / C = (q - s / c) + D := by rw [hD]; ring
  rw [e]
  have h6 := abs_add_le (q - s / c) D
  have h7 : 1 / 4503599627370496 * |s / c| ≤ 1 / 4503599627370496 * (T + |D|) :=
    mul_le_mul_of_nonneg_left hsc (by norm_num)
  generalize |D| = d at *
  linarith only [h6, h7, hD2, hq, hA0, hT0]

/-- `|s/c|` stays in the normal range. -/
private theorem nf_divM_range {s c S C : ℝ} (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1)
    (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1) (hs : |s - S| ≤ |S| / 2) (hc : |c - C| ≤ |C| / 2) :
    c ≠ 0 ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ |s / c| ∧ |s / c| ≤ 2 ^ (1000 : ℤ) := by
  have hc1 : 1 / 2 ^ 62 ≤ |c| := by
    have := abs_sub_abs_le_abs_sub C c; rw [abs_sub_comm] at this
    linarith only [this, hc, hClo]
  have hc2 : |c| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub c C; linarith only [this, hc, hC1]
  have hs1 : 1 / 2 ^ 62 ≤ |s| := by
    have := abs_sub_abs_le_abs_sub S s; rw [abs_sub_comm] at this
    linarith only [this, hs, hSlo]
  have hs2 : |s| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub s S; linarith only [this, hs, hS1]
  have hcp : 0 < |c| := lt_of_lt_of_le (by norm_num) hc1
  refine ⟨abs_pos.1 hcp, ?_, ?_⟩
  · rw [abs_div, le_div_iff₀ hcp]
    calc (2 : ℝ) ^ (-1000 : ℤ) * |c| ≤ 2 ^ (-1000 : ℤ) * 2 :=
          mul_le_mul_of_nonneg_left hc2 (by positivity)
      _ ≤ 1 / 2 ^ 62 := by norm_num
      _ ≤ |s| := hs1
  · rw [abs_div, div_le_iff₀ hcp]
    calc |s| ≤ 2 := hs2
      _ ≤ 2 ^ (1000 : ℤ) * (1 / 2 ^ 62) := by norm_num
      _ ≤ 2 ^ (1000 : ℤ) * |c| := mul_le_mul_of_nonneg_left hc1 (by positivity)

/-- **The quotient's error** for the binary64 division `s / c` in the mode `m`. -/
private theorem nf_divM (m : Mode) {s c : Binary64} {S C η : ℝ} (fs : Fin64 s) (fc : Fin64 c)
    (hSlo : 1 / 2 ^ 61 ≤ |S|) (hS1 : |S| ≤ 1) (hClo : 1 / 2 ^ 61 ≤ |C|) (hC1 : |C| ≤ 1)
    (hη0 : 0 ≤ η) (hηC : η ≤ 1 / 2 ^ 20 * |C|) (hηS : η ≤ |S| / 4)
    (hs : |val s - S| ≤ 15 / 2 ^ 31 * |S| + η) (hc : |val c - C| ≤ 15 / 2 ^ 31 * |C| + η) :
    Fin64 (ExecFloat.Binary.div s c m) ∧
      |val (ExecFloat.Binary.div s c m) - S / C| ≤
        1 / 2 ^ 26 * |S / C| + 2 * (η * (1 + |S / C|) / |C|) := by
  have hηC' : η ≤ |C| / 4 := by linarith only [hηC, hClo]
  have h15S : 15 / 2 ^ 31 * |S| ≤ |S| / 4 := by have := abs_nonneg S; linarith only [this]
  have h15C : 15 / 2 ^ 31 * |C| ≤ |C| / 4 := by have := abs_nonneg C; linarith only [this]
  obtain ⟨hc0, hlo, hhi⟩ := nf_divM_range (s := val s) (c := val c) hSlo hS1 hClo hC1
    (by linarith only [hs, hηS, h15S]) (by linarith only [hc, hηC', h15C])
  obtain ⟨fq, eq⟩ := divM_relErr m fs fc hc0
    (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) hlo)
    (hhi.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hu : 2 * u = 1 / 4503599627370496 := by unfold u; norm_num
  rw [hu] at eq
  exact ⟨fq, (nf_realM hSlo (lt_of_lt_of_le (by norm_num) hClo) hη0 hηC hs hc eq).2⟩

/-! ## From `y` to `Y` -/

/-- `π/128·|Y| ≤ 4/5` when `|Y| ≤ 1/2 + 2^-20 + 32`. -/
private theorem nf_kY {Y : ℝ} (hY : |Y| ≤ 1 / 2 + 1 / 2 ^ 20 + 32) :
    0 < Real.pi / 128 ∧ Real.pi / 128 * |Y| ≤ 4 / 5 := by
  have hp := Real.pi_pos
  have hp4 := Real.pi_lt_d2
  refine ⟨by positivity, ?_⟩
  have h1 : Real.pi / 128 * |Y| ≤ Real.pi / 128 * (1 / 2 + 1 / 2 ^ 20 + 32) :=
    mul_le_mul_of_nonneg_left hY (by positivity)
  have h2 : Real.pi / 128 * (1 / 2 + 1 / 2 ^ 20 + 32) ≤ 4 / 5 := by
    have : Real.pi ≤ 3.15 := hp4.le
    nlinarith
  linarith only [h1, h2]

/-- The sine and cosine move by at most `π/128·|y - Y|`. -/
private theorem nf_move {y Y d : ℝ} (hd : |y - Y| ≤ d) :
    |Real.sin (Real.pi / 128 * y) - Real.sin (Real.pi / 128 * Y)| ≤ Real.pi / 128 * d ∧
      |Real.cos (Real.pi / 128 * y) - Real.cos (Real.pi / 128 * Y)| ≤ Real.pi / 128 * d := by
  have hk : 0 ≤ Real.pi / 128 := by have := Real.pi_pos; positivity
  have e : |Real.pi / 128 * y - Real.pi / 128 * Y| ≤ Real.pi / 128 * d := by
    rw [← mul_sub, abs_mul, abs_of_nonneg hk]; exact mul_le_mul_of_nonneg_left hd hk
  exact ⟨(Real.abs_sin_sub_sin_le _ _).trans e, (Real.abs_cos_sub_cos_le _ _).trans e⟩

/-- The sine's error at `Y`, on real numbers. -/
private theorem nf_sinY_real {s sy sY k aY δ : ℝ} (hk : 0 < k) (hk1 : k ≤ 1 / 40)
    (hs : |s - sy| ≤ 14 / 2 ^ 31 * |sy| + 2 * η)
    (hmove : |sy - sY| ≤ k * (11 * u * aY + 2 * δ + 2 * η))
    (hlow : k * aY * (8 / 9) ≤ |sY|) (hδ0 : 0 ≤ δ) :
    |s - sY| ≤ 15 / 2 ^ 31 * |sY| + (3 * (k * δ) + 1 / 2 ^ 189) := by
  have hu : u = 1 / 2 ^ 53 := nf_u_eq
  have hη : η = 1 / 2 ^ 1075 := nf_η_eq
  rw [hη] at hs
  rw [hu, hη] at hmove
  have hsy : |sy| ≤ |sY| + k * (11 * (1 / 2 ^ 53) * aY + 2 * δ + 2 * (1 / 2 ^ 1075)) := by
    have := abs_sub_abs_le_abs_sub sy sY; linarith only [this, hmove]
  have h1 := abs_sub_le s sy sY
  have hkaY : k * aY ≤ 9 / 8 * |sY| := by linarith only [hlow]
  have hkδ : 0 ≤ k * δ := mul_nonneg hk.le hδ0
  have e : k * (11 * (1 / 2 ^ 53) * aY + 2 * δ + 2 * (1 / 2 ^ 1075)) =
      11 / 2 ^ 53 * (k * aY) + 2 * (k * δ) + 2 / 2 ^ 1075 * k := by ring
  rw [e] at hsy hmove
  have hsY := abs_nonneg sY
  have hk2 : 2 / 2 ^ 1075 * k ≤ 1 / 2 ^ 1078 := by
    have := mul_le_mul_of_nonneg_left hk1 (show (0 : ℝ) ≤ 2 / 2 ^ 1075 by norm_num)
    linarith only [this]
  have h14 : 14 / 2 ^ 31 * |sy| ≤ 14 / 2 ^ 31 * (|sY| + (11 / 2 ^ 53 * (k * aY) + 2 * (k * δ) +
      2 / 2 ^ 1075 * k)) := mul_le_mul_of_nonneg_left hsy (by norm_num)
  linarith only [hs, h1, h14, hmove, hkaY, hkδ, hk2, hsY]

/-- The cosine's error at `Y`, on real numbers. -/
private theorem nf_cosY_real {c cy cY k aY δ : ℝ} (hk : 0 < k) (hk1 : k ≤ 1 / 40)
    (hc : |c - cy| ≤ 1 / 2 ^ 30 * |cy|)
    (hmove : |cy - cY| ≤ k * (11 * u * aY + 2 * δ + 2 * η))
    (hkY : k * aY ≤ 4 / 5) (hlow : 1 - (k * aY) ^ 2 / 2 ≤ |cY|) (haY : 0 ≤ aY) (hδ0 : 0 ≤ δ) :
    |c - cY| ≤ 15 / 2 ^ 31 * |cY| + (3 * (k * δ) + 1 / 2 ^ 189) := by
  have hu : u = 1 / 2 ^ 53 := nf_u_eq
  have hη : η = 1 / 2 ^ 1075 := nf_η_eq
  rw [hu, hη] at hmove
  have hka0 : 0 ≤ k * aY := mul_nonneg hk.le haY
  have hcY : 3 / 5 ≤ |cY| := by nlinarith
  have e : k * (11 * (1 / 2 ^ 53) * aY + 2 * δ + 2 * (1 / 2 ^ 1075)) =
      11 / 2 ^ 53 * (k * aY) + 2 * (k * δ) + 2 / 2 ^ 1075 * k := by ring
  rw [e] at hmove
  have hcy : |cy| ≤ |cY| + (11 / 2 ^ 53 * (k * aY) + 2 * (k * δ) + 2 / 2 ^ 1075 * k) := by
    have := abs_sub_abs_le_abs_sub cy cY; linarith only [this, hmove]
  have h1 := abs_sub_le c cy cY
  have hkδ : 0 ≤ k * δ := mul_nonneg hk.le hδ0
  have hk2 : 2 / 2 ^ 1075 * k ≤ 1 / 2 ^ 1078 := by
    have := mul_le_mul_of_nonneg_left hk1 (show (0 : ℝ) ≤ 2 / 2 ^ 1075 by norm_num)
    linarith only [this]
  have h30 : 1 / 2 ^ 30 * |cy| ≤ 1 / 2 ^ 30 * (|cY| + (11 / 2 ^ 53 * (k * aY) + 2 * (k * δ) +
      2 / 2 ^ 1075 * k)) := mul_le_mul_of_nonneg_left hcy (by norm_num)
  linarith only [hc, h1, h30, hmove, hkδ, hk2, hcY, hka0, hkY]

set_option maxHeartbeats 1000000 in
/-- **`s` and `c` at a reduction** in the mode `m`: with `x = π/128·Y + q·π/2`
(`q = (K + 32) div 64`), `s` and `c` are within `15·2^-31` relative plus `η` of `sin(π·Y/128)`
and `cos(π·Y/128)`. -/
theorem nfSC_spec (m : Mode) {P : NFPoly} (hP : NFInst P) {x : ℝ} {K : ℤ}
    {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 40) (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ 4 * u * |x * (128 / Real.pi) - K| + δ)
    {η : ℝ} (hη : 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 ≤ η) :
    ∃ Y : ℝ, x = Real.pi / 128 * Y + (((K + 32) / 64 : ℤ) : ℝ) * (Real.pi / 2) ∧
      Fin64 (nfS m P t i) ∧ Fin64 (nfC m P t i) ∧
      |val (nfS m P t i) - Real.sin (Real.pi / 128 * Y)| ≤
        15 / 2 ^ 31 * |Real.sin (Real.pi / 128 * Y)| + η ∧
      |val (nfC m P t i) - Real.cos (Real.pi / 128 * Y)| ≤
        15 / 2 ^ 31 * |Real.cos (Real.pi / 128 * Y)| + η := by
  obtain ⟨fy, ey⟩ := nfY_spec m hi ht hδ0 hδ hT htT
  obtain ⟨hx, hYb⟩ := nf_Y hT
  generalize (((K + 32) % 64 - 32 : ℤ) : ℝ) + (x * (128 / Real.pi) - K) = Y at ey hx hYb
  obtain ⟨hk0, hkY⟩ := nf_kY hYb
  have hk1 : Real.pi / 128 ≤ 1 / 40 := by have := Real.pi_lt_d2; linarith only [this]
  -- `|y| ≤ 2081/64`
  have hyB : |val (nfY m t i)| ≤ nfB := by
    have h1 := abs_sub_abs_le_abs_sub (val (nfY m t i)) Y
    have h2 : 11 * u * |Y| ≤ 11 * u * 33 :=
      mul_le_mul_of_nonneg_left (by linarith only [hYb]) (by positivity)
    have h3 : 11 * u * 33 + 2 * (1 / 2 ^ 40) + 2 * Mathri.F64.η ≤ 1 / 100 := by
      rw [nf_u_eq, nf_η_eq]; norm_num
    rw [nf_u_eq] at h2 h3 ey
    unfold nfB
    linarith only [h1, h2, h3, ey, hYb, hδ]
  -- the polynomials, moved from `y` to `Y`
  have hv : (Real.pi / 128 * Y) ^ 2 = (Real.pi / 128 * |Y|) ^ 2 := by
    rw [mul_pow, mul_pow, sq_abs]
  have hlowS : Real.pi / 128 * |Y| * (8 / 9) ≤ |Real.sin (Real.pi / 128 * Y)| := by
    have ha0 : 0 ≤ Real.pi / 128 * |Y| := by positivity
    have hsq : (Real.pi / 128 * |Y|) ^ 2 ≤ 16 / 25 := by
      have := pow_le_pow_left₀ ha0 hkY 2; linarith only [this]
    have h1 := nf_sin_lower (v := Real.pi / 128 * Y) (by rw [hv]; linarith only [hsq])
    rw [hv, abs_mul, abs_of_pos hk0] at h1
    have h2 : Real.pi / 128 * |Y| * (8 / 9) ≤
        Real.pi / 128 * |Y| * (1 - (Real.pi / 128 * |Y|) ^ 2 / 6) :=
      mul_le_mul_of_nonneg_left (by linarith only [hsq]) ha0
    linarith only [h1, h2]
  have hlowC : 1 - (Real.pi / 128 * |Y|) ^ 2 / 2 ≤ |Real.cos (Real.pi / 128 * Y)| := by
    have := Real.one_sub_sq_div_two_le_cos (x := Real.pi / 128 * Y)
    rw [hv] at this
    exact this.trans (le_abs_self _)
  obtain ⟨mS, mC⟩ := nf_move ey
  obtain ⟨fs, es⟩ := nfSin_spec m hP fy hyB
  obtain ⟨fc, ec⟩ := nfCos_spec m hP fy hyB
  have es' := nf_sinY_real hk0 hk1 es mS hlowS hδ0
  have ec' := nf_cosY_real hk0 hk1 ec mC hkY hlowC (abs_nonneg Y) hδ0
  have hηr : 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 ≤ η := hη
  exact ⟨Y, hx, fs, fc, by unfold nfS; linarith only [es', hηr],
    by unfold nfC; linarith only [ec', hηr]⟩

set_option maxHeartbeats 1000000 in
/-- **The quotient at a reduction** in the mode `m`. -/
theorem nfQM_spec (m : Mode) {P : NFPoly} (hP : NFInst P) {x : ℝ} {K : ℤ}
    {i : BitVec 32} (hi : i.toNat % 256 = (K % 256).toNat) {t : Binary64} (ht : Fin64 t) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2 ^ 40) (hT : |x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20)
    (htT : |val t - (x * (128 / Real.pi) - K)| ≤ 4 * u * |x * (128 / Real.pi) - K| + δ)
    {η : ℝ} (hη : 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 ≤ η)
    (hS : 1 / 2 ^ 61 ≤ |Real.sin x|) (hC : 1 / 2 ^ 61 ≤ |Real.cos x|)
    (hηC : η ≤ 1 / 2 ^ 20 * |Real.cos x|) (hηS : η ≤ |Real.sin x| / 4) :
    Fin64 (nfQM m P t i) ∧ |val (nfQM m P t i) - Real.tan x| ≤
      1 / 2 ^ 26 * |Real.tan x| + 2 * (η * (1 + |Real.tan x|) / |Real.cos x|) := by
  obtain ⟨-, hodd⟩ := nf_index hi
  obtain ⟨Y, hx, fs, fc, es, ec⟩ := nfSC_spec m hP hi ht hδ0 hδ hT htT hη
  generalize hqd : (K + 32) / 64 = q at hx hodd
  have hη0 : 0 ≤ η := le_trans (by positivity) hη
  unfold nfQM
  generalize nfS m P t i = s at fs es
  generalize nfC m P t i = c at fc ec
  unfold nfDivM
  by_cases ho : nfOdd i = true
  · obtain ⟨htan, hN, hD⟩ := (nf_trig hx).2 (hodd.1 ho)
    obtain ⟨fn, vn, hden⟩ := (nf_sel s c).1 ho fc
    rw [hden]
    have es'' : |val (nfNum i s c) - -Real.cos (Real.pi / 128 * Y)| ≤
        15 / 2 ^ 31 * |-Real.cos (Real.pi / 128 * Y)| + η := by
      rw [vn, abs_neg, show -val c - -Real.cos (Real.pi / 128 * Y) =
        -(val c - Real.cos (Real.pi / 128 * Y)) by ring, abs_neg]
      exact ec
    obtain ⟨fq, eq⟩ := nf_divM m fn fs (by rw [hN]; exact hS)
      (by rw [hN]; exact Real.abs_sin_le_one x) (by rw [hD]; exact hC)
      (by rw [hD]; exact Real.abs_cos_le_one x) hη0 (by rw [hD]; exact hηC)
      (by rw [hN]; exact hηS) es'' es
    rw [htan, hD] at eq
    exact ⟨fq, eq⟩
  · obtain ⟨htan, hN, hD⟩ := (nf_trig hx).1 (by
      have := Int.emod_two_eq q; rcases this with h | h
      · exact h
      · exact absurd (hodd.2 h) ho)
    obtain ⟨hnum, hden⟩ := (nf_sel s c).2 (by simpa using ho)
    rw [hnum, hden]
    obtain ⟨fq, eq⟩ := nf_divM m fs fc (by rw [hN]; exact hS)
      (by rw [hN]; exact Real.abs_sin_le_one x) (by rw [hD]; exact hC)
      (by rw [hD]; exact Real.abs_cos_le_one x) hη0 (by rw [hD]; exact hηC)
      (by rw [hN]; exact hηS) es ec
    rw [htan, hD] at eq
    exact ⟨fq, eq⟩

end Mathri.Tan