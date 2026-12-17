/-
The output of the accurate path of the correctly rounded binary64 `exp10m1` on `|x| < 1/32`
against `y = |e^(±z) - 1|`, `z = Zr/2^128` (`asN_spec`): `T ∈ [2^128, 2^130)`, and
`N·2^b·2^(E - 1662)` lies in `[y - 2^-124·y, y]`.
-/
module

public import Mathri.Exp10m1.F64.CR.AccSF

@[expose] public section

namespace Mathri.Exp10m1

open Finset Mathri.Exp2
open Mathri.Atan (arcE arcM)

set_option exponentiation.threshold 2000

private theorem zp' (a b : ℤ) : (2 : ℝ) ^ a = 2 ^ b * 2 ^ (a - b) := by
  rw [← zpow_add₀ two_ne_zero]; congr 1; ring

/-- `T = ⌊P·F/2^179⌋` lies in `[2^128, 2^130)`. -/
private theorem asT_range {L P F G T δ : ℝ} (g1 : 2.302 < L) (g2 : L < 2.303)
    (hP1 : 2 ^ 52 * (L * 2 ^ 126 - 1) ≤ P) (hP2 : P ≤ 2 ^ 53 * (L * 2 ^ 126)) (hP0 : 0 ≤ P)
    (hF0 : 0 ≤ F) (hFG1 : G - 5 / 2 ^ 128 ≤ F / 2 ^ 128) (hFG2 : F / 2 ^ 128 ≤ G - δ)
    (hG1 : 19 / 20 ≤ G) (hG2 : G ≤ 21 / 20) (hδ : 0 ≤ δ) (t1 : T ≤ P * F / 2 ^ 179)
    (t2 : P * F / 2 ^ 179 - 1 ≤ T) : (2 : ℝ) ^ 128 ≤ T ∧ T < 2 ^ 130 := by
  have hT1 : (2 : ℝ) ^ 128 ≤ T := by
    have hF1 : 2 ^ 128 * (G - 5 / 2 ^ 128) ≤ F := by
      have := mul_le_mul_of_nonneg_left hFG1 (by positivity : (0 : ℝ) ≤ 2 ^ 128)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    have a := mul_le_mul hP1 hF1 (by nlinarith only [hG1]) hP0
    have b : (2 : ℝ) ^ 52 * (L * 2 ^ 126 - 1) * (2 ^ 128 * (G - 5 / 2 ^ 128)) / 2 ^ 179 ≥ 2 ^ 128 + 1 := by
      rw [ge_iff_le, le_div_iff₀ (by positivity)]
      have : (23 / 10 : ℝ) * 2 ^ 126 - 1 ≤ L * 2 ^ 126 - 1 := by nlinarith only [g1]
      have h2 : (0 : ℝ) ≤ 23 / 10 * 2 ^ 126 - 1 := by norm_num
      have h3 : (19 / 20 - 5 / 2 ^ 128 : ℝ) ≤ G - 5 / 2 ^ 128 := by linarith only [hG1]
      have h4 := mul_le_mul this (mul_le_mul_of_nonneg_left h3 (by positivity : (0 : ℝ) ≤ 2 ^ 128)) (by norm_num) (by nlinarith only [g1])
      nlinarith only [h4]
    have c : (2 : ℝ) ^ 52 * (L * 2 ^ 126 - 1) * (2 ^ 128 * (G - 5 / 2 ^ 128)) / 2 ^ 179 ≤ P * F / 2 ^ 179 :=
      div_le_div_of_nonneg_right a (by positivity)
    linarith only [b, c, t2]
  have hT2 : T < 2 ^ 130 := by
    have hF2 : F ≤ 2 ^ 128 * G := by
      have := mul_le_mul_of_nonneg_left hFG2 (by positivity : (0 : ℝ) ≤ 2 ^ 128)
      rw [mul_div_cancel₀ _ (by positivity)] at this
      have h' : (0 : ℝ) ≤ 2 ^ 128 * δ := mul_nonneg (by positivity) hδ
      linarith only [this, h']
    have a := mul_le_mul hP2 hF2 hF0 (by positivity)
    have b : (2 : ℝ) ^ 53 * (L * 2 ^ 126) * (2 ^ 128 * G) / 2 ^ 179 < 2 ^ 130 := by
      rw [div_lt_iff₀ (by positivity)]
      have h4 := mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right g2.le (by positivity : (0 : ℝ) ≤ 2 ^ 126)) (by positivity : (0 : ℝ) ≤ 2 ^ 53))
        (mul_le_mul_of_nonneg_left hG2 (by positivity : (0 : ℝ) ≤ 2 ^ 128)) (by nlinarith only [hG1]) (by positivity)
      nlinarith only [h4]
    have c : P * F / 2 ^ 179 ≤ (2 : ℝ) ^ 53 * (L * 2 ^ 126) * (2 ^ 128 * G) / 2 ^ 179 :=
      div_le_div_of_nonneg_right a (by positivity)
    linarith only [t1, c, b]
  exact ⟨hT1, hT2⟩

/-- `N·2^b` lies within one unit below `T`. -/
private theorem asNB_mem {ng : Bool} {w : ℕ} (hT : asT ng w < 2 ^ 130) :
    (asT ng w : ℝ) - 1 ≤ (asN ng w : ℝ) * 2 ^ asB ng w ∧ (asN ng w : ℝ) * 2 ^ asB ng w ≤ asT ng w := by
  unfold asN asB
  by_cases hb : asT ng w < 2 ^ 129
  · have : asT ng w / 2 ^ 129 = 0 := Nat.div_eq_of_lt hb
    simp only [this, lt_irrefl, ite_false, pow_zero, mul_one]
    exact ⟨by linarith, le_rfl⟩
  · have : asT ng w / 2 ^ 129 = 1 := by omega
    simp only [this, Nat.lt_one_iff, ite_true, pow_one]
    have h1 : asT ng w / 2 * 2 ≤ asT ng w := Nat.div_mul_le_self _ _
    have h2 : asT ng w ≤ asT ng w / 2 * 2 + 1 := by omega
    constructor
    · have : (asT ng w : ℝ) ≤ (asT ng w / 2 : ℕ) * 2 + 1 := by exact_mod_cast h2
      linarith only [this]
    · exact_mod_cast h1

/-- `y = |e^(±z) - 1|` against `z·G`. -/
private theorem asN_y {ng : Bool} {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z ≤ 29 / 400) :
    z * (1 + z ^ 2 * he9 (z ^ 2) + (if ng then -1 else 1) * z * ho9 (z ^ 2)) - z / 2 ^ 132 ≤
        |Real.exp ((if ng then -1 else 1) * z) - 1| ∧
      |Real.exp ((if ng then -1 else 1) * z) - 1| ≤
        z * (1 + z ^ 2 * he9 (z ^ 2) + (if ng then -1 else 1) * z * ho9 (z ^ 2)) + z / 2 ^ 132 ∧
      z * (1 + z ^ 2 * he9 (z ^ 2) + (if ng then -1 else 1) * z * ho9 (z ^ 2) -
        (if ng then 1 / 2 ^ 128 else 0)) ≤ |Real.exp ((if ng then -1 else 1) * z) - 1| := by
  obtain ⟨⟨p1, p2⟩, ⟨m1, m2⟩⟩ := as_exp hz0 hz1
  have hzz : (0 : ℝ) ≤ z / 2 ^ 132 := by positivity
  cases ng
  · simp only [Bool.false_eq_true, ite_false, one_mul, sub_zero]
    exact ⟨by linarith only [p1, hzz], p2, p1⟩
  · simp only [ite_true, neg_one_mul]
    have : z / 2 ^ 132 ≤ z * (1 / 2 ^ 128) := by
      rw [div_le_iff₀ (by positivity)]; nlinarith only [hz0]
    refine ⟨by linarith only [m1], by linarith only [m2], ?_⟩
    have e : z * (1 + z ^ 2 * he9 (z ^ 2) + -z * ho9 (z ^ 2) - 1 / 2 ^ 128) =
        z * (1 + z ^ 2 * he9 (z ^ 2) - z * ho9 (z ^ 2)) - z * (1 / 2 ^ 128) := by ring
    rw [e]; linarith only [m1, this]

/-- **The output against `y`.** -/
theorem asN_spec {ng : Bool} {w : ℕ} (hE2 : arcE w ≤ 1529) (hz : zr w ≤ 29 / 400 * 2 ^ 128) :
    let y := |Real.exp ((if ng then -1 else 1) * (zr w / 2 ^ 128)) - 1|
    2 ^ 128 ≤ asT ng w ∧ asT ng w < 2 ^ 130 ∧
      y - y / 2 ^ 124 ≤ (asN ng w : ℝ) * 2 ^ asB ng w * 2 ^ ((arcE w : ℤ) - 1662) ∧
      (asN ng w : ℝ) * 2 ^ asB ng w * 2 ^ ((arcE w : ℤ) - 1662) ≤ y := by
  intro y
  obtain ⟨⟨fp1, fp2⟩, ⟨fn1, fn2⟩⟩ := asF_mem hE2 hz
  obtain ⟨n1, n2⟩ := asLN_mem
  obtain ⟨g1, g2⟩ := ln10_mem'
  set E := arcE w with hEd
  set M := arcM w with hMd
  have hM52 : (2 : ℝ) ^ 52 ≤ M := by
    have : 2 ^ 52 ≤ M := by rw [hMd]; unfold arcM; omega
    exact_mod_cast this
  have hM53 : (M : ℝ) < 2 ^ 53 := by exact_mod_cast Mathri.Atan.arcM_lt w
  set q : ℝ := 2 ^ ((E : ℤ) - 1662) with hqd
  have hq0 : 0 < q := by positivity
  set z := zr w / 2 ^ 128 with hzd
  have hzq : z = M * Real.log 10 * q * 2 ^ 75 := by
    rw [hzd, zr, ← hEd, ← hMd, zp' ((E : ℤ) - 1459) ((E : ℤ) - 1662),
      show (E : ℤ) - 1459 - ((E : ℤ) - 1662) = (203 : ℕ) by push_cast; ring, zpow_natCast]
    rw [hqd]; field_simp
  have hz0 : 0 ≤ z := by rw [hzq]; positivity
  have hz1 : z ≤ 29 / 400 := by rw [hzd, div_le_iff₀ (by positivity)]; exact hz
  -- `q ≤ z/2^128`
  have hqz : q ≤ z / 2 ^ 128 := by
    rw [hzq, le_div_iff₀ (by positivity)]
    have : (2 : ℝ) ^ 128 ≤ M * Real.log 10 * 2 ^ 75 := by
      have := mul_le_mul hM52 g1.le (by norm_num) (by positivity)
      nlinarith only [this]
    nlinarith only [this, hq0]
  -- `P·q/2^51` against `z`
  set P : ℝ := (M : ℝ) * asLN with hPd
  have hPz1 : P * q / 2 ^ 51 ≤ z := by
    rw [hzq, hPd, div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_left n1 (by positivity : (0 : ℝ) ≤ M * q)
    nlinarith only [this]
  have hPz2 : z - z / 2 ^ 127 ≤ P * q / 2 ^ 51 := by
    have h1 : z - P * q / 2 ^ 51 ≤ M * q / 2 ^ 51 := by
      rw [hzq, hPd]
      have := mul_le_mul_of_nonneg_left (by linarith only [n2] : Real.log 10 * 2 ^ 126 - asLN ≤ 1)
        (by positivity : (0 : ℝ) ≤ M * q / 2 ^ 51)
      have e : M * Real.log 10 * q * 2 ^ 75 - M * asLN * q / 2 ^ 51 =
          M * q / 2 ^ 51 * (Real.log 10 * 2 ^ 126 - asLN) := by ring
      rw [e]; linarith only [this]
    have h2 : M * q / 2 ^ 51 ≤ z / 2 ^ 127 := by
      rw [hzq, div_le_div_iff₀ (by positivity) (by positivity)]
      have : (0 : ℝ) ≤ M * q := by positivity
      nlinarith only [this, g1]
    linarith only [h1, h2]
  -- `T`
  obtain ⟨t1, t2⟩ := ndiv_mem (arcM w * asLN * asF ng w) (2 ^ 179) (by positivity)
  have hT : asT ng w = arcM w * asLN * asF ng w / 2 ^ 179 := rfl
  rw [← hT, Nat.cast_mul, Nat.cast_mul, ← hMd, ← hPd, show ((2 ^ 179 : ℕ) : ℝ) = 2 ^ 179 by norm_num] at t1 t2
  set F := (asF ng w : ℝ) with hFd
  set G := 1 + z ^ 2 * he9 (z ^ 2) + (if ng then -1 else 1) * z * ho9 (z ^ 2) with hGd
  have hs1 : z ^ 2 ≤ 1 / 190 := by nlinarith only [hz1, hz0]
  obtain ⟨-, hm2⟩ := he9_mem (by positivity) hs1
  obtain ⟨-, om2⟩ := ho9_mem (by positivity) hs1
  obtain ⟨hm1, -⟩ := he9_mem (by positivity) hs1
  obtain ⟨om1, -⟩ := ho9_mem (by positivity) hs1
  have hzh : z * ho9 (z ^ 2) ≤ 1 / 25 := by nlinarith only [hz1, om2, hz0]
  have hsh : z ^ 2 * he9 (z ^ 2) ≤ 1 / 1000 := by nlinarith only [hs1, hm2, hm1]
  have hsh0 : 0 ≤ z ^ 2 * he9 (z ^ 2) := mul_nonneg (sq_nonneg z) (by linarith only [hm1])
  have hzh0 : 0 ≤ z * ho9 (z ^ 2) := mul_nonneg hz0 (by linarith only [om1])
  have hG1 : 19 / 20 ≤ G := by rw [hGd]; split_ifs <;> linarith only [hzh, hsh0, hzh0]
  have hG2 : G ≤ 21 / 20 := by rw [hGd]; split_ifs <;> linarith only [hzh, hsh, hzh0]
  have hFG1 : G - 5 / 2 ^ 128 ≤ F / 2 ^ 128 := by
    rw [hGd, hFd]; cases ng
    · simp only [Bool.false_eq_true, ite_false, one_mul]; linarith only [fp1]
    · simp only [ite_true, neg_one_mul]; linarith only [fn1]
  have hFG2 : F / 2 ^ 128 ≤ G - (if ng then 1 / 2 ^ 128 else 0) := by
    rw [hGd, hFd]; cases ng
    · simp only [Bool.false_eq_true, ite_false, one_mul, sub_zero]; linarith only [fp2]
    · simp only [ite_true, neg_one_mul]; linarith only [fn2]
  -- `y` against `z·G`
  have hy := asN_y (ng := ng) hz0 hz1
  obtain ⟨y1, y2, y3⟩ := hy
  -- `T` and `N`
  have hF0 : 0 ≤ F := by positivity
  have hP0 : 0 ≤ P := by positivity
  have hPF : P * F / 2 ^ 179 * q = (P * q / 2 ^ 51) * (F / 2 ^ 128) := by ring
  set T := (asT ng w : ℝ) with hTd
  have V1 : T * q ≤ P * q / 2 ^ 51 * (F / 2 ^ 128) := by
    rw [← hPF]; exact mul_le_mul_of_nonneg_right t1 hq0.le
  have V2 : P * q / 2 ^ 51 * (F / 2 ^ 128) - q ≤ T * q := by
    rw [← hPF]; have := mul_le_mul_of_nonneg_right t2 hq0.le; linarith only [this]
  have hδ : (0 : ℝ) ≤ (if ng then 1 / 2 ^ 128 else 0) := by split_ifs <;> positivity
  have U1 : T * q ≤ y := by
    have a := mul_le_mul hPz1 hFG2 (by positivity) hz0
    linarith only [V1, a, y3]
  have U2 : y - 19 / 2 * z / 2 ^ 128 ≤ T * q - q := by
    have a : (z - z / 2 ^ 127) * (G - 5 / 2 ^ 128) ≤ P * q / 2 ^ 51 * (F / 2 ^ 128) :=
      mul_le_mul hPz2 hFG1 (by linarith only [hG1]) (by positivity)
    have e : (z - z / 2 ^ 127) * (G - 5 / 2 ^ 128) = z * G - z * (2 * G + 5) / 2 ^ 128 +
        z * 5 / 2 ^ 255 := by ring
    have b : z * (2 * G + 5) ≤ z * (71 / 10) := mul_le_mul_of_nonneg_left (by linarith only [hG2]) hz0
    have c : (0 : ℝ) ≤ z * 5 / 2 ^ 255 := by positivity
    have d : z / 2 ^ 132 ≤ z / 2 ^ 128 / 16 := le_of_eq (by ring)
    have f : q ≤ z / 2 ^ 128 := hqz
    rw [e] at a
    have : z * (2 * G + 5) / 2 ^ 128 ≤ z * (71 / 10) / 2 ^ 128 := div_le_div_of_nonneg_right b (by positivity)
    have g : z * (71 / 10) / 2 ^ 128 = 71 / 10 * (z / 2 ^ 128) := by ring
    have g2 : 19 / 2 * z / 2 ^ 128 = 19 / 2 * (z / 2 ^ 128) := by ring
    rw [g] at this; rw [g2]
    have hz2 : 0 ≤ z / 2 ^ 128 := by positivity
    linarith only [y2, a, this, c, d, f, V2, hz2]
  have hzy : z ≤ 20 / 18 * y := by
    have : z * (19 / 20) ≤ z * G := mul_le_mul_of_nonneg_left hG1 hz0
    have d : z / 2 ^ 132 ≤ z / 1000 := div_le_div_of_nonneg_left hz0 (by norm_num) (by norm_num)
    linarith only [this, d, y1]
  -- `T ∈ [2^128, 2^130)`
  have hP1 : 2 ^ 52 * (Real.log 10 * 2 ^ 126 - 1) ≤ P := by
    rw [hPd]; exact mul_le_mul hM52 (by linarith only [n2]) (by nlinarith only [g1]) (by positivity)
  have hP2 : P ≤ 2 ^ 53 * (Real.log 10 * 2 ^ 126) := by
    rw [hPd]; exact mul_le_mul hM53.le n1 (by positivity) (by positivity)
  obtain ⟨hT1, hT2⟩ := asT_range g1 g2 hP1 hP2 hP0 hF0 hFG1 hFG2 hG1 hG2 hδ t1 t2
  have hTn1 : 2 ^ 128 ≤ asT ng w := by
    have h := hT1; rw [hTd] at h; exact_mod_cast h
  have hTn2 : asT ng w < 2 ^ 130 := by
    have h := hT2; rw [hTd] at h; exact_mod_cast h
  refine ⟨hTn1, hTn2, ?_⟩
  -- `N·2^b` within one unit below `T`
  have hNb := asNB_mem hTn2
  rw [← hTd] at hNb
  obtain ⟨k1, k2⟩ := hNb
  constructor
  · have hk := mul_le_mul_of_nonneg_right k1 hq0.le
    have hy0 : (0 : ℝ) ≤ y := abs_nonneg _
    have e : (T - 1) * q = T * q - q := by ring
    rw [e] at hk
    have e2 : y / 2 ^ 124 = y * 16 / 2 ^ 128 := by ring
    have h17 : 19 / 2 * z / 2 ^ 128 ≤ 19 / 2 * (20 / 18 * y) / 2 ^ 128 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hzy (by norm_num)) (by positivity)
    have h18 : 19 / 2 * (20 / 18 * y) / 2 ^ 128 ≤ y * 16 / 2 ^ 128 :=
      div_le_div_of_nonneg_right (by nlinarith only [hy0]) (by positivity)
    linarith only [hk, e2, h17, h18, U2]
  · have := mul_le_mul_of_nonneg_right k2 hq0.le
    linarith only [this, U1]

end Mathri.Exp10m1
