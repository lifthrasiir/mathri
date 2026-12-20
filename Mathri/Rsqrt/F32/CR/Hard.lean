/-
The cold path of `rsqrtf_cr` decides the side of `1/√x` exactly (`int_rel`): with `b = B·2^e` the
nearest point of the 25-bit grid and `X` the 24-bit significand of `x`, `b²·x = X·B²·2^-K` for some
`K ≥ 64`, and `X·B²` is within `2^30` of `2^K`.
-/
module

public import Mathri.Rsqrt.F32.CR.HardWord
public import Mathri.Cbrt.F32.Word

@[expose] public section

namespace Mathri.Rsqrt.F32

open Mathri.F64 FloatLib.Floats Mathri.Cbrt.F32
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `2^28·ulp(cb·2^28) = 2^(Eb - 1047)`. -/
private theorem v_eq (cb : ℕ) :
    (2 : ℝ) ^ 28 * ulpW (cb * 2 ^ 28) = 2 ^ (((cb / 2 ^ 24 : ℕ) : ℤ) - 1047) := by
  unfold ulpW
  rw [show cb * 2 ^ 28 / 2 ^ 52 = cb / 2 ^ 24 by omega, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 1; push_cast; ring

/-- `q = b²·x` within `2^-45` of `1`, from `T²·x = 1` and `|T - b| ≤ ρ·b`. -/
private theorem q_near {T b x : ℝ} (hT0 : 0 < T) (hb0 : 0 < b) (hx : T ^ 2 * x = 1)
    (hn : |T - b| ≤ 49 / 2 ^ 52 * b) : |b ^ 2 * x - 1| ≤ 1 / 2 ^ 45 := by
  obtain ⟨n1, n2⟩ := abs_le.1 hn
  have hbT : b ≤ 2 * T := by linarith only [n1, hb0]
  have hx0 : 0 < x := by
    by_contra hc
    have : T ^ 2 * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg T) (not_lt.1 hc)
    linarith only [this, hx]
  have e : b ^ 2 * x - 1 = (b - T) * (b + T) * x := by rw [← hx]; ring
  rw [e, abs_mul, abs_mul, abs_of_pos hx0, abs_of_pos (by linarith only [hT0, hb0] : 0 < b + T)]
  have hbT' : b ≤ 1001 / 1000 * T := by linarith only [n1, hbT, hT0]
  have h1 : |b - T| ≤ 49 / 2 ^ 52 * (1001 / 1000 * T) := by
    rw [abs_sub_comm]; linarith only [hn, hbT']
  have h2 : b + T ≤ 2001 / 1000 * T := by linarith only [hbT']
  have h3 : |b - T| * (b + T) ≤ 49 / 2 ^ 52 * (1001 / 1000 * T) * (2001 / 1000 * T) :=
    mul_le_mul h1 h2 (by linarith only [hT0, hb0]) (by positivity)
  have h4 := mul_le_mul_of_nonneg_right h3 hx0.le
  have h5 : 49 / 2 ^ 52 * (1001 / 1000 * T) * (2001 / 1000 * T) * x =
      49 / 2 ^ 52 * (1001 / 1000) * (2001 / 1000) := by
    rw [show 49 / 2 ^ 52 * (1001 / 1000 * T) * (2001 / 1000 * T) * x =
      49 / 2 ^ 52 * (1001 / 1000) * (2001 / 1000) * (T ^ 2 * x) by ring, hx, mul_one]
  rw [h5] at h4
  norm_num at h4 ⊢
  linarith only [h4]

/-- **The integer relation** between `x = T⁻²` and `b²`. -/
theorem int_rel {wdn cb : ℕ} {T : ℝ} (h29 : wdn % 2 ^ 29 = 0)
    (hx : T ^ 2 * wordAbs wdn = 1) (hT0 : 0 < T)
    (hn : |T - wordAbs (cb * 2 ^ 28)| ≤ 49 * ulpW (cb * 2 ^ 28)) :
    ∃ P : ℕ, P % 2 ^ 64 = 0 ∧
      (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 * (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) <
        P + 2 ^ 63 ∧
      P < (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 * (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) +
        2 ^ 63 ∧
      ((2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 * (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) = P ↔
        T = wordAbs (cb * 2 ^ 28)) ∧
      (P < (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29 * (2 ^ 24 + cb % 2 ^ 24) * (2 ^ 24 + cb % 2 ^ 24) ↔
        T < wordAbs (cb * 2 ^ 28)) := by
  set E := wdn / 2 ^ 52
  set X := (2 ^ 52 + wdn % 2 ^ 52) / 2 ^ 29
  set B := 2 ^ 24 + cb % 2 ^ 24 with hBd
  set eb := cb / 2 ^ 24
  set V := ulpW (cb * 2 ^ 28)
  have hV0 : 0 < V := ulpW_pos _
  have hXe : X * 2 ^ 29 = 2 ^ 52 + wdn % 2 ^ 52 := by omega
  have hX1 : 2 ^ 23 ≤ X := by omega
  have hX2 : X < 2 ^ 24 := by omega
  have hB1 : 2 ^ 24 ≤ B := by omega
  have hB2 : B < 2 ^ 25 := by omega
  -- the values
  have hxv : wordAbs wdn = X * (2 ^ 29 * 2 ^ ((E : ℤ) - 1075)) := by
    unfold wordAbs
    rw [show ((2 ^ 52 + wdn % 2 ^ 52 : ℕ) : ℝ) = (X : ℝ) * 2 ^ 29 by rw [← hXe]; push_cast; ring]
    ring
  have hbv : wordAbs (cb * 2 ^ 28) = B * (2 ^ 28 * V) := by
    unfold wordAbs V ulpW
    rw [show cb * 2 ^ 28 % 2 ^ 52 = cb % 2 ^ 24 * 2 ^ 28 by omega,
      show ((2 ^ 52 + cb % 2 ^ 24 * 2 ^ 28 : ℕ) : ℝ) = (B : ℝ) * 2 ^ 28 by rw [hBd]; push_cast; ring]
    ring
  set Z := (2 : ℝ) ^ 28 * V
  have hZ : Z = 2 ^ ((eb : ℤ) - 1047) := v_eq cb
  set k : ℤ := 3140 - E - 2 * eb
  have hsc : Z ^ 2 * (2 ^ 29 * 2 ^ ((E : ℤ) - 1075)) * 2 ^ k = 1 := by
    rw [hZ, ← zpow_natCast (2 ^ ((eb : ℤ) - 1047)), ← zpow_mul, ← zpow_natCast (2 : ℝ) 29,
      ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num), ← zpow_add₀ (by norm_num)]
    rw [show (((eb : ℤ) - 1047) * ((2 : ℕ) : ℤ) + (((29 : ℕ) : ℤ) + ((E : ℤ) - 1075)) + k) = 0 by
      push_cast; ring, zpow_zero]
  set bb := wordAbs (cb * 2 ^ 28)
  set xx := wordAbs wdn
  have hb0 : 0 < bb := wordAbs_pos _
  have hq : (X : ℝ) * B * B = bb ^ 2 * xx * 2 ^ k := by
    rw [hbv, hxv, show ((B : ℝ) * Z) ^ 2 * (X * (2 ^ 29 * 2 ^ ((E : ℤ) - 1075))) * 2 ^ k =
      X * B * B * (Z ^ 2 * (2 ^ 29 * 2 ^ ((E : ℤ) - 1075)) * 2 ^ k) by ring, hsc, mul_one]
  -- `|q - 1| ≤ 2^-45`
  have hVb : 49 * V ≤ 49 / 2 ^ 52 * bb := by
    have := ulp_le_wordAbs (cb * 2 ^ 28); linarith only [this]
  have hqn := q_near hT0 hb0 hx (hn.trans hVb)
  have hxx : 0 < xx := wordAbs_pos _
  have e1 : bb ^ 2 * xx = 1 ↔ T = bb := by
    rw [← hx]
    constructor
    · intro h
      exact ((pow_left_inj₀ hb0.le hT0.le two_ne_zero).1 (mul_right_cancel₀ hxx.ne' h)).symm
    · intro h; rw [h]
  have e2 : 1 < bb ^ 2 * xx ↔ T < bb := by
    rw [← hx, mul_lt_mul_iff_left₀ hxx, pow_lt_pow_iff_left₀ hT0.le hb0.le two_ne_zero]
  generalize bb ^ 2 * xx = q at hq hqn e1 e2
  obtain ⟨q1, q2⟩ := abs_le.1 hqn
  -- `70 ≤ k ≤ 75`
  have hX1' : (2 : ℝ) ^ 23 ≤ X := by exact_mod_cast hX1
  have hX2' : (X : ℝ) < 2 ^ 24 := by exact_mod_cast hX2
  have hB1' : (2 : ℝ) ^ 24 ≤ B := by exact_mod_cast hB1
  have hB2' : (B : ℝ) < 2 ^ 25 := by exact_mod_cast hB2
  have hN1 : (2 : ℝ) ^ 71 ≤ X * B * B := by
    have := mul_le_mul (mul_le_mul hX1' hB1' (by positivity) (by positivity)) hB1' (by positivity)
      (by positivity)
    linarith only [this]
  have hN2 : (X : ℝ) * B * B ≤ 2 ^ 74 := by
    have := mul_le_mul (mul_le_mul hX2'.le hB2'.le (by positivity) (by positivity)) hB2'.le
      (by positivity) (by positivity)
    linarith only [this]
  have hk0 : (0 : ℝ) < 2 ^ k := two_zpow_pos k
  have hk1 : 70 ≤ k := by
    by_contra hc
    have : (2 : ℝ) ^ k ≤ 2 ^ (69 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : q * 2 ^ k ≤ 2 * 2 ^ (69 : ℤ) :=
      mul_le_mul (by linarith only [q2]) this hk0.le (by norm_num)
    norm_num at h2
    linarith only [h2, hq, hN1]
  have hk2 : k ≤ 75 := by
    by_contra hc
    have : (2 : ℝ) ^ (76 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h2 : 1 / 2 * 2 ^ (76 : ℤ) ≤ q * 2 ^ k :=
      mul_le_mul (by linarith only [q1]) this (by positivity) (by linarith only [q1])
    norm_num at h2
    linarith only [h2, hq, hN2]
  -- `P = 2^k`
  refine ⟨2 ^ k.toNat, ?_, ?_⟩
  · rw [show k.toNat = 64 + (k.toNat - 64) by omega, pow_add, Nat.mul_mod_right]
  have hP : ((2 ^ k.toNat : ℕ) : ℝ) = 2 ^ k := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  have hP75 : (2 : ℝ) ^ k ≤ 2 ^ (75 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
  -- `|X·B² - 2^k| ≤ 2^30`
  have hd : |(X : ℝ) * B * B - 2 ^ k| ≤ 2 ^ 30 := by
    rw [hq, show q * 2 ^ k - 2 ^ k = (q - 1) * 2 ^ k by ring, abs_mul, abs_of_pos hk0]
    have := mul_le_mul hqn hP75 hk0.le (by norm_num)
    norm_num at this ⊢
    linarith only [this]
  obtain ⟨d1, d2⟩ := abs_le.1 hd
  have hPr : (2 : ℝ) ^ k.toNat = 2 ^ k := by rw [← zpow_natCast, Int.toNat_of_nonneg (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← Nat.cast_lt (α := ℝ)]; push_cast; rw [hPr]; linarith only [d2]
  · rw [← Nat.cast_lt (α := ℝ)]; push_cast; rw [hPr]; linarith only [d1]
  · rw [← Nat.cast_inj (R := ℝ)]; push_cast; rw [hPr, hq, ← e1]
    constructor
    · intro h; exact mul_right_cancel₀ hk0.ne' (h.trans (one_mul _).symm)
    · intro h; rw [h, one_mul]
  · rw [← Nat.cast_lt (α := ℝ)]; push_cast; rw [hPr, hq, ← e2]
    exact lt_mul_iff_one_lt_left hk0

end Mathri.Rsqrt.F32
