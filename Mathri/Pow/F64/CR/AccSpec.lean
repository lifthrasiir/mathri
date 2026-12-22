/-
The accurate path of the correctly rounded binary64 `pow` (`paAcc`): unless it returns `paUnd`, its
word holds `RN64(x^y)`, for finite `x > 0` and normal `y` with `2^-70 ≤ |y| < 2^64` and
`|y·log2 x| ≤ 1100`.

With `L = log2 x`, `Toff` is within `3` units of `(2048 + y·L)·2^256` (`paToff_err`), so
`x^y = 2^(ie' - 2048)·2^f·2^δ` with `ie' = ⌊Toff/2^256⌋`, `f` the fraction and `|δ| ≤ 3·2^-256`;
`2^256 + R` is within `19` units below `2^256·2^f` (`paExp_spec`), so within `31` of `x^y/c`,
`c = 2^(ie' - 2304)`, and `paOut_spec` applies.
-/
module

public import Mathri.Pow.F64.CR.AccLog
public import Mathri.Pow.F64.CR.AccT
public import Mathri.Pow.F64.CR.AccExp
public import Mathri.Pow.F64.CR.AccOut

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `|2^δ - 1| ≤ 2|δ|` for `|δ| ≤ 1/2`. -/
private theorem two_rpow_sub_one {δ : ℝ} (h : |δ| ≤ 1 / 2) : |(2 : ℝ) ^ δ - 1| ≤ 2 * |δ| := by
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 1 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num); linarith only [this]
  have ha : |δ * Real.log 2| ≤ |δ| := by
    rw [abs_mul, abs_of_pos hl0]; exact mul_le_of_le_one_right (abs_nonneg _) hl1.le
  rw [Mathri.Real.two_rpow_eq]
  have := Real.abs_exp_sub_one_le (x := δ * Real.log 2) (by linarith only [ha, h])
  linarith only [this, ha]

/-- The value of a finite normal `y` from its word, with the sign as `paTNeg` reads it. -/
private theorem val_of_word' {y : Binary64} (hy : Fin64 y) (he : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≠ 0) :
    val y = (if ExecFloat.Binary.toNatBits y / 2 ^ 63 % 2 = 1 then -1 else 1) *
      ((2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 : ℕ) : ℝ) *
      (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by
  rw [val_of_word y hy he]
  have hw : ExecFloat.Binary.toNatBits y < 2 ^ 64 := toNatBits_lt64 y
  have : ExecFloat.Binary.toNatBits y / 2 ^ 63 % 2 = ExecFloat.Binary.toNatBits y / 2 ^ 63 := by omega
  rw [this]

/-- **The accurate path's sum** on any exponent `t`: from `Toff` within `3` units of
`(2048 + t)·2^256`, `2^t` within `64·c` of `(2^256 + R)·c`, `R = paExp D Toff < 2^256`,
`c = 2^(ie' - 2304)`, `ie' = ⌊Toff/2^256⌋`. -/
theorem paAcc_near_t {D : PAccData} (hD : PAccOK D) {t : ℝ} {Toff : ℕ}
    (hT : |(Toff : ℝ) - (2048 + t) * 2 ^ 256| ≤ 3) :
    paExp D Toff < 2 ^ 256 ∧
      |(2 : ℝ) ^ t -
          (2 ^ 256 + paExp D Toff : ℕ) * (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304)| <
      64 * (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304) := by
  set ie' := Toff / 2 ^ 256
  set F := Toff % 2 ^ 256 with hFd
  have hTd : (Toff : ℝ) = ie' * 2 ^ 256 + F := by exact_mod_cast (Nat.div_add_mod' Toff (2 ^ 256)).symm
  have hS : (0 : ℝ) < 2 ^ 256 := by positivity
  set δ : ℝ := t - ((ie' : ℝ) - 2048) - F / 2 ^ 256 with hδd
  have hδ : |δ| ≤ 3 / 2 ^ 256 := by
    have e : δ = -(((Toff : ℝ) - (2048 + t) * 2 ^ 256) / 2 ^ 256) := by
      rw [hδd, hTd]; field_simp; ring
    rw [e, abs_neg, abs_div, abs_of_pos hS]
    exact div_le_div_of_nonneg_right hT hS.le
  -- `x^y = 2^256·c·P·Qd`
  set c : ℝ := (2 : ℝ) ^ ((ie' : ℤ) - 2304) with hc
  have hc0 : 0 < c := by positivity
  set P := (2 : ℝ) ^ ((F : ℝ) / 2 ^ 256) with hP
  set Qd := (2 : ℝ) ^ δ with hQd
  have hpow : (2 : ℝ) ^ t = 2 ^ 256 * c * P * Qd := by
    have h2 : t = (((ie' : ℤ) - 2304 : ℤ) : ℝ) + 256 + F / 2 ^ 256 + δ := by
      rw [hδd]; push_cast; ring
    rw [h2, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add,
      Mathri.Real.two_rpow_int, ← hc, ← hP, ← hQd,
      show (2 : ℝ) ^ (256 : ℝ) = 2 ^ 256 by norm_num]
    ring
  obtain ⟨hE1, hE2⟩ := paExp_spec hD Toff
  rw [← hFd, ← hP] at hE1 hE2
  have hP1 : 1 ≤ P := by
    have := Mathri.Real.two_rpow_le (show (0 : ℝ) ≤ F / 2 ^ 256 by positivity); rwa [Real.rpow_zero] at this
  have hP2 : P < 2 := by
    have := Mathri.Real.two_rpow_lt (show (F : ℝ) / 2 ^ 256 < 1 by
      rw [div_lt_one hS]; exact_mod_cast Nat.mod_lt Toff (by positivity))
    rwa [Real.rpow_one] at this
  set R := paExp D Toff
  have hR : R < 2 ^ 256 := by
    have : (R : ℝ) < 2 ^ 256 := by nlinarith only [hE2, hP2]
    exact_mod_cast this
  have hQ := two_rpow_sub_one (δ := δ) (by
    have : (3 : ℝ) / 2 ^ 256 ≤ 1 / 2 := by norm_num
    linarith only [hδ, this])
  rw [← hQd] at hQ
  refine ⟨hR, ?_⟩
  rw [hpow]
  -- `|2^256·P·Qd - (2^256 + R)| ≤ 2^257·6/2^256 + 19 < 64`
  have hNr : ((2 ^ 256 + R : ℕ) : ℝ) = 2 ^ 256 + R := by push_cast; ring
  rw [hNr]
  have hk : |2 ^ 256 * P * Qd - (2 ^ 256 + R)| < 64 := by
    have h1 : |2 ^ 256 * P * (Qd - 1)| ≤ 12 := by
      rw [abs_mul, abs_of_pos (by positivity)]
      have h3 : 2 * |δ| ≤ 6 / 2 ^ 256 := by linarith only [hδ]
      have h4 : 2 ^ 256 * P ≤ 2 ^ 257 := by linarith only [hP2]
      calc 2 ^ 256 * P * |Qd - 1| ≤ 2 ^ 257 * (6 / 2 ^ 256) :=
            mul_le_mul h4 (hQ.trans h3) (abs_nonneg _) (by norm_num)
        _ = 12 := by norm_num
    have e : 2 ^ 256 * P * Qd - (2 ^ 256 + R) = 2 ^ 256 * P * (Qd - 1) + (2 ^ 256 * P - (2 ^ 256 + R)) := by ring
    rw [e]
    have h2 := abs_add_le (2 ^ 256 * P * (Qd - 1)) (2 ^ 256 * P - (2 ^ 256 + R))
    have h5 : |2 ^ 256 * P - (2 ^ 256 + (R : ℝ))| ≤ 19 := by
      rw [abs_le]; constructor <;> linarith only [hE1, hE2]
    linarith only [h1, h2, h5]
  have e : 2 ^ 256 * c * P * Qd - (2 ^ 256 + R) * c = c * (2 ^ 256 * P * Qd - (2 ^ 256 + R)) := by ring
  rw [e, abs_mul, abs_of_pos hc0, mul_comm 64 c]
  exact mul_lt_mul_of_pos_left hk hc0

/-- **The accurate path's sum**: from `Toff` within `3` units of `(2048 + y·L)·2^256`, `x^y` within
`64·c` of `(2^256 + R)·c` (`paAcc_near_t` at `t = y·L`). -/
private theorem paAcc_near {D : PAccData} (hD : PAccOK D) {x : Binary64} (hpos : 0 < val x) {yv : ℝ}
    {Toff : ℕ} (hT : |(Toff : ℝ) - (2048 + yv * Real.logb 2 (val x)) * 2 ^ 256| ≤ 3) :
    paExp D Toff < 2 ^ 256 ∧
      |val x ^ yv - (2 ^ 256 + paExp D Toff : ℕ) * (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304)| <
      64 * (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304) := by
  have h1 : val x ^ yv = (2 : ℝ) ^ (yv * Real.logb 2 (val x)) := by
    rw [Real.rpow_def_of_pos hpos, Mathri.Real.two_rpow_eq, Real.logb, mul_assoc,
      div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne', mul_comm]
  rw [h1]
  exact paAcc_near_t hD hT

/-- **The accurate path** on `Y`, `E`: unless `paAccYE` returns `paUnd`, its word holds `RN64(x^y)`,
for `y = ±Y·2^(E mod 2048 - 1075)`, `|y| < 2^64`. -/
theorem paAccYE_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {Y E : ℕ} {yv : ℝ} (hbe2 : E % 2048 ≤ 1086)
    (hyv : yv = (if E / 2048 % 2 = 1 then -1 else 1) * (Y : ℝ) *
      (2 : ℝ) ^ (((E % 2048 : ℕ) : ℤ) - 1075))
    (hy64 : |yv| < 2 ^ 64) (hyL : |yv * Real.logb 2 (val x)| ≤ 1100)
    (hne : paAccYE D (l64AccW x) Y E ≠ paUnd) :
    paAccYE D (l64AccW x) Y E < 2 ^ 64 ∧
      RN64 (ExecFloat.Binary.ofNatBits (paAccYE D (l64AccW x) Y E)) (val x ^ yv) :=
  have hT := (paToff_err hbe2 hyv hy64 hyL (paLog_err hI hDL hD hRn hx hpos)).1
  have h := paAcc_near hD hpos (Toff := paT D (l64AccW x) Y E) hT
  paOut_spec h.1 h.2 hne

/-- **The accurate path's sum** on `Y`, `E`: within `64·2^(ie' - 2304)` of `x^y`, for
`y = ±Y·2^(E mod 2048 - 1075)`, `|y| < 2^64`. -/
theorem paAccYE_near {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) {Y E : ℕ} {yv : ℝ} (hbe2 : E % 2048 ≤ 1086)
    (hyv : yv = (if E / 2048 % 2 = 1 then -1 else 1) * (Y : ℝ) *
      (2 : ℝ) ^ (((E % 2048 : ℕ) : ℤ) - 1075))
    (hy64 : |yv| < 2 ^ 64) (hyL : |yv * Real.logb 2 (val x)| ≤ 1100) :
    let Toff := paT D (l64AccW x) Y E
    paExp D Toff < 2 ^ 256 ∧
      |val x ^ yv - (2 ^ 256 + paExp D Toff : ℕ) * (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304)| <
      64 * (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304) :=
  paAcc_near hD hpos (paToff_err hbe2 hyv hy64 hyL (paLog_err hI hDL hD hRn hx hpos)).1

/-- A normal `y` below `2^64` as `paAccYE` reads its word. -/
theorem paYE_of_word {y : Binary64} (hy : Fin64 y)
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086) :
    paEw (ExecFloat.Binary.toNatBits y) % 2048 ≤ 1086 ∧
      val y = (if paEw (ExecFloat.Binary.toNatBits y) / 2048 % 2 = 1 then -1 else 1) *
        (paYw (ExecFloat.Binary.toNatBits y) : ℝ) *
        (2 : ℝ) ^ (((paEw (ExecFloat.Binary.toNatBits y) % 2048 : ℕ) : ℤ) - 1075) ∧
      |val y| < 2 ^ 64 := by
  have hv := val_of_word' hy (by omega)
  have e1 : paEw (ExecFloat.Binary.toNatBits y) / 2048 % 2 = ExecFloat.Binary.toNatBits y / 2 ^ 63 % 2 := by
    unfold paEw; rw [Nat.div_div_eq_div_mul]; norm_num
  have e2 : paEw (ExecFloat.Binary.toNatBits y) % 2048 = ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 := rfl
  rw [e1, e2]
  refine ⟨hbe2, hv, ?_⟩
  rw [hv]
  have hY : ((2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 : ℕ) : ℝ) < 2 ^ 53 := by
    have : 2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 < 2 ^ 53 := by omega
    exact_mod_cast this
  have hP : (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) ≤ 2 ^ 11 := by
    rw [show (2 : ℝ) ^ 11 = 2 ^ (11 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  have hP0 : (0 : ℝ) < (2 : ℝ) ^ (((ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 : ℕ) : ℤ) - 1075) := by
    positivity
  rw [abs_mul, abs_mul, abs_of_pos hP0, Nat.abs_cast]
  have hs : |(if ExecFloat.Binary.toNatBits y / 2 ^ 63 % 2 = 1 then (-1 : ℝ) else 1)| = 1 := by
    split_ifs <;> norm_num
  rw [hs, one_mul]
  calc _ ≤ ((2 ^ 52 + ExecFloat.Binary.toNatBits y % 2 ^ 52 : ℕ) : ℝ) * 2 ^ 11 :=
        mul_le_mul_of_nonneg_left hP (Nat.cast_nonneg _)
    _ < 2 ^ 53 * 2 ^ 11 := mul_lt_mul_of_pos_right hY (by norm_num)
    _ = 2 ^ 64 := by norm_num

/-- **The accurate path's sum** on the word of `y`. -/
theorem paAcc_nearW {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x y : Binary64} (hx : Fin64 x) (hpos : 0 < val x) (hy : Fin64 y)
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val x)| ≤ 1100) :
    let Toff := paT D (l64AccW x) (paYw (ExecFloat.Binary.toNatBits y)) (paEw (ExecFloat.Binary.toNatBits y))
    paExp D Toff < 2 ^ 256 ∧
      |val x ^ val y - (2 ^ 256 + paExp D Toff : ℕ) * (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304)| <
      64 * (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304) :=
  have h := paYE_of_word hy hbe1 hbe2
  paAcc_near hD hpos (paToff_err h.1 h.2.1 h.2.2 hyL (paLog_err hI hDL hD hRn hx hpos)).1

/-- **The accurate path**: unless `paAcc` returns `paUnd`, its word holds `RN64(x^y)`. -/
theorem paAcc_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x y : Binary64} (hx : Fin64 x) (hpos : 0 < val x) (hy : Fin64 y)
    (hbe1 : 953 ≤ ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048)
    (hbe2 : ExecFloat.Binary.toNatBits y / 2 ^ 52 % 2048 ≤ 1086)
    (hyL : |val y * Real.logb 2 (val x)| ≤ 1100)
    (hne : paAcc D (l64AccW x) (ExecFloat.Binary.toNatBits y) ≠ paUnd) :
    paAcc D (l64AccW x) (ExecFloat.Binary.toNatBits y) < 2 ^ 64 ∧
      RN64 (ExecFloat.Binary.ofNatBits (paAcc D (l64AccW x) (ExecFloat.Binary.toNatBits y)))
        (val x ^ val y) :=
  have h := paYE_of_word hy hbe1 hbe2
  paAccYE_spec hI hDL hD hRn hx hpos h.1 h.2.1 h.2.2 hyL hne

end Mathri.Pow
