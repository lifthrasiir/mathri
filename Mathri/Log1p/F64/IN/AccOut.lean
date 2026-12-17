/-
The accurate paths of the binary64 `log1p_in`, as models on natural numbers: those of `log1p_cr`
(`Mathri.Log1p.F64.CR.Acc`, `Mathri.Log1p.F64.CR.Small`) with truncating outputs in place of the
rounding ones, `log2_in`'s `Mathri.Log2.l64OutTZ` on `T'` and `Mathri.Log2.c64BitsZ` on the series'
`N`. Each word is a strict truncation of `log(1 + x)` (`Mathri.F64.TruncOK`):

* `|x| ≥ 2^-26` (`lpAccIn_spec`, `lpNAccIn_spec`): `±T'/2^256` is within `(2^-120 + 2^-180)·|Y|` of
  `Y = log(1 + x)` (`lpTo_core`, `lpNTo_core`) and no binary64 within `2^-119·|Y|` of `Y` (axiom
  `Mathri.TMD.log1p_in_tmd`);
* `2^-54 ≤ |x| < 2^-26` (`lpSmallIn_spec`): `±N/2^224` is within `2^-161·|Y|` of `Y` and no
  binary64 within `2^-155·|Y|` (axiom `Mathri.TMD.log1p_in_tmd_small`).

The truncation itself is `sin_in`'s (`Mathri.Sin.c64z_truncOKSh`), as in `asinh_in`'s output
(`Mathri.Asinh.F64.IN.AccOut`), here with the margin `2^-119`.
-/
module

public import Mathri.Log1p.F64.CR.AccSpec
public import Mathri.Log1p.F64.CR.SmallSpec
public import Mathri.Log1p.F64.IN.TMD
public import Mathri.Log2.F64.IN.AccOut
public import Mathri.Sin.F64.IN.AccOut
import Mathri.Log1p.Real

@[expose] public section

namespace Mathri.Log1p

open Mathri.F64 Mathri.Atan Mathri.Log2 Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of the accurate path for `x ≥ 2^-26`: `RZ(log1p x)`. -/
def lpAccIn (D : L64AccData) (w : ℕ) : ℕ := l64OutTZ (lpTo D w) (arcS w)

/-- The word of the accurate path for `-1 < x ≤ -2^-26`: `RZ(log1p x)`. -/
def lpNAccIn (DA : ArcAccData) (D : L64AccData) (w : ℕ) : ℕ := l64OutTZ (lpNTo DA D w) (arcS w)

/-- The word of the accurate path for `2^-54 ≤ |x| < 2^-26`: `RZ(log1p x)`. -/
def lpSmallIn (w : ℕ) : ℕ := c64BitsZ (lpSN w) (arcS w)

/-! ## The truncation -/

/-- A margin around `Y` as the strict axioms state it, around `|Y|`. -/
theorem far_abs {Y B : ℝ} (h : ∀ y : Binary64, Fin64 y → B < |val y - Y|) :
    ∀ w : Binary64, Fin64 w → B < abs (val w - |Y|) := by
  intro w hw
  rcases le_or_gt 0 Y with h0 | h0
  · rw [abs_of_nonneg h0]; exact h w hw
  · have := h (-w) (neg_fin hw)
    rw [val_neg hw, show -val w - Y = -(val w - -Y) by ring, abs_neg] at this
    rw [abs_of_neg h0]; exact this

set_option maxRecDepth 10000 in
/-- **The word `±RZ(N·2^k/2^224)` is a strict truncation of `Y`**, from `±N·2^k/2^224` within `B`
of `Y`, `B < |Y|`, and no binary64 within `B` of `|Y|`. -/
theorem lpZ_truncOK {N k : ℕ} {s : Bool} {Y B : ℝ} (hk : k ≤ 32) (hlo : 2 ^ 162 ≤ N)
    (hhi : N < 2 ^ 225)
    (hs : |(if s then -1 else 1) * ((N : ℝ) / 2 ^ 224 * 2 ^ k) - Y| ≤ B) (hB : B < |Y|)
    (hfar : ∀ w : Binary64, Fin64 w → B < abs (val w - |Y|)) :
    c64BitsZ N s + k * 2 ^ 52 < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (c64BitsZ N s + k * 2 ^ 52) : Binary64) Y := by
  obtain ⟨hw, hf, hv, -⟩ := c64BitsZ_spec hlo hhi s hk
  refine ⟨hw, ?_⟩
  have hpk : (2 : ℝ) ^ ((k : ℤ) - ((0 : ℕ) : ℤ)) = 2 ^ k := by
    rw [Nat.cast_zero, sub_zero, zpow_natCast]
  have hz := Mathri.Sin.c64z_truncOKSh hlo hhi (p := k) (q := 0) (by omega) (by norm_num) (σ := s)
    (s := Y) (by rw [hpk]; exact hs) hB hfar
  obtain ⟨-, -, vz⟩ := Mathri.Sin.c64BitsZSh_spec hlo hhi s (p := k) (q := 0) (by omega) (by norm_num)
  refine truncOK_congr hz hf ?_
  rw [hv, vz, Nat.cast_zero, sub_zero]

set_option maxRecDepth 10000 in
/-- One case of `l64OutTZ`: `N = ⌊T/2^(k+32)⌋`. -/
private theorem outZ119 {T N k : ℕ} {s : Bool} {Y : ℝ} (hk : k ≤ 32) (hN : N = T / 2 ^ (k + 32))
    (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (hYl : 1 / 2 ^ 55 ≤ |Y|)
    (hzY : |(if s then -1 else 1) * ((T : ℝ) / 2 ^ 256) - Y| ≤ |Y| / 2 ^ 120 + |Y| / 2 ^ 180)
    (hfar : ∀ w : Binary64, Fin64 w → |Y| / 2 ^ 119 < abs (val w - |Y|)) :
    c64BitsZ N s + k * 2 ^ 52 < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (c64BitsZ N s + k * 2 ^ 52) : Binary64) Y := by
  set σ : ℝ := if s then -1 else 1 with hσd
  have hσ : |σ| = 1 := by rw [hσd]; split_ifs <;> simp
  have hY0 : 0 < |Y| := lt_of_lt_of_le (by positivity) hYl
  have hT1 : N * 2 ^ (k + 32) ≤ T := by rw [hN]; exact Nat.div_mul_le_self _ _
  have hT2 : T < (N + 1) * 2 ^ (k + 32) := by
    rw [hN, add_mul, one_mul]; exact Nat.lt_div_mul_add (by positivity)
  have hT1r : (N : ℝ) * 2 ^ (k + 32) ≤ T := by exact_mod_cast hT1
  have hT2r : (T : ℝ) < (N + 1) * 2 ^ (k + 32) := by exact_mod_cast hT2
  have e1 : (N : ℝ) / 2 ^ 224 * 2 ^ k = N * 2 ^ (k + 32) / 2 ^ 256 := by
    rw [pow_add]; field_simp
  have hk2 : (2 : ℝ) ^ (k + 32) ≤ 2 ^ 64 := pow_le_pow_right₀ (by norm_num) (by omega)
  have d1 : |(N : ℝ) / 2 ^ 224 * 2 ^ k - T / 2 ^ 256| ≤ 1 / 2 ^ 192 := by
    rw [e1, show (N : ℝ) * 2 ^ (k + 32) / 2 ^ 256 - T / 2 ^ 256 = (N * 2 ^ (k + 32) - T) / 2 ^ 256
      by ring, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256), div_le_iff₀ (by positivity)]
    rw [abs_le]; constructor <;> nlinarith only [hT1r, hT2r, hk2]
  refine lpZ_truncOK hk hlo hhi ?_ (by linarith only [hY0]) hfar
  have e : σ * ((N : ℝ) / 2 ^ 224 * 2 ^ k) - Y =
      σ * ((N : ℝ) / 2 ^ 224 * 2 ^ k - T / 2 ^ 256) + (σ * ((T : ℝ) / 2 ^ 256) - Y) := by ring
  rw [e]
  have k1 := abs_add_le (σ * ((N : ℝ) / 2 ^ 224 * 2 ^ k - T / 2 ^ 256)) (σ * ((T : ℝ) / 2 ^ 256) - Y)
  rw [abs_mul, hσ, one_mul] at k1
  have : (1 : ℝ) / 2 ^ 192 ≤ |Y| / 2 ^ 137 := by
    have := div_le_div_of_nonneg_right hYl (by positivity : (0 : ℝ) ≤ 2 ^ 137)
    refine le_trans (le_of_eq (by norm_num)) this
  linarith only [k1, d1, hzY, this, hY0]

set_option maxRecDepth 10000 in
/-- **The truncating output is a strict truncation of `Y`**: from `±T` within
`(2^-120 + 2^-180)·|Y|·2^256` of `Y·2^256` (`2^-55 ≤ |Y| ≤ 1100`), and no binary64 within
`2^-119·|Y|` of `|Y|`. -/
theorem outTZ_truncOK119 {T : ℕ} {s : Bool} {Y : ℝ} (hY : |Y| ≤ 1100) (hYl : 1 / 2 ^ 55 ≤ |Y|)
    (hD : |(if s then -1 else 1) * (T : ℝ) - Y * 2 ^ 256| ≤
      |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180)
    (hfar : ∀ w : Binary64, Fin64 w → |Y| / 2 ^ 119 < abs (val w - |Y|)) :
    l64OutTZ T s < 2 ^ 64 ∧ TruncOK (ExecFloat.Binary.ofNatBits (l64OutTZ T s) : Binary64) Y := by
  set σ : ℝ := if s then -1 else 1 with hσd
  have hσ1 : |σ| = 1 := by rw [hσd]; split_ifs <;> simp
  have hY0' := abs_nonneg Y
  have hTY : |(T : ℝ) - |Y| * 2 ^ 256| ≤ |Y| * 2 ^ 137 := by
    have h1 := abs_abs_sub_abs_le_abs_sub (σ * (T : ℝ)) (Y * 2 ^ 256)
    rw [abs_mul σ, hσ1, one_mul, Nat.abs_cast, abs_mul Y,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)] at h1
    have h3 : |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 ≤ |Y| * 2 ^ 137 := by
      rw [show |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 = |Y| * (2 ^ 136 + 2 ^ 76) by ring]
      exact mul_le_mul_of_nonneg_left (by norm_num) hY0'
    exact (h1.trans hD).trans h3
  obtain ⟨t1, t2⟩ := abs_le.1 hTY
  have hYlo : (1 / 2 ^ 55 : ℝ) * (2 ^ 256 - 2 ^ 137) ≤ |Y| * (2 ^ 256 - 2 ^ 137) :=
    mul_le_mul_of_nonneg_right hYl (by norm_num)
  have hTl : 2 ^ 200 ≤ T := by
    have h6 : (2 : ℝ) ^ 200 ≤ 1 / 2 ^ 55 * (2 ^ 256 - 2 ^ 137) := by norm_num
    have : (2 : ℝ) ^ 200 ≤ T := by linarith only [h6, hYlo, t1]
    exact_mod_cast this
  have hTh : T < 2 ^ 267 := by
    have h2 : |Y| * 2 ^ 256 + |Y| * 2 ^ 137 ≤ 1100 * 2 ^ 256 + 1100 * 2 ^ 137 := by
      have := mul_le_mul_of_nonneg_right hY (show (0 : ℝ) ≤ 2 ^ 256 + 2 ^ 137 by positivity)
      linarith only [this]
    have : (T : ℝ) < 2 ^ 267 := by
      have h7 : (1100 : ℝ) * 2 ^ 256 + 1100 * 2 ^ 137 < 2 ^ 267 := by norm_num
      linarith only [t2, h2, h7]
    exact_mod_cast this
  have hzY : |σ * ((T : ℝ) / 2 ^ 256) - Y| ≤ |Y| / 2 ^ 120 + |Y| / 2 ^ 180 := by
    rw [show σ * ((T : ℝ) / 2 ^ 256) - Y = (σ * T - Y * 2 ^ 256) / 2 ^ 256 by ring, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256), div_le_iff₀ (by positivity)]
    refine hD.trans (le_of_eq ?_)
    ring
  have hTn : T ≠ 0 := by omega
  unfold l64OutTZ
  simp only [hTn, ↓reduceIte]
  split_ifs with hbig
  · exact outZ119 (k := 32) le_rfl rfl
      (by rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hbig)
      (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le hTh (by norm_num))
      hYl hzY hfar
  · have := outZ119 (T := T) (k := 0) (s := s) (by norm_num) rfl
      (by rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hTl)
      (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le (not_le.1 hbig) (by norm_num))
      hYl hzY hfar
    simpa only [zero_mul, add_zero] using this

/-! ## `|x| ≥ 2^-26` -/

/-- **The accurate path for `x ≥ 2^-26` is a strict truncation of `log1p x`** (axiom
`Mathri.TMD.log1p_in_tmd`). -/
theorem lpAccIn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|)
    (hpos : 0 < val x) :
    lpAccIn D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (lpAccIn D (ExecFloat.Binary.toNatBits x)) : Binary64)
        (Real.log (1 + val x)) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨-, hT, hY27, hY1⟩ := lpTo_core hI hD hx hlo hpos
  rw [← hw] at hT
  obtain ⟨-, -, -, hsgn⟩ := lp_word hx hlo
  rw [← hw] at hsgn
  have hs : arcS w = false := by
    by_contra h
    rw [Bool.not_eq_false] at h
    rw [h, ite_eq_left_of_eq_true _ _ (eq_true rfl)] at hsgn
    have := abs_nonneg (val x)
    linarith only [hsgn, hpos, this]
  set Y := Real.log (1 + val x) with hYd
  have hY0 : 0 ≤ Y := le_trans (by positivity) hY27
  have hDo : |(if arcS w then -1 else 1) * (lpTo D w : ℝ) - Y * 2 ^ 256| ≤
      |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 := by
    rw [hs, abs_of_nonneg hY0]; simp only [Bool.false_eq_true, ↓reduceIte, one_mul]; exact hT
  exact outTZ_truncOK119 (by rw [abs_of_nonneg hY0]; linarith only [hY1])
    (by rw [abs_of_nonneg hY0]; exact le_trans (by norm_num) hY27) hDo
    (far_abs (Mathri.TMD.log1p_in_tmd x hx hlo (by linarith only [hpos])))

/-- **The accurate path for `-1 < x ≤ -2^-26` is a strict truncation of `log1p x`** (axiom
`Mathri.TMD.log1p_in_tmd`). -/
theorem lpNAccIn_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) (hneg : val x < 0) (h1 : -1 < val x) :
    lpNAccIn DA D (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (lpNAccIn DA D (ExecFloat.Binary.toNatBits x)) : Binary64)
        (Real.log (1 + val x)) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  obtain ⟨-, -, -, hT, hY27, hY1⟩ := lpNTo_core hI hD hDA hx hlo hneg h1
  rw [← hw] at hT
  obtain ⟨-, -, -, hsgn⟩ := lp_word hx hlo
  rw [← hw] at hsgn
  have hs : arcS w = true := by
    by_contra h
    rw [Bool.not_eq_true] at h
    rw [h] at hsgn
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hsgn
    have := abs_nonneg (val x)
    linarith only [hsgn, hneg, this]
  set Y := Real.log (1 + val x) with hYd
  have hY0 : Y < 0 := by linarith only [hY27]
  have hDo : |(if arcS w then -1 else 1) * (lpNTo DA D w : ℝ) - Y * 2 ^ 256| ≤
      |Y| * 2 ^ 256 / 2 ^ 120 + |Y| * 2 ^ 256 / 2 ^ 180 := by
    rw [hs, abs_of_neg hY0, ite_eq_left_of_eq_true _ _ (eq_true rfl),
      show -1 * (lpNTo DA D w : ℝ) - Y * 2 ^ 256 = -((lpNTo DA D w : ℝ) - -Y * 2 ^ 256) by ring,
      abs_neg]
    exact hT
  exact outTZ_truncOK119 (by rw [abs_of_neg hY0]; linarith only [hY1])
    (by rw [abs_of_neg hY0]; exact le_trans (by norm_num) hY27) hDo
    (far_abs (Mathri.TMD.log1p_in_tmd x hx hlo h1))

/-! ## `2^-54 ≤ |x| < 2^-26` -/

/-- `N` against `|log1p x|·2^224`, signed (`Mathri.Log1p.F64.CR.SmallSpec`). -/
private theorem lpSN_err' {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 54 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 26) :
    |(if arcS (ExecFloat.Binary.toNatBits x) then -1 else 1) * (lpSN (ExecFloat.Binary.toNatBits x) : ℝ) -
        Real.log (1 + val x) * 2 ^ 224| ≤ |Real.log (1 + val x)| * 2 ^ 224 / 2 ^ 161 := by
  obtain ⟨-, -, hu, hsg⟩ := lpS_word hx hlo hhi
  set w := ExecFloat.Binary.toNatBits x with hw
  set a := |val x| with had
  have ha : 0 ≤ a := abs_nonneg _
  set u := lpSu w with hud
  have h3 := lpSA_bd (k := 3) (by norm_num) hu ha
  have h4 := lpSA_bd (k := 4) (by norm_num) hu ha
  have h5 := lpSA_bd (k := 5) (by norm_num) hu ha
  have h6 := lpSA_bd (k := 6) (by norm_num) hu ha
  have h7 := lpSA_bd (k := 7) (by norm_num) hu ha
  simp only [Nat.cast_ofNat] at h3 h4 h5 h6 h7
  obtain ⟨sp, sn⟩ := lpS_series hlo hhi h3 h4 h5 h6 h7
  have hP : (lpSP u : ℝ) = a * 2 ^ 224 + lpSA u 3 + lpSA u 5 + lpSA u 7 := by
    unfold lpSP; push_cast; rw [hu]; ring
  have hQ : (lpSQ u : ℝ) = a ^ 2 * 2 ^ 223 + lpSA u 4 + lpSA u 6 := by
    unfold lpSQ; push_cast; rw [hu]; ring
  by_cases hs : arcS w
  · have hN : lpSN w = lpSP u + lpSQ u := by unfold lpSN; rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
    have hx' : val x = -a := by rw [hsg, hs]; simp
    rw [hs, ite_eq_left_of_eq_true _ _ (eq_true rfl), hN, hx']
    push_cast
    rw [hP, hQ, show -1 * (a * 2 ^ 224 + (lpSA u 3 : ℝ) + lpSA u 5 + lpSA u 7 +
        (a ^ 2 * 2 ^ 223 + lpSA u 4 + lpSA u 6)) - Real.log (1 + -a) * 2 ^ 224 =
        -(((a * 2 ^ 224 + (lpSA u 3 : ℝ) + lpSA u 5 + lpSA u 7) +
        (a ^ 2 * 2 ^ 223 + lpSA u 4 + lpSA u 6)) - -Real.log (1 + -a) * 2 ^ 224) by ring, abs_neg]
    exact sn
  · have hs' : arcS w = false := by simpa using hs
    have hx' : val x = a := by rw [hsg, hs']; simp
    obtain ⟨-, -, -, -, -, -, p2⟩ := lpS_pows ha hhi
    obtain ⟨p3, p4, p5, p6, -, -, -⟩ := lpS_pows ha hhi
    have hQP : (lpSQ u : ℝ) ≤ lpSP u := by
      rw [hP, hQ]
      have z3 : (0 : ℝ) ≤ lpSA u 3 := Nat.cast_nonneg _
      have z5 : (0 : ℝ) ≤ lpSA u 5 := Nat.cast_nonneg _
      have z7 : (0 : ℝ) ≤ lpSA u 7 := Nat.cast_nonneg _
      have q2 := mul_le_mul_of_nonneg_right p2 (by norm_num : (0 : ℝ) ≤ 2 ^ 223)
      have q4 := mul_le_mul_of_nonneg_right p4 (by norm_num : (0 : ℝ) ≤ 2 ^ 224 / 4)
      have q6 := mul_le_mul_of_nonneg_right p6 (by norm_num : (0 : ℝ) ≤ 2 ^ 224 / 6)
      have e4 : a ^ 4 * 2 ^ 224 / 4 = a ^ 4 * (2 ^ 224 / 4) := by ring
      have e6 : a ^ 6 * 2 ^ 224 / 6 = a ^ 6 * (2 ^ 224 / 6) := by ring
      have hs : a / 2 ^ 26 * 2 ^ 223 + a / 2 ^ 52 * (2 ^ 224 / 4) + a / 2 ^ 52 * (2 ^ 224 / 6) ≤
          a * 2 ^ 224 := by nlinarith only [ha]
      linarith only [z3, z5, z7, q2, q4, q6, h4.2, h6.2, e4, e6, hs]
    have hQP' : lpSQ u ≤ lpSP u := by exact_mod_cast hQP
    have hN : lpSN w = lpSP u - lpSQ u := by unfold lpSN; rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
    rw [hs', hN, hx', Nat.cast_sub hQP', hP, hQ]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul]
    exact sp

set_option maxRecDepth 10000 in
/-- **The accurate path for `2^-54 ≤ |x| < 2^-26` is a strict truncation of `log1p x`** (axiom
`Mathri.TMD.log1p_in_tmd_small`). -/
theorem lpSmallIn_spec {x : Binary64} (hx : Fin64 x) (hlo : 1 / 2 ^ 54 ≤ |val x|)
    (hhi : |val x| < 1 / 2 ^ 26) :
    lpSmallIn (ExecFloat.Binary.toNatBits x) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (lpSmallIn (ExecFloat.Binary.toNatBits x)) : Binary64)
        (Real.log (1 + val x)) := by
  have hE := lpSN_err' hx hlo hhi
  obtain ⟨hNlo, hNhi⟩ := lpSN_range hx hlo hhi
  set w := ExecFloat.Binary.toNatBits x with hw
  set L := Real.log (1 + val x) with hLd
  set σ : ℝ := if arcS w then -1 else 1 with hσ
  have hL1 : |val x| / 2 ≤ |L| :=
    log1p_abs_ge (by have := neg_abs_le (val x); linarith only [this, hhi]) (abs_nonneg _) le_rfl
      (by linarith only [hhi])
  have hL0 : 0 < |L| := by linarith only [hL1, hlo]
  have hs : |σ * ((lpSN w : ℝ) / 2 ^ 224 * 2 ^ 0) - L| ≤ |L| / 2 ^ 155 := by
    rw [pow_zero, mul_one, show σ * ((lpSN w : ℝ) / 2 ^ 224) - L = (σ * (lpSN w : ℝ) - L * 2 ^ 224) /
      2 ^ 224 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 224), div_le_iff₀ (by norm_num)]
    refine hE.trans ?_
    have e : |L| * 2 ^ 224 / 2 ^ 161 = |L| / 2 ^ 155 * 2 ^ 224 / 2 ^ 6 := by ring
    rw [e]
    have : 0 ≤ |L| / 2 ^ 155 * 2 ^ 224 := by positivity
    linarith only [this]
  have h := lpZ_truncOK (k := 0) (s := arcS w) (by norm_num) hNlo hNhi hs
    (by linarith only [hL0, (by positivity : (0 : ℝ) < |L| / 2 ^ 155),
      (show |L| / 2 ^ 155 * 2 ^ 155 = |L| by field_simp)])
    (far_abs (Mathri.TMD.log1p_in_tmd_small x hx hlo hhi))
  unfold lpSmallIn
  simpa only [zero_mul, add_zero] using h

end Mathri.Log1p
