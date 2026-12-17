/-
The main accurate path of the binary64 `log2p1_in` (`|x| ≥ 2^-8`), as a model on naturals: that of
`mathri_log2p1_cr` (`Mathri.Log2p1.lpAccM`, the sums `S1`, `S2` of `log2`'s accurate kernel) with
`log2_in`'s truncating output `Mathri.Log2.l64OutZ` in place of the rounding one. `lpAccMZ_spec`:
the word is a strict truncation of `log2(1 + x)` (axiom `Mathri.TMD.log2p1_in_tmd`), since
`S1 - S2` is within `0.6·2^-119·|y|·2^256` of `y·2^256` (`Mathri.Log2p1.lpAccM_err`). The output
lemmas are `log1p_in`'s (`Mathri.Log1p.outTZ_truncOK119`) with these margins.
-/
module

public import Mathri.Log2p1.F64.CR.AccMain
public import Mathri.Log2p1.F64.IN.TMD
public import Mathri.Log2p1.F64.IN.AccS
public import Mathri.Log2.F64.IN.AccOut
public import Mathri.Sin.F64.IN.AccOut

@[expose] public section

namespace Mathri.Log2p1

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **The main accurate path of `_in`**, `|x| ≥ 2^-8`: the word of `RZ(log2(1 + x))`. -/
def lpAccMZ (D : L64AccData) (wX wT : ℕ) : ℕ :=
  let r := l64AccRed wX
  let S := lpS D r.1 r.2.1 (lpAW D wX wT)
  l64OutZ S.1 S.2

set_option maxRecDepth 10000 in
/-- **The word `±RZ(N·2^k/2^224)` is a strict truncation of `Y`**, from `±N·2^k/2^224` within `B`
of `Y`, `B < |Y|`, and no binary64 within `B` of `|Y|`. -/
theorem lpZ_truncOK' {N k : ℕ} {s : Bool} {Y B : ℝ} (hk : k ≤ 32) (hlo : 2 ^ 162 ≤ N)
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
private theorem outZ118 {T N k : ℕ} {s : Bool} {Y : ℝ} (hk : k ≤ 32) (hN : N = T / 2 ^ (k + 32))
    (hlo : 2 ^ 162 ≤ N) (hhi : N < 2 ^ 225) (hYl : 1 / 2 ^ 55 ≤ |Y|)
    (hzY : |(if s then -1 else 1) * ((T : ℝ) / 2 ^ 256) - Y| ≤ 6 / 10 * (|Y| / 2 ^ 119))
    (hfar : ∀ w : Binary64, Fin64 w → |Y| / 2 ^ 118 < abs (val w - |Y|)) :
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
  refine lpZ_truncOK' hk hlo hhi ?_ (by linarith only [hY0]) hfar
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
`0.6·2^-119·|Y|·2^256` of `Y·2^256` (`2^-55 ≤ |Y| ≤ 1100`), and no binary64 within `2^-118·|Y|`
of `|Y|` (`Mathri.Log1p.outTZ_truncOK119` with `log2p1`'s margins). -/
theorem outTZ_truncOK118 {T : ℕ} {s : Bool} {Y : ℝ} (hY : |Y| ≤ 1100) (hYl : 1 / 2 ^ 55 ≤ |Y|)
    (hD : |(if s then -1 else 1) * (T : ℝ) - Y * 2 ^ 256| ≤ 6 / 10 * (|Y| * 2 ^ 256 / 2 ^ 119))
    (hfar : ∀ w : Binary64, Fin64 w → |Y| / 2 ^ 118 < abs (val w - |Y|)) :
    l64OutTZ T s < 2 ^ 64 ∧ TruncOK (ExecFloat.Binary.ofNatBits (l64OutTZ T s) : Binary64) Y := by
  set σ : ℝ := if s then -1 else 1 with hσd
  have hσ1 : |σ| = 1 := by rw [hσd]; split_ifs <;> simp
  have hY0' := abs_nonneg Y
  have hTY : |(T : ℝ) - |Y| * 2 ^ 256| ≤ |Y| * 2 ^ 137 := by
    have h1 := abs_abs_sub_abs_le_abs_sub (σ * (T : ℝ)) (Y * 2 ^ 256)
    rw [abs_mul σ, hσ1, one_mul, Nat.abs_cast, abs_mul Y,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)] at h1
    have h3 : 6 / 10 * (|Y| * 2 ^ 256 / 2 ^ 119) ≤ |Y| * 2 ^ 137 := by
      rw [show 6 / 10 * (|Y| * 2 ^ 256 / 2 ^ 119) = |Y| * 2 ^ 137 * (6 / 10) by ring]
      linarith only [mul_nonneg hY0' (by norm_num : (0 : ℝ) ≤ 2 ^ 137)]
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
  have hzY : |σ * ((T : ℝ) / 2 ^ 256) - Y| ≤ 6 / 10 * (|Y| / 2 ^ 119) := by
    rw [show σ * ((T : ℝ) / 2 ^ 256) - Y = (σ * T - Y * 2 ^ 256) / 2 ^ 256 by ring, abs_div,
      abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256), div_le_iff₀ (by positivity)]
    refine hD.trans (le_of_eq ?_)
    ring
  have hTn : T ≠ 0 := by omega
  unfold l64OutTZ
  simp only [hTn, ↓reduceIte]
  split_ifs with hbig
  · exact outZ118 (k := 32) le_rfl rfl
      (by rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hbig)
      (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le hTh (by norm_num))
      hYl hzY hfar
  · have := outZ118 (T := T) (k := 0) (s := s) (by norm_num) rfl
      (by rw [Nat.le_div_iff_mul_le (by positivity)]; exact le_trans (by norm_num) hTl)
      (by rw [Nat.div_lt_iff_lt_mul (by positivity)]; exact lt_of_lt_of_le (not_le.1 hbig) (by norm_num))
      hYl hzY hfar
    simpa only [zero_mul, add_zero] using this


private theorem l64Out_exact' (S1 S2 : ℕ) :
    (if decide (S1 < S2) then -1 else 1) * ((if S1 < S2 then S2 - S1 else S1 - S2 : ℕ) : ℝ) =
      (S1 : ℝ) - S2 := by
  by_cases h : S1 < S2
  · simp only [h, decide_true, ite_true]; rw [Nat.cast_sub h.le]; ring
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]; rw [Nat.cast_sub (not_lt.1 h)]; ring

/-- **The main accurate path of `_in` is a strict truncation** of `log2(1 + x)` (axiom
`Mathri.TMD.log2p1_in_tmd`), on its words, for `x` off the `2^n - 1`. -/
theorem lpAccMZ_out {D : L64AccData} {wX wT : ℕ} {x : Binary64} (hx : Fin64 x) (h1 : -1 < val x)
    (hne : ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n - 1) (h : LpMOK D wX wT (log2p1R (val x))) :
    lpAccMZ D wX wT < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (lpAccMZ D wX wT) : Binary64) (log2p1R (val x)) := by
  obtain ⟨-, -, -, hS, hy8, hyB⟩ := h
  have hfar := far_abs' (Mathri.TMD.log2p1_in_tmd x hx h1 hne)
  unfold Mathri.TMD.log2p1B at hfar
  refine outTZ_truncOK118 (by linarith only [hyB]) (le_trans (by norm_num) hy8) ?_ hfar
  rw [l64Out_exact']
  exact hS

/-- **The main accurate path of `_in`** on the words of `log1pT x`, for finite `x ≥ -1 + 2^-53`
with `|x| ≥ 2^-8`, off the `2^n - 1`. -/
theorem lpAccMZ_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) (hTab : lpTabOK D = true) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h8 : 1 / 2 ^ 8 ≤ |val x|) (hne : ∀ n : ℤ, val x ≠ (2 : ℝ) ^ n - 1) :
    lpAccMZ D (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1)
        (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2) < 2 ^ 64 ∧
      TruncOK (ExecFloat.Binary.ofNatBits (lpAccMZ D (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).1)
        (ExecFloat.Binary.toNatBits (Mathri.Log1p.log1pT x).2)) : Binary64) (log2p1R (val x)) :=
  lpAccMZ_out hx (by linarith only [h1, show (0 : ℝ) < 1 / 2 ^ 53 by positivity]) hne
    (lpAccM_err hI hD hTab hx h1 h8 (word_normal (le_trans (by norm_num) h8)))

end Mathri.Log2p1
