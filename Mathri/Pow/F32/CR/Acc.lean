/-
The accurate path of the correctly rounded `powf`, as a model on natural numbers, from the
binary64 words `wx` of `|x|` and `wy` of `y` (both binary32 values):

    (S1, S2) = l64AccKer wx                       (S1 - S2)/2^256 ≈ log2|x|, within 2^-120 relatively
    T = |S1 - S2|,  M = 2^52 + wy mod 2^52,  E = the exponent field of wy
    Q = ⌊T·M·2^(E - 851)/2^352⌋                   ≈ |t|·2^128, t = y·log2|x|, within 2^17
    Y = 2^139 ± Q                                 ≈ (t + 2048)·2^128, + when t ≥ 0
    N = 2^128 + R,  (R, ie') = a64KerY Y         N ≈ 2^t·2^(128-ie), ie = ie' - 2048

and the binary32 word `pfOut N ie'` (`Mathri.Pow.pfOut`). `T` reuses the binary64 `log2`'s accurate
kernel (`Mathri.Log2.l64AccKer`), `R` the binary64 `exp2`'s (`Mathri.Exp2.a64KerY`).
-/
module

public import Mathri.Pow.F32.CR.AccWord
public import Mathri.Pow.F32.CR.AccExp
public import Mathri.Log2.F64.CR.AccSpec

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Log2 Mathri.Exp2 FloatLib.Floats

set_option exponentiation.threshold 400
set_option maxRecDepth 10000

/-- `Q ≈ |log2|x|·y|·2^128`, from `T ≈ |log2|x||·2^256` and the word `w` of `y`. -/
def pfQ (T w : ℕ) : ℕ := T * ((2 ^ 52 + w % 2 ^ 52) * 2 ^ (w % 2 ^ 63 / 2 ^ 52 - 851)) / 2 ^ 352

/-- `Y ≈ (y·log2|x| + 2048)·2^128`. -/
def pfY (DL : L64AccData) (wx wy : ℕ) : ℕ :=
  if decide ((l64AccKer DL wx).1 < (l64AccKer DL wx).2) = decide (2 ^ 63 ≤ wy) then
    2 ^ 139 + pfQ (if (l64AccKer DL wx).1 < (l64AccKer DL wx).2 then
      (l64AccKer DL wx).2 - (l64AccKer DL wx).1 else (l64AccKer DL wx).1 - (l64AccKer DL wx).2) wy
  else
    2 ^ 139 - pfQ (if (l64AccKer DL wx).1 < (l64AccKer DL wx).2 then
      (l64AccKer DL wx).2 - (l64AccKer DL wx).1 else (l64AccKer DL wx).1 - (l64AccKer DL wx).2) wy

/-- **The accurate path**: the binary32 word of `RN(|x|^y)`. -/
def pfAcc (DL : L64AccData) (DE : A64Data) (wx wy : ℕ) : ℕ :=
  pfOut (2 ^ 128 + (a64KerY DE (pfY DL wx wy)).1) (pfY DL wx wy / 2 ^ 128)

/-! ## `Q` -/

/-- `Q` within `2^8·B + 1` of `|t|·2^128`, from `T` within `2^-120·|L|` of `|L|`, `|t| ≤ B`. -/
private theorem pfQ_err {T w : ℕ} {L yv B : ℝ} (hT : |(T : ℝ) - (|L|)| ≤ |L| / 2 ^ 120)
    (hE : 851 ≤ w % 2 ^ 63 / 2 ^ 52) (hy : |yv| = wordAbs (w % 2 ^ 63))
    (ht : |L / 2 ^ 256 * yv| ≤ B) :
    |(pfQ T w : ℝ) - |L / 2 ^ 256 * yv| * 2 ^ 128| ≤ 2 ^ 8 * B + 1 := by
  set A := T * ((2 ^ 52 + w % 2 ^ 52) * 2 ^ (w % 2 ^ 63 / 2 ^ 52 - 851)) with hA
  obtain ⟨q1, q2⟩ := Mathri.Pow.div_bounds_real A (2 ^ 352) (by positivity)
  have hfl : ((A / 2 ^ 352 : ℕ) : ℝ) = pfQ T w := rfl
  rw [hfl] at q1 q2
  -- `A/2^352 = T·|y|·2^-128`
  have hy' : |yv| = ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) * 2 ^ (((w % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
    rw [hy, wordAbs, show w % 2 ^ 63 % 2 ^ 52 = w % 2 ^ 52 by omega]
  have hAv : (A : ℝ) = T * |yv| * 2 ^ 224 := by
    rw [hA, hy']
    generalize w % 2 ^ 63 / 2 ^ 52 = E at hE ⊢
    generalize 2 ^ 52 + w % 2 ^ 52 = M
    have e : ((2 ^ (E - 851) : ℕ) : ℝ) = 2 ^ ((E : ℤ) - 1075) * 2 ^ 224 := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, ← zpow_natCast (2 : ℝ) 224,
        ← zpow_add₀ (by norm_num)]
      congr 1; push_cast [hE]; ring
    rw [Nat.cast_mul, Nat.cast_mul, e]; ring
  push_cast at q1 q2
  set Q := (pfQ T w : ℝ)
  have hS : (0 : ℝ) < 2 ^ 352 := by positivity
  -- `|T·|y| - |L|·|y|| ≤ |L|·|y|/2^120`
  have hy0 : 0 ≤ |yv| := abs_nonneg _
  have hTy : |(T : ℝ) * |yv| - |L| * (|yv|)| ≤ |L| * |yv| / 2 ^ 120 := by
    rw [← sub_mul, abs_mul, abs_abs, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right hT hy0
  have htt : |L / 2 ^ 256 * yv| * 2 ^ 128 = |L| * |yv| / 2 ^ 128 := by
    rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]; ring
  have hLy : |L| * |yv| / 2 ^ 248 ≤ 2 ^ 8 * B := by
    have : |L| * |yv| / 2 ^ 248 = |L / 2 ^ 256 * yv| * 2 ^ 8 := by
      rw [abs_mul, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]; ring
    rw [this]; nlinarith only [ht]
  rw [htt]
  have hTy' := abs_le.1 hTy
  rw [hAv] at q1 q2
  rw [abs_le]
  constructor
  · -- `Q > T|y|/2^128 - 1`
    have : (T : ℝ) * |yv| * 2 ^ 224 / 2 ^ 352 < Q + 1 := by
      rw [div_lt_iff₀ hS]; linarith only [q2]
    have e : (T : ℝ) * |yv| * 2 ^ 224 / 2 ^ 352 = T * |yv| / 2 ^ 128 := by ring
    have e2 : |L| * |yv| / 2 ^ 120 / 2 ^ 128 = |L| * |yv| / 2 ^ 248 := by ring
    have h3 : (T : ℝ) * |yv| / 2 ^ 128 ≥ |L| * |yv| / 2 ^ 128 - |L| * |yv| / 2 ^ 248 := by
      rw [← e2, ge_iff_le, ← sub_div, div_le_div_iff_of_pos_right (by positivity)]
      linarith only [hTy'.1]
    linarith only [this, e, h3, hLy]
  · have : Q ≤ (T : ℝ) * |yv| * 2 ^ 224 / 2 ^ 352 := by
      rw [le_div_iff₀ hS]; linarith only [q1]
    have e : (T : ℝ) * |yv| * 2 ^ 224 / 2 ^ 352 = T * |yv| / 2 ^ 128 := by ring
    have e2 : |L| * |yv| / 2 ^ 120 / 2 ^ 128 = |L| * |yv| / 2 ^ 248 := by ring
    have h3 : (T : ℝ) * |yv| / 2 ^ 128 ≤ |L| * |yv| / 2 ^ 128 + |L| * |yv| / 2 ^ 248 := by
      rw [← e2, ← add_div, div_le_div_iff_of_pos_right (by positivity)]
      linarith only [hTy'.2]
    linarith only [this, e, h3, hLy]

/-! ## `Y` -/

/-- The magnitude `|S1 - S2|` as a real. -/
private theorem pf_absdiff (a b : ℕ) : (((if a < b then b - a else a - b) : ℕ) : ℝ) = |(a : ℝ) - b| := by
  split_ifs with h
  · have h' : (a : ℝ) < b := by exact_mod_cast h
    rw [Nat.cast_sub h.le, abs_of_neg (by linarith only [h'])]; ring
  · have h' : (b : ℝ) ≤ a := by exact_mod_cast not_lt.1 h
    rw [Nat.cast_sub (not_lt.1 h), abs_of_nonneg (by linarith only [h'])]

/-- The sign of `S1 - S2` is that of `L` when `S1 - S2` is within `2^-120·|L|` of `L`. -/
private theorem pf_sgn {a b : ℕ} {L : ℝ} (h : |(a : ℝ) - b - L| ≤ |L| / 2 ^ 120) :
    (a < b → L < 0) ∧ (¬ a < b → 0 ≤ L) := by
  have h' := abs_le.1 h
  constructor
  · intro hab
    have : (a : ℝ) < b := by exact_mod_cast hab
    by_contra hL
    rw [abs_of_nonneg (not_lt.1 hL)] at h'
    have : L / 2 ^ 120 ≤ L := div_le_self (not_lt.1 hL) (by norm_num)
    linarith only [h'.1, this, ‹(a : ℝ) < b›]
  · intro hab
    have : (b : ℝ) ≤ a := by exact_mod_cast not_lt.1 hab
    by_contra hL
    have hL' := not_le.1 hL
    rw [abs_of_neg hL'] at h'
    have : -L / 2 ^ 120 < -L := div_lt_self (by linarith only [hL']) (by norm_num)
    linarith only [h'.2, this, ‹(b : ℝ) ≤ a›]

set_option maxHeartbeats 400000 in
/-- **`Y` within `2^8·B + 1` of `(t + 2048)·2^128`**, `t = log2 x·y`, for binary64 `x > 0` and `y`
with `|y| ≥ 2^-149` and `|t| ≤ B ≤ 2000`. -/
theorem pfY_specB {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hD : L64AccOK W DL = true) {xd yd : Binary64} (hx : Fin64 xd) (hx0 : 0 < val xd)
    (hy : Fin64 yd) (hy149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |val yd|) {B : ℝ} (hB : B ≤ 2000)
    (ht : |Real.logb 2 (val xd) * val yd| ≤ B) :
    |(pfY DL (l64AccW xd) (ExecFloat.Binary.toNatBits yd) : ℝ) -
        (Real.logb 2 (val xd) * val yd + 2048) * 2 ^ 128| ≤ 2 ^ 8 * B + 1 := by
  obtain ⟨-, herr⟩ := l64AccKer_err hI hD hx hx0
  set S1 := (l64AccKer DL (l64AccW xd)).1
  set S2 := (l64AccKer DL (l64AccW xd)).2
  set a := Real.logb 2 (val xd)
  set L := a * 2 ^ 256 with hLd
  have hLa : |L| / 2 ^ 120 = |a| * 2 ^ 256 / 2 ^ 120 := by
    rw [hLd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
  rw [← hLa] at herr
  obtain ⟨sg1, sg2⟩ := pf_sgn herr
  -- `T`
  set T := if S1 < S2 then S2 - S1 else S1 - S2 with hTd
  have hT : |(T : ℝ) - (|L|)| ≤ |L| / 2 ^ 120 := by
    rw [hTd, pf_absdiff]
    exact (abs_abs_sub_abs_le _ _).trans herr
  -- the word of `y`
  set w := ExecFloat.Binary.toNatBits yd
  have hw := toNatBits_lt64 yd
  have hw874 : 874 * 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra hc
    have h1 := (word_cmp hy (c := 874 * 2 ^ 52) (by norm_num)).1 (by omega)
    have h2 : wordAbs (874 * 2 ^ 52) = 2 ^ (-149 : ℤ) := by unfold wordAbs; norm_num
    rw [h2] at h1
    linarith only [h1, hy149]
  have hvw := val_word hy (by omega)
  have hyw : |val yd| = wordAbs (w % 2 ^ 63) := by
    rw [hvw, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp [w]
  have hys : (2 ^ 63 ≤ w → val yd < 0) ∧ (¬ 2 ^ 63 ≤ w → 0 < val yd) := by
    have hp := wordAbs_pos (w % 2 ^ 63)
    constructor
    · intro h; rw [hvw, ite_eq_right (by omega)]; linarith only [hp]
    · intro h; rw [hvw, ite_eq_left (by omega)]; linarith only [hp]
  -- `Q`
  have hta : L / 2 ^ 256 * val yd = a * val yd := by rw [hLd]; field_simp
  have hQ := pfQ_err (B := B) hT (by omega) hyw (by rw [hta]; exact ht)
  rw [hta] at hQ
  set t := a * val yd with htd
  set Q := pfQ T w
  have hQ' := abs_le.1 hQ
  have hat : |t| * 2 ^ 128 ≤ 2000 * 2 ^ 128 := by nlinarith only [ht, hB]
  unfold pfY
  rw [← hTd]
  split_ifs with hb
  · -- `t ≥ 0`
    have hb' : (S1 < S2 ↔ 2 ^ 63 ≤ w) := by simpa using hb
    have ht0 : 0 ≤ t := by
      by_cases hs : S1 < S2
      · have h1 := sg1 hs
        have h2 := hys.1 (hb'.1 hs)
        rw [htd]; nlinarith only [h1, h2]
      · have h1 := sg2 hs
        have h2 := hys.2 (fun h => hs (hb'.2 h))
        rw [htd]; nlinarith only [h1, h2]
    rw [abs_of_nonneg ht0] at hQ'
    push_cast
    rw [abs_le]; constructor <;> linarith only [hQ'.1, hQ'.2]
  · have hb' : ¬ (S1 < S2 ↔ 2 ^ 63 ≤ w) := by simpa using hb
    have ht0 : t ≤ 0 := by
      by_cases hs : S1 < S2
      · have h1 := sg1 hs
        have h2 := hys.2 (fun h => hb' ⟨fun _ => h, fun _ => hs⟩)
        rw [htd]; nlinarith only [h1, h2]
      · have h1 := sg2 hs
        have h2 := hys.1 (by
          by_contra h; exact hb' ⟨fun h' => absurd h' hs, fun h' => absurd h' h⟩)
        rw [htd]; nlinarith only [h1, h2]
    rw [abs_of_nonpos ht0] at hQ' hat
    have hQle : Q ≤ 2 ^ 139 := by
      have : (Q : ℝ) ≤ 2 ^ 139 := by linarith only [hQ'.2, hat, hB]
      exact_mod_cast this
    rw [Nat.cast_sub hQle]
    push_cast
    rw [abs_le]; constructor <;> linarith only [hQ'.1, hQ'.2]

/-- **`Y` within `2^17` of `(t + 2048)·2^128`**, `t = log2 x·y`, for binary64 `x > 0` and `y` with
`|y| ≥ 2^-149` and `|t| ≤ 256`. -/
theorem pfY_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hD : L64AccOK W DL = true) {xd yd : Binary64} (hx : Fin64 xd) (hx0 : 0 < val xd)
    (hy : Fin64 yd) (hy149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |val yd|)
    (ht : |Real.logb 2 (val xd) * val yd| ≤ 256) :
    |(pfY DL (l64AccW xd) (ExecFloat.Binary.toNatBits yd) : ℝ) -
        (Real.logb 2 (val xd) * val yd + 2048) * 2 ^ 128| ≤ 2 ^ 17 := by
  have := pfY_specB hI hD hx hx0 hy hy149 (by norm_num) ht
  linarith only [this]

/-- What the word program needs of `y` and `Q`: `y`'s exponent field in `[851, 1171)`, and
`Q < 2^139`, for `|t| ≤ 2000`. -/
theorem pf_preW {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hD : L64AccOK W DL = true) {xd yd : Binary64} (hx : Fin64 xd) (hx0 : 0 < val xd)
    (hy : Fin64 yd) (hy149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |val yd|) (hy128 : |val yd| ≤ 2 ^ (128 : ℤ))
    (ht : |Real.logb 2 (val xd) * val yd| ≤ 2000) :
    851 ≤ ExecFloat.Binary.toNatBits yd % 2 ^ 63 / 2 ^ 52 ∧
      ExecFloat.Binary.toNatBits yd % 2 ^ 63 / 2 ^ 52 < 1171 ∧
      pfQ (if (l64AccKer DL (l64AccW xd)).1 < (l64AccKer DL (l64AccW xd)).2 then
        (l64AccKer DL (l64AccW xd)).2 - (l64AccKer DL (l64AccW xd)).1 else
        (l64AccKer DL (l64AccW xd)).1 - (l64AccKer DL (l64AccW xd)).2)
        (ExecFloat.Binary.toNatBits yd) < 2 ^ 139 := by
  obtain ⟨-, herr⟩ := l64AccKer_err hI hD hx hx0
  set S1 := (l64AccKer DL (l64AccW xd)).1
  set S2 := (l64AccKer DL (l64AccW xd)).2
  set a := Real.logb 2 (val xd)
  set L := a * 2 ^ 256 with hLd
  have hLa : |L| / 2 ^ 120 = |a| * 2 ^ 256 / 2 ^ 120 := by
    rw [hLd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 256)]
  rw [← hLa] at herr
  set T := if S1 < S2 then S2 - S1 else S1 - S2 with hTd
  have hT : |(T : ℝ) - (|L|)| ≤ |L| / 2 ^ 120 := by
    rw [hTd, pf_absdiff]
    exact (abs_abs_sub_abs_le _ _).trans herr
  set w := ExecFloat.Binary.toNatBits yd
  have hw874 : 874 * 2 ^ 52 ≤ w % 2 ^ 63 := by
    by_contra hc
    have h1 := (word_cmp hy (c := 874 * 2 ^ 52) (by norm_num)).1 (by omega)
    have h2 : wordAbs (874 * 2 ^ 52) = 2 ^ (-149 : ℤ) := by unfold wordAbs; norm_num
    rw [h2] at h1
    linarith only [h1, hy149]
  have hw1171 : w % 2 ^ 63 < 1171 * 2 ^ 52 := by
    by_contra hc
    have h2 : wordAbs (1171 * 2 ^ 52) = 2 ^ (148 : ℤ) := by unfold wordAbs; norm_num
    have h3 : (2 : ℝ) ^ (128 : ℤ) < 2 ^ (148 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    rcases (show w % 2 ^ 63 = 1171 * 2 ^ 52 ∨ 1171 * 2 ^ 52 < w % 2 ^ 63 by omega) with h | h
    · have h1 := (word_cmp hy (c := 1171 * 2 ^ 52) (by norm_num)).2.1 h
      rw [h2] at h1; linarith only [h1, hy128, h3]
    · have h1 := (word_cmp hy (c := 1171 * 2 ^ 52) (by norm_num)).2.2 h
      rw [h2] at h1; linarith only [h1, hy128, h3]
  have hvw := val_word hy (by omega)
  have hyw : |val yd| = wordAbs (w % 2 ^ 63) := by
    rw [hvw, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp [w]
  have hta : L / 2 ^ 256 * val yd = a * val yd := by rw [hLd]; field_simp
  have hQ := pfQ_err (B := 2000) hT (by omega) hyw (by rw [hta]; exact ht)
  rw [hta] at hQ
  refine ⟨by omega, by omega, ?_⟩
  have h1 : (pfQ T w : ℝ) ≤ 2000 * 2 ^ 128 + (2 ^ 8 * 2000 + 1) := by
    have := (abs_le.1 hQ).2
    nlinarith only [this, ht]
  have h2 : (pfQ T w : ℝ) < 2 ^ 139 := by linarith only [h1]
  exact_mod_cast h2

/-- What the word program needs of `y` and `Q` (`pf_preW`), for `|t| ≤ 256`. -/
theorem pf_pre {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hD : L64AccOK W DL = true) {xd yd : Binary64} (hx : Fin64 xd) (hx0 : 0 < val xd)
    (hy : Fin64 yd) (hy149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |val yd|) (hy128 : |val yd| ≤ 2 ^ (128 : ℤ))
    (ht : |Real.logb 2 (val xd) * val yd| ≤ 256) :
    851 ≤ ExecFloat.Binary.toNatBits yd % 2 ^ 63 / 2 ^ 52 ∧
      ExecFloat.Binary.toNatBits yd % 2 ^ 63 / 2 ^ 52 < 1171 ∧
      pfQ (if (l64AccKer DL (l64AccW xd)).1 < (l64AccKer DL (l64AccW xd)).2 then
        (l64AccKer DL (l64AccW xd)).2 - (l64AccKer DL (l64AccW xd)).1 else
        (l64AccKer DL (l64AccW xd)).1 - (l64AccKer DL (l64AccW xd)).2)
        (ExecFloat.Binary.toNatBits yd) < 2 ^ 139 :=
  pf_preW hI hD hx hx0 hy hy149 hy128 (ht.trans (by norm_num))

end Mathri.Pow
