/-
Rounding a binary64 to binary32 on the words (`rndNat`), independent of the rounding mode: for
the magnitude word `A` of a binary64 `y`, with `E = A / 2^52` (897: the exponent field of
`2^-126`), ties to even, as round-to-nearest,

    E >= 897:  R = (A + 2^28 - 1 + (A >> 29) mod 2 - 896·2^52) >> 29
    E <  897:  X = A mod 2^52 + 2^52;  sh = 926 - max(E, 863)
               R = (X + 2^(sh-1) - 1 + (X >> sh) mod 2) >> sh

For normal results `A - 896·2^52` is the binary32 word scaled by `2^29`, a carry of the rounding
moving into the exponent field; below `2^-126` the significand is rounded to a multiple of
`2^-149` (to 0 below `2^-160`). The program takes the second branch only for those, which the
SPMD versions skip when no lane needs it.

`rndNat_near`: the binary32 word `R` is finite when `|y|` is at most the largest finite binary32,
and its value is a multiple `N·2^K` of a step `2^K` within `2^K/2` of `|y|`, `RN(|y|)` being a
multiple of `2^K` too. `near_le_round`: such a value is at least as close to `|y|` as `RN(|y|)`.
Ties are left open: the proofs need only the distance, so the word may break them either way.
-/
module

public import Mathri.F32.RoundNear
public import Mathri.F32.Interval
public import Mathri.F64.Interval
public import Mathri.IR.Mode
import Mathri.F64.Abs
import Mathri.F32.Class
import Mathri.F64.Bits
import Mathri.F64.Sign

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The binary32 magnitude word nearest to the binary64 magnitude word `A`. -/
def rndNat (A : ℕ) : ℕ :=
  if A / 2 ^ 52 < 897 then
    ((A % 2 ^ 52 + 2 ^ 52) + (2 ^ (925 - max (A / 2 ^ 52) 863) - 1) +
      (A % 2 ^ 52 + 2 ^ 52) / 2 ^ (926 - max (A / 2 ^ 52) 863) % 2) /
      2 ^ (926 - max (A / 2 ^ 52) 863)
  else (A + (2 ^ 28 - 1) + A / 2 ^ 29 % 2 - 896 * 2 ^ 52) / 2 ^ 29

/-- Rounding `X / 2h` to an integer by adding `h - 1` and a parity bit: the quotient moves by
`d ≤ 1`, to within `h` of `X`. -/
private theorem div_round (X h p : ℕ) (hh : 0 < h) (hp : p ≤ 1) :
    ∃ d : ℕ, d ≤ 1 ∧ (X + (h - 1) + p) / (2 * h) = X / (2 * h) + d ∧
      |(X : ℤ) - 2 * h * (X / (2 * h) + d : ℕ)| ≤ h := by
  have hP : 0 < 2 * h := by omega
  have hX := Nat.div_add_mod X (2 * h)
  have hT := Nat.mod_lt X hP
  set Q := X / (2 * h)
  set T := X % (2 * h)
  have e : X + (h - 1) + p = (T + (h - 1) + p) + 2 * h * Q := by omega
  rw [e, Nat.add_mul_div_left _ _ hP]
  by_cases hc : T + (h - 1) + p < 2 * h
  · refine ⟨0, by omega, by rw [Nat.div_eq_of_lt hc]; ring, ?_⟩
    have hB : ((X : ℕ) : ℤ) = ((2 * h * Q : ℕ) : ℤ) + T := by exact_mod_cast hX.symm.trans (by ring)
    rw [show 2 * (h : ℤ) * ((Q + 0 : ℕ) : ℤ) = ((2 * h * Q : ℕ) : ℤ) by push_cast; ring, hB]
    rw [abs_le]; constructor <;> omega
  · have : (T + (h - 1) + p) / (2 * h) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by omega)
    refine ⟨1, le_rfl, by rw [this]; ring, ?_⟩
    have hB : ((X : ℕ) : ℤ) = ((2 * h * Q : ℕ) : ℤ) + T := by exact_mod_cast hX.symm.trans (by ring)
    rw [show 2 * (h : ℤ) * ((Q + 1 : ℕ) : ℤ) = ((2 * h * Q : ℕ) : ℤ) + 2 * h by push_cast; ring, hB]
    rw [abs_le]; constructor <;> omega

/-- What `rndNat_near` gives: a finite word whose value `N·2^K` is within `2^K/2` of `z`, on a
step `2^K` that `RN(z)` is a multiple of. -/
def RndNear (z : ℝ) (R : ℕ) : Prop :=
  R < 0x7f800000 ∧ ∃ (N : ℕ) (K : ℤ), -149 ≤ K ∧ N ≤ 2 ^ 24 ∧ wordVal R = N * 2 ^ K ∧
    |z - N * 2 ^ K| ≤ 2 ^ K / 2 ∧ ∃ m : ℤ, Model.roundAt fmt z = m * 2 ^ K

/-- The value of a normal binary64 magnitude word. -/
private theorem wordVal64_normal {A : ℕ} (hA : 2 ^ 52 ≤ A) :
    F64.wordVal A = ((A % 2 ^ 52 + 2 ^ 52 : ℕ) : ℝ) * 2 ^ (((A / 2 ^ 52 : ℕ) : ℤ) - 1075) := by
  unfold F64.wordVal F64.wordAbs
  rw [ite_eq_right (by omega), add_comm (2 ^ 52) (A % 2 ^ 52)]

set_option maxRecDepth 8000 in
/-- Below `2^-160` the word is `0`. -/
private theorem rndNat_tiny {A : ℕ} (hE : A / 2 ^ 52 < 863) : RndNear (F64.wordVal A) (rndNat A) := by
  have hR : rndNat A = 0 := by
    unfold rndNat
    rw [ite_eq_left (show A / 2 ^ 52 < 897 by omega), show max (A / 2 ^ 52) 863 = 863 by omega]
    have hX : A % 2 ^ 52 + 2 ^ 52 < 2 ^ 53 := by omega
    generalize A % 2 ^ 52 + 2 ^ 52 = X at hX ⊢
    show (X + (2 ^ 62 - 1) + X / 2 ^ 63 % 2) / 2 ^ 63 = 0
    have h0 : X / 2 ^ 63 = 0 := Nat.div_eq_of_lt (by omega)
    rw [h0]
    exact Nat.div_eq_of_lt (by omega)
  have hz : 0 ≤ F64.wordVal A ∧ F64.wordVal A < 2 ^ (-160 : ℤ) := by
    unfold F64.wordVal
    split_ifs with h
    · refine ⟨by positivity, ?_⟩
      have : (A : ℝ) < 2 ^ 52 := by exact_mod_cast h
      calc (A : ℝ) * 2 ^ (-1074 : ℤ) < 2 ^ 52 * 2 ^ (-1074 : ℤ) :=
            mul_lt_mul_of_pos_right this (two_zpow_pos _)
        _ ≤ 2 ^ (-160 : ℤ) := by
            rw [show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_cast, ← zpow_add₀ (by norm_num)]
            exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · obtain ⟨h1, h2⟩ := F64.wordAbs_bounds A
      refine ⟨(two_zpow_pos _).le.trans h1, h2.trans_le ?_⟩
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine ⟨by omega, 0, -149, le_rfl, by norm_num, ?_, ?_, roundAt_mul_of_le _ le_rfl⟩
  · rw [hR]; unfold wordVal; simp
  · push_cast; rw [zero_mul, sub_zero, abs_of_nonneg hz.1]
    refine hz.2.le.trans ?_
    rw [show (2 : ℝ) ^ (-149 : ℤ) / 2 = 2 ^ (-150 : ℤ) by
      rw [show (-149 : ℤ) = -150 + 1 by norm_num, zpow_add₀ (by norm_num)]; ring]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

set_option maxRecDepth 8000 in
/-- Subnormal results: the shift `926 - E` makes the word the rounded multiple of `2^-149`. -/
private theorem rndNat_sub {A : ℕ} (hE1 : 863 ≤ A / 2 ^ 52) (hE2 : A / 2 ^ 52 < 897) :
    RndNear (F64.wordVal A) (rndNat A) := by
  set E := A / 2 ^ 52 with hEd
  set h : ℕ := 2 ^ (925 - E) with hhd
  set X := A % 2 ^ 52 + 2 ^ 52 with hXd
  have hh0 : 0 < h := by positivity
  have hsh : 2 ^ (926 - E) = 2 * h := by
    rw [hhd, show 926 - E = (925 - E) + 1 by omega, pow_succ]; ring
  have hR : rndNat A = (X + (h - 1) + X / (2 * h) % 2) / (2 * h) := by
    unfold rndNat
    rw [← hEd, ite_eq_left hE2, show max E 863 = E by omega, ← hhd, ← hXd, hsh]
  have hX53 : X < 2 ^ 53 := by omega
  have hX52 : 2 ^ 52 ≤ A := by omega
  clear_value X h
  obtain ⟨d, hd, hRd, hb⟩ := div_round X h (X / (2 * h) % 2) hh0 (by omega)
  rw [← hR] at hRd
  have hh30 : 2 ^ 29 ≤ h := by
    rw [hhd]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQ : X / (2 * h) < 2 ^ 23 := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    nlinarith
  have hRle : rndNat A ≤ 2 ^ 23 := by omega
  -- the scale: `h·2^(E-1075) = 2^-150`
  have hsc : (h : ℝ) * 2 ^ ((E : ℤ) - 1075) = 2 ^ (-150 : ℤ) := by
    rw [hhd]; push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast [show E ≤ 925 by omega]
    ring
  have hz : F64.wordVal A = (X : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
    rw [wordVal64_normal hX52, hXd]
  generalize rndNat A = R at hRd hRle ⊢
  refine ⟨by omega, R, -149, le_rfl, by omega, ?_, ?_, roundAt_mul_of_le _ le_rfl⟩
  · unfold wordVal
    by_cases h23 : R < 2 ^ 23
    · rw [ite_eq_left h23]
    · rw [ite_eq_right h23, show R = 2 ^ 23 by omega]
      unfold wordAbs32
      rw [show (2 : ℕ) ^ 23 % 2 ^ 23 = 0 from rfl, show (2 : ℕ) ^ 23 / 2 ^ 23 = 1 from rfl]
      push_cast; rfl
  · rw [hz, hRd]
    generalize X / (2 * h) + d = Q at hb ⊢
    have e : (2 : ℝ) ^ (-149 : ℤ) = 2 * h * 2 ^ ((E : ℤ) - 1075) := by
      rw [mul_assoc, hsc, show (-149 : ℤ) = 1 + -150 by norm_num, zpow_add₀ (by norm_num)]
      norm_num
    have hb' : |(X : ℝ) - 2 * h * (Q : ℝ)| ≤ h := by
      have h1 := (Int.cast_le (R := ℝ)).2 hb
      simp only [Int.cast_abs, Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at h1
      exact h1
    rw [e, show (X : ℝ) * 2 ^ ((E : ℤ) - 1075) - (Q : ℝ) *
        (2 * h * 2 ^ ((E : ℤ) - 1075)) =
        ((X : ℝ) - 2 * h * (Q : ℝ)) * 2 ^ ((E : ℤ) - 1075) by ring,
      abs_mul, abs_of_pos (two_zpow_pos _)]
    calc |(X : ℝ) - 2 * h * (Q : ℝ)| * 2 ^ ((E : ℤ) - 1075)
        ≤ h * 2 ^ ((E : ℤ) - 1075) := mul_le_mul_of_nonneg_right hb' (two_zpow_pos _).le
      _ = 2 * h * 2 ^ ((E : ℤ) - 1075) / 2 := by ring

set_option maxRecDepth 8000 in
/-- Normal results: `X` is the word shifted by the exponent bias, the rounding may carry into the
exponent field. -/
private theorem rndNat_norm {A : ℕ} (hE : 897 ≤ A / 2 ^ 52) (hA : A ≤ 0x47efffffe0000000) :
    RndNear (F64.wordVal A) (rndNat A) := by
  set E := A / 2 ^ 52 with hEd
  set X := A % 2 ^ 52 + 2 ^ 52 + (E - 897) * 2 ^ 52 with hXd
  have hR : rndNat A = (X + (2 ^ 28 - 1) + X / (2 * 2 ^ 28) % 2) / (2 * 2 ^ 28) := by
    unfold rndNat
    rw [← hEd, ite_eq_right (show ¬ E < 897 by omega), show (2 : ℕ) * 2 ^ 28 = 2 ^ 29 from rfl,
      show X + (2 ^ 28 - 1) + X / 2 ^ 29 % 2 = A + (2 ^ 28 - 1) + A / 2 ^ 29 % 2 - 896 * 2 ^ 52 by
        omega]
  set Y := A % 2 ^ 52 + 2 ^ 52 with hYd
  have hz : F64.wordVal A = (Y : ℝ) * 2 ^ ((E : ℤ) - 1075) := by
    rw [wordVal64_normal (by omega)]
  have hE2 : E ≤ 1150 := by omega
  have hXY : X / (2 * 2 ^ 28) = Y / 2 ^ 29 + (E - 897) * 2 ^ 23 := by omega
  obtain ⟨d, hd, hRd, hb⟩ := div_round X (2 ^ 28) (X / (2 * 2 ^ 28) % 2) (by norm_num) (by omega)
  rw [← hR, hXY] at hRd
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb
  rw [hXY] at hb1 hb2
  have hq : 2 ^ 23 ≤ Y / 2 ^ 29 ∧ Y / 2 ^ 29 < 2 ^ 24 := by omega
  have hYb : -(2 ^ 28 : ℤ) ≤ (Y : ℤ) - 2 ^ 29 * ((Y / 2 ^ 29 + d : ℕ) : ℤ) ∧
      (Y : ℤ) - 2 ^ 29 * ((Y / 2 ^ 29 + d : ℕ) : ℤ) ≤ 2 ^ 28 := by
    push_cast at hb1 hb2 ⊢; constructor <;> omega
  have hlast : E = 1150 → Y / 2 ^ 29 + d < 2 ^ 24 := by intro h; omega
  generalize hN : Y / 2 ^ 29 + d = N at hYb hlast
  have hN1 : 2 ^ 23 ≤ N ∧ N ≤ 2 ^ 24 := by omega
  have hRN : rndNat A = (E - 897) * 2 ^ 23 + N := by omega
  have hRlt : rndNat A < 0x7f800000 := by
    rcases Nat.lt_or_ge E 1150 with h | h
    · omega
    · have := hlast (by omega); omega
  generalize rndNat A = R at hRN hRlt ⊢
  clear_value X Y
  have hK : (-149 : ℤ) ≤ (E : ℤ) - 1046 := by omega
  refine ⟨hRlt, N, (E : ℤ) - 1046, hK, hN1.2, ?_, ?_, ?_⟩
  · unfold wordVal wordAbs32
    rw [ite_eq_right (by omega)]
    rcases Nat.lt_or_ge N (2 ^ 24) with h | h
    · rw [show 2 ^ 23 + R % 2 ^ 23 = N by omega, show R / 2 ^ 23 = E - 896 by omega]
      congr 2; push_cast [show 896 ≤ E by omega]; ring
    · rw [show 2 ^ 23 + R % 2 ^ 23 = 2 ^ 23 by omega, show R / 2 ^ 23 = E - 895 by omega,
        show N = 2 ^ 24 by omega]
      push_cast [show 895 ≤ E by omega]
      rw [show (E : ℤ) - 895 - 150 = 1 + ((E : ℤ) - 1046) by ring, zpow_add₀ (by norm_num)]
      ring
  · rw [hz]
    have hb' : |(Y : ℝ) - 2 ^ 29 * (N : ℝ)| ≤ 2 ^ 28 := by
      have h1 := (Int.cast_le (R := ℝ)).2 hYb.1
      have h2 := (Int.cast_le (R := ℝ)).2 hYb.2
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_neg, Int.cast_pow,
        Int.cast_ofNat] at h1 h2
      rw [abs_le]; constructor <;> linarith
    have e : (2 : ℝ) ^ ((E : ℤ) - 1046) = 2 ^ 29 * 2 ^ ((E : ℤ) - 1075) := by
      rw [show (E : ℤ) - 1046 = 29 + ((E : ℤ) - 1075) by ring, zpow_add₀ (by norm_num)]; norm_num
    rw [e, show (Y : ℝ) * 2 ^ ((E : ℤ) - 1075) - (N : ℝ) * (2 ^ 29 * 2 ^ ((E : ℤ) - 1075)) =
        ((Y : ℝ) - 2 ^ 29 * (N : ℝ)) * 2 ^ ((E : ℤ) - 1075) by ring,
      abs_mul, abs_of_pos (two_zpow_pos _)]
    calc |(Y : ℝ) - 2 ^ 29 * (N : ℝ)| * 2 ^ ((E : ℤ) - 1075)
        ≤ 2 ^ 28 * 2 ^ ((E : ℤ) - 1075) := mul_le_mul_of_nonneg_right hb' (two_zpow_pos _).le
      _ = 2 ^ 29 * 2 ^ ((E : ℤ) - 1075) / 2 := by ring
  · rcases Nat.lt_or_ge E 898 with h | h
    · exact roundAt_mul_of_le _ (by omega)
    · obtain ⟨h1, h2⟩ := F64.wordAbs_bounds A
      have hw : F64.wordVal A = F64.wordAbs A := by
        unfold F64.wordVal; rw [ite_eq_right (by omega)]
      rw [← hw, ← hEd] at h1 h2
      refine roundAt_mul_of_binade (by omega) ?_ ?_
      · rw [show (E : ℤ) - 1046 + 23 = (E : ℤ) - 1023 by ring]; exact h1
      · rw [show (E : ℤ) - 1046 + 25 = (E : ℤ) - 1021 by ring]
        exact h2.trans (zpow_lt_zpow_right₀ (by norm_num) (by omega))

/-- **The words in range.** -/
private theorem rndNat_near {A : ℕ} (hA : A ≤ 0x47efffffe0000000) : RndNear (F64.wordVal A) (rndNat A) := by
  rcases Nat.lt_or_ge (A / 2 ^ 52) 863 with h | h
  · exact rndNat_tiny h
  rcases Nat.lt_or_ge (A / 2 ^ 52) 897 with h' | h'
  · exact rndNat_sub h h'
  · exact rndNat_norm h' hA

/-- A value within half a step of `z`, on a step that `RN(z)` is a multiple of, is at least as close
to `z` as `RN(z)`. -/
private theorem near_le_round {z : ℝ} {R : ℕ} (h : RndNear z R) :
    |wordVal R - z| ≤ |Model.roundAt fmt z - z| := by
  obtain ⟨-, N, K, -, -, hv, hb, m, hm⟩ := h
  have hK := two_zpow_pos K
  rw [hv, abs_sub_comm, hm]
  by_cases hmN : m = N
  · rw [hmN, abs_sub_comm]; push_cast; rfl
  · have h1 : (1 : ℝ) ≤ |(m : ℝ) - N| := by
      have : (1 : ℤ) ≤ |m - N| := Int.one_le_abs (sub_ne_zero.2 hmN)
      exact_mod_cast this
    have e : (m : ℝ) * 2 ^ K - z = ((m : ℝ) - N) * 2 ^ K + (N * 2 ^ K - z) := by ring
    have h2 : 2 ^ K ≤ |((m : ℝ) - N) * 2 ^ K| := by
      rw [abs_mul, abs_of_pos hK]; nlinarith
    have h3 := abs_sub_abs_le_abs_sub (((m : ℝ) - N) * 2 ^ K) (z - N * 2 ^ K)
    rw [show ((m : ℝ) - N) * 2 ^ K - (z - N * 2 ^ K) = (m : ℝ) * 2 ^ K - z by ring,
      abs_sub_comm z] at h3
    have := abs_sub_comm ((N : ℝ) * 2 ^ K) z
    linarith

/-! ## The program -/

/-- The word program: `rndNat` on the magnitude, the sign added back. -/
def rndWB (b : BitVec 64) : BitVec 32 :=
  let A := b &&& 0x7fffffffffffffff#64
  let E := A >>> 52
  let S := (b >>> 63) <<< 31
  if decide (E.toNat < (897#64).toNat) then
    let c := if decide (E.toNat < (863#64).toNat) then 863#64 else E
    let X := (A + 0x10000000000000#64) - (E <<< 52)
    let sh := 926#64 - c
    ((((X + ((1#64 <<< ((sh - 1#64).toNat % 64)) - 1#64)) + ((X >>> (sh.toNat % 64)) &&& 1#64))
      >>> (sh.toNat % 64)) + S).setWidth 32
  else ((((A + 0xfffffff#64 + ((A >>> 29) &&& 1#64)) - 0x3800000000000000#64) >>> 29) + S).setWidth 32

/-- A binary64 rounded to binary32 on the words, in any rounding mode. -/
def rndWF (y : Binary64) : Binary32 :=
  ExecFloat.Binary.ofNatBits (rndWB (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))).toNat

set_option maxRecDepth 8000 in
/-- The word program computes `rndNat` on the magnitude and puts the sign back. -/
private theorem rndWB_toNat (b : BitVec 64) (hR : rndNat (b.toNat % 2 ^ 63) < 2 ^ 31) :
    (rndWB b).toNat = rndNat (b.toNat % 2 ^ 63) + b.toNat / 2 ^ 63 * 2 ^ 31 := by
  have hb := b.isLt
  set A := b.toNat % 2 ^ 63 with hAd
  have hA : (b &&& 0x7fffffffffffffff#64).toNat = A := by
    rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hE : ((b &&& 0x7fffffffffffffff#64) >>> 52).toNat = A / 2 ^ 52 := by
    rw [BitVec.toNat_ushiftRight, hA, Nat.shiftRight_eq_div_pow]
  have hS : ((b >>> 63) <<< 31).toNat = b.toNat / 2 ^ 63 * 2 ^ 31 := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow,
      Nat.shiftLeft_eq]
    exact Nat.mod_eq_of_lt (by omega)
  have hb63 : b.toNat / 2 ^ 63 ≤ 1 := by omega
  have hA63 : A < 2 ^ 63 := by omega
  unfold rndWB
  simp only []
  generalize b &&& 0x7fffffffffffffff#64 = Ab at hA hE ⊢
  generalize Ab >>> 52 = Eb at hE ⊢
  generalize (b >>> 63) <<< 31 = Sb at hS ⊢
  have hs : b.toNat / 2 ^ 63 * 2 ^ 31 ≤ 2 ^ 31 := by omega
  generalize b.toNat / 2 ^ 63 * 2 ^ 31 = s at hS hs ⊢
  clear_value A
  have fin : ∀ Rb : BitVec 64, Rb.toNat = rndNat A → ((Rb + Sb).setWidth 32).toNat = rndNat A + s := by
    intro Rb h
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, h, hS]
    omega
  have hAE := Nat.div_add_mod A (2 ^ 52)
  by_cases hc : A / 2 ^ 52 < 897
  · rw [ite_eq_left (by rw [hE]; simpa using hc)]
    apply fin
    have hcb : (if decide (Eb.toNat < (863#64).toNat) then 863#64 else Eb).toNat =
        max (A / 2 ^ 52) 863 := by
      rw [hE]
      by_cases h : A / 2 ^ 52 < 863
      · rw [ite_eq_left (by simpa using h)]; simp only [BitVec.toNat_ofNat]; omega
      · rw [ite_eq_right (by simpa using h), hE]; omega
    generalize (if decide (Eb.toNat < (863#64).toNat) then 863#64 else Eb) = cb at hcb ⊢
    have hX : ((Ab + 0x10000000000000#64) - (Eb <<< 52)).toNat = A % 2 ^ 52 + 2 ^ 52 := by
      rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_shiftLeft, hA, hE, Nat.shiftLeft_eq,
        show (0x10000000000000#64).toNat = 2 ^ 52 from rfl]
      have h1 : (A / 2 ^ 52 * 2 ^ 52) % 2 ^ 64 = A / 2 ^ 52 * 2 ^ 52 := Nat.mod_eq_of_lt (by omega)
      rw [h1]; omega
    generalize (Ab + 0x10000000000000#64) - (Eb <<< 52) = Xb at hX ⊢
    have hsh : (926#64 - cb).toNat = 926 - max (A / 2 ^ 52) 863 := by
      rw [BitVec.toNat_sub, hcb, show (926#64).toNat = 926 from rfl]; omega
    generalize 926#64 - cb = shb at hsh ⊢
    unfold rndNat
    rw [ite_eq_left hc]
    generalize hshd : 926 - max (A / 2 ^ 52) 863 = sh at hsh ⊢
    have hsh2 : 925 - max (A / 2 ^ 52) 863 = sh - 1 := by omega
    rw [hsh2]
    have hsh1 : 30 ≤ sh ∧ sh ≤ 63 := by omega
    generalize hXd : A % 2 ^ 52 + 2 ^ 52 = X at hX ⊢
    have hX53 : X < 2 ^ 53 := by omega
    clear hshd hsh2 hXd
    have hk1 : shb.toNat % 64 = sh := by rw [hsh]; omega
    have hk2 : (shb - 1#64).toNat % 64 = sh - 1 := by
      rw [BitVec.toNat_sub, hsh, show (1#64).toNat = 1 from rfl]; omega
    rw [hk1, hk2]
    have hp2 : 2 ^ (sh - 1) ≤ 2 ^ 62 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hp1 : 1 ≤ 2 ^ (sh - 1) := Nat.one_le_two_pow
    have hP : (1#64 <<< (sh - 1)).toNat = 2 ^ (sh - 1) := by
      rw [BitVec.toNat_shiftLeft, show (1#64).toNat = 1 from rfl, Nat.shiftLeft_eq, one_mul]
      exact Nat.mod_eq_of_lt (by omega)
    have hpar : ((Xb >>> sh) &&& 1#64).toNat = X / 2 ^ sh % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hX, Nat.shiftRight_eq_div_pow,
        show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
    have hpar1 : X / 2 ^ sh % 2 ≤ 1 := by omega
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_sub, hP, hX,
      hpar, show (1#64).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow]
    congr 1
    generalize 2 ^ (sh - 1) = P at hp1 hp2 ⊢
    generalize X / 2 ^ sh % 2 = q at hpar1 ⊢
    omega
  · rw [ite_eq_right (by rw [hE]; simpa using hc)]
    apply fin
    have hpar : ((Ab >>> 29) &&& 1#64).toNat = A / 2 ^ 29 % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, hA, Nat.shiftRight_eq_div_pow,
        show (1#64).toNat = 1 from rfl, Nat.and_one_is_mod]
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_add, hA, hpar,
      show (0xfffffff#64).toNat = 2 ^ 28 - 1 from rfl,
      show (0x3800000000000000#64).toNat = 896 * 2 ^ 52 from rfl, Nat.shiftRight_eq_div_pow]
    unfold rndNat
    rw [ite_eq_right hc]
    have hq : A / 2 ^ 29 % 2 ≤ 1 := by omega
    generalize A / 2 ^ 29 % 2 = q at hq ⊢
    refine congrArg (· / 2 ^ 29) ?_
    omega

/-- The magnitude word of the largest finite binary32 as a binary64. -/
private theorem wordVal64_posMax : F64.wordVal 0x47efffffe0000000 = (Model.posMaxFinite fmt).toReal := by
  rw [posMax_eq]
  unfold F64.wordVal F64.wordAbs
  rw [ite_eq_right (by norm_num)]
  norm_num

/-- The magnitude of a finite binary64 is the value of its magnitude word. -/
private theorem abs_val64_eq {y : Binary64} (hy : F64.Fin64 y) :
    |F64.val y| = F64.wordVal (ExecFloat.Binary.toNatBits y % 2 ^ 63) := by
  rw [← F64.val_abs hy, F64.val_eq_wordVal (F64.abs_fin hy), F64.toNatBits_abs64]
  rw [F64.toNatBits_abs64]; omega

/-- The magnitude of a finite binary32 is the value of its magnitude word. -/
private theorem abs_val32_eq {x : Binary32} (hx : Fin32 x) :
    |val x| = wordVal (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
  rw [← val_abs hx, val_eq_wordVal (abs_fin hx), toNatBits_abs32]
  rw [toNatBits_abs32]; omega

set_option maxRecDepth 8000 in
/-- **`rndWF`**: on a finite binary64 up to the largest finite binary32, a finite binary32 at least
as close as `RN`, in any rounding mode (it has none). -/
theorem rndWF_spec {y : Binary64} (hy : F64.Fin64 y)
    (hr : |F64.val y| ≤ (Model.posMaxFinite fmt).toReal) :
    Fin32 (rndWF y) ∧
      |val (rndWF y) - F64.val y| ≤ |Model.roundAt fmt (F64.val y) - F64.val y| := by
  set n := ExecFloat.Binary.toNatBits y with hnd
  have hn : n < 2 ^ 64 := F64.toNatBits_lt64 y
  set A := n % 2 ^ 63 with hAd
  have hyA := abs_val64_eq hy
  rw [← hnd, ← hAd] at hyA
  have hA : A ≤ 0x47efffffe0000000 := by
    by_contra h
    have := F64.wordVal_lt (not_le.1 h)
    rw [wordVal64_posMax, ← hyA] at this
    linarith
  have hN := rndNat_near hA
  have hR31 : rndNat A < 2 ^ 31 := by have := hN.1; omega
  have hw := rndWB_toNat (BitVec.ofNat 64 n) (by rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn])
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn, ← hAd] at hw
  have hbits : ExecFloat.Binary.toNatBits (rndWF y) = rndNat A + n / 2 ^ 63 * 2 ^ 31 := by
    unfold rndWF; rw [← hnd, hw]
    exact bits_lt32 _ (by have : n / 2 ^ 63 ≤ 1 := by omega
                          omega)
  have hmag : ExecFloat.Binary.toNatBits (rndWF y) % 2 ^ 31 = rndNat A := by
    rw [hbits]; omega
  have hfin : Fin32 (rndWF y) := fin_of_magword (by rw [hmag]; exact hN.1)
  refine ⟨hfin, ?_⟩
  have hrA := abs_val32_eq hfin
  rw [hmag] at hrA
  have hle := near_le_round hN
  rcases Nat.lt_or_ge n (2 ^ 63) with hs | hs
  · have h0 := (F64.val_word_sign y hy).1 hs
    have h1 := (val_word_sign (rndWF y) hfin).1 (by rw [hbits]; omega)
    rw [abs_of_nonneg h0] at hyA
    rw [abs_of_nonneg h1] at hrA
    rw [hrA, hyA]; exact hle
  · have h0 := (F64.val_word_sign y hy).2.1 hs
    have h1 := (val_word_sign (rndWF y) hfin).2.1 (by rw [hbits]; omega)
    rw [abs_of_nonpos h0] at hyA
    rw [abs_of_nonpos h1] at hrA
    have ey : F64.val y = -F64.wordVal A := by linarith
    have er : val (rndWF y) = -wordVal (rndNat A) := by linarith
    rw [ey, er, Model.roundAt_neg, Model.IEEERoundingMode.negate_nearest]
    rw [show -wordVal (rndNat A) - -F64.wordVal A = -(wordVal (rndNat A) - F64.wordVal A) by ring,
      show -Model.roundAt fmt (F64.wordVal A) - -F64.wordVal A =
        -(Model.roundAt fmt (F64.wordVal A) - F64.wordVal A) by ring, abs_neg, abs_neg]
    exact hle

/-- **`rndWF` is faithful** for a binary64 within `2^-25` of `F`, relatively, up to the largest
finite binary32. -/
theorem rndWF_faithful {K : Binary64} {F : ℝ} (hK : F64.Fin64 K)
    (hr : |F64.val K| ≤ 16777215 * 2 ^ (104 : ℤ)) (hb : |F64.val K - F| ≤ 2 ^ (-25 : ℤ) * |F|) :
    Fin32 (rndWF K) ∧ |val (rndWF K) - F| ≤ ulp F := by
  obtain ⟨f, hw⟩ := rndWF_spec hK (by rw [posMax_eq]; exact hr)
  exact ⟨f, faithful_of_le hw (hb.trans (half_ulp_rel F))⟩

/-- A kernel within `2^-26` of `F ≥ 0` and below `2^128·(1 - 2^-21)`, rounded on the words: within an
ulp of `F`. -/
theorem rndWF_faithful_nonneg {K : Binary64} {F c : ℝ} (hK : F64.Fin64 K) (hF0 : 0 ≤ F)
    (hb : |F64.val K - F| ≤ c * F) (hc : c ≤ 1 / 2 ^ 26)
    (hhi : F64.val K ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21)) :
    Fin32 (rndWF K) ∧ |val (rndWF K) - F| ≤ ulp F := by
  have hcF : c * F ≤ F / 2 ^ 26 := by
    have := mul_le_mul_of_nonneg_right hc hF0; linarith only [this]
  have hlo := (abs_le.1 hb).1
  refine rndWF_faithful hK ?_ ?_
  · rw [abs_of_nonneg (by linarith only [hlo, hcF, hF0])]
    rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ 104 by norm_num]; linarith only [hhi]
  · rw [abs_of_nonneg hF0, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    linarith only [hb, hcF, hF0]

open Mathri.IR in
/-- The MathriIR of `rndWF`, raising underflow (`flag`) below `2^-126`: C's Annex F asks for it where
the result is below `2^-126` and inexact. -/
def rndWIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f32 :=
  .note (.rem "Round the double a to float on its bits (nearest, ties to even), in any") <|
  .note (.rem "rounding mode. A: |a|, E: exponent field, S: sign bit of the float.") <|
  .let_ "b" (.bits64 a)
  (.let_ "A" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.let_ "E" (.shr (v# 0) 52)
  (.let_ "S" (.shl (.shr (v# 2) 63) 31)
  (.ofBits (.ite (.ult (v# 1) (.word 897#64))
    (.note (.rem "Below 2^-126 (subnormal float): shift the significand X right by sh with") <|
     .note (.rem "round-half-even. Raises underflow.") <|
     .let_ "c" (.ite (.ult (v# 1) (.word 863#64)) (.word 863#64) (v# 1))
    (.let_ "X" (.isub (.iadd (v# 3) (.word 0x10000000000000#64)) (.shl (v# 2) 52))
    (.let_ "sh" (.isub (.word 926#64) (v# 1))
    (.flag .underflow (.f32 1) (.trunc (.iadd
      (.shrv (.iadd (.iadd (v# 1) (.isub (.shlv (.word 1#64) (.isub (v# 0) (.word 1#64)))
        (.word 1#64))) (.and (.shrv (v# 1) (v# 0)) (.word 1#64))) (v# 0)) (v# 3)))))))
    (.note (.rem "Normal: add half an ulp less one plus the odd bit, rebias, shift by 29.") <|
     .trunc (.iadd (.shr (.isub (.iadd (.iadd (v# 2) (.word 0xfffffff#64))
      (.and (.shr (v# 2) 29) (.word 1#64))) (.word 0x3800000000000000#64)) 29) (v# 0))))))))

open Mathri.IR in
set_option maxRecDepth 8000 in
theorem rndWIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (a : Exp Γ .f64)
    (ρ : Env Γ) : (rndWIR a).evalM m pool ρ = rndWF (a.evalM m pool ρ) := by
  simp only [rndWIR, Exp.evalM, Env.get]
  rfl

end Mathri.F32
