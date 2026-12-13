module

public import Mathri.F64.Mode
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Division
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Packing.Upward
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Packing.Downward
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Packing.Internal
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.Executable
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.RoundedReal
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.Quotient
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rounded
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Positive
import Mathri.F64.EFT

@[expose] public section

/-!
# Division in any rounding mode

FloatLib proves `div` correct (finite, value `roundAt` of the quotient) in round-to-nearest only;
in the directed modes it gives one-sided bounds. This module proves the equality in every mode, by
matching the branches of the directed rational rounder (`roundRatMagnitudeDirectedScaled`) with
the floor and ceiling of the scaled mantissa.
-/

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib
open Mathri.IR (Mode)

section Rat

open Model Model.Packing.Internal

variable (F : FloatFormat)

local notation "fl" => Numerics.RationalBinary.floorLog2
local notation "sc" => Numerics.RationalBinary.scaleByPowerOfTwo

/-- Rounding a positive scaled rational down or up on the grid of `F`: the floor or ceiling of
its scaled mantissa at the canonical exponent. -/
private theorem roundAt_ratMag (up : Bool) (n d : ℕ) (e : ℤ) (hn : n ≠ 0) (hd : d ≠ 0) :
    roundAt F (scaledRatToReal n d e) (if up then .up else .down) =
      (roundQuotDirected up (sc n d (e - fexpOf F (fl n d + e + 1))).1
          (sc n d (e - fexpOf F (fl n d + e + 1))).2 : ℝ) *
        Model.bpow (fexpOf F (fl n d + e + 1)) := by
  have hsign : signedScaledRatToReal false n d e = scaledRatToReal n d e := by
    simp [signedScaledRatToReal]
  have hs := scaledMantissa_signedScaledRatToReal F false n d e
  have hc := cexp_signedScaledRatToReal F false n d e hn hd
  simp only [Bool.false_eq_true, ite_false, hsign] at hs hc
  set s := sc n d (e - fexpOf F (fl n d + e + 1))
  cases up
  · have hm : floorRound (scaledMantissa Numerics.binaryRadix (fexpOf F)
        (scaledRatToReal n d e)) = ((s.1 / s.2 : ℕ) : ℤ) := by
      rw [hs]; unfold floorRound
      rw [Int.floor_div_natCast, Int.floor_natCast]; push_cast; rfl
    change round (β := Numerics.binaryRadix) (fexp := fexpOf F) floorRound _ = _
    rw [round_eq_toReal_of_scaled_round_eq floorRound _ _ hm, hc]
    simp [roundQuotDirected, FloatLib.Floats.Formats.Flocq.toReal, Model.bpow]
    left; norm_cast
  · have hm : ceilRound (scaledMantissa Numerics.binaryRadix (fexpOf F)
        (scaledRatToReal n d e)) = Int.ofNat (Numerics.roundQuotient .up s.1 s.2) := by
      rw [hs]; unfold ceilRound; exact ceil_div_eq_roundQuotient_up _ _
    change round (β := Numerics.binaryRadix) (fexp := fexpOf F) ceilRound _ = _
    rw [round_eq_toReal_of_scaled_round_eq ceilRound _ _ hm, hc]
    simp [roundQuotDirected, FloatLib.Floats.Formats.Flocq.toReal, Model.bpow]

private theorem fexpOf_sub (n d : ℕ) (e : ℤ) (h : fl n d + e < F.minNormalExponent) :
    fexpOf F (fl n d + e + 1) = F.minSubnormalExponent ∧
      e - fexpOf F (fl n d + e + 1) = e + Int.ofNat (FloatFormat.subnormalAlignExp F) := by
  have h1 := fexpOf_total_eq_minSubnormal F _ h
  have h2 := subnormalAlignExp_add_minSubnormalExponent F
  exact ⟨h1, by rw [h1]; omega⟩

private theorem fexpOf_norm (n d : ℕ) (e : ℤ) (h : F.minNormalExponent ≤ fl n d + e) :
    fexpOf F (fl n d + e + 1) = fl n d + e - Int.ofNat F.fracWidth ∧
      e - fexpOf F (fl n d + e + 1) = Int.ofNat F.fracWidth - fl n d := by
  have h1 := fexpOf_total_eq_normal F _ h
  exact ⟨h1, by rw [h1]; omega⟩

/-- Below the least subnormal exponent, the scaled quotient at the subnormal spacing is in
`(0, 1)`. -/
private theorem tiny_scaled (n d : ℕ) (e : ℤ) (hn : n ≠ 0) (hd : d ≠ 0)
    (h : fl n d + e < F.minSubnormalExponent) :
    (sc n d (e - F.minSubnormalExponent)).1 ≠ 0 ∧
      (sc n d (e - F.minSubnormalExponent)).1 < (sc n d (e - F.minSubnormalExponent)).2 := by
  set s := sc n d (e - F.minSubnormalExponent)
  have hr : (s.1 : ℝ) / s.2 = scaledRatToReal n d e * Model.bpow (-F.minSubnormalExponent) := by
    rw [scaleByPowerOfTwo_real, scaledRatToReal_mul_bpow]; rfl
  have hb := scaledRatToReal_floorLog2_bounds n d e hn hd
  have hp := scaledRatToReal_pos n d e hn hd
  have hq : Model.bpow (fl n d + e + 1) * Model.bpow (-F.minSubnormalExponent) ≤ 1 := by
    rw [← bpow_add, ← bpow_zero]; exact bpow_le_bpow_of_le (by omega)
  have hpos : 0 < (s.1 : ℝ) / s.2 := by rw [hr]; exact mul_pos hp (bpow_pos _)
  have hlt : (s.1 : ℝ) / s.2 < 1 := by
    rw [hr]; exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hb.2 (bpow_pos _)) hq
  have h2 : (0 : ℝ) < s.2 := by
    rcases Nat.eq_zero_or_pos s.2 with h0 | h0
    · rw [h0] at hpos; simp at hpos
    · exact_mod_cast h0
  have h1 : (0 : ℝ) < s.1 := by
    by_contra hc; replace hc := not_lt.mp hc
    exact absurd hpos (not_lt.mpr (div_nonpos_of_nonpos_of_nonneg hc h2.le))
  rw [div_lt_one h2] at hlt
  exact ⟨by exact_mod_cast h1.ne', by exact_mod_cast hlt⟩

/-- Positive rounding toward zero is finite and is the grid rounding down. -/
private theorem ratMag_down (hF : F.isIEEE = true) (n d : ℕ) (e : ℤ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hmax : fl n d + e ≤ F.maxNormalExponent) :
    isFinite (roundRatMagnitudeDirectedScaled F false false n d e) = true ∧
      toReal (roundRatMagnitudeDirectedScaled F false false n d e) =
        roundAt F (scaledRatToReal n d e) .down := by
  have hR := roundAt_ratMag F false n d e hn hd
  simp only [Bool.false_eq_true, ite_false] at hR
  rw [hR]
  by_cases hu : fl n d + e < F.minSubnormalExponent
  · have hround : roundRatMagnitudeDirectedScaled F false false n d e = zero F false := by
      simpa using roundRatMagnitudeDirectedScaled_pos_eq_underflow F false n d e hn hd hu
    obtain ⟨hT, -⟩ := fexpOf_sub F n d e
      (hu.trans (minSubnormalExponent_lt_minNormalExponent F))
    obtain ⟨h1, h2⟩ := tiny_scaled F n d e hn hd hu
    rw [hround, hT, KernelPath.roundQuotDirected_tiny false h1 h2]
    exact ⟨isFinite_eq_true_of_isZero_eq_true _ (isZero_zero F false), by simp⟩
  replace hu := not_lt.mp hu
  by_cases hs : fl n d + e < F.minNormalExponent
  · have hpos := (roundQuotDirected_subnormal_bounds F false n d e hn hd hu hs).1
    have hlt := roundQuotDirected_false_subnormal_lt_pow2 F n d e hn hd hs
    have hround := roundRatMagnitudeDirectedScaled_pos_eq_subnormal_down F n d e hn hd hu hs
    dsimp only at hpos hlt hround
    have hvalue := toReal_roundSubnormalDown F _ hlt
    rw [ite_eq_right (Nat.one_le_iff_ne_zero.mp hpos)] at hvalue
    obtain ⟨hT, hE⟩ := fexpOf_sub F n d e hs
    rw [hround, hE, hT]
    exact ⟨isFinite_ofFields_subnormal F hF _, hvalue⟩
  · replace hs := not_lt.mp hs
    have hbounds := roundQuotDirected_normal_bounds F false n d hn hd
    have hlt := roundQuotDirected_false_normal_lt_pow2_succ F n d hn hd
    have hround := roundRatMagnitudeDirectedScaled_pos_eq_normal_down F n d e hF hn hd hs hmax
    dsimp only at hbounds hlt hround
    obtain ⟨hT, hE⟩ := fexpOf_norm F n d e hs
    rw [hround, hE, hT]
    refine ⟨Directed.Internal.isFinite_ofFields_normalized F hF _ _ hmax, ?_⟩
    exact toReal_ofFields_normalized F _ _ hbounds.1 hlt hs hmax
      (Directed.Internal.isFinite_ofFields_normalized F hF _ _ hmax)

/-- Positive rounding away from zero of a magnitude at most the largest finite value is finite
and is the grid rounding up. -/
private theorem ratMag_up (hF : F.isIEEE = true) (n d : ℕ) (e : ℤ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hq : scaledRatToReal n d e ≤ toReal (posMaxFinite F)) :
    isFinite (roundRatMagnitudeDirectedScaled F true false n d e) = true ∧
      toReal (roundRatMagnitudeDirectedScaled F true false n d e) =
        roundAt F (scaledRatToReal n d e) .up := by
  have hb := scaledRatToReal_floorLog2_bounds n d e hn hd
  have hmax : fl n d + e ≤ F.maxNormalExponent := by
    by_contra hc
    have h1 : Model.bpow (F.maxNormalExponent + 1) ≤ Model.bpow (fl n d + e) :=
      bpow_le_bpow_of_le (by omega)
    linarith only [h1, hb.1, hq, toReal_posMaxFinite_lt_bpow F]
  have hR := roundAt_ratMag F true n d e hn hd
  simp only [ite_true] at hR
  have hle : roundAt F (scaledRatToReal n d e) .up ≤ toReal (posMaxFinite F) := by
    change round (β := Numerics.binaryRadix) (fexp := fexpOf F) ceilRound _ ≤ _
    exact round_le_generic ceilRound
      (toReal_genericFormat_of_isFinite _ (isFinite_posMaxFinite F)) hq
  rw [hR] at hle ⊢
  by_cases hu : fl n d + e < F.minSubnormalExponent
  · have hround : roundRatMagnitudeDirectedScaled F true false n d e = posMinSubnormal F := by
      simpa using roundRatMagnitudeDirectedScaled_pos_eq_underflow F true n d e hn hd hu
    obtain ⟨hT, -⟩ := fexpOf_sub F n d e
      (hu.trans (minSubnormalExponent_lt_minNormalExponent F))
    obtain ⟨h1, h2⟩ := tiny_scaled F n d e hn hd hu
    rw [hround, hT, KernelPath.roundQuotDirected_tiny true h1 h2]
    exact ⟨isFinite_posMinSubnormal F, by simp⟩
  replace hu := not_lt.mp hu
  by_cases hs : fl n d + e < F.minNormalExponent
  · have hbd := roundQuotDirected_subnormal_bounds F true n d e hn hd hu hs
    have hround := roundRatMagnitudeDirectedScaled_pos_eq_subnormal_up F n d e hn hd hu hs
    dsimp only at hbd hround
    have hvalue := toReal_roundSubnormalUp F _ (Nat.one_le_iff_ne_zero.mp hbd.1) hbd.2
    rw [ite_eq_right_iff.mpr (fun h => absurd h (Nat.one_le_iff_ne_zero.mp hbd.1))] at hvalue
    obtain ⟨hT, hE⟩ := fexpOf_sub F n d e hs
    rw [hround, hE, hT]
    refine ⟨?_, hvalue⟩
    split_ifs
    · exact isFinite_ofFields_minNormal F
    · exact isFinite_ofFields_subnormal F hF _
  replace hs := not_lt.mp hs
  have hbounds := roundQuotDirected_normal_bounds F true n d hn hd
  obtain ⟨hT, hE⟩ := fexpOf_norm F n d e hs
  dsimp only at hbounds
  rw [hE, hT] at hle ⊢
  by_cases hc : roundQuotDirected true (sc n d (Int.ofNat F.fracWidth - fl n d)).1
      (sc n d (Int.ofNat F.fracWidth - fl n d)).2 = pow2 (F.fracWidth + 1)
  · have hcm : fl n d + e + 1 ≤ F.maxNormalExponent := by
      by_contra hcm
      have hv : ((pow2 (F.fracWidth + 1) : ℕ) : ℝ) *
          Model.bpow (fl n d + e - Int.ofNat F.fracWidth) = Model.bpow (fl n d + e + 1) := by
        rw [← bpow_ofNat, ← bpow_add]; congr 1; simp only [Int.ofNat_eq_natCast]; push_cast; ring
      have h1 : Model.bpow (F.maxNormalExponent + 1) ≤ Model.bpow (fl n d + e + 1) :=
        bpow_le_bpow_of_le (by omega)
      rw [hc, hv] at hle
      linarith only [hle, h1, toReal_posMaxFinite_lt_bpow F]
    have hround := roundRatMagnitudeDirectedScaled_pos_eq_normal_up_carry F n d e hn hd hs hc hcm
    have hfin := Directed.Internal.isFinite_ofFields_normalized F hF (pow2 F.fracWidth)
      (fl n d + e + 1) hcm
    have hv := toReal_ofFields_normalized F (pow2 F.fracWidth) (fl n d + e + 1) le_rfl
      (by rw [pow2_eq_two_pow, pow2_eq_two_pow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega)) (by omega) hcm hfin
    rw [Nat.sub_self] at hfin hv
    rw [hround, hc]
    refine ⟨hfin, ?_⟩
    rw [hv, Directed.Internal.normalizationCarry_value]
  · have hlt := lt_of_le_of_ne hbounds.2 hc
    have hround := roundRatMagnitudeDirectedScaled_pos_eq_normal_up_no_carry F n d e hF hn hd hs
      hmax hc
    dsimp only at hround
    rw [hround]
    refine ⟨Directed.Internal.isFinite_ofFields_normalized F hF _ _ hmax, ?_⟩
    exact toReal_ofFields_normalized F _ _ hbounds.1 hlt hs hmax
      (Directed.Internal.isFinite_ofFields_normalized F hF _ _ hmax)

private theorem ratMag (hF : F.isIEEE = true) (b : Bool) (n d : ℕ) (e : ℤ) (hn : n ≠ 0) (hd : d ≠ 0)
    (hq : scaledRatToReal n d e ≤ toReal (posMaxFinite F)) :
    isFinite (roundRatMagnitudeDirectedScaled F b false n d e) = true ∧
      toReal (roundRatMagnitudeDirectedScaled F b false n d e) =
        roundAt F (scaledRatToReal n d e) (if b then .up else .down) := by
  cases b
  · have hb := scaledRatToReal_floorLog2_bounds n d e hn hd
    have hmax : fl n d + e ≤ F.maxNormalExponent := by
      by_contra hc
      have h1 : Model.bpow (F.maxNormalExponent + 1) ≤ Model.bpow (fl n d + e) :=
        bpow_le_bpow_of_le (by omega)
      linarith only [h1, hb.1, hq, toReal_posMaxFinite_lt_bpow F]
    exact ratMag_down F hF n d e hn hd hmax
  · exact ratMag_up F hF n d e hn hd hq

private theorem smant (n d : ℕ) (e : ℤ) :
    scaledMantissa Numerics.binaryRadix (fexpOf F) (scaledRatToReal n d e) =
      ((sc n d (e - fexpOf F (fl n d + e + 1))).1 : ℝ) /
        (sc n d (e - fexpOf F (fl n d + e + 1))).2 := by
  have hsign : signedScaledRatToReal false n d e = scaledRatToReal n d e := by
    simp [signedScaledRatToReal]
  have hs := scaledMantissa_signedScaledRatToReal F false n d e
  simpa only [Bool.false_eq_true, ite_false, hsign] using hs

private theorem half_iff (a b : ℕ) (hb : 0 < b) :
    (2 * (a % b) == b) = true ↔ Int.fract ((a : ℝ) / b) = 1 / 2 := by
  rw [Int.fract_div_natCast_eq_div_natCast_mod, beq_iff_eq]
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [div_eq_iff hb'.ne']
  constructor
  · intro h
    have h' : (b : ℝ) = 2 * ((a % b : ℕ) : ℝ) := by exact_mod_cast h.symm
    linarith only [h']
  · intro h
    have h2 : ((2 * (a % b) : ℕ) : ℝ) = b := by push_cast; linarith only [h]
    exact_mod_cast h2

/-- The rational tie test is the tie of the scaled mantissa. -/
private theorem tie_iff (n d : ℕ) (e : ℤ) (hn : n ≠ 0) (hd : d ≠ 0) :
    rationalIsGridTieScaled F n d e = true ↔
      Int.fract (scaledMantissa Numerics.binaryRadix (fexpOf F) (scaledRatToReal n d e)) =
        1 / 2 := by
  rw [smant]
  set s := sc n d (e - fexpOf F (fl n d + e + 1)) with hsdef
  have hr : (s.1 : ℝ) / s.2 = scaledRatToReal n d e * Model.bpow (-fexpOf F (fl n d + e + 1)) := by
    rw [scaleByPowerOfTwo_real, scaledRatToReal_mul_bpow]; rfl
  have hp := scaledRatToReal_pos n d e hn hd
  have hpos : 0 < (s.1 : ℝ) / s.2 := by rw [hr]; exact mul_pos hp (bpow_pos _)
  have h2 : 0 < s.2 := by
    rcases Nat.eq_zero_or_pos s.2 with h0 | h0
    · rw [h0] at hpos; simp at hpos
    · exact h0
  unfold rationalIsGridTieScaled
  have hnd : (d == 0 || n == 0) = false := by simp [hn, hd]
  rw [hnd]
  simp only [Bool.false_eq_true, ite_false]
  by_cases h1 : fl n d + e + 1 < F.minSubnormalExponent
  · simp only [h1, ↓reduceIte]
    simp only [Bool.false_eq_true, false_iff]
    obtain ⟨hT, -⟩ := fexpOf_sub F n d e
      (by have := minSubnormalExponent_lt_minNormalExponent F; omega)
    have hb := scaledRatToReal_floorLog2_bounds n d e hn hd
    have hq : Model.bpow (fl n d + e + 1) * Model.bpow (-F.minSubnormalExponent) ≤ 1 / 2 := by
      rw [← bpow_add, one_div, ← bpow_neg_one]; exact bpow_le_bpow_of_le (by omega)
    have hlt : (s.1 : ℝ) / s.2 < 1 / 2 := by
      rw [hr, hT]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_right hb.2 (bpow_pos _)) hq
    rw [Int.fract_eq_self.mpr ⟨hpos.le, by linarith only [hlt]⟩]
    exact hlt.ne
  · simp only [h1, ↓reduceIte]
    by_cases h3 : fl n d + e < F.minNormalExponent
    · obtain ⟨-, hE⟩ := fexpOf_sub F n d e h3
      simp only [h3, ↓reduceIte]
      rw [show e + Int.ofNat (F.exponentBias + F.fracWidth - 1) =
        e - fexpOf F (fl n d + e + 1) from hE.symm, ← hsdef]
      exact half_iff _ _ h2
    · obtain ⟨-, hE⟩ := fexpOf_norm F n d e (not_lt.mp h3)
      simp only [h3, ↓reduceIte]
      rw [← hE, ← hsdef]
      exact half_iff _ _ h2

/-- Directed rational rounding of a positive magnitude at most the largest finite value is
finite and is its grid rounding, in every mode. -/
private theorem ratPos (hF : F.isIEEE = true) (m : IEEERoundingMode) (n d : ℕ) (e : ℤ) (hn : n ≠ 0)
    (hd : d ≠ 0) (hq : scaledRatToReal n d e ≤ toReal (posMaxFinite F)) :
    isFinite (Internal.Directed.roundRatScaled F m false n d e) = true ∧
      toReal (Internal.Directed.roundRatScaled F m false n d e) =
        roundAt F (scaledRatToReal n d e) m := by
  have hsign : signedScaledRatToReal false n d e = scaledRatToReal n d e := by
    simp [signedScaledRatToReal]
  have h0 := scaledRatToReal_nonneg n d e
  have hnear : isFinite (roundRatScaled F false n d e) = true ∧
      toReal (roundRatScaled F false n d e) = roundAt F (scaledRatToReal n d e) .nearest := by
    have hfin := isFinite_roundRatScaled_of_abs_le_posMaxFinite F false n d e hF hd
      (by rw [abs_signedScaledRatToReal]; exact hq)
    exact ⟨hfin, by rw [toReal_roundRatScaled_eq_roundAt F false n d e hF hfin, hsign]⟩
  have hdir (m' : IEEERoundingMode) (h1 : m' ≠ .nearest) (h2 : m' ≠ .nearestAway) :
      isFinite (roundRatMagnitudeDirectedScaled F (m'.roundsAwayFromZero false) false n d e)
          = true ∧
        toReal (roundRatMagnitudeDirectedScaled F (m'.roundsAwayFromZero false) false n d e) =
          roundAt F (scaledRatToReal n d e) m' := by
    rw [roundAt_of_nonneg F h1 h2 h0]
    generalize m'.roundsAwayFromZero false = b
    cases b
    · exact ratMag F hF false n d e hn hd hq
    · exact ratMag F hF true n d e hn hd hq
  cases m with
  | nearest => exact hnear
  | towardZero => exact hdir .towardZero (by decide) (by decide)
  | up => exact hdir .up (by decide) (by decide)
  | down => exact hdir .down (by decide) (by decide)
  | away => exact hdir .away (by decide) (by decide)
  | nearestAway =>
    change isFinite (roundRatNearestAwayScaled F false n d e) = true ∧
      toReal (roundRatNearestAwayScaled F false n d e) = _
    unfold roundRatNearestAwayScaled
    by_cases ht : rationalIsGridTieScaled F n d e = true
    · simp only [ht, ↓reduceIte]
      have hr : roundAt F (scaledRatToReal n d e) .nearestAway =
          roundAt F (scaledRatToReal n d e) .away := by
        change round (β := Numerics.binaryRadix) (fexp := fexpOf F)
          (nearestChoice nearestAwayChoice) _ = round (β := Numerics.binaryRadix)
          (fexp := fexpOf F) awayRound _
        exact round_congr (nearestChoice_tieAway_eq_awayRound_of_fract_eq_half
          ((tie_iff F n d e hn hd).mp ht))
      rw [hr]; exact hdir .away (by decide) (by decide)
    · simp only [ht, ↓reduceIte, Bool.false_eq_true]
      have hr : roundAt F (scaledRatToReal n d e) .nearestAway =
          roundAt F (scaledRatToReal n d e) .nearest := by
        change round (β := Numerics.binaryRadix) (fexp := fexpOf F)
          (nearestChoice nearestAwayChoice) _ = round (β := Numerics.binaryRadix)
          (fexp := fexpOf F) nearestEven _
        apply round_congr
        rw [← nearestChoice_even_eq]
        exact nearestChoice_eq_of_fract_ne_half _ _ (fun h => ht ((tie_iff F n d e hn hd).mpr h))
      rw [hr]; exact hnear

private theorem ratNeg (hF : F.isIEEE = true) (m : IEEERoundingMode) (n d : ℕ) (e : ℤ) (hd : d ≠ 0) :
    Internal.Directed.roundRatScaled F m true n d e =
      neg (Internal.Directed.roundRatScaled F m.negate false n d e) := by
  cases m with
  | nearest => exact roundRatScaled_true_eq_neg_false F n d e hF hd
  | towardZero => exact roundRatMagnitudeDirectedScaled_neg F false n d e hF hd
  | up => exact roundRatMagnitudeDirectedScaled_neg F false n d e hF hd
  | down => exact roundRatMagnitudeDirectedScaled_neg F true n d e hF hd
  | away => exact roundRatMagnitudeDirectedScaled_neg F true n d e hF hd
  | nearestAway =>
    change roundRatNearestAwayScaled F true n d e = neg (roundRatNearestAwayScaled F false n d e)
    unfold roundRatNearestAwayScaled
    split_ifs
    · exact roundRatMagnitudeDirectedScaled_neg F true n d e hF hd
    · exact roundRatScaled_true_eq_neg_false F n d e hF hd

/-- Directed rational rounding of a signed rational of magnitude at most the largest finite
value is finite and is its grid rounding, in every mode. -/
private theorem ratSigned (hF : F.isIEEE = true) (m : IEEERoundingMode) (sign : Bool) (n d : ℕ) (e : ℤ)
    (hd : d ≠ 0) (hq : scaledRatToReal n d e ≤ toReal (posMaxFinite F)) :
    isFinite (Internal.Directed.roundRatScaled F m sign n d e) = true ∧
      toReal (Internal.Directed.roundRatScaled F m sign n d e) =
        roundAt F (signedScaledRatToReal sign n d e) m := by
  by_cases hn : n = 0
  · subst hn
    have hz : Internal.Directed.roundRatScaled F m sign 0 d e = zero F sign := by
      cases m <;> simp [Internal.Directed.roundRatScaled, roundRatNearestAwayScaled,
        rationalIsGridTieScaled, roundRatMagnitudeDirectedScaled, hd]
    have hv : signedScaledRatToReal sign 0 d e = 0 := by
      cases sign <;> simp [signedScaledRatToReal, scaledRatToReal]
    rw [hz, hv, roundAt_of_genericFormat F genericRepresentable_zero m]
    exact ⟨isFinite_eq_true_of_isZero_eq_true _ (isZero_zero F sign), toReal_zero F sign⟩
  cases sign
  · have hsign : signedScaledRatToReal false n d e = scaledRatToReal n d e := by
      simp [signedScaledRatToReal]
    rw [hsign]; exact ratPos F hF m n d e hn hd hq
  · have hsign : signedScaledRatToReal true n d e = -scaledRatToReal n d e := by
      simp [signedScaledRatToReal]
    obtain ⟨hf, hv⟩ := ratPos F hF m.negate n d e hn hd hq
    rw [hsign, ratNeg F hF m n d e hd, roundAt_neg F _ m, isFinite_neg, toReal_neg _ hf, hv]
    exact ⟨hf, rfl⟩

/-- Division of finite values by a nonzero value, with a quotient of magnitude at most the
largest finite value, is finite and is the grid rounding of the quotient, in every mode. -/
private theorem div_finite_roundAtM (hF : F.isIEEE = true) {x y : Model F} (m : IEEERoundingMode)
    (hx : isFinite x = true) (hy : isFinite y = true) (hy0 : toReal y ≠ 0)
    (hbound : |toReal x / toReal y| ≤ toReal (posMaxFinite F)) :
    isFinite (div x y (mode := m)) = true ∧
      toReal (div x y (mode := m)) = roundAt F (toReal x / toReal y) m := by
  have hz : isZero y = false := by
    cases h : isZero y
    · rfl
    · exact absurd (toReal_eq_zero_of_isZero y h) hy0
  by_cases hm : m = .nearest
  · subst hm
    exact ⟨isFinite_div_of_abs_div_le_posMaxFinite x y hF hx hy hz hbound,
      toReal_div_eq_roundAt_of_abs_div_le_posMaxFinite x y hF hx hy hz hbound⟩
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  have hq := signedScaledRatToReal_of_toDyadic?_some hdx hdy
  rw [div_eq_of_toDyadic?_some m hm hdx hdy hz, ← hq]
  refine ratSigned F hF m _ _ _ _ (significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hdy hz)
    ?_
  rw [← abs_signedScaledRatToReal (Bool.xor dx.negative dy.negative), hq]
  exact hbound

end Rat

section

variable (m : Mode) {a b : Binary64}

/-- Binary64 division in the mode `m`: finite, the rounding in `m` of the exact quotient. -/
theorem divM_spec (ha : Fin64 a) (hb : Fin64 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.div a b m) ∧
      val (ExecFloat.Binary.div a b m) = Model.roundAt fmt (val a / val b) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_div]
  exact div_finite_roundAtM fmt fmt_ieee m ha hb hb0 (hr.trans big_le_posMax)

theorem divM_err (ha : Fin64 a) (hb : Fin64 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.div a b m) ∧
      |val (ExecFloat.Binary.div a b m) - val a / val b| ≤ 2 * u * |val a / val b| + 2 * η := by
  obtain ⟨f, v⟩ := divM_spec m ha hb hb0 hr
  exact ⟨f, by rw [v]; exact roundAtM_err m _⟩

/-- Binary64 division in the mode `m`, a quotient in the normal range: within `2u·|z|` of it. -/
theorem divM_relErr (ha : Fin64 a) (hb : Fin64 b) (hb0 : val b ≠ 0)
    (hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val a / val b|) (hr : |val a / val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.div a b m) ∧
      |val (ExecFloat.Binary.div a b m) - val a / val b| ≤ 2 * u * |val a / val b| := by
  obtain ⟨f, v⟩ := divM_spec m ha hb hb0 hr
  exact ⟨f, by rw [v]; exact roundAtM_relErr m hlo⟩

/-- A rounded quotient of nonnegative numbers is nonnegative. -/
theorem divM_nonneg (ha : Fin64 a) (hb : Fin64 b) (ha0 : 0 ≤ val a)
    (hb0 : 0 < val b) (hr : |val a / val b| ≤ 2 ^ (1023 : ℤ)) :
    0 ≤ val (div64M m a b) := by
  obtain ⟨-, v⟩ := divM_spec m ha hb hb0.ne' hr
  rw [v, ← roundAtM_of_onGrid m onGrid_zero]
  exact Model.roundAt_mono fmt (div_nonneg ha0 hb0.le) m

/-- A rounded quotient of a zero is zero. -/
theorem divM_zero (ha : Fin64 a) (hb : Fin64 b) (ha0 : val a = 0)
    (hb0 : val b ≠ 0) : Fin64 (div64M m a b) ∧ val (div64M m a b) = 0 := by
  obtain ⟨f, v⟩ := divM_spec m ha hb hb0 (by rw [ha0, zero_div, abs_zero]; positivity)
  rw [ha0, zero_div, roundAtM_of_onGrid m onGrid_zero] at v
  exact ⟨f, v⟩

end

end Mathri.F64
