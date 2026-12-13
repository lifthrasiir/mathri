/-
Binary64 operations in any rounding mode that `Mathri.F64.Mode` does not cover: the conversion of
an integer below `2^53` is exact (`cvt64M_exact`), and division: a quotient `z` of finite operands with
`2^-1000 ≤ |z| ≤ 2^1000` gives a finite result within `2u·|z|` of `z` (`divM_relErr`).

FloatLib proves the directed division one-sided only (`Model.toEReal_div_down_le`); this module
bounds both sides from the packing of the directed rational rounding in the normal range: the
mantissa `R` is the floor or the ceiling of the scaled quotient `s ∈ [2^52, 2^53)`, so
`|R - s| ≤ 1`, one unit in the last place.
-/
import Mathri.F64.Mode

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

namespace DivM

open Model

theorem bpow_eq (e : ℤ) : Model.bpow e = (2 : ℝ) ^ e := by
  show Formats.Flocq.bpow binaryRadix e = _
  simp [Formats.Flocq.bpow, Radix.toReal, binaryRadix]

/-- The positive directed rounding of a scaled rational in the normal range, within one unit in
the last place. -/
theorem mag_err (up : Bool) {n d : ℕ} {e : ℤ} (hn : n ≠ 0) (hd : d ≠ 0)
    (hlo : -1000 ≤ RationalBinary.floorLog2 n d + e)
    (hhi : RationalBinary.floorLog2 n d + e ≤ 1000) :
    isFinite (roundRatMagnitudeDirectedScaled fmt up false n d e) = true ∧
      |toReal (roundRatMagnitudeDirectedScaled fmt up false n d e) - scaledRatToReal n d e| ≤
        2 ^ (-52 : ℤ) * scaledRatToReal n d e := by
  have hfw : fmt.fracWidth = 52 := fmt_frac
  have hminN : fmt.minNormalExponent = -1022 := by decide
  have hmaxN : fmt.maxNormalExponent = 1023 := by decide
  set F := RationalBinary.floorLog2 n d with hF
  set sc := RationalBinary.scaleByPowerOfTwo n d (Int.ofNat fmt.fracWidth - F) with hsc
  have hb := scaleByPowerOfTwo_normal_bounds fmt n d hn hd
  simp only [← hF, ← hsc] at hb
  have hq : scaledRatToReal n d e = (sc.1 : ℝ) / sc.2 * bpow (F + e - Int.ofNat fmt.fracWidth) := by
    rw [hsc, scaleByPowerOfTwo_real, ← scaledRatToReal_normal_grid fmt n d F e]
  have hp52 : ((pow2 fmt.fracWidth : ℕ) : ℝ) = 2 ^ 52 := by rw [pow2_eq_two_pow, hfw]; norm_num
  have hp53 : ((pow2 (fmt.fracWidth + 1) : ℕ) : ℝ) = 2 ^ 53 := by
    rw [pow2_eq_two_pow, hfw]; norm_num
  rw [hp52, hp53] at hb
  have hd2 : sc.2 ≠ 0 := by
    intro h; rw [h, Nat.cast_zero, div_zero] at hb; linarith [hb.1]
  set s := (sc.1 : ℝ) / sc.2 with hs
  set B := bpow (F + e - Int.ofNat fmt.fracWidth) with hB
  have hB0 : 0 < B := bpow_pos _
  -- the error at a mantissa `R` with `|R - s| ≤ 1`
  have key : ∀ R : ℝ, |R - s| ≤ 1 → |R * B - scaledRatToReal n d e| ≤
      2 ^ (-52 : ℤ) * scaledRatToReal n d e := by
    intro R hR
    rw [hq, ← sub_mul, abs_mul, abs_of_pos hB0]
    have : (1 : ℝ) * B ≤ 2 ^ (-52 : ℤ) * (s * B) := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hB0.le
      rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num]
      linarith [hb.1]
    nlinarith
  have hnorm : fmt.minNormalExponent ≤ F + e := by rw [hminN]; omega
  have hmax : F + e ≤ fmt.maxNormalExponent := by rw [hmaxN]; omega
  cases up with
  | false =>
    have h := roundRatMagnitudeDirectedScaled_pos_eq_normal_down fmt n d e fmt_ieee hn hd hnorm hmax
    simp only [← hF, ← hsc] at h
    rw [h]
    have hR := roundQuotDirected_normal_bounds fmt false n d hn hd
    have hlt := roundQuotDirected_false_normal_lt_pow2_succ fmt n d hn hd
    simp only [← hF, ← hsc] at hR hlt
    have hfin := Directed.Internal.isFinite_ofFields_normalized fmt fmt_ieee
      (roundQuotDirected false sc.1 sc.2) (F + e) hmax
    refine ⟨hfin, ?_⟩
    rw [toReal_ofFields_normalized fmt _ _ hR.1 hlt hnorm hmax hfin]
    rw [show (F + e - Int.ofNat fmt.fracWidth) = F + e - Int.ofNat fmt.fracWidth from rfl, ← hB]
    apply key
    have h1 := natCast_roundQuotDirected_false_le sc.1 sc.2
    have h2 : (sc.1 : ℝ) / sc.2 < (roundQuotDirected false sc.1 sc.2 : ℝ) + 1 := by
      have hp : (0 : ℝ) < sc.2 := by exact_mod_cast Nat.pos_of_ne_zero hd2
      rw [div_lt_iff₀ hp]
      have := Nat.lt_div_mul_add (a := sc.1) (Nat.pos_of_ne_zero hd2)
      have : (sc.1 : ℝ) < (sc.1 / sc.2 : ℕ) * sc.2 + sc.2 := by exact_mod_cast this
      simp only [roundQuotDirected, Bool.false_eq_true, ite_false]
      linarith
    rw [abs_le]; constructor <;> linarith
  | true =>
    have h1 := le_natCast_roundQuotDirected_true sc.1 sc.2
    have h2 : (roundQuotDirected true sc.1 sc.2 : ℝ) ≤ (sc.1 : ℝ) / sc.2 + 1 := by
      have a := roundQuotient_up_le_div_add_one sc.1 sc.2
      have b : ((sc.1 / sc.2 : ℕ) : ℝ) ≤ (sc.1 : ℝ) / sc.2 := Nat.cast_div_le
      have : ((roundQuotient .up sc.1 sc.2 : ℕ) : ℝ) ≤ (sc.1 / sc.2 : ℕ) + 1 := by
        exact_mod_cast a
      simp only [roundQuotDirected, ite_true]
      linarith
    have hR := roundQuotDirected_normal_bounds fmt true n d hn hd
    simp only [← hF, ← hsc] at hR
    by_cases hc : roundQuotDirected true sc.1 sc.2 = pow2 (fmt.fracWidth + 1)
    · have h := roundRatMagnitudeDirectedScaled_pos_eq_normal_up_carry fmt n d e hn hd hnorm
        (by simp only [← hF, ← hsc]; exact hc) (by rw [hmaxN]; omega)
      simp only [← hF] at h
      rw [h]
      have hmax1 : F + e + 1 ≤ fmt.maxNormalExponent := by rw [hmaxN]; omega
      have hfin0 := Directed.Internal.isFinite_ofFields_normalized fmt fmt_ieee
        (pow2 fmt.fracWidth) (F + e + 1) hmax1
      rw [Nat.sub_self] at hfin0
      refine ⟨hfin0, ?_⟩
      have hv := toReal_ofFields_normalized fmt (pow2 fmt.fracWidth) (F + e + 1) le_rfl
        (by rw [pow2_eq_two_pow, pow2_eq_two_pow]; exact Nat.pow_lt_pow_right (by norm_num) (by omega))
        (by omega) hmax1 (by rw [Nat.sub_self]; exact hfin0)
      rw [Nat.sub_self] at hv
      rw [hv]
      have e2 : ((pow2 fmt.fracWidth : ℕ) : ℝ) * Model.bpow (F + e + 1 - Int.ofNat fmt.fracWidth) =
          (roundQuotDirected true sc.1 sc.2 : ℝ) * B := by
        rw [hc, hp52, hp53, hB, bpow_eq, bpow_eq,
          show F + e + 1 - Int.ofNat fmt.fracWidth = (F + e - Int.ofNat fmt.fracWidth) + 1 by ring,
          zpow_add_one₀ (by norm_num)]
        ring
      rw [e2]
      apply key
      rw [abs_le]; constructor <;> linarith
    · have h := roundRatMagnitudeDirectedScaled_pos_eq_normal_up_no_carry fmt n d e fmt_ieee hn hd
        hnorm hmax (by simp only [← hF, ← hsc]; exact hc)
      simp only [← hF, ← hsc] at h
      rw [h]
      have hlt : roundQuotDirected true sc.1 sc.2 < pow2 (fmt.fracWidth + 1) := lt_of_le_of_ne hR.2 hc
      have hfin := Directed.Internal.isFinite_ofFields_normalized fmt fmt_ieee
        (roundQuotDirected true sc.1 sc.2) (F + e) hmax
      refine ⟨hfin, ?_⟩
      rw [toReal_ofFields_normalized fmt _ _ hR.1 hlt hnorm hmax hfin, ← hB]
      apply key
      rw [abs_le]; constructor <;> linarith

/-- The signed directed rounding, within one unit in the last place. -/
theorem sgn_err (up sg : Bool) {n d : ℕ} {e : ℤ} (hn : n ≠ 0) (hd : d ≠ 0)
    (hlo : -1000 ≤ RationalBinary.floorLog2 n d + e)
    (hhi : RationalBinary.floorLog2 n d + e ≤ 1000) :
    isFinite (roundRatMagnitudeDirectedScaled fmt up sg n d e) = true ∧
      |toReal (roundRatMagnitudeDirectedScaled fmt up sg n d e) -
        signedScaledRatToReal sg n d e| ≤ 2 ^ (-52 : ℤ) * scaledRatToReal n d e := by
  obtain ⟨hf, hv⟩ := mag_err up hn hd hlo hhi
  cases sg with
  | false => exact ⟨hf, by simpa [signedScaledRatToReal] using hv⟩
  | true =>
    rw [roundRatMagnitudeDirectedScaled_neg fmt up n d e fmt_ieee hd]
    refine ⟨by rw [isFinite_neg]; exact hf, ?_⟩
    rw [toReal_neg _ hf]
    simp only [signedScaledRatToReal, ite_true]
    rw [show -toReal (roundRatMagnitudeDirectedScaled fmt up false n d e) - -scaledRatToReal n d e =
      -(toReal (roundRatMagnitudeDirectedScaled fmt up false n d e) - scaledRatToReal n d e) by ring,
      abs_neg]
    exact hv

theorem scaled_nonneg (n d : ℕ) (e : ℤ) : 0 ≤ scaledRatToReal n d e := by
  unfold scaledRatToReal; have := bpow_pos e; positivity

theorem abs_signed (sg : Bool) (n d : ℕ) (e : ℤ) :
    |signedScaledRatToReal sg n d e| = scaledRatToReal n d e := by
  cases sg <;> simp [signedScaledRatToReal, abs_of_nonneg (scaled_nonneg n d e)]

set_option maxRecDepth 10000 in
/-- **Division in any mode**, on the model: within `2^-52·|z|` of `z` in the range
`2^-1000 ≤ |z| ≤ 2^1000`. -/
theorem div_err (mode : IEEERoundingMode) {x y : Model fmt} (hx : isFinite x = true)
    (hy : isFinite y = true) (hy0 : toReal y ≠ 0)
    (hlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ |toReal x / toReal y|)
    (hhi : |toReal x / toReal y| ≤ 2 ^ (1000 : ℤ)) :
    isFinite (div x y (mode := mode)) = true ∧
      |toReal (div x y (mode := mode)) - toReal x / toReal y| ≤
        2 ^ (-52 : ℤ) * |toReal x / toReal y| := by
  have hyz : isZero y = false := by
    cases h : isZero y
    · rfl
    · exact absurd (toReal_eq_zero_of_isZero y h) hy0
  have hpm : |toReal x / toReal y| ≤ toReal (posMaxFinite fmt) :=
    hhi.trans ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans big_le_posMax)
  have hη : η ≤ 2 ^ (-53 : ℤ) * |toReal x / toReal y| := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hlo (by positivity))
    rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hnear : ∀ r : ℝ, r = Model.roundAt fmt (toReal x / toReal y) →
      |r - toReal x / toReal y| ≤ 2 ^ (-52 : ℤ) * |toReal x / toReal y| := by
    intro r hr; rw [hr]
    refine (roundAt_err _).trans ?_
    have : (2 : ℝ) ^ (-52 : ℤ) = 2 ^ (-53 : ℤ) + 2 ^ (-53 : ℤ) := by norm_num
    rw [this]; unfold u at *; linarith
  by_cases hm : mode = .nearest
  · subst hm
    have hf := isFinite_div_of_abs_div_le_posMaxFinite x y fmt_ieee hx hy hyz hpm
    exact ⟨hf, hnear _ (toReal_div_eq_roundAt x y fmt_ieee hy hf)⟩
  obtain ⟨dx, hdx⟩ := exists_toDyadic?_of_isFinite hx
  obtain ⟨dy, hdy⟩ := exists_toDyadic?_of_isFinite hy
  have hz := signedScaledRatToReal_of_toDyadic?_some hdx hdy
  rw [div_eq_of_toDyadic?_some mode hm hdx hdy hyz, ← hz]
  rw [← hz] at hlo hhi hpm hnear
  rw [abs_signed] at hlo hhi ⊢
  generalize Bool.xor dx.negative dy.negative = sg at *
  have hd := significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hdy hyz
  generalize dx.significand = n at *
  generalize dy.significand = d at *
  generalize dx.exponent - dy.exponent = e at *
  have hn : n ≠ 0 := by
    rintro rfl
    simp [scaledRatToReal] at hlo
    exact absurd hlo (not_le.2 (by positivity))
  obtain ⟨b1, b2⟩ := scaledRatToReal_floorLog2_bounds n d e hn hd
  rw [bpow_eq] at b1
  rw [bpow_eq] at b2
  have hF1 : -1000 ≤ RationalBinary.floorLog2 n d + e := by
    by_contra h
    have : (2 : ℝ) ^ (RationalBinary.floorLog2 n d + e + 1) ≤ 2 ^ (-1000 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hF2 : RationalBinary.floorLog2 n d + e ≤ 1000 := by
    by_contra h
    have : (2 : ℝ) ^ (1000 : ℤ) < 2 ^ (RationalBinary.floorLog2 n d + e) :=
      zpow_lt_zpow_right₀ (by norm_num) (by omega)
    generalize (2 : ℝ) ^ (1000 : ℤ) = A at *
    generalize (2 : ℝ) ^ (RationalBinary.floorLog2 n d + e) = A' at *
    linarith
  have hS := fun up => sgn_err up sg hn hd hF1 hF2
  cases mode with
  | nearest => exact absurd rfl hm
  | towardZero => exact hS false
  | up => exact hS _
  | down => exact hS _
  | away => exact hS true
  | nearestAway =>
    simp only [Internal.Directed.roundRatScaled, roundRatNearestAwayScaled]
    split_ifs
    · exact hS true
    · have hf := isFinite_roundRatScaled_of_abs_le_posMaxFinite fmt sg n d e fmt_ieee hd hpm
      refine ⟨hf, ?_⟩
      have := hnear _ (toReal_roundRatScaled_eq_roundAt fmt sg n d e fmt_ieee hf)
      rwa [abs_signed] at this

end DivM

/-- **Binary64 division in any mode**: within `2u·|z|` of `z = a/b` for `2^-1000 ≤ |z| ≤ 2^1000`. -/
theorem divM_relErr (m : Mode) {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hb0 : val b ≠ 0)
    (hlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val a / val b|) (hhi : |val a / val b| ≤ 2 ^ (1000 : ℤ)) :
    Fin64 (ExecFloat.Binary.div a b m) ∧
      |val (ExecFloat.Binary.div a b m) - val a / val b| ≤ 2 * u * |val a / val b| := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_div]
  have h := DivM.div_err m ha hb hb0 hlo hhi
  refine ⟨h.1, h.2.trans (le_of_eq ?_)⟩
  rw [show (2 : ℝ) * u = 2 ^ (-52 : ℤ) by unfold u; norm_num]
  rfl

/-- `cvt64` in the mode `m`, as `Mathri.IR.Exp.evalM` runs it. -/
def cvt64M (m : Mode) (a : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofModel (ExecDType.convertFromInt FloatFormat.binary64
    (⟨a⟩ : FloatLib.Numerics.Representations.FixedInt 64) m)

/-- `cvt64` in the mode `m` is the rounding of the integer in `m`. -/
theorem cvt64M_spec (m : Mode) (a : BitVec 64) :
    Fin64 (cvt64M m a) ∧ val (cvt64M m a) = Model.roundAt fmt (a.toInt : ℝ) m := by
  let n := FloatLib.Numerics.Representations.FixedInt.toInt
    (⟨a⟩ : FloatLib.Numerics.Representations.FixedInt 64)
  have hn : n = a.toInt := rfl
  have hd : (({ negative := decide (n < 0), significand := n.natAbs, exponent := 0 } :
      FloatLib.Numerics.Dyadic)).toReal = n := by
    cases n <;> simp [FloatLib.Numerics.Dyadic.toReal]
  have hb : |(({ negative := decide (n < 0), significand := n.natAbs, exponent := 0 } :
      FloatLib.Numerics.Dyadic)).toReal| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [hd, hn]
    have : |(a.toInt : ℝ)| ≤ 2 ^ 63 := by
      have h1 := BitVec.toInt_lt (x := a)
      have h2 := BitVec.le_toInt (x := a)
      have : |a.toInt| ≤ 2 ^ 63 := by rw [abs_le]; constructor <;> push_cast at h1 h2 <;> omega
      rw [← Int.cast_abs]; exact_mod_cast this
    refine this.trans (le_trans ?_ big_le_posMax)
    rw [show (2 : ℝ) ^ 63 = 2 ^ (63 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨h1, h2⟩ := Model.Internal.Directed.roundDyadic_finite_roundAt fmt fmt_ieee m _ hb
  have e : ExecDType.convertFromInt FloatFormat.binary64
      (⟨a⟩ : FloatLib.Numerics.Representations.FixedInt 64) m =
      Model.Internal.Directed.roundDyadic FloatFormat.binary64 m
        ({ negative := decide (n < 0), significand := n.natAbs, exponent := 0 } :
          FloatLib.Numerics.Dyadic) := rfl
  refine ⟨?_, ?_⟩
  · unfold cvt64M Fin64
    rw [e]; exact (congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1
  · unfold cvt64M val
    rw [e]
    refine (ExecFloat.Binary.toReal_ofModel _).trans (h2.trans ?_)
    rw [hd, hn]

/-- **An integer below `2^53` converts exactly** in every mode. -/
theorem cvt64M_exact (m : Mode) (a : BitVec 64) (h : |a.toInt| < 2 ^ 53) :
    Fin64 (cvt64M m a) ∧ val (cvt64M m a) = a.toInt := by
  obtain ⟨f, v⟩ := cvt64M_spec m a
  refine ⟨f, v.trans ?_⟩
  have hg := onGrid_of_int a.toInt 0 h (by norm_num)
  rw [zpow_zero, mul_one] at hg
  exact roundAtM_of_onGrid m hg

end Mathri.F64
