/-
The binary64 square root in any rounding mode (`Mathri.IR.Exp.evalM`): a finite result within
`6u·√a + 2η` of the exact one (`sqrtM_err'`). FloatLib proves `Model.roundAt` equalities for
directed addition and multiplication (`Mathri.F64.Mode`, division in `Mathri.F64.ModeDiv`) but, for
the square root, only one-sided bounds; this lemma reads the other side off FloatLib's directed
packers.
-/
import Mathri.F64.Mode
import Mathri.F64.Sqrt
import Mathri.F64.Class

namespace Mathri.Atan

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open Mathri.F64
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

theorem bpow_eq (e : ℤ) : Model.bpow e = (2 : ℝ) ^ e := by
  simp [Model.bpow, FloatLib.Floats.Formats.Flocq.bpow, binaryRadix, Radix.toReal]

section Sqrt
open Model

/-- The scaled mantissa of the square-root bracket has at least 105 bits. -/
theorem sqrt_scaled_ge (M : ℕ) (h0 : M ≠ 0) (h1 : M < 2 ^ 54) :
    2 ^ 104 ≤ M <<< (2 * (52 - M.log2 / 2)) := by
  rw [Nat.shiftLeft_eq]
  have hL := Nat.log2_self_le h0
  have hL2 : M.log2 < 54 := (Nat.log2_lt h0).2 h1
  calc 2 ^ 104 ≤ 2 ^ (M.log2 + 2 * (52 - M.log2 / 2)) :=
        Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = 2 ^ M.log2 * 2 ^ (2 * (52 - M.log2 / 2)) := by rw [pow_add]
    _ ≤ M * 2 ^ (2 * (52 - M.log2 / 2)) := Nat.mul_le_mul_right _ hL

/-- What the square root needs of FloatLib's bracket: a lower end `s·2^E` with `s ≥ 2^52`, and an
upper end at most `2^E` above it. -/
theorem bracket_spec (d : FloatLib.Numerics.Dyadic) (hs : d.significand ≠ 0)
    (hlt : d.significand < 2 ^ 53) :
    ∃ (s : ℕ) (E : ℤ), (sqrtDyadicBracket FloatFormat.binary64 d).lower = ⟨false, s, E⟩ ∧
      2 ^ 52 ≤ s ∧ ∃ s' : ℕ, (sqrtDyadicBracket FloatFormat.binary64 d).upper = ⟨false, s', E⟩ ∧
        s ≤ s' ∧ s' ≤ s + 1 := by
  refine ⟨_, _, rfl, ?_, _, rfl, ?_, ?_⟩
  · apply Nat.le_sqrt.2
    rw [← pow_add]
    have hfw : (FloatFormat.binary64).fracWidth = 52 := by decide
    rw [hfw]
    apply sqrt_scaled_ge
    · split_ifs <;> omega
    · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

theorem two_sqrt_le (y : ℝ) (h0 : 0 ≤ y) : 2 * √y ≤ max y 4 := by
  have hs := Real.sqrt_nonneg y
  have hsq := Real.sq_sqrt h0
  rcases le_or_gt 4 y with h | h
  · have : 2 ≤ √y := by
      rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt h
    have : 2 * √y ≤ y := by nlinarith
    exact this.trans (le_max_left _ _)
  · have : √y < 2 := by nlinarith
    exact (by linarith : 2 * √y ≤ 4).trans (le_max_right _ _)

theorem dy_val (s : ℕ) (E : ℤ) :
    (⟨false, s, E⟩ : FloatLib.Numerics.Dyadic).toReal = s * (2 : ℝ) ^ E := by
  simp [FloatLib.Numerics.Dyadic.toReal]

/-- **Binary64 square root in any mode.** -/
theorem sqrtM_err' (m : Mode) {a : Binary64} (ha : Fin64 a) (h0 : 0 ≤ val a) :
    Fin64 (ExecFloat.Binary.sqrt a m) ∧
      |val (ExecFloat.Binary.sqrt a m) - √(val a)| ≤ 6 * u * √(val a) + 2 * η := by
  have hfmt : (FloatFormat.binary64).isIEEE = true := by decide
  have hpm : val a ≤ (posMaxFinite FloatFormat.binary64).toReal :=
    (le_abs_self _).trans (abs_toReal_le_posMaxFinite_of_isFinite _ ha)
  have hP4 : (4 : ℝ) ≤ (posMaxFinite FloatFormat.binary64).toReal := by
    have := big_le_posMax; have h : (4 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith
  have h2s : 2 * √(val a) ≤ (posMaxFinite FloatFormat.binary64).toReal :=
    (two_sqrt_le _ h0).trans (max_le hpm hP4)
  have hu0 : 0 ≤ u := by positivity
  have hη0 : 0 ≤ η := by positivity
  have hsq0 := Real.sqrt_nonneg (val a)
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_sqrt]
  set x := ExecFloat.Binary.toModel a
  by_cases hz : isZero x = true
  · rw [sqrt_of_isZero hz, toReal_eq_zero_of_isZero x hz, Real.sqrt_zero]
    exact ⟨ha, by simp⟩
  obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite ha
  have hxd : toReal x = d.toReal := by simp [toReal_eq, hd]
  have hmant :=
    significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hd (Bool.eq_false_iff.mpr hz)
  have hdsign : d.negative = false := by
    cases hs : d.negative with
    | false => rfl
    | true =>
      have := Dyadic.toReal_lt_zero_of_negative_eq_true hs hmant
      rw [← hxd] at this; linarith
  have hsign : signBit x = false := (sign_eq_signBit_of_toDyadic?_some hd).symm.trans hdsign
  have hlt : d.significand < 2 ^ 53 := toDyadic?_significand_lt x hd
  obtain ⟨hlo, hhi⟩ := sqrtDyadicBracket_sound FloatFormat.binary64 d hdsign
  rw [← hxd] at hlo hhi
  obtain ⟨s, E, hL, hs52, s', hU, hss1, hss2⟩ := bracket_spec d hmant hlt
  rw [hL, dy_val] at hlo
  rw [hU, dy_val] at hhi
  have hE0 : (0 : ℝ) < 2 ^ E := by positivity
  have hs52' : (2 : ℝ) ^ 52 ≤ s := by exact_mod_cast hs52
  have hss2' : (s' : ℝ) ≤ s + 1 := by exact_mod_cast hss2
  have hss1' : (s : ℝ) ≤ s' := by exact_mod_cast hss1
  set L := (s : ℝ) * 2 ^ E with hLd
  have hEL : 2 ^ E ≤ 2 * u * L := by
    have : 2 * u * L = (2 : ℝ) ^ (-52 : ℤ) * s * 2 ^ E := by
      rw [hLd, show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]
      rw [show (2 : ℝ) ^ (-52 : ℤ) = 2 * 2 ^ (-53 : ℤ) by norm_num]; ring
    rw [this]
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (-52 : ℤ) * s := by
      have h := mul_le_mul_of_nonneg_left hs52' (show (0 : ℝ) ≤ 2 ^ (-52 : ℤ) by positivity)
      rw [show (2 : ℝ) ^ (-52 : ℤ) * 2 ^ 52 = 1 by norm_num] at h; exact h
    nlinarith
  have hs0 : s ≠ 0 := by omega
  have hs0' : s' ≠ 0 := by omega
  have hL0 : 0 ≤ L := by positivity
  -- the two directed cases
  have hdown : isFinite (roundDyadicDown FloatFormat.binary64
        (sqrtDyadicBracket FloatFormat.binary64 d).lower) = true ∧
      |toReal (roundDyadicDown FloatFormat.binary64
        (sqrtDyadicBracket FloatFormat.binary64 d).lower) - √(toReal x)| ≤
        6 * u * √(toReal x) + 2 * η := by
    rw [hL]
    have hr : roundDyadicDown FloatFormat.binary64 ⟨false, s, E⟩ = roundDyadicPosDown _ s E := by
      simp [roundDyadicDown, hs0, roundDyadicPosDown]
    rw [hr]
    refine ⟨isFinite_roundDyadicPosDown _ s E, ?_⟩
    have hmax : (s.log2 : ℤ) + E ≤ (FloatFormat.binary64).maxNormalExponent := by
      have hmx : (FloatFormat.binary64).maxNormalExponent = 1023 := by decide
      rw [hmx]
      by_contra hc
      have h1 : (2 : ℝ) ^ (1024 : ℤ) ≤ 2 ^ ((s.log2 : ℤ) + E) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      have h2 : (2 : ℝ) ^ ((s.log2 : ℤ) + E) ≤ L := by
        rw [zpow_add₀ (by norm_num), zpow_natCast]
        have : ((2 ^ s.log2 : ℕ) : ℝ) ≤ s := by exact_mod_cast Nat.log2_self_le hs0
        push_cast at this
        exact mul_le_mul_of_nonneg_right this hE0.le
      have h3 : (posMaxFinite FloatFormat.binary64).toReal ≤ 2 ^ (1024 : ℤ) := by
        rw [show (posMaxFinite FloatFormat.binary64).toReal =
          (Model.posMaxFinite fmt).toReal from rfl, posMax_eq]; norm_num
      linarith
    rw [toReal_roundDyadicPosDown_eq_roundAt_of_le_max _ s E hfmt hs0 hmax, bpow_eq]
    have he := roundAtM_err .down L
    rw [abs_of_nonneg hL0] at he
    have : |roundAt FloatFormat.binary64 L .down - √(toReal x)| ≤
        |roundAt FloatFormat.binary64 L .down - L| + |L - √(toReal x)| := abs_sub_le _ _ _
    have h4 : |L - √(toReal x)| ≤ 2 ^ E := by rw [abs_le]; constructor <;> nlinarith
    have : 2 * u * L ≤ 2 * u * √(toReal x) := by nlinarith
    linarith
  have hup : isFinite (roundDyadicUp FloatFormat.binary64
        (sqrtDyadicBracket FloatFormat.binary64 d).upper) = true ∧
      |toReal (roundDyadicUp FloatFormat.binary64
        (sqrtDyadicBracket FloatFormat.binary64 d).upper) - √(toReal x)| ≤
        6 * u * √(toReal x) + 2 * η := by
    rw [hU]
    have hr : roundDyadicUp FloatFormat.binary64 ⟨false, s', E⟩ = roundDyadicPosUp _ s' E := by
      simp [roundDyadicUp, hs0', roundDyadicPosUp]
    rw [hr]
    set U := (s' : ℝ) * 2 ^ E
    have hUL : U ≤ L + 2 ^ E := by
      show (s' : ℝ) * 2 ^ E ≤ s * 2 ^ E + 2 ^ E; nlinarith
    have hbd : (s' : ℝ) * Model.bpow E ≤ (posMaxFinite FloatFormat.binary64).toReal := by
      rw [bpow_eq]
      have : 2 * u ≤ 1 := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
      have : L + 2 ^ E ≤ 2 * √(toReal x) := by nlinarith
      linarith
    obtain ⟨hf, hv⟩ := roundDyadicPosUp_finite_roundAt_of_le_posMaxFinite _ s' E hfmt hs0' hbd
    refine ⟨hf, ?_⟩
    rw [hv, bpow_eq]
    have hU0 : 0 ≤ U := by positivity
    have he := roundAtM_err .up U
    rw [abs_of_nonneg hU0] at he
    have : |roundAt FloatFormat.binary64 U .up - √(toReal x)| ≤
        |roundAt FloatFormat.binary64 U .up - U| + |U - √(toReal x)| := abs_sub_le _ _ _
    have h4 : |U - √(toReal x)| ≤ 2 ^ E := by rw [abs_le]; constructor <;> nlinarith
    have hu1 : 2 * u ≤ 1 := by rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
    have hELS : 2 * u * L ≤ 2 * u * √(toReal x) :=
      mul_le_mul_of_nonneg_left hlo (by positivity)
    have h5 : 2 * u * U ≤ 2 * u * (√(toReal x) + 2 * u * √(toReal x)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity); linarith
    have h7 : 2 * u * √(toReal x) ≤ 1 * √(toReal x) := mul_le_mul_of_nonneg_right hu1 hsq0
    have h6 : 2 * u * (2 * u * √(toReal x)) ≤ 2 * u * √(toReal x) := by
      have := mul_le_mul_of_nonneg_left h7 (show (0 : ℝ) ≤ 2 * u by positivity)
      linarith
    linarith
  cases m with
  | nearest | nearestAway =>
    show isFinite x.sqrt = true ∧ |toReal x.sqrt - √(toReal x)| ≤ _
    refine ⟨isFinite_sqrt_of_isFinite x hfmt ha (Or.inr hsign), ?_⟩
    rw [toReal_sqrt_eq_roundAt x hfmt ha (Or.inr hsign)]
    have he := roundAt_err (√(toReal x))
    rw [abs_of_nonneg (Real.sqrt_nonneg _)] at he
    have : u * √(toReal x) ≤ 6 * u * √(toReal x) := by nlinarith
    exact he.trans (by linarith)
  | down =>
    rw [sqrt_down_eq_roundDyadicDown_of_toDyadic?_some hd hsign]; exact hdown
  | towardZero =>
    show isFinite (x.sqrt .down) = true ∧ |toReal (x.sqrt .down) - _| ≤ _
    rw [sqrt_down_eq_roundDyadicDown_of_toDyadic?_some hd hsign]; exact hdown
  | up =>
    rw [sqrt_up_eq_roundDyadicUp_of_toDyadic?_some hd hsign]; exact hup
  | away =>
    show isFinite (x.sqrt .up) = true ∧ |toReal (x.sqrt .up) - _| ≤ _
    rw [sqrt_up_eq_roundDyadicUp_of_toDyadic?_some hd hsign]; exact hup

end Sqrt

/-- The square root of a zero is a zero, in any mode. -/
theorem sqrtM_zero (m : Mode) {a : Binary64} (ha : Fin64 a) (h0 : val a = 0) :
    Fin64 (ExecFloat.Binary.sqrt a m) ∧ val (ExecFloat.Binary.sqrt a m) = 0 := by
  have hw := word_zero ha h0
  have hl := toNatBits_lt64 a
  refine zero_of_magword ?_
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a]
  rcases (by omega : ExecFloat.Binary.toNatBits a = 0 ∨ ExecFloat.Binary.toNatBits a = 2 ^ 63)
    with h | h <;> rw [h] <;> cases m <;> decide +kernel

end Mathri.Atan
