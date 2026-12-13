/-
The conversions of MathriIR that involve binary64: `ext` (binary32 to binary64, exact), `rnd`
(binary64 to binary32, nearest-even) and `cvt64` (a signed 64-bit integer to binary64).
-/
module

public import Mathri.F64.Ops
public import Mathri.F32.Cvt
public import Mathri.F32.EFT
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics
open FloatLib.Numerics.Representations

/-- The meaning of `ext`. -/
def extF (a : Binary32) : Binary64 :=
  ExecFloat.Binary.ofModel (Model.cast FloatFormat.binary32 FloatFormat.binary64
    (ExecFloat.Binary.toModel a))

/-- The meaning of `rnd`. -/
def rndF (a : Binary64) : Binary32 :=
  ExecFloat.Binary.ofModel (Model.cast FloatFormat.binary64 FloatFormat.binary32
    (ExecFloat.Binary.toModel a))

/-- The meaning of `cvt64`. -/
def cvt64F (a : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofModel (ExecDType.convertFromInt FloatFormat.binary64 (⟨a⟩ : FixedInt 64) .nearest)

/-- A finite binary32 value cast to binary64: the nearest rounding of its dyadic value. -/
private theorem ext_eq (x : Model FloatFormat.binary32) (hx : x.isFinite = true) :
    ∃ d : FloatLib.Numerics.Dyadic, d.toReal = x.toReal ∧
      Model.cast FloatFormat.binary32 FloatFormat.binary64 x = Model.roundDyadic FloatFormat.binary64 d := by
  have hnan := Model.isNaN_eq_false_of_isFinite_eq_true x hx
  have hinf := Model.isInfinite_eq_false_of_isFinite_eq_true x hx
  obtain ⟨d, hd⟩ := Model.exists_toDyadic?_of_isFinite hx
  refine ⟨d, by rw [Model.toReal_eq, hd], ?_⟩
  simp only [Model.cast, Model.Internal.Nearest.cast, hnan, hinf, Bool.false_eq_true, dite_false]
  rw [dite_eq_right_of_eq_false (by decide), dite_eq_right_of_eq_false (by decide)]
  simp [hd]

private theorem rnd_eq (x : Model FloatFormat.binary64) (hx : x.isFinite = true) :
    ∃ d : FloatLib.Numerics.Dyadic, d.toReal = x.toReal ∧
      Model.cast FloatFormat.binary64 FloatFormat.binary32 x = Model.roundDyadic FloatFormat.binary32 d := by
  have hnan := Model.isNaN_eq_false_of_isFinite_eq_true x hx
  have hinf := Model.isInfinite_eq_false_of_isFinite_eq_true x hx
  obtain ⟨d, hd⟩ := Model.exists_toDyadic?_of_isFinite hx
  refine ⟨d, by rw [Model.toReal_eq, hd], ?_⟩
  simp only [Model.cast, Model.Internal.Nearest.cast, hnan, hinf, Bool.false_eq_true, dite_false]
  rw [dite_eq_right_of_eq_false (by decide), dite_eq_right_of_eq_false (by decide)]
  simp [hd]

private theorem ext_model (x : Model FloatFormat.binary32) (hx : x.isFinite = true) :
    (Model.cast FloatFormat.binary32 FloatFormat.binary64 x).isFinite = true ∧
      (Model.cast FloatFormat.binary32 FloatFormat.binary64 x).toReal = x.toReal := by
  obtain ⟨d, hd, hc⟩ := ext_eq x hx
  have hfin : (Model.cast FloatFormat.binary32 FloatFormat.binary64 x).isFinite = true := by
    rw [hc]
    apply Model.isFinite_roundDyadic_of_isIEEE_of_abs_toReal_le_posMaxFinite _ fmt_ieee
    rw [hd]
    refine (Model.abs_toReal_le_posMaxFinite_of_isFinite _ hx).trans ?_
    have := F32.posMax_eq
    simp only [F32.fmt] at this
    rw [this]
    refine le_trans ?_ (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (128 : ℤ) ≤ 1023))
      big_le_posMax)
    norm_num
  exact ⟨hfin, Model.cast_exact_of_gridExtension _ fmt_ieee (by decide) (by decide) hfin⟩

private theorem rnd_model (x : Model FloatFormat.binary64) (hx : x.isFinite = true)
    (hr : |x.toReal| ≤ 2 ^ (127 : ℤ)) :
    (Model.cast FloatFormat.binary64 FloatFormat.binary32 x).isFinite = true ∧
      (Model.cast FloatFormat.binary64 FloatFormat.binary32 x).toReal =
        Model.roundAt FloatFormat.binary32 x.toReal := by
  obtain ⟨d, hd, hc⟩ := rnd_eq x hx
  have hfin : (Model.cast FloatFormat.binary64 FloatFormat.binary32 x).isFinite = true := by
    rw [hc]
    apply Model.isFinite_roundDyadic_of_isIEEE_of_abs_toReal_le_posMaxFinite _ F32.fmt_ieee
    rw [hd]
    exact hr.trans F32.big_le_posMax
  exact ⟨hfin, Model.cast_eq_roundAt F32.fmt_ieee _ hfin⟩

/-- `ext` is exact. -/
theorem ext_spec {a : Binary32} (ha : F32.Fin32 a) : Fin64 (extF a) ∧ val (extF a) = F32.val a := by
  obtain ⟨h1, h2⟩ := ext_model (ExecFloat.Binary.toModel a) ha
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold extF val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

private theorem rnd_model_max (x : Model FloatFormat.binary64) (hx : x.isFinite = true)
    (hr : |x.toReal| ≤ (Model.posMaxFinite F32.fmt).toReal) :
    (Model.cast FloatFormat.binary64 FloatFormat.binary32 x).isFinite = true ∧
      (Model.cast FloatFormat.binary64 FloatFormat.binary32 x).toReal =
        Model.roundAt FloatFormat.binary32 x.toReal := by
  obtain ⟨d, hd, hc⟩ := rnd_eq x hx
  have hfin : (Model.cast FloatFormat.binary64 FloatFormat.binary32 x).isFinite = true := by
    rw [hc]
    apply Model.isFinite_roundDyadic_of_isIEEE_of_abs_toReal_le_posMaxFinite _ F32.fmt_ieee
    rw [hd]
    exact hr
  exact ⟨hfin, Model.cast_eq_roundAt F32.fmt_ieee _ hfin⟩

/-- `rnd` is the nearest-even binary32 rounding up to the largest finite binary32 value. -/
theorem rnd_spec_max {a : Binary64} (ha : Fin64 a)
    (hr : |val a| ≤ (Model.posMaxFinite F32.fmt).toReal) :
    F32.Fin32 (rndF a) ∧ F32.val (rndF a) = Model.roundAt F32.fmt (val a) := by
  obtain ⟨h1, h2⟩ := rnd_model_max (ExecFloat.Binary.toModel a) ha hr
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold rndF F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

/-- `rnd` is the nearest-even binary32 rounding, when the value is within binary32 range. -/
theorem rnd_spec {a : Binary64} (ha : Fin64 a) (hr : |val a| ≤ 2 ^ (127 : ℤ)) :
    F32.Fin32 (rndF a) ∧ F32.val (rndF a) = Model.roundAt F32.fmt (val a) := by
  obtain ⟨h1, h2⟩ := rnd_model (ExecFloat.Binary.toModel a) ha hr
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1, ?_⟩
  unfold rndF F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans h2

/-- `cvt64` is finite and the nearest-even rounding of the signed integer. -/
theorem cvt64_spec (a : BitVec 64) :
    Fin64 (cvt64F a) ∧ val (cvt64F a) = Model.roundAt fmt (a.toInt : ℝ) := by
  have hfin : Model.isFinite (ExecDType.convertFromInt FloatFormat.binary64
      (⟨a⟩ : FixedInt 64) .nearest) = true := by
    let n := FixedInt.toInt (⟨a⟩ : FixedInt 64)
    simp only [ExecDType.convertFromInt]
    simp only [ExecDType.Internal.Status.convertFromInt]
    change Model.isFinite
      (Model.Internal.Directed.roundDyadic FloatFormat.binary64 .nearest
        ({ negative := decide (n < 0), significand := n.natAbs, exponent := 0 } :
          FloatLib.Numerics.Dyadic)) = true
    simp only [Model.Internal.Directed.roundDyadic]
    apply Model.isFinite_roundDyadic_of_isIEEE_of_abs_toReal_le_posMaxFinite _ fmt_ieee
    have hn : |(n : ℝ)| ≤ 2 ^ 63 := by
      have h1 := BitVec.toInt_lt (x := a)
      have h2 := BitVec.le_toInt (x := a)
      have : |n| ≤ 2 ^ 63 := by
        change |a.toInt| ≤ _; rw [abs_le]; constructor <;> push_cast at h1 h2 <;> omega
      rw [← Int.cast_abs]; exact_mod_cast this
    have hd : (({ negative := decide (n < 0), significand := n.natAbs, exponent := 0 } :
        FloatLib.Numerics.Dyadic)).toReal = n := by
      cases n <;> simp [FloatLib.Numerics.Dyadic.toReal]
    rw [hd]
    refine hn.trans (le_trans ?_ (le_trans (zpow_le_zpow_right₀ (by norm_num)
      (by norm_num : (63 : ℤ) ≤ 1023)) big_le_posMax))
    norm_num
  refine ⟨?_, ?_⟩
  · unfold cvt64F Fin64
    exact (congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans hfin
  · unfold cvt64F val
    exact (ExecFloat.Binary.toReal_ofModel _).trans
      (ExecDType.convertFromInt_nearest_eq_round _ fmt_ieee hfin)

/-! ## Up to the binary32 overflow threshold

The threshold `2^128 - 2^103` (`340282356779733661637539395458142568448`) is written out: a
hypothesis `a < 2 ^ k` over the reals with a large `k` exhausts the recursion depth when a tactic
or linter reduces it. -/

/-- A nonnegative real below the binary32 overflow threshold `2^128 - 2^103` rounds to at most the
largest finite value. -/
theorem round32_le_max {v : ℝ} (h0 : 0 ≤ v) (h : v < 340282356779733661637539395458142568448) :
    |Model.roundAt F32.fmt v| ≤ (Model.posMaxFinite F32.fmt).toReal := by
  have hr0 : 0 ≤ Model.roundAt F32.fmt v := by
    have := Model.roundAt_mono F32.fmt h0
    rwa [show Model.roundAt F32.fmt 0 = 0 from F32.roundAt_of_onGrid F32.onGrid_zero] at this
  rw [abs_of_nonneg hr0, F32.posMax_eq]
  have e104 : (2 : ℝ) ^ (104 : ℤ) = 20282409603651670423947251286016 := by norm_num
  rw [e104]
  rcases le_or_gt v 170141183460469231731687303715884105728 with hv | hv
  · have := Model.roundAt_mono F32.fmt hv
    have h127 : Model.roundAt F32.fmt 170141183460469231731687303715884105728 =
        170141183460469231731687303715884105728 := by
      have := F32.roundAt_int_mul (2 ^ 23) 104 (by norm_num) (by norm_num)
      push_cast at this
      rw [e104] at this
      norm_num at this
      exact this
    rw [h127] at this
    linarith
  · obtain ⟨he, n, hn⟩ := F32.round_near v 127 (by norm_num)
      (by rw [abs_of_nonneg h0]; norm_num; linarith)
      (by rw [abs_of_nonneg h0]; norm_num; linarith)
    rw [abs_le] at he
    norm_num at he hn
    rw [hn] at he ⊢
    have h3 : n < 2 ^ 24 := by
      have : (n : ℝ) < 16777216 := by nlinarith [he.2]
      exact_mod_cast this
    have : (n : ℝ) ≤ 16777215 := by exact_mod_cast (show n ≤ 16777215 by omega)
    nlinarith

private theorem dyadic_neg_false (d : FloatLib.Numerics.Dyadic) (h : 0 < d.toReal) : d.negative = false := by
  rcases d with ⟨s, m, e⟩
  cases s
  · rfl
  · exfalso
    simp only [Dyadic.toReal, Dyadic.cast_signedSignificand, ite_true] at h
    have : (0 : ℝ) ≤ (m : ℝ) * 2 ^ e := mul_nonneg (Nat.cast_nonneg _) (zpow_pos (by norm_num) _).le
    linarith

/-- `rnd` is the nearest-even binary32 rounding below the overflow threshold `2^128 - 2^103`. -/
theorem rnd_spec_ovf {a : Binary64} (ha : Fin64 a) (h0 : 0 ≤ val a)
    (h : val a < 340282356779733661637539395458142568448) :
    F32.Fin32 (rndF a) ∧ F32.val (rndF a) = Model.roundAt F32.fmt (val a) := by
  obtain ⟨d, hd, hc⟩ := rnd_eq (ExecFloat.Binary.toModel a) ha
  have hr := round32_le_max h0 h
  have hv : val a = d.toReal := hd.symm
  rw [hv] at hr
  obtain ⟨h1, h2⟩ := (Model.roundDyadic_spec F32.fmt d).1 hr
  have hfin : (Model.cast FloatFormat.binary64 FloatFormat.binary32
      (ExecFloat.Binary.toModel a)).isFinite = true := by rw [hc]; exact h1
  have hval : (Model.cast FloatFormat.binary64 FloatFormat.binary32
      (ExecFloat.Binary.toModel a)).toReal = Model.roundAt F32.fmt (val a) := by rw [hc, hv]; exact h2
  refine ⟨(congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans hfin, ?_⟩
  unfold rndF F32.val
  exact (ExecFloat.Binary.toReal_ofModel _).trans hval

/-- From the overflow threshold `2^128 - 2^103` up, binary32 rounding is beyond the largest finite
value (stated with `¬ ≤`: a `<` against the largest finite value exhausts the recursion depth): the threshold is a tie, and the even neighbour is `2^128`. -/
theorem round32_gt_max {v : ℝ} (h : 340282356779733661637539395458142568448 ≤ v) :
    ¬ Model.roundAt F32.fmt v ≤ (Model.posMaxFinite F32.fmt).toReal := by
  -- the threshold, a binary64 word, does not round to a finite binary32
  set w : Binary64 := ExecFloat.Binary.ofNatBits 0x47EFFFFFF0000000 with hw
  have hwf : Fin64 w := by decide
  have hwv : val w = 340282356779733661637539395458142568448 := by
    rw [val_of_word w hwf (by decide)]
    have : ExecFloat.Binary.toNatBits w = 0x47EFFFFFF0000000 := by decide
    rw [this]
    norm_num
  obtain ⟨d0, hd0, hc0⟩ := rnd_eq (ExecFloat.Binary.toModel w) hwf
  have hinf0 : (Model.roundDyadic F32.fmt d0).isFinite = false := by
    rw [← hc0]; decide
  have hbig0 : ¬ |Model.roundAt F32.fmt d0.toReal| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    intro hle
    have := ((Model.roundDyadic_spec F32.fmt d0).1 hle).1
    rw [hinf0] at this; exact Bool.false_ne_true this
  have hd0v : d0.toReal = val w := hd0
  rw [hd0v, hwv] at hbig0
  -- and so does everything above it
  have hpos : 0 ≤ Model.roundAt F32.fmt (340282356779733661637539395458142568448 : ℝ) := by
    have := Model.roundAt_mono F32.fmt (show (0 : ℝ) ≤ 340282356779733661637539395458142568448 by norm_num)
    rwa [show Model.roundAt F32.fmt 0 = 0 from F32.roundAt_of_onGrid F32.onGrid_zero] at this
  rw [abs_of_nonneg hpos] at hbig0
  exact fun hle => hbig0 ((Model.roundAt_mono F32.fmt h).trans hle)

/-- `rnd` gives `+∞` from the overflow threshold `2^128 - 2^103` up. -/
theorem rnd_inf {a : Binary64} (ha : Fin64 a)
    (h : 340282356779733661637539395458142568448 ≤ val a) :
    rndF a = ExecFloat.Binary.ofNatBits 0x7f800000 := by
  obtain ⟨d, hd, hc⟩ := rnd_eq (ExecFloat.Binary.toModel a) ha
  have hv : val a = d.toReal := hd.symm
  have hg := round32_gt_max h
  have hbig : ¬ |Model.roundAt F32.fmt d.toReal| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [← hv]; exact fun hle => hg ((le_abs_self _).trans hle)
  have hneg : d.negative = false := dyadic_neg_false d (by
    rw [← hv]; exact lt_of_lt_of_le (show (0 : ℝ) < 340282356779733661637539395458142568448 by norm_num) h)
  have ho : Model.roundDyadic F32.fmt d = Model.nativeOverflow F32.fmt d.negative :=
    (Model.roundDyadic_spec F32.fmt d).2 (by
      rw [F32.posMax_eq] at hbig ⊢; norm_num at hbig ⊢; exact hbig)
  unfold rndF
  rw [hc]
  rw [ho, hneg]
  decide

/-- `rnd` keeps the sign of a positive value: the word has its sign bit clear, even on `+0` and
`+∞`. -/
theorem rnd_bits_pos {a : Binary64} (ha : Fin64 a) (h0 : 0 < val a) :
    ExecFloat.Binary.toNatBits (rndF a) < 2 ^ 31 := by
  obtain ⟨d, hd, hc⟩ := rnd_eq (ExecFloat.Binary.toModel a) ha
  have hneg : d.negative = false := dyadic_neg_false d (by rw [hd]; exact h0)
  have hs : Model.signBit (ExecFloat.Binary.toModel (rndF a)) = false :=
    (congrArg Model.signBit (ExecFloat.Binary.toModel_ofModel _)).trans
      (by rw [hc]; exact (Model.signBit_roundDyadic (by decide) d).trans hneg)
  obtain ⟨hsb, -, -⟩ := F32.fields_of_word (ExecFloat.Binary.toModel (rndF a))
  have h2 := hsb.symm.trans hs
  simp only [decide_eq_false_iff_not] at h2
  have h3 : ¬ (ExecFloat.Binary.toNatBits (rndF a) / 2 ^ 31 = 1) := h2
  have h4 : ExecFloat.Binary.toNatBits (rndF a) < 2 ^ 32 :=
    (ExecFloat.Binary.toModel (rndF a)).toNatBits_lt_two_pow
  omega

end Mathri.F64
