module

public import Mathri.F64.Mode
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.SquareRoot
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rounded
public import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Positive
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SqrtSemantics
public import Mathri.F64.EFT

@[expose] public section

/-!
# Square root in any rounding mode

FloatLib proves `sqrt` correct (finite, value `roundAt` of the exact square root) in
round-to-nearest only; in the directed modes it gives one-sided bounds. The directed modes round
an integer square-root bracket `lo·2^c ≤ √x ≤ hi·2^c` (`sqrtDyadicBracket`), with `lo` of
exactly `p` bits; there `c` is the canonical exponent of `√x`, so the two ends are the floor and
the ceiling of its scaled mantissa `√s` (`s` an integer), which is never a tie.
-/

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib
open Mathri.IR (Mode)

section Bracket

open Model

variable (F : FloatFormat)

/-- The integer square-root bracket of a positive dyadic of at most `p` bits. -/
private theorem bracket (d : Numerics.Dyadic) (hneg : d.negative = false) (hs0 : d.significand ≠ 0)
    (hs : d.significand < 2 ^ (F.fracWidth + 1)) :
    ∃ (sc lo : ℕ) (c : ℤ),
      sqrtDyadicBracket F d = ⟨⟨false, lo, c⟩, ⟨false, if sc - lo * lo == 0 then lo else lo + 1, c⟩⟩ ∧
      lo = Nat.sqrt sc ∧ Real.sqrt d.toReal = Real.sqrt sc * (2 : ℝ) ^ c ∧
      2 ^ F.fracWidth ≤ lo ∧ lo < 2 ^ (F.fracWidth + 1) ∧
      (d.exponent - 1) / 2 - F.fracWidth ≤ c := by
  have hfw := F.fracWidth_pos
  let odd : Bool := (d.exponent % 2) != 0
  let M : ℕ := if odd then d.significand * 2 else d.significand
  let ev : ℤ := if odd then d.exponent - 1 else d.exponent
  let h : ℤ := ev / 2
  let r : ℕ := Nat.log2 M / 2
  let X : ℕ := F.fracWidth - r
  let sc : ℕ := Nat.shiftLeft M (2 * X)
  have hM0 : M ≠ 0 := by
    simp only [M]; split_ifs <;> omega
  have hMlt : M < 2 ^ (F.fracWidth + 2) := by
    simp only [M]; rw [pow_succ]; split_ifs <;> omega
  have hl1 : 2 ^ Nat.log2 M ≤ M := Nat.log2_self_le hM0
  have hl2 : M < 2 ^ (Nat.log2 M + 1) := Nat.lt_log2_self
  have hlog : Nat.log2 M ≤ F.fracWidth + 1 := by
    have := lt_of_le_of_lt hl1 hMlt
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 this
    omega
  have hrX : r + X = F.fracWidth := by simp only [r, X]; omega
  have hsc : sc = M * 2 ^ (2 * X) := Nat.shiftLeft_eq M (2 * X)
  have hev : ev = 2 * h := by
    simp only [h, ev, odd]
    by_cases ho : d.exponent % 2 = 0 <;> simp [ho] <;> omega
  refine ⟨sc, Nat.sqrt sc, h - Int.ofNat X, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · have hd : d.toReal = (M : ℝ) * (2 : ℝ) ^ ev := by
      obtain ⟨neg, s, e⟩ := d
      simp only at hneg; subst hneg
      rw [Numerics.Dyadic.toReal_mk_false]
      simp only [M, ev, odd]
      by_cases ho : e % 2 = 0
      · simp [ho]
      · simp only [ho, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte]
        push_cast
        rw [mul_assoc, ← zpow_one_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
        congr 2; ring
    have hsq : (Real.sqrt sc * (2 : ℝ) ^ (h - Int.ofNat X)) ^ 2 = d.toReal := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hd, hsc, hev, Nat.cast_mul, Nat.cast_pow,
        Nat.cast_ofNat]
      have e1 : ((2 : ℝ) ^ (h - Int.ofNat X)) ^ 2 = (2 : ℝ) ^ ((h - Int.ofNat X) * 2) := by
        rw [zpow_mul]; norm_cast
      have e2 : (2 : ℝ) ^ (2 * X) = (2 : ℝ) ^ (((2 * X : ℕ)) : ℤ) := (zpow_natCast _ _).symm
      rw [e1, e2, mul_assoc, ← zpow_add₀ (by norm_num)]
      congr 2; simp only [Int.ofNat_eq_natCast]; push_cast; ring
    rw [← hsq, Real.sqrt_sq (by positivity)]
  · rw [Nat.le_sqrt, ← pow_add, hsc]
    calc 2 ^ (F.fracWidth + F.fracWidth) = 2 ^ (2 * r) * 2 ^ (2 * X) := by
          rw [← pow_add]; congr 1; omega
      _ ≤ M * 2 ^ (2 * X) := by
          apply Nat.mul_le_mul_right
          exact le_trans (Nat.pow_le_pow_right (by norm_num) (by simp only [r]; omega)) hl1
  · rw [Nat.sqrt_lt, ← pow_add, hsc]
    calc M * 2 ^ (2 * X) < 2 ^ (Nat.log2 M + 1) * 2 ^ (2 * X) :=
          Nat.mul_lt_mul_of_pos_right hl2 (by positivity)
      _ ≤ 2 ^ (F.fracWidth + 1 + (F.fracWidth + 1)) := by
          rw [← pow_add]; exact Nat.pow_le_pow_right (by norm_num) (by simp only [r] at hrX; omega)
  · simp only [h, ev, odd]
    have : (X : ℤ) ≤ F.fracWidth := by simp only [X]; omega
    by_cases ho : d.exponent % 2 = 0 <;> simp [ho] <;> omega

/-- With `lo = ⌊√s⌋` of exactly `p` bits, `2^c` is the spacing of the grid at `√s·2^c`: its
roundings down and up are `lo·2^c` and `⌈√s⌉·2^c`, and it is never a tie. -/
private theorem sqrt_grid (sc lo : ℕ) (c : ℤ) (hlo : lo = Nat.sqrt sc) (h1 : 2 ^ F.fracWidth ≤ lo)
    (h2 : lo < 2 ^ (F.fracWidth + 1)) (hc : F.minSubnormalExponent ≤ c) :
    roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .down = (lo : ℝ) * (2 : ℝ) ^ c ∧
      roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .up =
        ((if sc - lo * lo == 0 then lo else lo + 1 : ℕ) : ℝ) * (2 : ℝ) ^ c ∧
      roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .nearestAway =
        roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .nearest := by
  set y := Real.sqrt sc * (2 : ℝ) ^ c with hy
  have hs1 : (lo : ℝ) ≤ Real.sqrt sc := by rw [hlo]; exact Real.nat_sqrt_le_real_sqrt
  have hs2 : Real.sqrt sc < (lo : ℝ) + 1 := by rw [hlo]; exact Real.real_sqrt_lt_nat_sqrt_succ
  have hp : (0 : ℝ) < (2 : ℝ) ^ c := by positivity
  have hl1 : (2 : ℝ) ^ F.fracWidth ≤ lo := by exact_mod_cast h1
  have hl2 : (lo : ℝ) + 1 ≤ 2 ^ (F.fracWidth + 1) := by exact_mod_cast h2
  have hy0 : 0 < y := mul_pos (lt_of_lt_of_le (by positivity) (hl1.trans hs1)) hp
  have hmag : magnitude Numerics.binaryRadix y = F.fracWidth + 1 + c := by
    apply magnitude_eq_of_bpow_bounds
    · rw [bpow_binaryRadix, abs_of_pos hy0]
      rw [show (F.fracWidth : ℤ) + 1 + c - 1 = (F.fracWidth : ℕ) + c by ring,
        zpow_add₀ (by norm_num), zpow_natCast]
      exact mul_le_mul_of_nonneg_right (hl1.trans hs1) hp.le
    · rw [bpow_binaryRadix, abs_of_pos hy0]
      rw [show (F.fracWidth : ℤ) + 1 + c = ((F.fracWidth + 1 : ℕ) : ℤ) + c by push_cast; ring,
        zpow_add₀ (by norm_num), zpow_natCast]
      exact mul_lt_mul_of_pos_right (hs2.trans_le hl2) hp
  have hcexp : cexp Numerics.binaryRadix (fexpOf F) y = c := by
    rw [cexp, hmag]; unfold fexpOf fltExp; omega
  have hsm : scaledMantissa Numerics.binaryRadix (fexpOf F) y = Real.sqrt sc := by
    rw [scaledMantissa_eq_div, hcexp, bpow_binaryRadix, hy, mul_div_cancel_right₀ _ hp.ne']
  have hround (rnd : ℝ → ℤ) (k : ℤ) (hk : rnd (Real.sqrt sc) = k) :
      round (β := Numerics.binaryRadix) (fexp := fexpOf F) rnd y = (k : ℝ) * (2 : ℝ) ^ c := by
    rw [round_eq_toReal_of_scaled_round_eq rnd y k (by rw [hsm, hk]), hcexp]
    simp [FloatLib.Floats.Formats.Flocq.toReal, bpow_binaryRadix]
  refine ⟨hround floorRound lo ?_, hround ceilRound _ ?_, ?_⟩
  · unfold floorRound; rw [hlo]; exact Real.floor_real_sqrt_eq_nat_sqrt
  · unfold ceilRound
    have hsq : lo * lo ≤ sc := by rw [hlo]; exact Nat.sqrt_le sc
    by_cases he : sc - lo * lo = 0
    · have : sc = lo * lo := by omega
      simp only [he, beq_self_eq_true, ↓reduceIte]
      rw [this, Nat.cast_mul, Real.sqrt_mul_self (Nat.cast_nonneg _)]; simp
    · simp only [beq_iff_eq, he, ↓reduceIte]
      rw [Int.ceil_eq_iff]
      refine ⟨?_, ?_⟩
      · push_cast
        rcases hs1.lt_or_eq with h | h
        · linarith only [h]
        · exfalso
          have : (sc : ℝ) = lo * lo := by
            rw [← Real.sq_sqrt (Nat.cast_nonneg sc), ← h]; ring
          have : sc = lo * lo := by exact_mod_cast this
          omega
      · push_cast; linarith only [hs2]
  · change round (β := Numerics.binaryRadix) (fexp := fexpOf F)
      (nearestChoice nearestAwayChoice) y = round (β := Numerics.binaryRadix)
      (fexp := fexpOf F) nearestEven y
    apply round_congr
    rw [← nearestChoice_even_eq, hsm]
    refine nearestChoice_eq_of_fract_ne_half _ _ (fun hf => ?_)
    have hfl : (⌊Real.sqrt sc⌋ : ℝ) = lo := by
      rw [hlo, Real.floor_real_sqrt_eq_nat_sqrt]; simp
    have hv : Real.sqrt sc = lo + 1 / 2 := by
      rw [← Int.floor_add_fract (Real.sqrt sc), hf, hfl]
    have : (4 * sc : ℝ) = 4 * (lo * lo + lo) + 1 := by
      have := Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) sc)
      rw [hv] at this; linarith only [this]
    have : 4 * sc = 4 * (lo * lo + lo) + 1 := by exact_mod_cast this
    omega

private theorem roundAt_idem (z : ℝ) (m : IEEERoundingMode) :
    roundAt F (roundAt F z m) m = roundAt F z m := by
  apply roundAt_of_genericFormat
  rw [roundAt_eq_round]
  exact genericRepresentable_round _ _

/-- Square root of a finite nonnegative value, with a root at most the largest finite value, is
finite and is the grid rounding of the root, in every mode (formats whose subnormal range reaches
below the root of the least subnormal, as binary64). -/
private theorem sqrt_finite_roundAtM (hF : F.isIEEE = true)
    (hsub : F.minSubnormalExponent ≤ (F.minSubnormalExponent - 1) / 2 - F.fracWidth)
    {x : Model F} (m : IEEERoundingMode) (hx : isFinite x = true) (h0 : 0 ≤ toReal x)
    (hb : Real.sqrt (toReal x) ≤ toReal (posMaxFinite F)) :
    isFinite (sqrt x (mode := m)) = true ∧
      toReal (sqrt x (mode := m)) = roundAt F (Real.sqrt (toReal x)) m := by
  by_cases hz : isZero x = true
  · rw [sqrt_of_isZero hz, toReal_eq_zero_of_isZero x hz, Real.sqrt_zero,
      roundAt_of_genericFormat F genericRepresentable_zero m]
    exact ⟨hx, rfl⟩
  have hzero : isZero x = false := Bool.eq_false_iff.mpr hz
  have hsign : signBit x = false :=
    (isZero_or_signBit_eq_false_of_toReal_nonneg x hx h0).resolve_left hz
  obtain ⟨d, hd⟩ := exists_toDyadic?_of_isFinite hx
  have hneg : d.negative = false := (sign_eq_signBit_of_toDyadic?_some hd).trans hsign
  have hs0 := significand_ne_zero_of_toDyadic?_some_of_isZero_eq_false hd hzero
  obtain ⟨hs, he⟩ := toDyadic?_significand_lt_and_minSubnormalExponent_le x hd
  have hxd : toReal x = d.toReal := by simp [toReal_eq, hd]
  obtain ⟨sc, lo, c, hB, hlo, hsq, h1, h2, hc⟩ := bracket F d hneg hs0 hs
  have hc' : F.minSubnormalExponent ≤ c := by omega
  obtain ⟨hdown, hup, hna⟩ := sqrt_grid F sc lo c hlo h1 h2 hc'
  rw [hxd] at hb h0 ⊢
  rw [hsq] at hb ⊢
  have hy0 : 0 ≤ Real.sqrt sc * (2 : ℝ) ^ c := by positivity
  have hchoose := chooseNaN1_none_of_isFinite x hx
  have hinf := isInfinite_eq_false_of_isFinite_eq_true x hx
  have hnear : isFinite (sqrt x) = true ∧
      toReal (sqrt x) = roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .nearest := by
    refine ⟨isFinite_sqrt_of_isFinite x hF hx (Or.inr hsign), ?_⟩
    rw [toReal_sqrt_eq_roundAt x hF hx (Or.inr hsign), hxd, hsq]
  -- the directed ends
  have hupv : isFinite (Internal.Directed.roundDyadic F .up (sqrtDyadicBracket F d).upper) = true ∧
      toReal (Internal.Directed.roundDyadic F .up (sqrtDyadicBracket F d).upper) =
        roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .up := by
    have hU : (sqrtDyadicBracket F d).upper.toReal = roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .up := by
      rw [hB, hup, Numerics.Dyadic.toReal_mk_false]
    have hle : roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .up ≤ toReal (posMaxFinite F) := by
      change round (β := Numerics.binaryRadix) (fexp := fexpOf F) ceilRound _ ≤ _
      exact round_le_generic ceilRound
        (toReal_genericFormat_of_isFinite _ (isFinite_posMaxFinite F)) hb
    have hge : 0 ≤ roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .up := by
      exact hy0.trans (le_round_ceil _)
    have := Internal.Directed.roundDyadic_finite_roundAt F hF .up (sqrtDyadicBracket F d).upper
      (by rw [hU, abs_of_nonneg hge]; exact hle)
    rwa [hU, roundAt_idem] at this
  have hdnv : isFinite (Internal.Directed.roundDyadic F .down (sqrtDyadicBracket F d).lower) =
        true ∧
      toReal (Internal.Directed.roundDyadic F .down (sqrtDyadicBracket F d).lower) =
        roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .down := by
    have hL : (sqrtDyadicBracket F d).lower.toReal =
        roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .down := by
      rw [hB, hdown, Numerics.Dyadic.toReal_mk_false]
    have hle : roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .down ≤ Real.sqrt sc * (2 : ℝ) ^ c := by
      change round (β := Numerics.binaryRadix) (fexp := fexpOf F) floorRound _ ≤ _
      exact round_floor_le _
    have hge : 0 ≤ roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .down := by
      rw [hdown]; positivity
    have := Internal.Directed.roundDyadic_finite_roundAt F hF .down (sqrtDyadicBracket F d).lower
      (by rw [hL, abs_of_nonneg hge]; exact hle.trans hb)
    rwa [hL, roundAt_idem] at this
  have hrz : roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .towardZero =
      roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .down := by
    rw [roundAt_of_nonneg F (by decide) (by decide) hy0]; rfl
  have hra : roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .away =
      roundAt F (Real.sqrt sc * (2 : ℝ) ^ c) .up := by
    rw [roundAt_of_nonneg F (by decide) (by decide) hy0]; rfl
  cases m with
  | nearest => exact hnear
  | nearestAway => rw [hna]; exact hnear
  | up =>
    have hv : sqrt x (mode := .up) = roundDyadicUp F (sqrtDyadicBracket F d).upper := by
      simp [sqrt, Internal.Directed.sqrt, hchoose, hinf, hzero, hsign, hd]
    rw [hv]; exact hupv
  | away =>
    have hv : sqrt x (mode := .away) = roundDyadicUp F (sqrtDyadicBracket F d).upper := by
      simp [sqrt, Internal.Directed.sqrt, hchoose, hinf, hzero, hsign, hd]
    rw [hv, hra]; exact hupv
  | down =>
    have hv : sqrt x (mode := .down) = roundDyadicDown F (sqrtDyadicBracket F d).lower := by
      simp [sqrt, Internal.Directed.sqrt, hchoose, hinf, hzero, hsign, hd]
    rw [hv]; exact hdnv
  | towardZero =>
    have hv : sqrt x (mode := .towardZero) =
        roundDyadicDown F (sqrtDyadicBracket F d).lower := by
      simp [sqrt, Internal.Directed.sqrt, hchoose, hinf, hzero, hsign, hd]
    rw [hv, hrz]; exact hdnv

end Bracket

section

private theorem sqrt_le_of_le {v P : ℝ} (h1 : 1 ≤ P) (h0 : 0 ≤ v) (hv : v ≤ P) : Real.sqrt v ≤ P := by
  have hs := Real.sq_sqrt h0
  have hq := sq_nonneg (Real.sqrt v - 1)
  have : Real.sqrt v ≤ (v + 1) / 2 := by nlinarith only [hs, hq]
  linarith only [this, hv, h1]

variable (m : Mode) {a : Binary64}

/-- Binary64 square root in the mode `m`: finite, the rounding in `m` of the exact root. -/
theorem sqrtM_spec (ha : Fin64 a) (h0 : 0 ≤ val a) :
    Fin64 (ExecFloat.Binary.sqrt a m) ∧
      val (ExecFloat.Binary.sqrt a m) = Model.roundAt fmt (Real.sqrt (val a)) m := by
  have hmax := Model.abs_toReal_le_posMaxFinite_of_isFinite _ ha
  have h1 : (1 : ℝ) ≤ (Model.posMaxFinite fmt).toReal :=
    le_trans (one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (0 : ℤ) ≤ 1023))
      big_le_posMax
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
  rw [ExecFloat.Binary.toModel_sqrt]
  refine sqrt_finite_roundAtM fmt fmt_ieee (by rw [fmt_minSub, fmt_frac]; norm_num) m ha h0 ?_
  exact sqrt_le_of_le h1 h0 ((le_abs_self _).trans hmax)

theorem sqrtM_err (ha : Fin64 a) (h0 : 0 ≤ val a) :
    Fin64 (ExecFloat.Binary.sqrt a m) ∧
      |val (ExecFloat.Binary.sqrt a m) - Real.sqrt (val a)| ≤
        2 * u * |Real.sqrt (val a)| + 2 * η := by
  obtain ⟨f, v⟩ := sqrtM_spec m ha h0
  exact ⟨f, by rw [v]; exact roundAtM_err m _⟩

/-- The square root of a zero is a zero, in any mode. -/
theorem sqrtM_zero (ha : Fin64 a) (h0 : val a = 0) :
    Fin64 (ExecFloat.Binary.sqrt a m) ∧ val (ExecFloat.Binary.sqrt a m) = 0 := by
  obtain ⟨f, v⟩ := sqrtM_spec m ha h0.ge
  rw [h0, Real.sqrt_zero] at v
  exact ⟨f, v.trans (roundAtM_of_onGrid m onGrid_zero)⟩

end

end Mathri.F64
