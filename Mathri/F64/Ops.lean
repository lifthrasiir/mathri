/-
The binary64 grid and the binary64 operations of MathriIR, as `Mathri.F32.Grid` and
`Mathri.F32.Ops` are for binary32: when a result is finite, how far it is from the exact real
result, and when it is exact; and the two conversions between binary32 and binary64.

`u = 2^-53` is the unit roundoff and `η = 2^-1075` half the subnormal spacing.
-/
module

public import Mathri.F32.Ops

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

/-- The binary64 descriptor. -/
abbrev fmt : FloatFormat := FloatFormat.binary64

/-- The real value of a binary64 word (meaningful for finite words). -/
noncomputable abbrev val (x : Binary64) : ℝ := ExecFloat.Binary.toReal x

/-- Whether a binary64 value is finite. -/
abbrev Fin64 (x : Binary64) : Prop := ExecFloat.Binary.isFinite x = true

/-- Unit roundoff. -/
noncomputable abbrev u : ℝ := 2 ^ (-53 : ℤ)
/-- Half the subnormal spacing. -/
noncomputable abbrev η : ℝ := 2 ^ (-1075 : ℤ)

theorem fmt_minSub : fmt.minSubnormalExponent = -1074 := by decide
theorem fmt_frac : fmt.fracWidth = 52 := by decide
theorem fmt_ieee : fmt.isIEEE = true := by decide

/-- The binary64 grid: a 53-bit integer times a power of two no smaller than `2^-1074`. -/
def OnGrid (x : ℝ) : Prop := ∃ m e : ℤ, x = m * 2 ^ e ∧ |m| < 2 ^ 53 ∧ -1074 ≤ e

theorem onGrid_iff (x : ℝ) :
    GenericRepresentable binaryRadix (Model.fexpOf fmt) x ↔ OnGrid x := by
  unfold Model.fexpOf
  rw [genericRepresentable_flt_iff _ _ (by decide)]
  rw [fmt_minSub, fmt_frac]
  constructor
  · rintro ⟨-, f, hx, hm, he⟩
    refine ⟨f.mantissa, f.exponent, ?_, ?_, he⟩
    · rw [hx]; simp [FloatLib.Floats.Formats.Flocq.toReal, bpow, binaryRadix, Radix.toReal]
    · have : (f.mantissa.natAbs : ℤ) < 2 ^ 53 := by
        exact_mod_cast (by simpa [binaryRadix] using hm)
      rwa [Int.natCast_natAbs] at this
  · rintro ⟨m, e, hx, hm, he⟩
    refine ⟨by decide, ⟨m, e⟩, ?_, ?_, he⟩
    · rw [hx]; simp [FloatLib.Floats.Formats.Flocq.toReal, bpow, binaryRadix, Radix.toReal]
    · have : (m.natAbs : ℤ) < 2 ^ 53 := by rwa [Int.natCast_natAbs]
      simpa [binaryRadix] using (by exact_mod_cast this : m.natAbs < 2 ^ 53)

theorem roundAt_of_onGrid {x : ℝ} (h : OnGrid x) : Model.roundAt fmt x = x :=
  Model.roundAt_of_genericFormat fmt ((onGrid_iff x).2 h)

theorem onGrid_val {x : Binary64} (h : Fin64 x) : OnGrid (val x) :=
  (onGrid_iff _).1 (Model.toReal_genericFormat_of_isFinite _ h)

theorem onGrid_of_int (n e : ℤ) (hn : |n| < 2 ^ 53) (he : -1074 ≤ e) :
    OnGrid ((n : ℝ) * 2 ^ e) :=
  ⟨n, e, rfl, hn, he⟩

/-- A grid point at or above `2^E` (`E ≥ -1022`) is an integer multiple of `2^(E-52)`. -/
theorem exists_int_of_le {x : ℝ} (h : OnGrid x) (E : ℤ) (hx : (2 : ℝ) ^ E ≤ |x|) :
    ∃ n : ℤ, x = n * 2 ^ (E - 52) := by
  obtain ⟨m, e, rfl, hm, -⟩ := h
  have hlt : (2 : ℝ) ^ E < 2 ^ (e + 53) := by
    calc (2 : ℝ) ^ E ≤ |(m : ℝ) * 2 ^ e| := hx
      _ = |(m : ℝ)| * 2 ^ e := by rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0:ℝ) < 2) e)]
      _ < 2 ^ 53 * 2 ^ e := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          exact_mod_cast hm
      _ = 2 ^ (e + 53) := by rw [zpow_add₀ (by norm_num)]; ring
  have he : E - 52 ≤ e := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hlt
    omega
  refine ⟨m * 2 ^ (e - (E - 52)).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2
  omega

set_option maxRecDepth 100000 in
theorem posMax_eq : (Model.posMaxFinite fmt).toReal = 9007199254740991 * 2 ^ (971 : ℤ) := by
  rw [Model.toReal_posMaxFinite_of_eq fmt (significand := 9007199254740991) (exponent := 971)
    (by decide) (by decide)]
  norm_num

theorem big_le_posMax : (2 : ℝ) ^ (1023 : ℤ) ≤ (Model.posMaxFinite fmt).toReal := by
  rw [posMax_eq, show (1023 : ℤ) = 52 + 971 by norm_num, zpow_add₀ (by norm_num)]
  have : (0 : ℝ) < 2 ^ (971 : ℤ) := by positivity
  generalize (2 : ℝ) ^ (971 : ℤ) = c at this ⊢
  norm_num
  nlinarith

theorem halfUlp_le (z : ℝ) : Model.halfUlpAt fmt z ≤ u * |z| + η := by
  have h := Model.halfUlpAt_le fmt z
  rwa [Model.unitRoundoffAt_eq, Model.underflowErrorAt_eq, fmt_frac, fmt_minSub] at h

/-- Nearest rounding at binary64 is within `u·|z| + η` of `z`. -/
theorem roundAt_err (z : ℝ) : |Model.roundAt fmt z - z| ≤ u * |z| + η :=
  (Model.abs_roundAt_sub_le fmt z).trans (halfUlp_le z)

section

variable {a b : Binary64}

theorem mul_fin (ha : Fin64 a) (hb : Fin64 b) (hr : |val a * val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (a * b) := by
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hMul]
  refine Model.isFinite_mul_of_abs_mul_le_posMaxFinite _ _ fmt_ieee ha hb ?_
  rw [← abs_mul]; exact hr.trans big_le_posMax

theorem add_fin (ha : Fin64 a) (hb : Fin64 b) (hr : |val a + val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (a + b) := by
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hAdd]
  exact Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite _ _ fmt_ieee ha hb
    (hr.trans big_le_posMax)

theorem sub_fin (ha : Fin64 a) (hb : Fin64 b) (hr : |val a - val b| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (a - b) := by
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hSub]
  exact Model.isFinite_sub_of_abs_toReal_sub_le_posMaxFinite _ _ fmt_ieee ha hb
    (hr.trans big_le_posMax)

theorem add_val (h : Fin64 (a + b)) : val (a + b) = Model.roundAt fmt (val a + val b) := by
  rw [val, ExecFloat.Binary.toReal_add_eq_roundAt h]; rfl

theorem sub_val (h : Fin64 (a - b)) : val (a - b) = Model.roundAt fmt (val a - val b) := by
  rw [val, ExecFloat.Binary.toReal_sub_eq_roundAt h]; rfl

theorem mul_val (h : Fin64 (a * b)) : val (a * b) = Model.roundAt fmt (val a * val b) := by
  have h' : (Model.mul (ExecFloat.Binary.toModel a) (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin64 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hMul] at h
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_hMul]
  exact Model.toReal_mul_eq_roundAt _ _ fmt_ieee h'

theorem div_fin (ha : Fin64 a) (hb : Fin64 b) (hb0 : val b ≠ 0)
    (hr : |val a / val b| ≤ 2 ^ (1023 : ℤ)) : Fin64 (a / b) := by
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hDiv]
  refine Model.isFinite_div_of_abs_div_le_posMaxFinite _ _ fmt_ieee ha hb ?_ (hr.trans big_le_posMax)
  cases hz : (ExecFloat.Binary.toModel b).isZero
  · rfl
  · exact absurd (Model.toReal_eq_zero_of_isZero _ hz) hb0

theorem div_val (hb : Fin64 b) (h : Fin64 (a / b)) :
    val (a / b) = Model.roundAt fmt (val a / val b) := by
  have h' : (Model.div (ExecFloat.Binary.toModel a) (ExecFloat.Binary.toModel b)).isFinite = true := by
    unfold Fin64 ExecFloat.Binary.isFinite at h; rwa [ExecFloat.Binary.toModel_hDiv] at h
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_hDiv]
  exact Model.toReal_div_eq_roundAt _ _ fmt_ieee hb h'

theorem neg_fin (ha : Fin64 a) : Fin64 (-a) := by
  unfold Fin64; rw [ExecFloat.Binary.isFinite_neg]; exact ha

theorem fma_fin {c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) : Fin64 (ExecFloat.Binary.fma a b c) := by
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.isFinite_fma_of_abs_toReal_fma_le_posMaxFinite _ _ _ fmt_ieee ha hb hc
    (hr.trans big_le_posMax)

theorem fma_val {c : Binary64} (h : Fin64 (ExecFloat.Binary.fma a b c)) :
    val (ExecFloat.Binary.fma a b c) = Model.roundAt fmt (val a * val b + val c) := by
  rw [val, ExecFloat.Binary.toReal_fma_eq_roundAt h]; rfl

theorem fma_exact {c : Binary64} (h : Fin64 (ExecFloat.Binary.fma a b c))
    (hg : OnGrid (val a * val b + val c)) :
    val (ExecFloat.Binary.fma a b c) = val a * val b + val c := by
  rw [fma_val h]; exact roundAt_of_onGrid hg

theorem add_exact (h : Fin64 (a + b)) (hg : OnGrid (val a + val b)) : val (a + b) = val a + val b := by
  rw [add_val h]; exact roundAt_of_onGrid hg

theorem sub_exact (h : Fin64 (a - b)) (hg : OnGrid (val a - val b)) : val (a - b) = val a - val b := by
  rw [sub_val h]; exact roundAt_of_onGrid hg

theorem mul_exact (h : Fin64 (a * b)) (hg : OnGrid (val a * val b)) : val (a * b) = val a * val b := by
  rw [mul_val h]; exact roundAt_of_onGrid hg

/-- The square root of a finite `a ≥ 0` (`+0`, `-0` included) is finite. -/
theorem sqrt_fin (ha : Fin64 a) (h0 : 0 ≤ val a) : Fin64 (ExecFloat.Binary.sqrt a) := by
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_sqrt]
  exact Model.isFinite_sqrt_of_isFinite _ fmt_ieee ha
    (Model.isZero_or_signBit_eq_false_of_toReal_nonneg _ ha h0)

/-- The square root of a finite `a ≥ 0`, rounded once. -/
theorem sqrt_val (ha : Fin64 a) (h0 : 0 ≤ val a) :
    val (ExecFloat.Binary.sqrt a) = Model.roundAt fmt (Real.sqrt (val a)) := by
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_sqrt]
  exact Model.toReal_sqrt_eq_roundAt _ fmt_ieee ha
    (Model.isZero_or_signBit_eq_false_of_toReal_nonneg _ ha h0)

theorem val_neg (ha : Fin64 a) : val (-a) = -val a := by
  unfold val ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_neg]
  exact Model.toReal_neg _ ha

theorem lt_iff (ha : Fin64 a) (hb : Fin64 b) : a < b ↔ val a < val b :=
  ExecFloat.Binary.lt_iff_toReal_lt ha hb

end

/-- Rounding to nearest is no farther than any grid point. -/
theorem round_nearest {g : ℝ} (hg : OnGrid g) (z : ℝ) :
    |Model.roundAt fmt z - z| ≤ |g - z| :=
  Model.abs_roundAt_sub_le_abs_sub fmt ((onGrid_iff _).2 hg) z

theorem onGrid_roundAt (z : ℝ) : OnGrid (Model.roundAt fmt z) :=
  (onGrid_iff _).1 (Model.genericFormat_roundAt fmt z)

/-- An integer below `2^53` in magnitude is a grid point. -/
theorem onGrid_int (n : ℤ) (hn : |n| < 2 ^ 53) : OnGrid (n : ℝ) :=
  ⟨n, 0, by simp, hn, by norm_num⟩

/-! ## Decoding constant words -/

/-- The word `w` is a finite binary64 of value `q`. -/
def decodes (w : Nat) (q : ℚ) : Bool :=
  ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary64) == some q

theorem of_decodes {w : Nat} {q : ℚ} (h : decodes w q = true) :
    Fin64 (ExecFloat.Binary.ofNatBits w : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits w : Binary64) = q := by
  have h' : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary64) = some q := by
    simpa [decodes] using h
  exact ⟨Model.Algebraic.isFinite_of_toRat?_eq_some
    (value := ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits w : Binary64)) h',
    ExecFloat.Binary.toReal_of_toRat?_eq_some h'⟩

/-! ## Words -/

/-- The binary64 of a word (`f64w` is the same, under the name the binary32 programs use). -/
abbrev d64 (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w
abbrev f64w (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w

/-- The word of a binary64. -/
abbrev bits64 (x : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)

/-- The word of `1`. -/
def wOne64 : Nat := 0x3ff0000000000000

end Mathri.F64
