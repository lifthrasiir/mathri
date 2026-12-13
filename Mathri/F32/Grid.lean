/-
The binary32 grid: which reals are binary32 values, when an operation is exact, and the ulp.

Everything here is about real numbers and FloatLib's `roundAt`; nothing is about a specific program.
-/
module

public import FloatLib.Floats.ExecFloat.Backends.Kernel.Exact
public import FloatLib.Floats.ExecFloat.Backends.Kernel.Plumbing
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.Rational
public import FloatLib.Floats.Formats.BinaryInterchange.Analysis.RoundedDifference
public import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.CopySign
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.NativeDispatch
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Operations.Proof
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Real
public import FloatLib.Floats.Formats.BinaryInterchange.Configured.Recommended.KernelPath
public import FloatLib.Floats.Formats.BinaryInterchange.Conversion.Cast.Through
public import FloatLib.Floats.Formats.BinaryInterchange.DType.Semantics
public import FloatLib.Numerics.Enclosure.Expression.ConstraintProof
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Pi.Irrational
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Artanh

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

/-- The binary32 descriptor. -/
abbrev fmt : FloatFormat := FloatFormat.binary32

/-- The real value of a binary32 word (meaningful for finite words). -/
noncomputable abbrev val (x : Binary32) : ℝ := ExecFloat.Binary.toReal x

/-- The binary32 grid: a 24-bit integer times a power of two no smaller than `2^-149`. -/
def OnGrid (x : ℝ) : Prop := ∃ m e : ℤ, x = m * 2 ^ e ∧ |m| < 2 ^ 24 ∧ -149 ≤ e

theorem fmt_minSub : fmt.minSubnormalExponent = -149 := by decide
theorem fmt_frac : fmt.fracWidth = 23 := by decide

theorem onGrid_iff (x : ℝ) :
    GenericRepresentable binaryRadix (Model.fexpOf fmt) x ↔ OnGrid x := by
  unfold Model.fexpOf
  rw [genericRepresentable_flt_iff _ _ (by decide)]
  rw [fmt_minSub, fmt_frac]
  constructor
  · rintro ⟨-, f, hx, hm, he⟩
    refine ⟨f.mantissa, f.exponent, ?_, ?_, he⟩
    · rw [hx]; simp [FloatLib.Floats.Formats.Flocq.toReal, bpow, binaryRadix, Radix.toReal]
    · have : (f.mantissa.natAbs : ℤ) < 2 ^ 24 := by
        exact_mod_cast (by simpa [binaryRadix] using hm)
      rwa [Int.natCast_natAbs] at this
  · rintro ⟨m, e, hx, hm, he⟩
    refine ⟨by decide, ⟨m, e⟩, ?_, ?_, he⟩
    · rw [hx]; simp [FloatLib.Floats.Formats.Flocq.toReal, bpow, binaryRadix, Radix.toReal]
    · have : (m.natAbs : ℤ) < 2 ^ 24 := by rwa [Int.natCast_natAbs]
      simpa [binaryRadix] using (by exact_mod_cast this : m.natAbs < 2 ^ 24)

/-- Rounding fixes a grid point. -/
theorem roundAt_of_onGrid {x : ℝ} (h : OnGrid x) : Model.roundAt fmt x = x :=
  Model.roundAt_of_genericFormat fmt ((onGrid_iff x).2 h)

/-- Every finite binary32 value is a grid point. -/
theorem onGrid_val {x : Binary32} (h : ExecFloat.Binary.isFinite x = true) : OnGrid (val x) :=
  (onGrid_iff _).1 (Model.toReal_genericFormat_of_isFinite _ h)

/-- A grid point at or above `2^E` (`E ≥ -126`) is an integer multiple of `2^(E-23)`. -/
theorem exists_int_of_le {x : ℝ} (h : OnGrid x) (E : ℤ) (hx : (2 : ℝ) ^ E ≤ |x|) :
    ∃ n : ℤ, x = n * 2 ^ (E - 23) := by
  obtain ⟨m, e, rfl, hm, -⟩ := h
  have hlt : (2 : ℝ) ^ E < 2 ^ (e + 24) := by
    calc (2 : ℝ) ^ E ≤ |(m : ℝ) * 2 ^ e| := hx
      _ = |(m : ℝ)| * 2 ^ e := by rw [abs_mul, abs_of_pos (zpow_pos (by norm_num : (0:ℝ) < 2) e)]
      _ < 2 ^ 24 * 2 ^ e := by
          apply mul_lt_mul_of_pos_right _ (by positivity)
          exact_mod_cast hm
      _ = 2 ^ (e + 24) := by rw [zpow_add₀ (by norm_num)]; ring
  have he : E - 23 ≤ e := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 hlt
    omega
  refine ⟨m * 2 ^ (e - (E - 23)).toNat, ?_⟩
  push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]
  congr 2
  omega

/-- An integer multiple of a power of two is a grid point when the integer has at most 24 bits. -/
theorem onGrid_of_int (n e : ℤ) (hn : |n| < 2 ^ 24) (he : -149 ≤ e) :
    OnGrid ((n : ℝ) * 2 ^ e) :=
  ⟨n, e, rfl, hn, he⟩

/-- Rounding is exact on an integer multiple of `2^e` with at most 24 bits. -/
theorem roundAt_int_mul (n e : ℤ) (hn : |n| < 2 ^ 24) (he : -149 ≤ e) :
    Model.roundAt fmt ((n : ℝ) * 2 ^ e) = n * 2 ^ e :=
  roundAt_of_onGrid (onGrid_of_int n e hn he)

/-! ## The unit in the last place -/

/-- `ulp` of a binary32 result: the spacing of the grid at that real. -/
noncomputable abbrev ulp (v : ℝ) : ℝ := Model.ulpAt fmt v

theorem ulp_ge (v : ℝ) : 2 ^ (-24 : ℤ) * |v| ≤ ulp v := by
  by_cases hv : v = 0
  · subst hv
    simp only [abs_zero, mul_zero]
    obtain ⟨e, -, h⟩ := Model.exists_ulpAt_eq_bpow fmt (0 : ℝ)
    unfold ulp; rw [h]; exact (bpow.pos _ _).le
  · unfold ulp Model.ulpAt
    rw [ulp.of_ne_zero _ _ _ hv]
    unfold cexp Model.fexpOf fltExp
    have hm := abs_lt_bpow_magnitude binaryRadix v
    set M := magnitude binaryRadix v
    have h2 : bpow binaryRadix (M - (fmt.fracWidth + 1 : ℕ)) ≤
        bpow binaryRadix (max (M - (fmt.fracWidth + 1 : ℕ)) fmt.minSubnormalExponent) :=
      (bpow_le_bpow_iff _ _ _).2 (le_max_left _ _)
    refine le_trans ?_ h2
    simp only [bpow, binaryRadix, Radix.toReal, fmt_frac] at hm ⊢
    push_cast at hm ⊢
    rw [show M - 24 = -24 + M by ring, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left hm.le (by positivity)

/-- Half an ulp is at least `2^-25·|v|`. -/
theorem half_ulp_rel (v : ℝ) : 2 ^ (-25 : ℤ) * |v| ≤ ulp v / 2 := by
  have := ulp_ge v
  rw [show (2 : ℝ) ^ (-25 : ℤ) * |v| = 2 ^ (-24 : ℤ) * |v| / 2 by
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 2 ^ (-24 : ℤ) / 2 by norm_num]; ring]
  generalize (2 : ℝ) ^ (-24 : ℤ) * |v| = a at this ⊢
  linarith

end Mathri.F32
