/-
π to 2^-228 (and to 2^-268), from FloatLib's Machin enclosure of π/4 (`piQuarter_bounds`). Mathlib's decimal
bounds stop at 10^-20, too coarse for Payne–Hanek tables and for distances to multiples of π
beyond 2^15.
-/
import FloatLib.Numerics.Enclosure.Constants.Proof

namespace Mathri.Real

/-- A lower bound of π: `⌊π·2^230⌋ - 1` over `2^230`. -/
def piLo : ℚ := 5420618905004357163313551884557751754721900482898837774377646313875002 / 2 ^ 230

/-- An upper bound of π: `⌈π·2^230⌉ + 1` over `2^230`. -/
def piHi : ℚ := 5420618905004357163313551884557751754721900482898837774377646313875005 / 2 ^ 230

private theorem machin_lo : piLo < 4 * (FloatLib.Numerics.Enclosure.piQuarter 50).lo := by
  decide +kernel

private theorem machin_hi : 4 * (FloatLib.Numerics.Enclosure.piQuarter 50).hi < piHi := by
  decide +kernel

theorem piLo_lt : (piLo : ℝ) < Real.pi := by
  obtain ⟨h, -, -⟩ := FloatLib.Numerics.Enclosure.piQuarter_bounds 50
  have : (piLo : ℝ) < 4 * ((FloatLib.Numerics.Enclosure.piQuarter 50).lo : ℝ) := by
    exact_mod_cast machin_lo
  linarith

theorem lt_piHi : Real.pi < piHi := by
  obtain ⟨-, h, -⟩ := FloatLib.Numerics.Enclosure.piQuarter_bounds 50
  have : 4 * ((FloatLib.Numerics.Enclosure.piQuarter 50).hi : ℝ) < piHi := by
    exact_mod_cast machin_hi
  linarith

/-- π to `2^-268`, for the 128-bit Payne–Hanek tables: `⌊π·2^270⌋ - 1` over `2^270`. -/
def piLo270 : ℚ :=
  5960033515794699457007369302470326069713197094148381572444522923916310846933979465 / 2 ^ 270

/-- `⌈π·2^270⌉ + 1` over `2^270`. -/
def piHi270 : ℚ :=
  5960033515794699457007369302470326069713197094148381572444522923916310846933979468 / 2 ^ 270

private theorem machin60_lo : piLo270 < 4 * (FloatLib.Numerics.Enclosure.piQuarter 60).lo := by
  decide +kernel

private theorem machin60_hi : 4 * (FloatLib.Numerics.Enclosure.piQuarter 60).hi < piHi270 := by
  decide +kernel

theorem piLo270_lt : (piLo270 : ℝ) < Real.pi := by
  obtain ⟨h, -, -⟩ := FloatLib.Numerics.Enclosure.piQuarter_bounds 60
  have : (piLo270 : ℝ) < 4 * ((FloatLib.Numerics.Enclosure.piQuarter 60).lo : ℝ) := by
    exact_mod_cast machin60_lo
  linarith

theorem lt_piHi270 : Real.pi < piHi270 := by
  obtain ⟨-, h, -⟩ := FloatLib.Numerics.Enclosure.piQuarter_bounds 60
  have : 4 * ((FloatLib.Numerics.Enclosure.piQuarter 60).hi : ℝ) < piHi270 := by
    exact_mod_cast machin60_hi
  linarith

end Mathri.Real
