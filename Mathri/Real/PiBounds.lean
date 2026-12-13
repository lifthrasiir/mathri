/-
π to 2^-228 (and to 2^-268 and 2^-1298), from FloatLib's Machin enclosure of π/4 (`piQuarter_bounds`). Mathlib's decimal
bounds stop at 10^-20, too coarse for Payne–Hanek tables and for distances to multiples of π
beyond 2^15.
-/
module

public import FloatLib.Numerics.Enclosure.Constants.Proof

@[expose] public section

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

/-- π to `2^-1298`, for binary64 Payne–Hanek tables and distances to multiples of π over the
whole binary64 range: `⌊π·2^1300⌋ - 1` over `2^1300`. -/
def piLo1300 : ℚ := 68571592543318038263841692485508011044147585021659222228248792181362182149584821454288069728997331757672800624885908394952005679429803088663293244331118708659616555348156440557823478267179616979767655666843804841837559264467488309441780329048405653136928239778050814149088529833741929470849872023573575198488291782348884787110030037905421845848181132987487065869192557375941241636456314290956 / 2 ^ 1300

/-- `⌊π·2^1300⌋ + 2` over `2^1300`. -/
def piHi1300 : ℚ := 68571592543318038263841692485508011044147585021659222228248792181362182149584821454288069728997331757672800624885908394952005679429803088663293244331118708659616555348156440557823478267179616979767655666843804841837559264467488309441780329048405653136928239778050814149088529833741929470849872023573575198488291782348884787110030037905421845848181132987487065869192557375941241636456314290959 / 2 ^ 1300

private theorem machin290_lo : piLo1300 < 4 * (FloatLib.Numerics.Enclosure.piQuarter 290).lo := by
  decide +kernel

private theorem machin290_hi : 4 * (FloatLib.Numerics.Enclosure.piQuarter 290).hi < piHi1300 := by
  decide +kernel

theorem piLo1300_lt : (piLo1300 : ℝ) < Real.pi := by
  obtain ⟨h, -, -⟩ := FloatLib.Numerics.Enclosure.piQuarter_bounds 290
  have : (piLo1300 : ℝ) < 4 * ((FloatLib.Numerics.Enclosure.piQuarter 290).lo : ℝ) := by
    exact_mod_cast machin290_lo
  linarith

theorem lt_piHi1300 : Real.pi < piHi1300 := by
  obtain ⟨-, h, -⟩ := FloatLib.Numerics.Enclosure.piQuarter_bounds 290
  have : 4 * ((FloatLib.Numerics.Enclosure.piQuarter 290).hi : ℝ) < piHi1300 := by
    exact_mod_cast machin290_hi
  linarith

/-- π to `2^-94` with a literal denominator (`2^96`), the form `interval` reads. -/
def piLo96 : ℚ := 248902613312231085230521944621 / 79228162514264337593543950336
def piHi96 : ℚ := 248902613312231085230521944624 / 79228162514264337593543950336

theorem piLo96_le : ((piLo96 : ℚ) : ℝ) ≤ Real.pi := by
  have : piLo96 < piLo270 := by decide +kernel
  exact le_of_lt (lt_trans (by exact_mod_cast this) piLo270_lt)

theorem le_piHi96 : Real.pi ≤ ((piHi96 : ℚ) : ℝ) := by
  have : piHi270 < piHi96 := by decide +kernel
  exact le_of_lt (lt_trans lt_piHi270 (by exact_mod_cast this))

/-- The bounds as `interval` reads them. -/
theorem pi_mem96 : (248902613312231085230521944621 / 79228162514264337593543950336 : ℝ) ≤ Real.pi ∧ Real.pi ≤ 248902613312231085230521944624 / 79228162514264337593543950336 := by
  have h1 := piLo96_le
  have h2 := le_piHi96
  unfold piLo96 at h1; unfold piHi96 at h2
  push_cast at h1 h2
  exact ⟨h1, h2⟩

end Mathri.Real
