/-
The accurate path of the correctly rounded binary64 `tanh`, as a model on natural numbers in the
fixed point `F = 2^190` of the binary64 `atan` (`Mathri.Atan.aF`).

It runs on one word `w`: the word of `a ∈ [2^-27, 1/8)` (the polynomial fast path) or of
`m = -2a < 0`, `a ∈ [1/8, 19.06…)` (the exp fast path). Both end in a quotient `Y1/X1 ≈ tanh a`,
`X1 ∈ [2^197, 2^199)`, `Y1 ≤ X1`, computed as `atan`'s (`Mathri.Atan.arcR_spec`: four Newton steps
of `1/X1` from the seed `RD`) and rounded by `atan`'s output (`Mathri.Atan.arcOut`):

* the series (`w < 2^63`): `A = a·F` exactly (`Mathri.Atan.arcA`), `U = ⌊A²/F⌋`, Horner's schemes
  `Hc ≈ F·Σ_{k≤10} a^2k/(2k)!` and `Hs ≈ F·Σ_{k≤10} a^2k/(2k+1)!` (`thCRHor`), `X1 = 128·Hc`,
  `Y1 = ⌊A·Hs/2^183⌋`, so `Y1/X1 ≈ sinh a/cosh a`;
* the exponential (`w ≥ 2^63`): `exp`'s reduction `Y` of `m` (`Mathri.Exp.ae64Red`) and `exp2`'s
  kernel (`Mathri.Exp2.a64KerY`), `P = (2^128 + R)·2^(ie' - 1979) ≈ e^-2a·2^197`
  (`ie' = ⌊Y/2^128⌋`), `X1 = 2^197 + P`, `Y1 = 2^197 - P`.

The one listed input of the axiom `Mathri.TMD.tanh_tmd` returns its listed word (`wThHard`,
`wThHardR`).
-/
module

public import Mathri.Atan.F64.CR.AccThetaRec
public import Mathri.Atan.F64.CR.AccOut
public import Mathri.Exp2.F64.CR.Acc
import Mathri.Exp.F64.CR.AccRed
import Mathri.Sin.F64.CR.AccRound
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (aF arcA arcOut arcRecStep ArcAccData ArcAccInst)
open Mathri.Exp2 (A64Data a64KerY)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `round(F/n!)`. -/
def thCRc (n : ℕ) : ℕ := (2 * aF + n.factorial) / (2 * n.factorial)

/-- Horner in `U`: `c(f k) + U·(c(f (k+1)) + U·(…)/F)/F`, `m` terms, every product truncated. -/
def thCRHor (U : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | _, 0 => 0
  | k, m + 1 => thCRc (f k) + U * thCRHor U f (k + 1) m / aF

/-- `⌊Y1·R/2^199⌋ ≈ (Y1/X1)·F`, `R` from four Newton steps of `1/⌊X1/2^9⌋`. -/
def thCRDiv (D : ArcAccData) (X1 Y1 : ℕ) : ℕ :=
  Y1 * (arcRecStep (X1 / 2 ^ 9))^[4] (D.RD.getD (X1 / 2 ^ 9 / 2 ^ 180 % 1024) 0 * 2 ^ 178) / 2 ^ 199

/-- `Hc`, `Hs` of the series from `U`. -/
abbrev thHc (U : ℕ) : ℕ := thCRHor U (fun k => 2 * k) 0 11
abbrev thHs (U : ℕ) : ℕ := thCRHor U (fun k => 2 * k + 1) 0 11

/-- `(X1, Y1)` of the series, from the word `w` of `a`. -/
def thSerXY (w : ℕ) : ℕ × ℕ :=
  (thHc (arcA w * arcA w / aF) * 128, arcA w * thHs (arcA w * arcA w / aF) / 2 ^ 183)

/-- `P ≈ e^-2a·2^197` from `exp`'s reduction `Y` of `m = -2a`. -/
def thExpP (E : A64Data) (Y : ℕ) : ℕ := (2 ^ 128 + (a64KerY E Y).1) * 2 ^ (Y / 2 ^ 128 - 1979)

/-- `(X1, Y1)` of the exponential. -/
def thExpXY (E : A64Data) (Y : ℕ) : ℕ × ℕ := (2 ^ 197 + thExpP E Y, 2 ^ 197 - thExpP E Y)

/-- The listed input of the axiom, and the word of its `RN(tanh)`. -/
abbrev wThHard : ℕ := 0x3e9e0000000000e1
abbrev wThHardR : ℕ := 0x3e9dfffffffffeaf

/-! ## The quotient and the output -/

/-- **The quotient**: if `Y1/X1` is within `2^-120·T` of `T ≥ 2^-28`, then `thCRDiv` is
within `2^-119·T·F` of `T·F`. -/
theorem thCRDiv_spec {D : ArcAccData} (hD : ArcAccInst D) {X1 Y1 : ℕ} (h1 : 2 ^ 197 ≤ X1)
    (h2 : X1 < 2 ^ 199) {T : ℝ} (hT0 : 1 / 2 ^ 28 ≤ T)
    (hρ : |(Y1 : ℝ) / X1 - T| ≤ T / 2 ^ 120) :
    |(thCRDiv D X1 Y1 : ℝ) - T * 2 ^ 190| ≤ T * 2 ^ 190 / 2 ^ 119 := by
  have hr := Mathri.Atan.arcR_spec hD h1 h2 Y1
  unfold thCRDiv
  generalize ((Y1 * (arcRecStep (X1 / 2 ^ 9))^[4] (D.RD.getD (X1 / 2 ^ 9 / 2 ^ 180 % 1024) 0 * 2 ^ 178) /
    2 ^ 199 : ℕ) : ℝ) = r at hr ⊢
  generalize (Y1 : ℝ) / X1 = ρ at hr hρ
  have hρ' := abs_le.1 hρ
  have hρ0 : 0 ≤ ρ := by linarith only [hρ'.1, hT0]
  have hρ1 : ρ ≤ 2 * T := by linarith only [hρ'.2, hT0]
  have e1 : r - T * 2 ^ 190 = (r - ρ * 2 ^ 190) + (ρ - T) * 2 ^ 190 := by ring
  have k1 : |(ρ - T) * 2 ^ 190| ≤ T / 2 ^ 120 * 2 ^ 190 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 190)]
    exact mul_le_mul_of_nonneg_right hρ (by positivity)
  have k2 : ρ * (2 ^ 190 / 10 ^ 43 + 5) ≤ 2 * T * (2 ^ 190 / 10 ^ 43 + 5) :=
    mul_le_mul_of_nonneg_right hρ1 (by positivity)
  rw [e1]
  have := abs_add_le (r - ρ * 2 ^ 190) ((ρ - T) * 2 ^ 190)
  have k3 : (1 : ℝ) ≤ T * 2 ^ 190 / 2 ^ 121 := by
    rw [le_div_iff₀ (by positivity)]
    calc (1 : ℝ) * 2 ^ 121 ≤ 1 / 2 ^ 28 * 2 ^ 190 := by norm_num
      _ ≤ T * 2 ^ 190 := mul_le_mul_of_nonneg_right hT0 (by positivity)
  have k4 : 2 * T * (2 ^ 190 / 10 ^ 43 + 5) ≤ T * 2 ^ 190 / 2 ^ 121 := by
    have hT : 0 ≤ T := le_trans (by positivity) hT0
    have : 2 * (2 ^ 190 / 10 ^ 43 + 5 : ℝ) ≤ 2 ^ 190 / 2 ^ 121 := by norm_num
    nlinarith only [this, hT]
  have e2 : T * 2 ^ 190 / 2 ^ 119 = T * 2 ^ 190 / 2 ^ 121 + T * 2 ^ 190 / 2 ^ 121 +
      T / 2 ^ 120 * 2 ^ 190 := by ring
  rw [e2]
  refine this.trans ((add_le_add hr k1).trans (add_le_add ?_ le_rfl))
  linarith only [k2, k3, k4]

/-- **The output rounds right**: `V` within `2^-119·T·F` of `T·F`, `T ∈ [2^-28, 1]`, and the bracket
of `T` at `2^-118·T` rounds one way. -/
theorem thCR_out {V : ℕ} {T : ℝ} (hT0 : 1 / 2 ^ 28 ≤ T) (hT1 : T ≤ 1)
    (hV : |(V : ℝ) - T * 2 ^ 190| ≤ T * 2 ^ 190 / 2 ^ 119)
    (hR : Model.roundAt fmt (T - T / 2 ^ 118) = Model.roundAt fmt (T + T / 2 ^ 118)) :
    Fin64 (ExecFloat.Binary.ofNatBits (arcOut V false) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (arcOut V false) : Binary64) = Model.roundAt fmt T ∧
      2 ^ 134 ≤ V ∧ V < 2 ^ 192 := by
  have hV' := abs_le.1 hV
  have hT : 0 < T := lt_of_lt_of_le (by positivity) hT0
  have hlo : 2 ^ 134 ≤ V := by
    have : (2 : ℝ) ^ 134 ≤ V := by
      have : (2 : ℝ) ^ 134 * 2 ≤ 1 / 2 ^ 28 * 2 ^ 190 := by norm_num
      nlinarith only [hV'.1, hT0, this]
    exact_mod_cast this
  have hhi : V < 2 ^ 192 := by
    have : (V : ℝ) < 2 ^ 192 := by nlinarith only [hV'.2, hT1, hT]
    exact_mod_cast this
  obtain ⟨hfin, hval⟩ := Mathri.Atan.arcOut_spec hlo hhi false
  refine ⟨hfin, ?_, hlo, hhi⟩
  rw [hval]; simp only [Bool.false_eq_true, ite_false, one_mul]
  refine Mathri.F64.round_eq_of_tmd64 (by positivity) hR ?_
  have e : (V : ℝ) / 2 ^ 190 - T = ((V : ℝ) - T * 2 ^ 190) / 2 ^ 190 := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 190), div_le_iff₀ (by positivity)]
  have : T * 2 ^ 190 / 2 ^ 119 ≤ T / 2 ^ 118 * 2 ^ 190 := by
    rw [div_le_iff₀ (by positivity)]
    have : T / 2 ^ 118 * 2 ^ 190 * 2 ^ 119 = T * 2 ^ 190 * 2 := by ring
    rw [this]; linarith only [hT]
  exact hV.trans this

end Mathri.Sinh
