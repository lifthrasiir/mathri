/-
What the word program of the binary64 `asinh_cr`'s accurate path needs of the input (`AsPre`), and
that every finite `x` with `|x| ≥ 2^-26` meets it (`asPre_of`): the exponent field at `997` or above,
`2^376 ≤ V < 2^381`, `wf ≤ 2^184` (`|w| ≤ 2^-8`), `S2 ≤ S1`, and `T' ≥ 2^194`.
-/
module

public import Mathri.Asinh.F64.CR.AccSpec
public import Mathri.Asinh.F64.CR.AccLogRed
import Mathri.Asinh.F64.CR.AccLogV
import Mathri.Asinh.F64.Core

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Atan Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- What the word program needs of the word `w`. -/
def AsPre (DA : ArcAccData) (D : L64AccData) (w : ℕ) : Prop :=
  997 ≤ arcE w ∧ 2 ^ 376 ≤ asV DA w ∧ asV DA w < 2 ^ 381 ∧ asWf (asP D (asV DA w)) ≤ 2 ^ 184 ∧
    (asLogV D (2 * asEa w) (asV DA w)).2 ≤ (asLogV D (2 * asEa w) (asV DA w)).1 ∧
    2 ^ 194 ≤ asTo DA D w

/-- `|w| ≤ 2^-8`, hence `wf ≤ 2^184`. -/
theorem asWf_le {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {V : ℕ} (hV0 : 2 ^ 376 ≤ V) (hV1 : V < 2 ^ 381) :
    asWf (asP D V) ≤ 2 ^ 184 := by
  obtain ⟨-, -, hj, z, hzlo, hzhi, -, hZ⟩ := asRed_spec hV0 hV1
  obtain ⟨-, -, -, hT⟩ := l2TabP_spec hI.tab
  obtain ⟨r, lh, ll, -, vR, -, -, -, -, hE⟩ := hT (asJ V) hj
  obtain ⟨-, -, -, -, -, -, -, -, hwb, -, -, -⟩ := l2EntryG_spec hE
  obtain ⟨-, -, -, -, hEnt, -, -⟩ := L64AccOK_spec hD
  obtain ⟨r', vR', hRn, -, -⟩ := l64AccEntry_spec (hEnt (asJ V) hj)
  have hrr : (r' : ℝ) = r := by rw [← vR', ← vR]
  rw [hrr] at hRn
  have hP : ((asP D V : ℕ) : ℝ) / 2 ^ 424 = z * r := by
    unfold asP; rw [Nat.cast_mul, hZ, hRn]; field_simp
  obtain ⟨hwf1, -, -⟩ := asWf_spec (asP D V)
  rw [hP] at hwf1
  have hwb' := hwb z hzlo hzhi
  have h1 : |z * r - 1| * 2 ^ 192 ≤ 2 ^ 184 := by
    have := mul_le_mul_of_nonneg_right hwb' (by positivity : (0 : ℝ) ≤ 2 ^ 192)
    refine this.trans ?_; norm_num
  exact_mod_cast hwf1.trans h1

/-- **Every finite `x` with `|x| ≥ 2^-26` meets `AsPre`.** -/
theorem asPre_of {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {D : L64AccData}
    (hD : L64AccOK W D = true) {DA : ArcAccData} (hDA : ArcAccInst DA) {x : Binary64}
    (hx : Fin64 x) (hlo : 1 / 2 ^ 26 ≤ |val x|) : AsPre DA D (ExecFloat.Binary.toNatBits x) := by
  obtain ⟨r1, r2, -⟩ := asV_word hDA hx hlo
  obtain ⟨hS, hT, -⟩ := asTo_core hI hD hDA hx hlo
  refine ⟨asE_ge hx hlo, by omega, r2, asWf_le hI hD (by omega) r2, hS, ?_⟩
  have hY27 : 1 / 2 ^ 27 ≤ Real.arsinh |val x| := arsinh_ge hlo
  have h1 := (abs_le.1 hT).1
  have h2 : (2 : ℝ) ^ 194 ≤ asTo DA D (ExecFloat.Binary.toNatBits x) := by
    have h3 : (2 : ℝ) ^ 194 + (Real.arsinh |val x| * 2 ^ 256 / 2 ^ 120 +
        Real.arsinh |val x| * 2 ^ 256 / 2 ^ 180) ≤ Real.arsinh |val x| * 2 ^ 256 := by
      have : (2 : ℝ) ^ 194 ≤ Real.arsinh |val x| * (2 ^ 256 - 2 ^ 136 - 2 ^ 76) := by
        have := mul_le_mul_of_nonneg_right hY27 (by norm_num : (0 : ℝ) ≤ 2 ^ 256 - 2 ^ 136 - 2 ^ 76)
        refine le_trans ?_ this; norm_num
      linarith only [this]
    linarith only [h1, h3]
  exact_mod_cast h2

end Mathri.Asinh
