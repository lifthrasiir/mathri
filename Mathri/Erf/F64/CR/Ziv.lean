/-
Ziv's test of `erf_cr`'s fast path, in the caller's mode: with the kernel's pair `(s, l)` within
`T` of `v = erf x` and a bound `e` past `T` and the roundings, `s + (l - e)` lies below `v` and
`s + (l + e)` above it (`ziv_real`); when the two round alike, so does `v`
(`Mathri.F64.roundAtM_squeeze`). `e` is a word of a table on the cells (`zivCellOK`) and
`|x|·K` on the small path (`zivSmallOK`).
-/
module

public import Mathri.Erf.F64.Poly
public import Mathri.Erf.F64.Data
public import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F64.ModeZiv

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The bound `e` of the cell `i` (`i = 1 … 94`): past the kernel's error `ET` of the cell,
the rounding of `l ± e` (`|l| ≤ 2^-11`) and an underflow. -/
def zivCellOK (zE : List (BitVec 64)) (i : ℕ) : Bool :=
  isFinW (zE.getD i 0).toNat && decide (0 ≤ dq (zE.getD i 0).toNat) &&
    decide (dq (zE.getD i 0).toNat ≤ 1) &&
    decide ((F64.Data.cells.getD (i - 1) ⟨0, [], 0, 0, 0⟩).ET + 1 / 2 ^ 63 + 1 / 2 ^ 1074 ≤
      dq (zE.getD i 0).toNat * (1 - 1 / 2 ^ 52))

/-- The factor `K` of the small path's bound `e = |x|·K`: past the kernel's error `|x|·smE`, the
roundings of `|x|·K` and of `l ± e` (`|l| ≤ |x|/2^7`) and an underflow (`|x| ≥ 2^-30`). -/
def zivSmallOK (K : ℕ) : Bool :=
  isFinW K && decide (0 ≤ dq K) && decide (dq K ≤ 1) &&
    decide (smE F64.Data.smallS F64.Data.smallN F64.Data.smallP F64.Data.smallM + 1 / 2 ^ 59 +
      1 / 2 ^ 1000 ≤ dq K * (1 - 1 / 2 ^ 52) ^ 2)

/-- The low end of the test. -/
noncomputable def zivLb (m : Mode) (s l e : Binary64) : Binary64 := add64M m s (sub64M m l e)

/-- The high end of the test. -/
noncomputable def zivUb (m : Mode) (s l e : Binary64) : Binary64 := add64M m s (add64M m l e)

/-- **The test** on real numbers. -/
theorem ziv_real {s l v e d1 d2 T L : ℝ} (hv : |s + l - v| ≤ T) (hl : |l| ≤ L) (he0 : 0 ≤ e)
    (he : T + L / 2 ^ 52 + 1 / 2 ^ 1074 ≤ e * (1 - 1 / 2 ^ 52))
    (ed1 : |d1 - (l - e)| ≤ 2 * u * |l - e| + 2 * η)
    (ed2 : |d2 - (l + e)| ≤ 2 * u * |l + e| + 2 * η) : s + d1 ≤ v ∧ v ≤ s + d2 := by
  have hu : 2 * u = 1 / 2 ^ 52 := by rw [u_val]; norm_num
  have hη : 2 * η = 1 / 2 ^ 1074 := by norm_num
  rw [hu, hη] at ed1 ed2
  have hm : |l - e| ≤ L + e := (abs_sub _ _).trans (by rw [abs_of_nonneg he0]; linarith only [hl])
  have hp : |l + e| ≤ L + e := (abs_add_le _ _).trans (by rw [abs_of_nonneg he0]; linarith only [hl])
  have hm' : 1 / 2 ^ 52 * |l - e| ≤ 1 / 2 ^ 52 * (L + e) := mul_le_mul_of_nonneg_left hm (by norm_num)
  have hp' : 1 / 2 ^ 52 * |l + e| ≤ 1 / 2 ^ 52 * (L + e) := mul_le_mul_of_nonneg_left hp (by norm_num)
  obtain ⟨-, d12⟩ := abs_le.1 ed1
  obtain ⟨d21, -⟩ := abs_le.1 ed2
  obtain ⟨v1, v2⟩ := abs_le.1 hv
  constructor <;> linarith only [d12, d21, v1, v2, hm', hp', he]

/-- **The test in the mode `m`**: when its two ends are the same binary64, it is `v` rounded. -/
theorem ziv_spec (m : Mode) {s l e : Binary64} {v T L : ℝ} (fs : Fin64 s) (fl : Fin64 l)
    (fe : Fin64 e) (hv : |val s + val l - v| ≤ T) (hl : |val l| ≤ L) (he0 : 0 ≤ val e)
    (he : T + L / 2 ^ 52 + 1 / 2 ^ 1074 ≤ val e * (1 - 1 / 2 ^ 52)) (hs : |val s| ≤ 2 ^ 1000)
    (hL : L ≤ 2 ^ 1000) (heb : val e ≤ 2 ^ 1000) (heq : zivLb m s l e = zivUb m s l e) :
    Fin64 (zivLb m s l e) ∧ val (zivLb m s l e) = Model.roundAt fmt v m := by
  have h2 : (2 : ℝ) ^ 1000 + 2 ^ 1000 = 2 ^ 1001 := by norm_num
  have hle : |val l - val e| ≤ 2 ^ 1001 := (abs_sub _ _).trans (by
    rw [abs_of_nonneg he0]; linarith only [hl, hL, heb, h2])
  have hpe : |val l + val e| ≤ 2 ^ 1001 := (abs_add_le _ _).trans (by
    rw [abs_of_nonneg he0]; linarith only [hl, hL, heb, h2])
  have b1 : (2 : ℝ) ^ 1001 ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨g1, e1⟩ := subM_err m fl fe (hle.trans b1)
  obtain ⟨g2, e2⟩ := addM_err m fl fe (hpe.trans b1)
  obtain ⟨lo, hi⟩ := ziv_real hv hl he0 he e1 e2
  have hd1 : |val (sub64M m l e)| ≤ 2 ^ 1003 := by
    have h := abs_le_of_sub e1
    have hu : 2 * u * |val l - val e| ≤ 2 ^ 1001 := by
      have : 2 * u ≤ 1 := by rw [u_val]; norm_num
      nlinarith only [this, hle, abs_nonneg (val l - val e)]
    have : 2 * η ≤ 1 := by norm_num
    have h3 : (2 : ℝ) ^ 1001 + 2 ^ 1001 + 1 ≤ 2 ^ 1003 := by norm_num
    linarith only [h, hu, hle, this, h3]
  have hd2 : |val (add64M m l e)| ≤ 2 ^ 1003 := by
    have h := abs_le_of_sub e2
    have hu : 2 * u * |val l + val e| ≤ 2 ^ 1001 := by
      have : 2 * u ≤ 1 := by rw [u_val]; norm_num
      nlinarith only [this, hpe, abs_nonneg (val l + val e)]
    have : 2 * η ≤ 1 := by norm_num
    have h3 : (2 : ℝ) ^ 1001 + 2 ^ 1001 + 1 ≤ 2 ^ 1003 := by norm_num
    linarith only [h, hu, hpe, this, h3]
  have b2 : (2 : ℝ) ^ 1000 + 2 ^ 1003 ≤ 2 ^ (1023 : ℤ) := by norm_num
  obtain ⟨glb, vlb⟩ := addM_spec m fs g1 ((abs_add_le _ _).trans ((add_le_add hs hd1).trans b2))
  obtain ⟨-, vub⟩ := addM_spec m fs g2 ((abs_add_le _ _).trans ((add_le_add hs hd2).trans b2))
  refine ⟨glb, ?_⟩
  unfold zivLb
  rw [vlb]
  refine (roundAtM_squeeze m lo hi ?_).symm
  rw [← vlb, ← vub]
  exact congrArg val heq

end Mathri.Erf
