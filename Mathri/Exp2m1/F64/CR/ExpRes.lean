/-
The end of the exp path of the correctly rounded binary64 `2^x - 1`: Ziv's test gives `RN(2^x - 1)` or
calls the accurate path of the sign of `x` (`e2ExpCRF_spec`). Copies of
`Mathri.Expm1.emExpOut_cr` and `Mathri.Expm1.emExpCRF_spec` with `2^x` for `e^x`.
-/
module

public import Mathri.Exp2m1.F64.CR.ExpPath
public import Mathri.Expm1.F64.ExpRes
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.Exp2.F64.CR.AccOut
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 Mathri.Expm1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **`cr`'s exp path ends correctly rounded.** -/
theorem e2ExpOut_cr {x y0 : Binary64} {Y : ℝ} {ie : ℤ} (fy : Fin64 y0) (hY1 : 1 / 64 ≤ Y)
    (hie1 : -60 ≤ ie) (hYt : Y * 2 ^ ie ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48))
    (hy : val y0 = Model.roundAt fmt Y) (hE : (2 : ℝ) ^ (val x) - 1 = sgnOf x * (Y * 2 ^ ie)) :
    Fin64 (emFin x (BitVec.ofInt 64 (ie * 2 ^ 52)) y0) ∧
      val (emFin x (BitVec.ofInt 64 (ie * 2 ^ 52)) y0) =
        Model.roundAt fmt ((2 : ℝ) ^ (val x) - 1) := by
  have hy' : |val y0 - Y| ≤ ulp Y := by
    rw [hy]; exact faithful (by rw [sub_self, abs_zero]; have := ulp64_ge_min Y; have := two_zpow_pos (-1074 : ℤ); linarith)
  obtain ⟨f, v⟩ := emExpOut fy hY1 hie1 hYt hy'
  refine ⟨f, ?_⟩
  have hP := two_zpow_pos ie
  have hP60 : (2 : ℝ) ^ (-60 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) hie1
  have g1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Y| := by
    rw [abs_of_pos (by linarith only [hY1])]
    exact le_trans (le_trans (zpow_le_zpow_right₀ (by norm_num) (show (-1022 : ℤ) ≤ -6 by norm_num))
      (le_of_eq (by norm_num))) hY1
  have g2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |Y * 2 ^ ie| := by
    rw [abs_of_pos (mul_pos (by linarith only [hY1]) hP)]
    have e : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-6 : ℤ) * 2 ^ (-60 : ℤ) := by
      rw [← zpow_add₀ (by norm_num)]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact e.trans (mul_le_mul (le_trans (le_of_eq (by norm_num)) hY1) hP60 (by positivity)
      (by linarith only [hY1]))
  have hR := roundAt_mul_two_zpow ie g1 g2
  rw [v, hE, hy, ← hR]
  unfold sgnOf; split_ifs
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, Model.roundAt_neg_nearest]

/-- **`cr`'s exp path**: the accurate path of the sign of `x`, or `RN(2^x - 1)`. -/
theorem e2ExpCRF_spec {ker : Mathri.Exp2.Ker64} {accP accN : BitVec 64 → Binary64} {x : Binary64}
    (hx : Fin64 x) (hK : Mathri.Exp2.E64KerOK (val x) (ker x)) (ha : 23 / 256 ≤ |val x|)
    (hlo : -54 < val x) (hhi : val x ≤ 1024 - 1 / 2 ^ 45) :
    emExpCRF ker accP accN x =
        (if (wordOf x).toNat < (0x8000000000000000#64).toNat then accP (wordOf x)
          else accN (wordOf x)) ∨
      (Fin64 (emExpCRF ker accP accN x) ∧
        val (emExpCRF ker accP accN x) = Model.roundAt fmt ((2 : ℝ) ^ (val x) - 1)) := by
  obtain ⟨ie, Y, hk, hie, ⟨δ, fs, fl, fw, hd, hm, hw0, hw1, hl, hs⟩, -, hY1, hYt, hYE⟩ :=
    e2ExpP_spec hx hK ha hlo hhi
  unfold emExpCRF
  simp only
  rcases emZiv_spec (fin := emFin x (emExpP ker x).2.2.2)
    (acc := fun u => if u.toNat < (0x8000000000000000#64).toNat then accP u else accN u)
    (u := wordOf x) fs fl fw hd hw0 hw1 hl hs hm with h | ⟨lb, g, v, e⟩
  · exact Or.inl h
  · right
    rw [e, hk]
    exact e2ExpOut_cr g hY1 hie hYt v hYE

end Mathri.Exp2m1
