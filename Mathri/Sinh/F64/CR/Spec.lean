/-
The correctly rounded binary64 `cosh` against its promise (`CoshSpec64CR`), around any paths that
return `RN(cosh x)` on their ranges (`coshCRG_spec`); the accurate path does
(`Mathri.Sinh.chAccPathF_spec`).

Below `2^-26` the shell returns `1`, which is `RN(cosh x)` there: the largest such binary64 is
`2^-26 - 2^-79`, and `cosh x - 1 ≤ x²/2 + x⁴/16` (Taylor's bound on `exp`, `Real.exp_bound`), so
`cosh x` lies below the midpoint `1 + 2^-53` (`roundAt_cosh_tiny`). The rest of the shell is `p0`'s
(`Mathri.Sinh.coshG_fin`, `coshG_special`).
-/
module

public import Mathri.Sinh.F64.CR.AccPath
import Mathri.Exp.F64.Spec
public import Mathri.F64.Exact
public import Mathri.F64.Word
public import Mathri.Sinh.F64.Spec

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ite_f ite_t)

set_option exponentiation.threshold 2000

/-- **`RN(cosh y) = 1`** for `|y| ≤ 2^-26 - 2^-79`. -/
private theorem roundAt_cosh_tiny {y : ℝ} (h : |y| ≤ 1 / 2 ^ 26 - 1 / 2 ^ 79) :
    Model.roundAt fmt (Real.cosh y) = 1 := by
  have hc1 := Real.one_le_cosh y
  have hy1 : |y| ≤ 1 := by linarith only [h]
  have b1 := Real.exp_bound (x := y) hy1 (n := 4) (by norm_num)
  have b2 := Real.exp_bound (x := -y) (by rw [abs_neg]; exact hy1) (n := 4) (by norm_num)
  rw [abs_neg] at b2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at b1 b2
  norm_num at b1 b2
  have e1 := (abs_le.1 b1).2
  have e2 := (abs_le.1 b2).2
  have hy2 : y ^ 2 ≤ (1 / 2 ^ 26 - 1 / 2 ^ 79) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg y) h 2
  have hy4 : |y| ^ 4 ≤ ((1 / 2 ^ 26 - 1 / 2 ^ 79 : ℝ) ^ 2) ^ 2 := by
    rw [show |y| ^ 4 = (y ^ 2) ^ 2 by rw [← sq_abs y]; ring]
    exact pow_le_pow_left₀ (by positivity) hy2 2
  have hB : (1 / 2 ^ 26 - 1 / 2 ^ 79 : ℝ) ^ 2 / 2 + ((1 / 2 ^ 26 - 1 / 2 ^ 79 : ℝ) ^ 2) ^ 2 / 16 <
      1 / 2 ^ 53 := by
    norm_num
  have hc2 : Real.cosh y - 1 < 1 / 2 ^ 53 := by
    rw [Real.cosh_eq]
    have e3 : (-y) ^ 3 = -(y ^ 3) := by ring
    rw [e3] at e2
    linarith only [e1, e2, hy2, hy4, hB]
  have d := round_nearest (onGrid_int 1 (by norm_num)) (Real.cosh y)
  push_cast at d
  rw [show |1 - Real.cosh y| = Real.cosh y - 1 by
    rw [abs_sub_comm, abs_of_nonneg (by linarith only [hc1])]] at d
  have d1 := abs_le.1 d
  have := grid_eq_pow (j := 0) (onGrid_roundAt (Real.cosh y))
    (by rw [zpow_zero]; linarith only [d1.1, hc1])
    (by rw [zpow_zero]; linarith only [d1.2, hc2])
  rwa [zpow_zero] at this

/-- A path returns `RN(cosh x)` on `|x|` for the words of `|x|` in `[lo, hi]`. -/
def ChPathOK (p : Binary64 → Binary64) (lo hi : ℕ) : Prop :=
  ∀ x : Binary64, Fin64 x → ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo →
    ExecFloat.Binary.toNatBits x % 2 ^ 63 ≤ hi →
    Fin64 (p (ExecFloat.Binary.abs x)) ∧
      val (p (ExecFloat.Binary.abs x)) = Model.roundAt fmt (Real.cosh (val x))

private theorem wordAbs_tinyC'' : wordAbs 0x3e4fffffffffffff = 1 / 2 ^ 26 - 1 / 2 ^ 79 := by
  unfold wordAbs; norm_num

set_option maxRecDepth 100000 in
/-- **`cr` is correctly rounded**, around paths that are. -/
theorem coshCRG_spec {mid big : Binary64 → Binary64}
    (hm : ChPathOK mid 0x3e50000000000000 0x4039ffffffffffff)
    (hb : ChPathOK big 0x403a000000000000 0x408633ce8fb9f87d) : CoshSpec64CR (coshCRG mid big) := by
  obtain ⟨hn, hi, hni⟩ := coshG_special mid big
  have hT : ∀ x : Binary64, ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000 →
      coshCRG mid big x = coshG mid big x := fun x h => by
    unfold coshCRG; rw [word64_abs_toNat, show wTinyCh64.toNat = 0x3e50000000000000 from rfl, ite_f h]
  have hbig : ∀ x : Binary64, ¬ Fin64 x → ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000 :=
    fun x hnf h => hnf ((fin_iff_word64 x).2 (by omega))
  refine ⟨fun x hx hlt => ?_, fun x hx hge => ?_, fun x hx => ?_, ?_, ?_⟩
  · by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000
    · unfold coshCRG
      rw [word64_abs_toNat, show wTinyCh64.toNat = 0x3e50000000000000 from rfl, ite_t ht]
      have hy := word_le hx (c := 0x3e4fffffffffffff) (by norm_num) (by omega)
      rw [wordAbs_tinyC''] at hy
      rw [roundAt_cosh_tiny hy]; exact wOne64_spec
    · rw [hT x ht]
      rcases coshG_fin mid big hx with ⟨hw, he⟩ | ⟨hw1, hw2, he⟩ | ⟨hw, -⟩
      · rw [he]; exact hm x hx ht (by omega)
      · rw [he]; exact hb x hx hw1 hw2
      · exact absurd hlt (not_lt.2 (cosh_ge_of_word hx hw))
  · have hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x408633ce8fb9f87e :=
      fun h => absurd hge (not_le.2 (cosh_lt_of_word hx h))
    rw [hT x (by omega)]
    rcases coshG_fin mid big hx with ⟨hw', -⟩ | ⟨-, hw2, -⟩ | ⟨-, he⟩
    · omega
    · omega
    · exact he
  · have hnf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    rw [hT x (hbig x hnf)]; exact hn x hx
  · rw [hT _ (hbig _ (by unfold inf64; decide))]; exact hi
  · rw [hT _ (hbig _ (by unfold ninf64; decide))]; exact hni

end Mathri.Sinh
