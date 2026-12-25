/-
The faithful end of a binary64 kernel `t + t·q`: `fma(t, q, t)` is within one ulp of every value
within `2^-55·t` of `t + t·q` (`fma_tq_faithful`). It is what remains of the first stage of a
correctly rounded function without its rounding test: the fast path of a `p0`.
-/
module

public import Mathri.F64.Ops
public import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **`fma(t, q, t)` is faithful** for `t + t·q` within `ε·t` of `Y`, `ε ≤ 2^-55`. -/
theorem fma_tq_faithful' {t q : Binary64} {Y ε : ℝ} (ft : Fin64 t) (fq : Fin64 q)
    (ht1 : 0 < val t) (ht2 : val t ≤ 2 ^ (1021 : ℤ)) (hq : |val q| ≤ 1 / 4)
    (hV : |val t * val q + val t - Y| ≤ ε * val t) (hε : ε ≤ 1 / 2 ^ 55) :
    Fin64 (ExecFloat.Binary.fma t q t) ∧ |val (ExecFloat.Binary.fma t q t) - Y| ≤ ulp Y := by
  have hb : (2 : ℝ) ^ (1021 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 1021 + 2 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (zpow_pos (by norm_num) _).le
  have hm : |val t * val q| ≤ 1 / 4 * val t := by
    rw [abs_mul, abs_of_pos ht1, mul_comm]; exact mul_le_mul_of_nonneg_right hq ht1.le
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  have ff : Fin64 (ExecFloat.Binary.fma t q t) := fma_fin ft fq ft (by
    rw [abs_le]; constructor <;> linarith only [m1, m2, ht1, ht2, hb])
  refine ⟨ff, ?_⟩
  rw [fma_val ff]
  refine faithful (hV.trans ?_)
  have h1 := mul_le_mul_of_nonneg_right hε ht1.le
  obtain ⟨v1, -⟩ := abs_le.1 (hV.trans h1)
  obtain ⟨-, v2⟩ := abs_le.1 (hV.trans h1)
  have h2 := ulp_ge Y
  rw [abs_of_pos (by linarith only [v2, m1, ht1]), zpow_neg] at h2
  norm_num at h2 h1 v1 v2 ⊢
  linarith only [h1, h2, v2, m1, ht1]

theorem fma_tq_faithful {t q : Binary64} {Y ε : ℝ} (ft : Fin64 t) (fq : Fin64 q)
    (ht1 : 0 < val t) (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hq : |val q| ≤ 1 / 4)
    (hV : |val t * val q + val t - Y| ≤ ε * val t) (hε : ε ≤ 1 / 2 ^ 55) :
    Fin64 (ExecFloat.Binary.fma t q t) ∧ |val (ExecFloat.Binary.fma t q t) - Y| ≤ ulp Y :=
  fma_tq_faithful' ft fq ht1 (ht2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) hq hV hε

end Mathri.F64
