/-
`arsinh(1/a)` and `arcosh(1/a)` for `0 < a < 2^-1000`, where `1/a` can overflow: both are
`log(2/a)` far beyond binary64, computed as `arsinh(1/(2^100·a)) + 100·log 2` with a faithful `arsinh`
(`bigK`), within `4` ulp (`bigK_spec`).
-/
module

public import Mathri.Special.IR.Call1
public import Mathri.Asinh.Spec
import Mathri.Special.F64.NearU
import Mathri.Real.Exp2
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Acsch

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `log(2/a)` for a tiny `a > 0`, with `A` for `arsinh`. -/
def bigK (A : Binary64 → Binary64) (a : Binary64) : Binary64 :=
  A (d64 0x3ff0000000000000 / (a * d64 0x4630000000000000)) + d64 0x4051542457337d43

/-- `bigK` on `[a, …]`. -/
def bigIR {Γ : List Ty} (A : Fn1D) : Exp (.f64 :: Γ) .f64 :=
  .add64 (call1 "asinh_nf" A (.div64 (.f64 0x3ff0000000000000) (.mul64 (v# 0) (.f64 0x4630000000000000))))
    (.f64 0x4051542457337d43)

/-- `arsinh z` is `log(2z)` to `1/(2z)`. -/
theorem arsinh_log {z : ℝ} (hz : 0 < z) :
    Real.log (2 * z) ≤ Real.arsinh z ∧ Real.arsinh z ≤ Real.log (2 * z) + 1 / (2 * z) := by
  unfold Real.arsinh
  have h1 : z ≤ Real.sqrt (1 + z ^ 2) := Real.le_sqrt_of_sq_le (by linarith only)
  have h2 : Real.sqrt (1 + z ^ 2) ≤ z + 1 := Real.sqrt_le_iff.2 ⟨by linarith only [hz], by nlinarith only [hz]⟩
  have h2z : 0 < 2 * z := by linarith only [hz]
  constructor
  · exact Real.log_le_log h2z (by linarith only [h1])
  · have h3 : z + Real.sqrt (1 + z ^ 2) ≤ 2 * z * (1 + 1 / (2 * z)) := by
      have : 2 * z * (1 + 1 / (2 * z)) = 2 * z + 1 := by field_simp
      rw [this]; linarith only [h2]
    refine (Real.log_le_log (by linarith only [hz, h1]) h3).trans ?_
    rw [Real.log_mul h2z.ne' (by positivity)]
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (2 * z) by positivity)
    linarith only [this]

private theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem w100 : Fin64 (d64 0x4630000000000000) ∧ val (d64 0x4630000000000000) = 2 ^ (100 : ℤ) := by
  have := of_decodes (w := 0x4630000000000000) (q := 2 ^ 100) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem wC : Fin64 (d64 0x4051542457337d43) ∧
    |val (d64 0x4051542457337d43) - 100 * Real.log 2| ≤ 1 / 2 ^ 47 := by
  have := of_decodes (w := 0x4051542457337d43) (q := 4877589662629187 / 2 ^ 46) (by decide +kernel)
  refine ⟨this.1, ?_⟩
  rw [this.2]
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at h1
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h1 h2 ⊢
  rw [abs_le]; constructor <;> linarith only [h1, h2]

/-- **The tiny branch**: within `4` ulp of any `F` near `log(2/a)`. -/
theorem bigK_spec {A : Binary64 → Binary64} (hA : Mathri.Asinh.AsinhSpec64 A 0) {a : Binary64}
    (fa : Fin64 a) (h0 : 0 < val a) (h1 : val a < 2 ^ (-1000 : ℤ)) {F : ℝ}
    (hF : |F - Real.log (2 / val a)| ≤ 1 / 2 ^ 60) :
    Fin64 (bigK A a) ∧ |val (bigK A a) - F| ≤ 4 * ulp F := by
  have hb1 : (2 : ℝ) ^ (-1074 : ℤ) ≤ val a := by
    obtain ⟨m, e, hv, -, he⟩ := onGrid_val fa
    have hp : (0 : ℝ) < 2 ^ e := by positivity
    have hm : 0 < m := by
      rw [hv] at h0; exact_mod_cast (mul_pos_iff_of_pos_right hp).1 h0
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
    rw [hv]
    exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left hp.le hm1)
  have e100 : ∀ k : ℤ, (2 : ℝ) ^ k * 2 ^ (100 : ℤ) = 2 ^ (k + 100) := fun k =>
    (zpow_add₀ (by norm_num) _ _).symm
  have p100 : (0 : ℝ) < 2 ^ (100 : ℤ) := by positivity
  -- `b = 2^100·a`, exact
  have fb : Fin64 (a * d64 0x4630000000000000) := mul_fin fa w100.1 (by
    rw [w100.2, abs_of_pos (mul_pos h0 p100)]
    refine (mul_le_mul_of_nonneg_right h1.le p100.le).trans ?_
    rw [e100]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have vb : val (a * d64 0x4630000000000000) = val a * 2 ^ (100 : ℤ) := by
    rw [mul_exact fb ?_, w100.2]
    rw [w100.2]
    obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fa
    exact ⟨m, e + 100, by rw [hv, mul_assoc, e100], hm, by omega⟩
  set b := val a * 2 ^ (100 : ℤ) with hb
  have b0 : 0 < b := mul_pos h0 p100
  have b1 : (2 : ℝ) ^ (-974 : ℤ) ≤ b := by
    have := mul_le_mul_of_nonneg_right hb1 p100.le; rwa [e100] at this
  have b2 : b < 2 ^ (-900 : ℤ) := by
    have := mul_lt_mul_of_pos_right h1 p100; rwa [e100] at this
  -- `t = 1/b`
  have t1 : (2 : ℝ) ^ (900 : ℤ) ≤ b⁻¹ := by
    rw [show (900 : ℤ) = -(-900) by norm_num, zpow_neg]; exact inv_anti₀ b0 b2.le
  have t2 : b⁻¹ ≤ 2 ^ (974 : ℤ) := by
    rw [show (974 : ℤ) = -(-974) by norm_num, zpow_neg]; exact inv_anti₀ (by positivity) b1
  have tp : 0 < b⁻¹ := inv_pos.2 b0
  have big : (2 : ℝ) ^ (64 : ℤ) ≤ 2 ^ (900 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have t64 : (18446744073709551616 : ℝ) ≤ b⁻¹ :=
    le_trans (by norm_num : (18446744073709551616 : ℝ) ≤ 2 ^ (64 : ℤ)) (big.trans t1)
  have ft : Fin64 (d64 0x3ff0000000000000 / (a * d64 0x4630000000000000)) :=
    div_fin w1.1 fb (by rw [vb]; exact b0.ne') (by
      rw [w1.2, vb, one_div, abs_of_pos tp]
      exact t2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have vt := div_val fb ft
  rw [w1.2, vb, one_div] at vt
  have nt : NearU (1 + 1 / 2 ^ 40) (val (d64 0x3ff0000000000000 / (a * d64 0x4630000000000000))) b⁻¹ := by
    rw [vt]; exact near_rn (by
      rw [abs_of_pos tp]; exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans t1)
  unfold bigK
  obtain ⟨fy, ey⟩ := hA.1 _ ft
  set y := A (d64 0x3ff0000000000000 / (a * d64 0x4630000000000000))
  set T := val (d64 0x3ff0000000000000 / (a * d64 0x4630000000000000))
  rw [zpow_zero, one_mul] at ey
  have es := Mathri.Real.subHom_arsinh.err (ε := (1 + 1 / 2 ^ 40) / 2 ^ 53) tp.le (by positivity)
    (by norm_num) (by unfold NearU at nt; rwa [abs_of_pos tp] at nt)
  -- the sizes
  obtain ⟨g1, g2⟩ := arsinh_log tp
  have l2 := Mathri.Real.log2_lt
  have l1 := Mathri.Real.log2_gt
  have hlt : ∀ {z : ℝ} {k : ℤ}, 0 < z → z ≤ 2 ^ k → Real.log z ≤ k * Real.log 2 := fun h h' => by
    have := Real.log_le_log h h'; rwa [Real.log_zpow] at this
  have hq : 1 / (2 * b⁻¹) ≤ 1 / 2 ^ 60 := by
    rw [div_le_div_iff₀ (by linarith only [tp]) (by positivity)]
    norm_num; linarith only [t64]
  have s1 : Real.log (2 * b⁻¹) ≤ 700 := by
    have := hlt (z := 2 * b⁻¹) (k := 975) (by linarith only [tp]) (by
      rw [show (975 : ℤ) = 974 + 1 by norm_num, zpow_add_one₀ (by norm_num)]; linarith only [t2])
    push_cast at this; linarith only [this, l2]
  have s0 : 0 ≤ Real.log (2 * b⁻¹) := Real.log_nonneg (by linarith only [t64])
  -- `log(2/a) = log(2/b) + 100·log 2`
  have hsplit : Real.log (2 / val a) = Real.log (2 * b⁻¹) + 100 * Real.log 2 := by
    have : 2 / val a = 2 * b⁻¹ * 2 ^ (100 : ℤ) := by
      rw [hb]; field_simp
    rw [this, Real.log_mul (by positivity) p100.ne', Real.log_zpow]; norm_num
  have hlow : 693 ≤ Real.log (2 / val a) := by
    have h := Real.log_le_log (show (0 : ℝ) < 2 ^ (1001 : ℤ) by positivity) (show (2 : ℝ) ^ (1001 : ℤ) ≤ 2 / val a by
      rw [le_div_iff₀ h0]
      refine (mul_le_mul_of_nonneg_left h1.le (by positivity)).trans ?_
      rw [← zpow_add₀ (by norm_num)]; norm_num)
    rw [Real.log_zpow] at h; push_cast at h; linarith only [h, l1]
  obtain ⟨fC, hC⟩ := wC
  set C := val (d64 0x4051542457337d43)
  set S := Real.arsinh b⁻¹
  set S' := Real.arsinh T
  obtain ⟨c1, c2⟩ := abs_le.1 hC
  obtain ⟨f1, f2⟩ := abs_le.1 hF
  have hS1 : S ≤ 701 := by linarith only [g2, hq, s1]
  have hS0 : 0 ≤ S := s0.trans g1
  have es' : |S' - S| ≤ 1 / 2 ^ 43 := by
    refine es.trans ?_
    have := mul_le_mul_of_nonneg_left hS1 (by positivity : (0 : ℝ) ≤ (1 + 1 / 2 ^ 40) / 2 ^ 53)
    refine this.trans (by norm_num)
  obtain ⟨d1, d2⟩ := abs_le.1 es'
  have uS : ulp S' ≤ 1 / 2 ^ 43 := by
    by_cases h : S' = 0
    · refine (Model.ulpAt_mono fmt (show |S'| ≤ |(1 : ℝ)| by rw [h, abs_zero]; positivity)).trans ?_
      refine (ulp_le_rel (v := 1) (by
        rw [abs_one]; exact zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))).trans (by norm_num)
    · have := ulp_le_of_lt (E := 10) h (by norm_num) (by rw [abs_lt]; constructor <;> norm_num <;>
        linarith only [d1, d2, hS0, hS1])
      exact this.trans (by norm_num)
  have uF : 1 / 2 ^ 43 ≤ ulp F := by
    have := ulp_ge_pow (v := F) (E := 9) (by
      rw [abs_of_nonneg (by linarith only [f1, hlow])]; norm_num; linarith only [f1, hlow])
    refine le_trans (by norm_num) this
  obtain ⟨y1, y2⟩ := abs_le.1 (ey.trans uS)
  have hv0 : 0 ≤ val y + C := by linarith only [y1, d1, hS0, c1, l1]
  have hv1 : val y + C ≤ 1000 := by linarith only [y2, d2, hS1, c2, l2]
  have fr : Fin64 (y + d64 0x4051542457337d43) := add_fin fy fC (by
    rw [abs_of_nonneg hv0]
    exact hv1.trans ((by norm_num : (1000 : ℝ) ≤ 2 ^ 64).trans (by
      rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  refine ⟨fr, ?_⟩
  have er := roundAt_err (val y + C)
  have hη : η ≤ 1 / 2 ^ 60 := by
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [← add_val fr, abs_of_nonneg hv0, show u = 1 / 2 ^ 53 by norm_num] at er
  obtain ⟨r1, r2⟩ := abs_le.1 er
  refine le_trans ?_ (mul_le_mul_of_nonneg_left uF (by norm_num))
  rw [abs_le]
  constructor <;> linarith only [r1, r2, hη, hv1, y1, y2, d1, d2, g1, g2, hq, c1, c2, f1, f2, hsplit]

end Mathri.Special.Acsch
