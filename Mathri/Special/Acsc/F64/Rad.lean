/-
`√(a² - 1)` for a binary64 `a ≥ 1`, computed as `√((a - 1)(a + 1))` (`rad`): `0` at `1`, and within
`4·2^-53`, relative, above (`rad_near`). Near `1` the factor `a - 1` keeps its full relative accuracy,
which `1/a` would lose. With it `arcsin(1/a) = arctan(1/√(a² - 1))` and
`arccos(1/a) = arctan √(a² - 1)`.
-/
module

public import Mathri.Special.IR.Call1
public import Mathri.Special.F64.NearU
import Mathri.F64.Err
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

@[expose] public section

namespace Mathri.Special.Acsc

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `√((a - 1)(a + 1))`. -/
def rad (a : Binary64) : Binary64 :=
  ExecFloat.Binary.sqrt ((a - d64 0x3ff0000000000000) * (a + d64 0x3ff0000000000000))

/-- `rad`. -/
def radIR {Γ : List Ty} (a : Exp Γ .f64) : Exp Γ .f64 :=
  .sqrt64 (.mul64 (.sub64 a (.f64 0x3ff0000000000000)) (.add64 a (.f64 0x3ff0000000000000)))

theorem radIR_eval (pool : Nat → Binary32) {Γ : List Ty} (a : Exp Γ .f64) (ρ : Env Γ) :
    (radIR a).evalP pool ρ = rad (a.evalP pool ρ) := rfl

/-- `√(v² - 1)`, factored. -/
noncomputable def radR (v : ℝ) : ℝ := Real.sqrt ((v - 1) * (v + 1))

theorem w1 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
  have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

private theorem m900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 2 ^ 60 := by
  rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem le_big {v : ℝ} (h : |v| ≤ 2 ^ 250) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by
    rw [show (2 : ℝ) ^ 250 = 2 ^ (250 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- A binary64 above `1` is at least `1 + 2^-52`. -/
private theorem gt_one_ge {v : ℝ} (hg : OnGrid v) (h1 : 1 < v) : 1 / 2 ^ 52 ≤ v - 1 := by
  obtain ⟨n, hn⟩ := exists_int_of_le hg 0 (by
    rw [abs_of_pos (by linarith only [h1]), zpow_zero]; exact h1.le)
  rw [show (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 by norm_num] at hn
  have a1 : (2 : ℝ) ^ 52 < n := by rw [hn] at h1; linarith only [h1]
  have b1 : (2 : ℤ) ^ 52 < n := by exact_mod_cast a1
  have b2 : (2 : ℤ) ^ 52 + 1 ≤ n := b1
  have a2 : (2 : ℝ) ^ 52 + 1 ≤ n := by exact_mod_cast b2
  rw [hn]; linarith only [a2]

/-- **`rad`** for a finite `1 < a ≤ 2^100`. -/
theorem rad_near {a : Binary64} (fa : Fin64 a) (h1 : 1 < val a) (h2 : val a ≤ 2 ^ 100) :
    Fin64 (rad a) ∧ NearU (4 + 1 / 2 ^ 34) (val (rad a)) (radR (val a)) ∧
      1 / 2 ^ 52 ≤ radR (val a) ∧ radR (val a) ≤ 2 ^ 101 ∧ 0 < val (rad a) := by
  have hd := gt_one_ge (onGrid_val fa) h1
  set v := val a
  have hd0 : 0 < v - 1 := by linarith only [h1]
  have hs0 : 2 < v + 1 := by linarith only [h1]
  unfold rad
  have e100 : (2 : ℝ) ^ 100 + 1 ≤ 2 ^ 250 := by norm_num
  have fs : Fin64 (a - d64 0x3ff0000000000000) := sub_fin fa w1.1 (by
    rw [w1.2]; exact le_big (by rw [abs_of_pos hd0]; exact show v - 1 ≤ _ by linarith only [h2, e100]))
  have fb : Fin64 (a + d64 0x3ff0000000000000) := add_fin fa w1.1 (by
    rw [w1.2]; exact le_big (by
      rw [abs_of_pos (show 0 < v + 1 by linarith only [hs0])]
      exact show v + 1 ≤ _ by linarith only [h2, e100]))
  have na : NearU (1 + 1 / 2 ^ 40) (val (a - d64 0x3ff0000000000000)) (v - 1) := by
    rw [sub_val fs, w1.2]
    exact near_rn (by rw [abs_of_pos hd0]; exact m900.trans (le_trans (by norm_num) hd))
  have nb : NearU (1 + 1 / 2 ^ 40) (val (a + d64 0x3ff0000000000000)) (v + 1) := by
    rw [add_val fb, w1.2]
    exact near_rn (by
      rw [abs_of_pos (show 0 < v + 1 by linarith only [hs0])]
      exact m900.trans (le_trans (by norm_num) hs0.le))
  have nab := na.mul (by norm_num) (by norm_num) (by norm_num) (by norm_num) nb
  unfold radR
  set P := (v - 1) * (v + 1)
  have hP0 : 1 / 2 ^ 52 ≤ P := hd.trans (le_mul_of_one_le_right hd0.le (by linarith only [hs0]))
  have hP1 : P ≤ (2 ^ 101) ^ 2 := by
    have : P ≤ 2 ^ 100 * 2 ^ 101 := mul_le_mul (by linarith only [h2])
      (by linarith only [h2, (by norm_num : (2 : ℝ) ^ 101 = 2 * 2 ^ 100), (by norm_num : (1 : ℝ) ≤ 2 ^ 100)])
      (by linarith only [hs0]) (by positivity)
    refine this.trans (by norm_num)
  have hPp : 0 < P := lt_of_lt_of_le (by positivity) hP0
  set p' := val (a - d64 0x3ff0000000000000) * val (a + d64 0x3ff0000000000000)
  have hpb : P / 2 ≤ p' ∧ p' ≤ 2 * P := by
    obtain ⟨u1, u2⟩ := abs_le.1 nab
    rw [abs_of_pos hPp] at u1 u2
    constructor <;> linarith only [u1, u2, hPp]
  have hpp : 0 < p' := by linarith only [hpb.1, hPp]
  have fm : Fin64 ((a - d64 0x3ff0000000000000) * (a + d64 0x3ff0000000000000)) := mul_fin fs fb
    (le_big (by
      rw [abs_of_pos hpp]
      have : 2 * ((2 : ℝ) ^ 101) ^ 2 ≤ 2 ^ 250 := by norm_num
      linarith only [hpb.2, hP1, this]))
  have nm : NearU (3 + 1 / 2 ^ 35) (val ((a - d64 0x3ff0000000000000) * (a + d64 0x3ff0000000000000))) P := by
    rw [mul_val fm]
    refine (nab.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) (near_rn ?_)).mono
      (by norm_num)
    rw [abs_of_pos hpp]
    exact m900.trans (le_trans (by norm_num) ((by linarith only [hP0] : 1 / 2 ^ 52 / 2 ≤ P / 2).trans hpb.1))
  set p := (a - d64 0x3ff0000000000000) * (a + d64 0x3ff0000000000000)
  have hp0 : 0 ≤ val p := by
    have := (abs_le.1 nm).1
    rw [abs_of_pos hPp] at this
    linarith only [this, hPp]
  have ns := nm.sqrt (by norm_num) (by norm_num) hPp.le
  set s := Real.sqrt P
  have hs2 : 1 / 2 ^ 52 ≤ s := by
    refine Real.le_sqrt_of_sq_le (le_trans (by norm_num) hP0)
  have hsp : 0 < s := lt_of_lt_of_le (by positivity) hs2
  have hS : s / 2 ≤ Real.sqrt (val p) := by
    have := (abs_le.1 ns).1
    rw [abs_of_pos hsp] at this; linarith only [this, hsp]
  have nq : NearU (4 + 1 / 2 ^ 34) (val (ExecFloat.Binary.sqrt p)) s := by
    rw [sqrt_val fm hp0]
    refine (ns.trans (by norm_num) (by norm_num) (by norm_num) (by norm_num) (near_rn ?_)).mono
      (by norm_num)
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact m900.trans (le_trans (by norm_num) ((by linarith only [hs2] : 1 / 2 ^ 52 / 2 ≤ s / 2).trans hS))
  refine ⟨sqrt_fin fm hp0, nq, hs2, Real.sqrt_le_iff.2 ⟨by positivity, hP1⟩, ?_⟩
  have := (abs_le.1 nq).1
  rw [abs_of_pos hsp] at this; linarith only [this, hsp]

/-- `arcsin(1/v) = arctan(1/√(v² - 1))`. -/
theorem acsc_arctan {v : ℝ} (h1 : 1 < v) : Real.arcsin v⁻¹ = Real.arctan (radR v)⁻¹ := by
  have h0 : 0 < v := by linarith only [h1]
  have hi := inv_pos.2 h0
  rw [Real.arcsin_eq_arctan ⟨by linarith only [hi], inv_lt_one_of_one_lt₀ h1⟩]
  congr 1
  unfold radR
  rw [show 1 - v⁻¹ ^ 2 = (v - 1) * (v + 1) / v ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq h0.le]
  field_simp

/-- `arccos(1/v) = arctan √(v² - 1)`. -/
theorem asec_arctan {v : ℝ} (h1 : 1 ≤ v) : Real.arccos v⁻¹ = Real.arctan (radR v) := by
  have h0 : 0 < v := by linarith only [h1]
  rw [Real.arccos_eq_arctan (inv_pos.2 h0)]
  congr 1
  unfold radR
  rw [show 1 - v⁻¹ ^ 2 = (v - 1) * (v + 1) / v ^ 2 by field_simp; ring,
    Real.sqrt_div' _ (by positivity), Real.sqrt_sq h0.le]
  field_simp

end Mathri.Special.Acsc
