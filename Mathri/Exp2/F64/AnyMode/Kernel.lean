/-
Proof of the binary64 `exp2` program of every rounding mode (`anyFast` with FMA, `anynFast`
without): in round-down, round-up and round-toward-zero, within `1` ulp of `2^x` on finite
`|x| < 1000` (`anyFast_spec`, `anynFast_spec`). Before the correction, `V = t + t·q` (or `t + a`)
is within `55·2^-60` of `2^x` (relatively): `47·2^-60` from `q` (`anyQ_round`), the table's and
`r`'s rounding the rest. `Mathri.F64.fixR_faithful` takes up to `63·2^-60`.
-/
module

public import Mathri.Exp2.F64.AnyMode.Fix
public import Mathri.Exp2.F64.AnyMode.Poly
public import Mathri.Exp2.F64.AnyMode.Red
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

private theorem anyV_err {k : ℤ} {j : ℕ} {h tr q r : ℝ} (h1 : 1 ≤ h)
    (htr : |tr| ≤ 1 / 2 ^ 53)
    (hT : |h * (1 + tr) - (2 : ℝ) ^ ((j : ℝ) / 512)| ≤ h * (1 + tr) / 2 ^ 64)
    (hr : |r| ≤ 1 / 511) (hq : |q - (((2 : ℝ) ^ r - 1) + tr)| ≤ 47 / 2 ^ 60) :
    |q| ≤ 1 / 499 ∧
    |(2 : ℝ) ^ k * h * (1 + q) - (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 512 + r)| ≤
      50 / 2 ^ 60 * (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 512 + r) := by
  set s : ℝ := 2 ^ k
  have hs : 0 < s := two_zpow_pos k
  set E := (2 : ℝ) ^ r - 1
  have hE : |E| ≤ 1 / 500 := by
    have hl1 : Real.log 2 < 7 / 10 := by
      have := Mathri.Real.ln2_mem.2
      have h' : (Mathri.Real.ln2Hi : ℝ) < 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
      linarith only [this, h']
    rw [show E = Real.exp (r * Real.log 2) - 1 from Mathri.Real.two_rpow_eq _ ▸ rfl]
    have ha : |r * Real.log 2| ≤ 7 / 5110 := by
      rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num))]
      exact (mul_le_mul hr hl1.le (Real.log_pos (by norm_num)).le (by norm_num)).trans (by norm_num)
    have h1' := Real.abs_exp_sub_one_sub_id_le (x := r * Real.log 2) (ha.trans (by norm_num))
    have h2' : (r * Real.log 2) ^ 2 ≤ (7 / 5110) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have he : Real.exp (r * Real.log 2) - 1 =
        (Real.exp (r * Real.log 2) - 1 - r * Real.log 2) + r * Real.log 2 := by ring
    rw [he]
    exact (abs_add_le _ _).trans (by linarith only [h1', h2', ha])
  have hqa : |q| ≤ 1 / 499 := by
    have := abs_le_of_sub hq
    have hEt : |E + tr| ≤ 1 / 500 + 1 / 2 ^ 53 := (abs_add_le _ _).trans (add_le_add hE htr)
    linarith only [this, hEt]
  set A := (2 : ℝ) ^ ((j : ℝ) / 512)
  have hX : (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 512 + r) = s * A * (1 + E) := by
    rw [Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]; ring
  have hA0 : 0 < A := Mathri.Real.two_rpow_pos _
  -- Tight ratio `h ≤ A * (1 + 2^-51)` instead of `h ≤ 2, A ≥ 1`!
  have hhtr_lo : h * (1 - 1 / 2 ^ 53) ≤ h * (1 + tr) :=
    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 htr).1]) (by linarith only [h1])
  have hhtr_hi : h * (1 + tr) ≤ h * (1 + 1 / 2 ^ 53) :=
    mul_le_mul_of_nonneg_left (by linarith only [(abs_le.1 htr).2]) (by linarith only [h1])
  have hT_lo : h * (1 + tr) * (1 - 1 / 2 ^ 64) ≤ A := by
    have := (abs_le.1 hT).2; linarith only [this]
  have hh_le_A : h ≤ A * (1 + 1 / 2 ^ 51) := by
    have h1' : h * (1 - 1 / 2 ^ 52) ≤ h * (1 + tr) * (1 - 1 / 2 ^ 64) := by
      have : h * (1 - 1 / 2 ^ 53) * (1 - 1 / 2 ^ 64) ≤ h * (1 + tr) * (1 - 1 / 2 ^ 64) :=
        mul_le_mul_of_nonneg_right hhtr_lo (by norm_num)
      linarith only [this, h1]
    have h2' : h * (1 - 1 / 2 ^ 52) ≤ A := h1'.trans hT_lo
    nlinarith only [h2', h1, hA0]
  have hT_A : |h * (1 + tr) - A| ≤ 2 / 2 ^ 64 * A := by
    have : h * (1 + tr) ≤ 2 * A := by nlinarith only [hhtr_hi, hh_le_A, hA0]
    exact hT.trans (by linarith only [this])
  have hE1 : |1 + E| ≤ 1 + 1 / 500 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hE])
  have h1E_lo : 499 / 500 ≤ 1 + E := by linarith only [(abs_le.1 hE).1]
  have hh0 : |h| ≤ A * (1 + 1 / 2 ^ 51) := by rw [abs_of_pos (by linarith only [h1])]; exact hh_le_A
  have m1 : |(h * (1 + tr) - A) * (1 + E)| ≤ 2 / 2 ^ 64 * A * (1 + 1 / 500) := pm hT_A hE1
  have m2 : |h * (q - (E + tr))| ≤ A * (1 + 1 / 2 ^ 51) * (47 / 2 ^ 60) := pm hh0 hq
  have m3 : |h * (tr * E)| ≤ A * (1 + 1 / 2 ^ 51) * (1 / 2 ^ 53 * (1 / 500)) := pm hh0 (pm htr hE)
  have e : s * h * (1 + q) - s * A * (1 + E) =
      s * ((h * (1 + tr) - A) * (1 + E) + h * (q - (E + tr)) - h * (tr * E)) := by ring
  refine ⟨hqa, ?_⟩
  rw [hX, e, abs_mul, abs_of_pos hs]
  have a1 := abs_sub ((h * (1 + tr) - A) * (1 + E) + h * (q - (E + tr))) (h * (tr * E))
  have a2 := abs_add_le ((h * (1 + tr) - A) * (1 + E)) (h * (q - (E + tr)))
  have hsum : |(h * (1 + tr) - A) * (1 + E) + h * (q - (E + tr)) - h * (tr * E)| ≤
      49 / 2 ^ 60 * A := by
    have := mul_le_mul_of_nonneg_left (by norm_num :
      (2 / 2 ^ 64 * (1 + 1 / 500) + (1 + 1 / 2 ^ 51) * (47 / 2 ^ 60) +
        (1 + 1 / 2 ^ 51) * (1 / 2 ^ 53 * (1 / 500)) : ℝ) ≤ 49 / 2 ^ 60) hA0.le
    linarith only [a1, a2, m1, m2, m3, this]
  have hm := mul_le_mul_of_nonneg_left hsum hs.le
  have h49 : 49 / 2 ^ 60 * (s * A) ≤ 50 / 2 ^ 60 * (s * A * (1 + E)) := by
    have hsA : 0 < s * A := mul_pos hs hA0
    have : 49 / 2 ^ 60 ≤ 50 / 2 ^ 60 * (1 + E) := by linarith only [h1E_lo]
    have := mul_le_mul_of_nonneg_right this hsA.le
    linarith only [this]
  linarith only [hm, h49]

/-- `2^z` near `1` for tiny `z`. -/
private theorem two_rpow_near {z : ℝ} (hz : |z| ≤ 1 / 2 ^ 60) : |(2 : ℝ) ^ z - 1| ≤ 2 / 2 ^ 60 := by
  rw [Mathri.Real.two_rpow_eq]
  have hl1 : Real.log 2 < 7 / 10 := by
    have := Mathri.Real.ln2_mem.2
    have h' : (Mathri.Real.ln2Hi : ℝ) < 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith only [this, h']
  have ha : |z * Real.log 2| ≤ 7 / 10 / 2 ^ 60 := by
    rw [abs_mul, abs_of_pos (Real.log_pos (by norm_num))]
    have := mul_le_mul hz hl1.le (Real.log_pos (by norm_num)).le (by norm_num)
    linarith only [this]
  have := Real.abs_exp_sub_one_le (x := z * Real.log 2) (ha.trans (by norm_num))
  linarith only [this, ha]

/-- `V` against `2^X` when `X = k + j/512 + ρ` and `r` is `ρ` rounded (also `exp`'s program of
every mode, `Mathri.Exp.expAnyTQ_spec`, with `X = x/log 2` and `r = ρ`). -/
theorem anyV_x {k : ℤ} {j : ℕ} {h tr q r ρ X : ℝ} (h1 : 1 ≤ h)
    (htr : |tr| ≤ 1 / 2 ^ 53)
    (hT : |h * (1 + tr) - (2 : ℝ) ^ ((j : ℝ) / 512)| ≤ h * (1 + tr) / 2 ^ 64)
    (hr : |r| ≤ 1 / 511) (hq : |q - (((2 : ℝ) ^ r - 1) + tr)| ≤ 47 / 2 ^ 60)
    (hX : X = k + j / 512 + ρ) (hrρ : |r - ρ| ≤ 1 / 2 ^ 60) :
    |q| ≤ 1 / 499 ∧ |(2 : ℝ) ^ k * h * (1 + q) - (2 : ℝ) ^ X| ≤ 53 / 2 ^ 60 * (2 : ℝ) ^ X := by
  obtain ⟨hqa, hVe⟩ := anyV_err (k := k) (j := j) h1 htr hT hr hq
  refine ⟨hqa, ?_⟩
  have hW : (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 512 + r) = 2 ^ X * 2 ^ (r - ρ) := by
    rw [← Mathri.Real.two_rpow_add, hX]; ring_nf
  have hn := two_rpow_near hrρ
  have hX0 := Mathri.Real.two_rpow_pos X
  have hWX : |(2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 512 + r) - 2 ^ X| ≤ 2 / 2 ^ 60 * 2 ^ X := by
    rw [hW, show (2 : ℝ) ^ X * 2 ^ (r - ρ) - 2 ^ X = 2 ^ X * (2 ^ (r - ρ) - 1) by ring, abs_mul,
      abs_of_pos hX0, mul_comm]
    exact mul_le_mul_of_nonneg_right hn hX0.le
  have hW2 : (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 512 + r) ≤ 2 ^ X * (1 + 2 / 2 ^ 60) := by
    have := (abs_le.1 hWX).2; linarith only [this]
  have e := abs_sub_le ((2 : ℝ) ^ k * h * (1 + q)) ((2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 512 + r)) (2 ^ X)
  have := mul_le_mul_of_nonneg_left hW2 (by norm_num : (0 : ℝ) ≤ 50 / 2 ^ 60)
  nlinarith only [e, hVe, hWX, this, hX0]

/-- The value of `t`, `q` and `V` of `x`, in any mode. -/
private theorem anyTQ_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : AnyInst W T c1 c2 c3 c4) (m : Mode) (nf : Bool) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 1000) :
    let tq := if nf then anynTQ W T m x else anyTQ W T m x
    Fin64 tq.1 ∧ Fin64 tq.2 ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ val tq.1 ∧ val tq.1 ≤ 2 ^ (1001 : ℤ) ∧
      |val tq.2| ≤ 1 / 499 ∧ val tq.1 ≤ 2 * (2 : ℝ) ^ val x * (100 / 99) ∧
      |val tq.1 * val tq.2 + val tq.1 - (2 : ℝ) ^ val x| ≤ 53 / 2 ^ 60 * (2 : ℝ) ^ val x := by
  intro tq
  obtain ⟨n, hn1, hn2, hnX, hrf, hr, hrρ, hmod⟩ := any_red m hx hxa
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, ftr, vt, vtr, h1, h2, htr, hTj⟩ :=
    anyT_spec hI.tab _ (toNatBits_lt64 (ExecFloat.Binary.add x (d64 wSH43) m)) n hn1 hn2 hmod
  have hq : Fin64 tq.2 ∧ |val tq.2 - (((2 : ℝ) ^ val (anyR m x) - 1) + val (tabW T (2 * j + 1)))| ≤
      47 / 2 ^ 60 := by
    have h3 : val (anyTrF T (anySB m x)) = val (tabW T (2 * j + 1)) := congrArg val vtr
    cases nf
    · obtain ⟨f, e⟩ := anyQ_round hI m hrf hr ftr (by rw [vtr]; exact htr)
      refine ⟨f, ?_⟩; rw [← h3]; exact e
    · obtain ⟨f, e⟩ := anynQ_round hI m hrf hr ftr (by rw [vtr]; exact htr)
      refine ⟨f, ?_⟩; rw [← h3]; exact e
  have ht : tq.1 = anyTF T (anySB m x) := by cases nf <;> rfl
  have hrρ' : |val (anyR m x) - (val x - n / 512)| ≤ 1 / 2 ^ 60 := by
    refine hrρ.trans ?_
    have := η_le; rw [u_val]; linarith only [this]
  have hXe : val x = k + j / 512 + (val x - n / 512) := by
    have : (n : ℝ) = 512 * k + j := by rw [hn]; push_cast; ring
    rw [this]; ring
  obtain ⟨hqa, hVe⟩ := anyV_x h1 htr hTj (hr.trans (by norm_num)) hq.2 hXe hrρ'
  have hk := two_zpow_pos k
  have vt' : val tq.1 = 2 ^ k * val (tabW T (2 * j)) := by rw [ht, mul_comm]; exact vt
  refine ⟨ht ▸ ft, hq.1, ?_, ?_, hqa, ?_, ?_⟩
  · rw [vt']
    have : (2 : ℝ) ^ (-1000 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk1
    nlinarith only [this, h1, hk]
  · rw [vt']
    have : (2 : ℝ) ^ k * 2 ≤ 2 ^ (1001 : ℤ) := by
      rw [show (1001 : ℤ) = (k + (1001 - k)) by ring, zpow_add₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left (by
        have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (1001 - k) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        simpa using this) hk.le
    nlinarith only [this, h2, hk]
  · -- `2^x ≥ 2^k·(99/100)`
    have hle1 := Mathri.Real.two_rpow_le (show (k : ℝ) - 1 / 512 ≤ val x by
      have hj0 : (0 : ℝ) ≤ (j : ℝ) / 512 := by positivity
      rw [hXe]; linarith only [hj0, (abs_le.1 hnX).1])
    have h2m : (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 512 : ℝ)) := by
      have hl := Mathri.Real.two_rpow_le (show (-1 / 128 : ℝ) ≤ -(1 / 512 : ℝ) by norm_num)
      have h128 : (99 / 100 : ℝ) ^ 128 ≤ 1 / 2 := by norm_num
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (-1 / 128 : ℝ) := Mathri.Real.two_rpow_pos _
      have hpow : ((2 : ℝ) ^ (-1 / 128 : ℝ)) ^ 128 = 1 / 2 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      have hle : (99 / 100 : ℝ) ≤ (2 : ℝ) ^ (-1 / 128 : ℝ) := by
        by_contra hc; push Not at hc
        have := pow_lt_pow_left₀ hc hpos.le (by norm_num : 128 ≠ 0)
        linarith only [this, h128, hpow]
      linarith only [hl, hle]
    have hsplit : (2 : ℝ) ^ ((k : ℝ) - 1 / 512) = 2 ^ k * 2 ^ (-(1 / 512 : ℝ)) := by
      rw [sub_eq_add_neg, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]
    rw [hsplit] at hle1
    have := mul_le_mul_of_nonneg_left h2m hk.le
    rw [vt']
    nlinarith only [this, hle1, h2, hk]
  · rw [show val tq.1 * val tq.2 + val tq.1 = 2 ^ k * val (tabW T (2 * j)) * (1 + val tq.2) by
      rw [vt']; ring]
    exact hVe

private theorem two_x_big {x : Binary64} (hxa : |val x| < 1000) :
    (2 : ℝ) ^ (-1000 : ℤ) ≤ |(2 : ℝ) ^ val x| := by
  rw [abs_of_pos (Mathri.Real.two_rpow_pos _), ← Mathri.Real.two_rpow_int]
  exact Mathri.Real.two_rpow_le (by push_cast; linarith only [(abs_lt.1 hxa).1])

/-- The correction with FMA is faithful when `V = t + t·q` is within `53·2^-60` of `v`. -/
theorem fixFma_of {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {t q : Binary64}
    (ft : Fin64 t) (fq : Fin64 q) (ht1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val t)
    (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hq : |val q| ≤ 1 / 499) {v : ℝ}
    (hv : (2 : ℝ) ^ (-1000 : ℤ) ≤ v) (hV : |val t * val q + val t - v| ≤ 53 / 2 ^ 60 * v) :
    Fin64 (fixFma m t q) ∧ |val (fixFma m t q) - v| ≤ ulp v := by
  obtain ⟨f, e⟩ := fixFma_val m ft fq ht1 ht2 hq
  have hv0 : 0 < v := lt_of_lt_of_le (two_zpow_pos _) hv
  refine ⟨f, ?_⟩
  rw [e]
  refine fixR_faithful hm (by rw [abs_of_pos hv0]; exact hv) ?_
  rw [abs_of_pos hv0]
  exact hV.trans (mul_le_mul_of_nonneg_right (by norm_num) hv0.le)

/-- The correction without FMA is faithful when `V = t + t·q` is within `53·2^-60` of `v`. -/
theorem fixNoFma_of {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {t q : Binary64}
    (ft : Fin64 t) (fq : Fin64 q) (ht1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ val t)
    (ht2 : val t ≤ 2 ^ (1001 : ℤ)) (hq : |val q| ≤ 1 / 499) {v : ℝ}
    (hv : (2 : ℝ) ^ (-1000 : ℤ) ≤ v) (htX : val t ≤ 2 * v * (100 / 99))
    (hV : |val t * val q + val t - v| ≤ 53 / 2 ^ 60 * v) :
    Fin64 (fixNoFma m t q) ∧ |val (fixNoFma m t q) - v| ≤ ulp v := by
  obtain ⟨f, a, ha, e⟩ := fixNoFma_val m ft fq ht1 ht2 hq
  have hX0 : 0 < v := lt_of_lt_of_le (two_zpow_pos _) hv
  refine ⟨f, ?_⟩
  rw [e]
  refine fixR_faithful hm (by rw [abs_of_pos hX0]; exact hv) ?_
  rw [abs_of_pos hX0]
  set t' := val t
  set q' := val q
  have ht0 : 0 < t' := lt_of_lt_of_le (two_zpow_pos _) ht1
  have htq : |t' * q'| ≤ t' / 499 := by rw [abs_mul, abs_of_pos ht0]; nlinarith only [hq, ht0]
  have hη : 2 * η ≤ t' / 2 ^ 70 := by
    have : 2 * η = 2 ^ (-1000 : ℤ) / 2 ^ 74 := by
      unfold η
      rw [show (2 : ℝ) ^ (-1000 : ℤ) = 2 ^ (-1075 : ℤ) * 2 ^ (75 : ℤ) by
        rw [← zpow_add₀ (by norm_num)]; norm_num]
      norm_num
    rw [this]
    have h0 : (0 : ℝ) < 2 ^ (-1000 : ℤ) := two_zpow_pos _
    have : (2 : ℝ) ^ (-1000 : ℤ) / 2 ^ 74 ≤ 2 ^ (-1000 : ℤ) / 2 ^ 70 :=
      div_le_div_of_nonneg_left h0.le (by norm_num) (by norm_num)
    exact this.trans (div_le_div_of_nonneg_right ht1 (by norm_num))
  have hae : |a - t' * q'| ≤ t' / 2 ^ 60 := by
    rw [u_val] at ha
    have := mul_le_mul_of_nonneg_left htq (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    linarith only [ha, this, hη, ht0]
  have e := abs_sub_le (t' + a) (t' * q' + t') v
  rw [show t' + a - (t' * q' + t') = a - t' * q' by ring] at e
  linarith only [e, hae, hV, htX, hX0]

/-- **The program with FMA is faithful** in round-down, round-up and round-toward-zero, on finite
`|x| < 1000`. -/
theorem anyFast_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : AnyInst W T c1 c2 c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1000) :
    Fin64 (anyFast W T m x) ∧ |val (anyFast W T m x) - (2 : ℝ) ^ val x| ≤ ulp ((2 : ℝ) ^ val x) := by
  obtain ⟨ft, fq, ht1, ht2, hq, -, hV⟩ := anyTQ_spec hI m false hx hxa
  simp only [Bool.false_eq_true, ↓reduceIte] at ft fq ht1 ht2 hq hV
  have hv := two_x_big hxa
  rw [abs_of_pos (Mathri.Real.two_rpow_pos _)] at hv
  exact fixFma_of hm ft fq ht1 ht2 hq hv hV

/-- **The program without FMA is faithful** in round-down, round-up and round-toward-zero, on
finite `|x| < 1000`. -/
theorem anynFast_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : AnyInst W T c1 c2 c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1000) :
    Fin64 (anynFast W T m x) ∧ |val (anynFast W T m x) - (2 : ℝ) ^ val x| ≤ ulp ((2 : ℝ) ^ val x) := by
  obtain ⟨ft, fq, ht1, ht2, hq, htX, hV⟩ := anyTQ_spec hI m true hx hxa
  simp only [↓reduceIte] at ft fq ht1 ht2 hq htX hV
  have hv := two_x_big hxa
  rw [abs_of_pos (Mathri.Real.two_rpow_pos _)] at hv
  exact fixNoFma_of hm ft fq ht1 ht2 hq hv htX hV

end Mathri.Exp2
