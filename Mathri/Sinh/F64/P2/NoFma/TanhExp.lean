/-
The path of the binary64 `tanh_p2` without FMA on `9/16 ≤ a < 19` (`Mathri.Sinh.h2nThExpF`) is
within 4 ulp of `tanh a` (`h2nThExp_spec`).

`x = 2a` is exact, and `E = exp_p1` without FMA on `x` (`Mathri.Exp.efP1nFast_spec`) is within
2 ulp of `e^x`, at most `4·2^-53·e^x` (`h2nUlpRel`). `d = E + 1` is within `5.0001·2^-53` of
`e^x + 1` relatively, so `2/d` within `2.5002·2^-53` of `2/(e^x + 1) ≤ 1/2`; the roundings of
`q = 2/d` and of `y = 1 - q` add `2^-53·(q + (1 - q))`: `y` is within `3.6·2^-53` of
`tanh a = 1 - 2/(e^x + 1)` (`h2nThE_real`), and an ulp of `tanh a ≥ 1/2` is `2^-53`.
`h2nUlpRel` is a copy of a private lemma of `Mathri.Pow.F64.P12.Spec`.
-/
module

public import Mathri.Sinh.F64.P2.NoFma.Fn
public import Mathri.Exp.F64.P1.NoFma.Kernel
import Mathri.Sinh.F64.P2.TanhExp
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.FastSum
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics

set_option exponentiation.threshold 2000

/-- `ulp v ≤ 2^-52·|v|` for a normal `v`. -/
private theorem h2nUlpRel {v : ℝ} (hv : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v|) :
    F64.ulp v ≤ 2 ^ (-52 : ℤ) * |v| := by
  have hv0 : v ≠ 0 := by
    intro h; rw [h, abs_zero] at hv; exact absurd hv (not_le.2 (by positivity))
  unfold F64.ulp Model.ulpAt
  rw [Formats.Flocq.ulp.of_ne_zero _ _ _ hv0]
  unfold cexp Model.fexpOf fltExp
  have hm := abs_lt_bpow_magnitude binaryRadix v
  have hm1 := bpow_magnitude_sub_one_le binaryRadix v hv0
  set M := magnitude binaryRadix v
  simp only [bpow, binaryRadix, Radix.toReal, fmt_frac, fmt_minSub] at hm hm1 ⊢
  push_cast at hm hm1 ⊢
  have hM : -1022 < M := by
    have := hv.trans_lt hm
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  rw [max_eq_left (by omega), show M - 53 = -52 + (M - 1) by ring, zpow_add₀ (by norm_num)]
  exact mul_le_mul_of_nonneg_left hm1 (by positivity)

set_option maxHeartbeats 1000000 in
/-- The last steps on real numbers: `d = E' + 1`, `q = 2/d`, `y = 1 - q`, `E'` within
`4·2^-53` of `E` relatively. -/
private theorem h2nThE_real {E' E d q y : ℝ} (hE : 3 ≤ E) (hX : |E' - E| ≤ 4 / 2 ^ 53 * E)
    (ed : |d - (E' + 1)| ≤ 1 / 9007199254740992 * |E' + 1| + 1 / 2 ^ 200)
    (eq : |q - 2 / d| ≤ 1 / 9007199254740992 * |2 / d| + 1 / 2 ^ 200)
    (ey : |y - (1 - q)| ≤ 1 / 9007199254740992 * |1 - q| + 1 / 2 ^ 200) :
    |y - (1 - 2 / (E + 1))| ≤ 36 / 10 / 2 ^ 53 := by
  have hE0 : 0 < E + 1 := by linarith only [hE]
  -- d against E + 1
  have hd1 : |E' + 1 - (E + 1)| ≤ 4 / 2 ^ 53 * (E + 1) := by
    rw [show E' + 1 - (E + 1) = E' - E by ring]; linarith only [hX]
  have hd2 : |E' + 1| ≤ 10001 / 10000 * (E + 1) := by
    have := abs_le_of_sub hd1; rw [abs_of_pos hE0] at this; linarith only [this, hE]
  have hd : |d - (E + 1)| ≤ 50002 / 10000 / 2 ^ 53 * (E + 1) := by
    have e : d - (E + 1) = (d - (E' + 1)) + (E' + 1 - (E + 1)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [ed, hd1, hd2, hE]
  have hdl : (E + 1) * (1 - 50002 / 10000 / 2 ^ 53) ≤ d := by
    have := (abs_le.1 hd).1; linarith only [this]
  have hd0 : 0 < d := lt_of_lt_of_le (by nlinarith only [hE0]) hdl
  -- 2/d against 2/(E + 1)
  have hQ0 : 2 / (E + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ hE0]; linarith only [hE]
  have hQ : |2 / d - 2 / (E + 1)| ≤ 25002 / 10000 / 2 ^ 53 := by
    rw [div_sub_div _ _ hd0.ne' hE0.ne', abs_div, abs_mul, abs_of_pos hd0, abs_of_pos hE0,
      div_le_iff₀ (mul_pos hd0 hE0)]
    have e : 2 * (E + 1) - d * 2 = -(2 * (d - (E + 1))) := by ring
    rw [e, abs_neg, abs_mul, abs_two]
    have h3 := mul_le_mul_of_nonneg_right hdl hE0.le
    have h4 : 0 ≤ (E + 1) * (E + 1) := by positivity
    have h5 : 4 * (E + 1) ≤ (E + 1) * (E + 1) := by nlinarith only [hE]
    nlinarith only [hd, h3, h4, h5, hE0]
  have hQa : |2 / d| ≤ 1 / 2 + 25002 / 10000 / 2 ^ 53 := by
    have := abs_le_of_sub hQ
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / (E + 1))] at this
    linarith only [this, hQ0]
  have hq0 : 0 ≤ 2 / d := by positivity
  -- y
  have hqQ : |q - 2 / d| ≤ (1 / 2 + 25002 / 10000 / 2 ^ 53) / 2 ^ 53 + 1 / 2 ^ 200 := by
    linarith only [eq, hQa]
  have h1q : |1 - q| ≤ 1 - 2 / d + |q - 2 / d| := by
    have e : 1 - q = (1 - 2 / d) - (q - 2 / d) := by ring
    rw [e]; refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by linarith only [hQa, abs_le.1 hQa, hq0] : 0 ≤ 1 - 2 / d)]
  have e : y - (1 - 2 / (E + 1)) = (y - (1 - q)) - (q - 2 / d) - (2 / d - 2 / (E + 1)) := by ring
  rw [e]
  have a1 := abs_sub ((y - (1 - q)) - (q - 2 / d)) (2 / d - 2 / (E + 1))
  have a2 := abs_sub (y - (1 - q)) (q - 2 / d)
  rw [abs_of_nonneg hq0] at eq
  have hu1 : 1 / 9007199254740992 * |1 - q| ≤
      1 / 9007199254740992 * (1 - 2 / d + ((1 / 2 + 25002 / 10000 / 2 ^ 53) / 2 ^ 53 +
        1 / 2 ^ 200)) :=
    mul_le_mul_of_nonneg_left (h1q.trans (by linarith only [hqQ])) (by norm_num)
  linarith only [a1, a2, ey, eq, hu1, hQ, hq0]

set_option maxHeartbeats 1000000 in
/-- **The path** on finite `9/16 ≤ a < 19`: within 4 ulp of `tanh a`. -/
theorem h2nThExp_spec {W : H2Words} {inv : ℚ} {N : ℕ} {l2l : ℚ}
    (hI : Ef64P1nInst W.V inv N l2l) {a : Binary64} (fa : Fin64 a) (h0 : 9 / 16 ≤ val a)
    (h1 : val a < 19) :
    Fin64 (h2nThExpF W a) ∧
      |val (h2nThExpF W a) - Real.tanh (val a)| ≤ 4 * ulp (Real.tanh (val a)) := by
  -- x = 2a
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨fx, vx⟩ := add_ex fa fa (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fa))
    (by rw [abs_of_pos (by linarith only [hA0])]; linarith only [h1])
  set x := a + a
  have hxa : |val x| < 700 := by rw [vx, abs_of_pos (by linarith only [hA0])]; linarith only [h1]
  obtain ⟨fE, hE⟩ := efP1nFast_spec hI fx hxa
  set E := efP1nFast W.V x
  set X := Real.exp (val x) with hXd
  have hX3 : 3 ≤ X := by
    have e1 := Real.exp_one_gt_d9
    have e2 := Real.add_one_le_exp (1 / 8)
    have e3 : Real.exp (9 / 8) = Real.exp 1 * Real.exp (1 / 8) := by rw [← Real.exp_add]; norm_num
    have e4 : Real.exp (9 / 8) ≤ X := Real.exp_le_exp.2 (by rw [vx]; linarith only [h0])
    have e5 : 2.7182818283 * (1 / 8 + 1) ≤ Real.exp 1 * Real.exp (1 / 8) :=
      mul_le_mul e1.le e2 (by norm_num) (Real.exp_pos 1).le
    linarith only [e3, e4, e5]
  have hX38 : X ≤ 2 ^ 61 := by
    have e1 := Real.exp_one_lt_d9
    calc X ≤ Real.exp 38 := Real.exp_le_exp.2 (by rw [vx]; linarith only [h1])
      _ = Real.exp 1 ^ 38 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ 3 ^ 38 := pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith only [e1]) 38
      _ ≤ 2 ^ 61 := by norm_num
  have hXE : |val E - X| ≤ 4 / 2 ^ 53 * X := by
    have hu := h2nUlpRel (v := X) (by
      rw [abs_of_pos (by linarith only [hX3])]
      exact le_trans (by norm_num) hX3)
    rw [abs_of_pos (by linarith only [hX3])] at hu
    have : (2 : ℝ) ^ (-52 : ℤ) = 2 / 2 ^ 53 := by norm_num
    rw [this] at hu
    linarith only [hE, hu]
  have aE : |val E| ≤ 2 ^ 62 := by
    have := abs_le_of_sub hXE
    rw [abs_of_pos (a := X) (by linarith only [hX3])] at this; linarith only [this, hX38]
  -- the operations
  obtain ⟨f1, v1⟩ := wOne64_spec
  have a1 : |val (d64 wOne64)| ≤ 1 := by rw [v1]; norm_num
  obtain ⟨fd, ed, ad⟩ := rn_add fE f1 aE a1 (by norm_num)
  rw [v1] at ed
  set d := E + d64 wOne64
  obtain ⟨f2, v2⟩ := of_decodes (w := wTwo64) (q := 2) (by decide +kernel)
  have hd12 : 1 / 2 ≤ val d := by
    have k1 := weaken_η ed
    have k2 := (abs_le.1 hXE).1
    have k3 : 0 < val E + 1 := by linarith only [k2, hX3]
    rw [abs_of_pos k3] at k1
    have k4 := (abs_le.1 k1).1
    have k5 : 2 ≤ val E + 1 := by linarith only [k2, hX3]
    linarith only [k4, k5, aE]
  have a2 : |val (d64 wTwo64)| ≤ 2 := by rw [v2]; norm_num
  obtain ⟨fq, eq, aq⟩ := rn_div f2 fd a2 hd12 (by norm_num)
  rw [v2] at eq
  set q := d64 wTwo64 / d
  obtain ⟨fy, ey, -⟩ := rn_sub f1 fq a1 aq (by norm_num)
  rw [v1] at ey
  have h := h2nThE_real hX3 hXE (weaken_η ed) (weaken_η eq) (weaken_η ey)
  have hy : h2nThExpF W a = d64 wOne64 - q := rfl
  rw [hy]
  refine ⟨fy, ?_⟩
  have ht : Real.tanh (val a) = 1 - 2 / (X + 1) := by rw [h2_tanh_exp, hXd, vx, two_mul]
  rw [ht]
  have hE0 : 0 < X + 1 := by linarith only [hX3]
  have hth : (2 : ℝ) ^ (-1 : ℤ) ≤ |1 - 2 / (X + 1)| := by
    have : 2 / (X + 1) ≤ 1 / 2 := by rw [div_le_iff₀ hE0]; linarith only [hX3]
    rw [abs_of_nonneg (by linarith only [this])]; norm_num; linarith only [this]
  have hu := ulp_ge_pow hth
  norm_num at hu
  linarith only [h, hu]

end Mathri.Sinh
