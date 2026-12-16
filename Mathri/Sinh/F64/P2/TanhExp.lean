/-
The path of the binary64 `tanh_p2` on `9/16 ≤ a < 19` (`Mathri.Sinh.h2ThExpF`) is within 3 ulp of
`tanh a` (`h2ThExp_spec`).

`exp_p1`'s fast path on `x = 2a` (exact) gives `t ≈ 2^(n/256)` (`h2Tab`) and `p = z·q ≈ e^zt - 1`
(`h2Q_round`). `t·(1 + p)` is within `1.38·2^-53` of `e^x` relatively (`h2HalfE`),
`d = fma(t, p, t + 1)` within `3.4·2^-53` of `e^x + 1`, and `y = 1 - 2/d` within `2.7·2^-53` of
`tanh a = 1 - 2/(e^x + 1)`, as `e^x ≥ 3` makes `2/d ≤ 1/2` (`h2ThE_real`). `tanh a ≥ 1/2` there, so
an ulp is `2^-53`.
-/
module

public import Mathri.Sinh.F64.P2.Kernel
public import Mathri.Sinh.F64.P2.TanhQ
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.FastSum
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A table value `t` within `2^-53` of `G` relatively, times `1 + p` with `p` within `3·2^-56` of
`e^ζ - 1`: within `1.38·2^-53` of `G·e^ζ` relatively. -/
theorem h2HalfE {t G p ζ : ℝ} (ht0 : 0 < t) (ht : |t - G| ≤ t / 2 ^ 53)
    (hp : |p - (Real.exp ζ - 1)| ≤ 3 / 2 ^ 56) (hpa : |p| ≤ 1 / 700) (hζ : |ζ| ≤ 13540 / 10 ^ 7) :
    |t * (1 + p) - G * Real.exp ζ| ≤ 138 / 100 / 2 ^ 53 * (G * Real.exp ζ) := by
  have hG : t * (1 - 1 / 2 ^ 53) ≤ G := by have := (abs_le.1 ht).2; linarith only [this]
  have hG0 : 0 ≤ G := le_trans (mul_nonneg ht0.le (by norm_num)) hG
  have hE : 1 - 13540 / 10 ^ 7 ≤ Real.exp ζ := by
    have := Real.add_one_le_exp ζ; have := (abs_le.1 hζ).1; linarith
  have hGE : G * (1 - 13540 / 10 ^ 7) ≤ G * Real.exp ζ := mul_le_mul_of_nonneg_left hE hG0
  have e : t * (1 + p) - G * Real.exp ζ = (t - G) * (1 + p) + G * (p - (Real.exp ζ - 1)) := by ring
  rw [e]
  have h1 : |(t - G) * (1 + p)| ≤ t / 2 ^ 53 * (1 + 1 / 700) := by
    rw [abs_mul]
    exact mul_le_mul ht ((abs_add_le _ _).trans (by rw [abs_one]; linarith only [hpa]))
      (abs_nonneg _) (by positivity)
  have h2 : |G * (p - (Real.exp ζ - 1))| ≤ G * (3 / 2 ^ 56) := by
    rw [abs_mul, abs_of_nonneg hG0]; exact mul_le_mul_of_nonneg_left hp hG0
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, hG, hGE, hG0]

set_option maxHeartbeats 1000000 in
/-- The last steps on real numbers: `c1 = t + 1`, `d = t·p + c1`, `q = 2/d`, `y = 1 - q`. -/
private theorem h2ThE_real {t p E c1 d q y : ℝ} (ht0 : 0 < t) (hE : 3 ≤ E) (hp : |p| ≤ 1 / 700)
    (hX : |t * (1 + p) - E| ≤ 138 / 100 / 2 ^ 53 * E)
    (e1 : |c1 - (t + 1)| ≤ 1 / 9007199254740992 * |t + 1| + 1 / 2 ^ 200)
    (ed : |d - (t * p + c1)| ≤ 1 / 9007199254740992 * |t * p + c1| + 1 / 2 ^ 200)
    (eq : |q - 2 / d| ≤ 1 / 9007199254740992 * |2 / d| + 1 / 2 ^ 200)
    (ey : |y - (1 - q)| ≤ 1 / 9007199254740992 * |1 - q| + 1 / 2 ^ 200) :
    |y - (1 - 2 / (E + 1))| ≤ 3 / 2 ^ 53 := by
  have hE0 : 0 < E + 1 := by linarith only [hE]
  -- t against E
  have htp : |t * p| ≤ t / 700 := by
    rw [abs_mul, abs_of_pos ht0]; nlinarith only [hp, ht0]
  have ht1 : t ≤ 10015 / 10000 * E := by
    have := (abs_le.1 hX).2; have := (abs_le.1 htp).1
    have e : t * (1 + p) = t + t * p := by ring
    linarith
  rw [abs_of_pos (by linarith only [ht0] : 0 < t + 1)] at e1
  -- d against E + 1
  have hd1 : |t * p + c1 - (E + 1)| ≤ 23816 / 10000 / 2 ^ 53 * (E + 1) + 1 / 2 ^ 200 := by
    have e : t * p + c1 - (E + 1) = (c1 - (t + 1)) + (t * (1 + p) - E) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [e1, hX, ht1, hE]
  have hd2 : |t * p + c1| ≤ 10001 / 10000 * (E + 1) := by
    have := abs_le_of_sub hd1; rw [abs_of_pos hE0] at this; linarith only [this, hE]
  have hd : |d - (E + 1)| ≤ 33818 / 10000 / 2 ^ 53 * (E + 1) := by
    have e : d - (E + 1) = (d - (t * p + c1)) + (t * p + c1 - (E + 1)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [ed, hd1, hd2, hE]
  have hdl : (E + 1) * (1 - 33818 / 10000 / 2 ^ 53) ≤ d := by
    have := (abs_le.1 hd).1; linarith only [this]
  have hd0 : 0 < d := lt_of_lt_of_le (by nlinarith only [hE0]) hdl
  -- 2/d against 2/(E + 1)
  have hQ0 : 2 / (E + 1) ≤ 1 / 2 := by
    rw [div_le_iff₀ hE0]; linarith only [hE]
  have hQ00 : 0 ≤ 2 / (E + 1) := by positivity
  have hQ : |2 / d - 2 / (E + 1)| ≤ 17 / 10 / 2 ^ 53 := by
    rw [div_sub_div _ _ hd0.ne' hE0.ne', abs_div, abs_mul, abs_of_pos hd0, abs_of_pos hE0,
      div_le_iff₀ (mul_pos hd0 hE0)]
    have e : 2 * (E + 1) - d * 2 = -(2 * (d - (E + 1))) := by ring
    rw [e, abs_neg, abs_mul, abs_two]
    have h3 := mul_le_mul_of_nonneg_right hdl hE0.le
    have h4 : 0 ≤ (E + 1) * (E + 1) := by positivity
    have h5 : 4 * (E + 1) ≤ (E + 1) * (E + 1) := by nlinarith only [hE]
    nlinarith only [hd, h3, h4, h5, hE0]
  have hQa : |2 / d| ≤ 1 / 2 + 17 / 10 / 2 ^ 53 := by
    have := abs_le_of_sub hQ; rw [abs_of_nonneg hQ00] at this; linarith only [this, hQ0]
  have hq0 : 0 ≤ 2 / d := by positivity
  -- y
  have hqQ : |q - 2 / d| ≤ (1 / 2 + 17 / 10 / 2 ^ 53) / 2 ^ 53 + 1 / 2 ^ 200 := by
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
      1 / 9007199254740992 * (1 - 2 / d + ((1 / 2 + 17 / 10 / 2 ^ 53) / 2 ^ 53 + 1 / 2 ^ 200)) :=
    mul_le_mul_of_nonneg_left (h1q.trans (by linarith only [hqQ])) (by norm_num)
  linarith only [a1, a2, ey, eq, hu1, hQ, hq0]

/-- `tanh a = 1 - 2/(e^(2a) + 1)`. -/
theorem h2_tanh_exp (a : ℝ) : Real.tanh a = 1 - 2 / (Real.exp (2 * a) + 1) := by
  have h1 := Real.exp_pos a
  have h2 := Real.exp_pos (-a)
  have e : Real.exp (2 * a) = Real.exp a / Real.exp (-a) := by
    rw [← Real.exp_sub]; ring_nf
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, e]
  field_simp
  ring

set_option maxHeartbeats 1000000 in
/-- **The path** on finite `9/16 ≤ a < 19`: within 3 ulp of `tanh a`. -/
theorem h2ThExp_spec {W : H2Words} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64P1Inst W.V inv M l2l c3 c4) {a : Binary64} (fa : Fin64 a) (h0 : 9 / 16 ≤ val a)
    (h1 : val a < 19) :
    Fin64 (h2ThExpF W a) ∧ |val (h2ThExpF W a) - Real.tanh (val a)| ≤ 3 * ulp (Real.tanh (val a)) := by
  obtain ⟨⟨inv0, M0, l2l0, hI0⟩, hR, htab⟩ := hI
  -- x = 2a
  have hA0 : 0 < val a := lt_of_lt_of_le (by norm_num) h0
  obtain ⟨fx, vx⟩ := add_ex fa fa (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fa))
    (by rw [abs_of_pos (by linarith only [hA0])]; linarith only [h1])
  set x := a + a
  have hxa : |val x| < 700 := by rw [vx, abs_of_pos (by linarith only [hA0])]; linarith only [h1]
  obtain ⟨n, hn1, hn2, hzf, hzd, hzt, hmod⟩ := efP1_red hR fx hxa
  set s := ExecFloat.Binary.fma x (d64 W.V.wInv) (d64 wSH52) with hsd
  set z := efP1Z W.V x s with hzd'
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Mathri.Real.log2_pos
  have hL1 : 6931 / 10000 < L := by have := Real.log_two_gt_d9; linarith only [this]
  set zt := val x - n * L / 256 with hztd
  have hnr := abs_le.1 hzt
  have hn0 : 256 ≤ n := by
    by_contra hc
    have : (n : ℝ) ≤ 255 := by exact_mod_cast (show n ≤ 255 by omega)
    have : (n : ℝ) * L ≤ 255 * L := mul_le_mul_of_nonneg_right this hL0.le
    have hL2 : L < 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
    linarith only [this, hnr.2, h0, hL2, hztd, vx]
  have hn9 : n ≤ 14100 := by
    by_contra hc
    have : (14101 : ℝ) ≤ n := by exact_mod_cast (show 14101 ≤ n by omega)
    have : 14101 * L ≤ (n : ℝ) * L := mul_le_mul_of_nonneg_right this hL0.le
    linarith only [this, hnr.1, h1, hL1, hztd, vx]
  obtain ⟨k, j, hj, hn, -, -, ft, vt, ht1, ht2, -, hTj⟩ :=
    p1T_spec htab _ (toNatBits_lt64 s) n hn1 hn2 hmod
  set t := p1TF W.V.T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
  obtain ⟨t0, te, tu, tl⟩ := h2Tab hn vt ht1 ht2 hTj
  have hk1 : 1 ≤ k := by omega
  have hk2 : k ≤ 55 := by omega
  have t2 : 2 ≤ val t := by
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk1
    norm_num at this; linarith only [this, tl]
  have t56 : val t ≤ 2 ^ 56 := by
    have : (2 : ℝ) ^ k ≤ 2 ^ (55 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    norm_num at this ⊢; linarith only [this, tu]
  -- the polynomial
  have hz : |val z| ≤ 13541 / 10 ^ 7 := by
    have := abs_le_of_sub hzd; linarith only [this, hzt]
  obtain ⟨fp, hp⟩ := h2Q_round hI0 hzf hz hzt hzd
  set p := z * efP1Q W.V.E z
  have hpa : |val p| ≤ 1 / 700 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := zt) (hzt.trans (by norm_num))
    have hz2 : zt ^ 2 ≤ (13540 / 10 ^ 7) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hzt 2
    have h3 : |Real.exp zt - 1| ≤ 13540 / 10 ^ 7 + (13540 / 10 ^ 7) ^ 2 := by
      have e : Real.exp zt - 1 = (Real.exp zt - 1 - zt) + zt := by ring
      rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [h, hz2, hzt]
    have := abs_le_of_sub hp
    have : (13540 / 10 ^ 7 : ℝ) + (13540 / 10 ^ 7) ^ 2 + 3 / 2 ^ 56 ≤ 1 / 700 := by norm_num
    linarith
  -- e^x = 2^(n/256)·e^zt
  have eG : (2 : ℝ) ^ ((n : ℝ) / 256) * Real.exp zt = Real.exp (val x) := by
    rw [Mathri.Real.two_rpow_eq, ← Real.exp_add, hztd, ← hLd]; ring_nf
  have hX := h2HalfE t0 te hp hpa hzt
  rw [eG] at hX
  -- the operations
  obtain ⟨f1, v1⟩ := wOne64_spec
  have a1 : |val (d64 wOne64)| ≤ 1 := by rw [v1]; norm_num
  have at' : |val t| ≤ 2 ^ 56 := by rw [abs_of_pos t0]; exact t56
  obtain ⟨fc, ec, ac⟩ := rn_add ft f1 at' a1 (by norm_num)
  rw [v1] at ec
  obtain ⟨fd, ed, -⟩ := rn_fma ft fp fc at' hpa (ac.trans (le_refl _)) (by norm_num)
  set d := ExecFloat.Binary.fma t p (t + d64 wOne64)
  have hE : 3 ≤ Real.exp (val x) := by
    have e1 := Real.exp_one_gt_d9
    have e2 := Real.add_one_le_exp (1 / 8)
    have e3 : Real.exp (9 / 8) = Real.exp 1 * Real.exp (1 / 8) := by rw [← Real.exp_add]; norm_num
    have e4 : Real.exp (9 / 8) ≤ Real.exp (val x) := Real.exp_le_exp.2 (by rw [vx]; linarith only [h0])
    have e5 : 2.7182818283 * (1 / 8 + 1) ≤ Real.exp 1 * Real.exp (1 / 8) :=
      mul_le_mul e1.le e2 (by norm_num) (Real.exp_pos 1).le
    linarith only [e3, e4, e5]
  obtain ⟨f2, v2⟩ := of_decodes (w := wTwo64) (q := 2) (by decide +kernel)
  have hd12 : 1 / 2 ≤ val d := by
    have k2 := weaken_η ec
    rw [abs_of_pos (by linarith only [t0] : 0 < val t + 1)] at k2
    have k3 := abs_le.1 (pm (show |val t| ≤ val t from le_of_eq (abs_of_pos t0)) hpa)
    have k5 : 1 ≤ val t * val p + val (t + d64 wOne64) := by
      linarith only [(abs_le.1 k2).1, k3.1, t2, t56]
    have k1 := weaken_η ed
    rw [abs_of_pos (show 0 < val t * val p + val (t + d64 wOne64) by linarith only [k5])] at k1
    linarith only [(abs_le.1 k1).1, k5]
  have a2 : |val (d64 wTwo64)| ≤ 2 := by rw [v2]; norm_num
  obtain ⟨fq, eq, aq⟩ := rn_div f2 fd a2 hd12 (by norm_num)
  rw [v2] at eq
  set q := d64 wTwo64 / d
  obtain ⟨fy, ey, -⟩ := rn_sub f1 fq a1 aq (by norm_num)
  rw [v1] at ey
  have h := h2ThE_real (p := val p) t0 hE hpa hX (weaken_η ec) (weaken_η ed) (weaken_η eq)
    (weaken_η ey)
  have hy : h2ThExpF W a = d64 wOne64 - q := rfl
  rw [hy]
  refine ⟨fy, ?_⟩
  have ht : Real.tanh (val a) = 1 - 2 / (Real.exp (val x) + 1) := by rw [vx, h2_tanh_exp, two_mul]
  rw [ht]
  have hE0 : 0 < Real.exp (val x) + 1 := by linarith only [hE]
  have hth : (2 : ℝ) ^ (-1 : ℤ) ≤ |1 - 2 / (Real.exp (val x) + 1)| := by
    have : 2 / (Real.exp (val x) + 1) ≤ 1 / 2 := by rw [div_le_iff₀ hE0]; linarith only [hE]
    rw [abs_of_nonneg (by linarith only [this])]; norm_num; linarith only [this]
  have hu := ulp_ge_pow hth
  norm_num at hu
  linarith only [h, hu]

end Mathri.Sinh
