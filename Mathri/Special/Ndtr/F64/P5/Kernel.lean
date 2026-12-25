/-
`Φ(-a)` for the binary64 `ndtr` (`Mathri.Special.Ndtr.big64`): for `2^-28 ≤ a ≤ 38.5` and `z ≥ 7/16`, within
`26·2^-53·Φ(-a)` and half the least subnormal (`big64_spec`).

* `z = a·K` is within `3·2^-53·z` of `t = a/√2` (`z_spec`); `erfcx t` within `12·2^-53·erfcx z` of
  `erfcx z` (`Mathri.Real.abs_erfcx_add_sub_le`);
* `Φ(-a) = (e^(-p/4))²·e^(-e/2)·erfcx t/2` for `a² = p + e`; `E` within `5·2^-54`
  (`Mathri.Exp.expE_spec`), `Ph + Pl` within `2^-57` (`Mathri.Erfc.c64Cell_spec`), and the
  roundings; the last one may be subnormal.
-/
module

public import Mathri.Special.Ndtr.F64.P5.Fn
public import Mathri.Special.Ndtr.Real
import all Mathri.Special.Ndtr.F32.Kernel
import Mathri.Special.Real.ErfcxLip
import Mathri.F64.TwoSum
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.Mode
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Ndtr

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.Exp (expE expE_spec)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)
open Mathri.Erfc (c64CellM c64Cell_spec xB)

set_option exponentiation.threshold 2000

/-! ## Relative errors -/

private theorem rel_mul {x X y Y a b : ℝ} (hX : 0 ≤ X) (hY : 0 ≤ Y) (ha : 0 ≤ a)
    (h1 : |x - X| ≤ a * X) (h2 : |y - Y| ≤ b * Y) : |x * y - X * Y| ≤ (a + b + a * b) * (X * Y) := by
  have hy : |y| ≤ (1 + b) * Y := by
    have := abs_sub_abs_le_abs_sub y Y
    rw [abs_of_nonneg hY] at this; linarith only [this, h2]
  have t1 : |(x - X) * y| ≤ a * X * ((1 + b) * Y) := by
    rw [abs_mul]; exact mul_le_mul h1 hy (abs_nonneg _) (by positivity)
  have t2 : |X * (y - Y)| ≤ X * (b * Y) := by
    rw [abs_mul, abs_of_nonneg hX]; exact mul_le_mul_of_nonneg_left h2 hX
  have h := abs_add_le ((x - X) * y) (X * (y - Y))
  rw [show (x - X) * y + X * (y - Y) = x * y - X * Y by ring] at h
  linarith only [h, t1, t2]

private theorem rel_rnd {z w W c t : ℝ} (hW : 0 ≤ W) (h1 : |w - W| ≤ c * W)
    (h2 : |z - w| ≤ 1 / 2 ^ 53 * |w| + t) : |z - W| ≤ (c + 1 / 2 ^ 53 * (1 + c)) * W + t := by
  have hw := abs_sub_abs_le_abs_sub w W
  rw [abs_of_nonneg hW] at hw
  have h := abs_sub_le z w W
  linarith only [h, h1, h2, hw]

/-! ## `z ≈ a/√2` -/

theorem z_spec {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ^ 60 ≤ val a) (h2 : val a ≤ 64) :
    Fin64 (a * f64w wK) ∧ |val (a * f64w wK) - val a / √2| ≤ 3 / 2 ^ 53 * val (a * f64w wK) ∧
      0 < val (a * f64w wK) ∧ val (a * f64w wK) ≤ val a * (70711 / 100000) ∧
      val a * (7 / 10) ≤ val (a * f64w wK) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  obtain ⟨kf, kv⟩ := k_spec
  have hp : 0 < val a * (6369051672525773 / 2 ^ 53) := by positivity
  obtain ⟨tf, -, te⟩ := op_mul fa kf (by
    rw [kv, abs_of_pos hp]
    have : (64 : ℝ) ≤ 2 ^ 1000 := by norm_num
    linarith only [this, h2])
  rw [kv, abs_of_pos hp] at te
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 180 := by norm_num
  have hk := inv_sqrt2
  have h3 : |val a * (6369051672525773 / 2 ^ 53) - val a * (1 / √2)| ≤ val a * (1 / 2 ^ 54) := by
    rw [← mul_sub, abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left hk ha0.le
  have h4 := abs_sub_le (val (a * f64w wK)) (val a * (6369051672525773 / 2 ^ 53)) (val a * (1 / √2))
  obtain ⟨t1, t2⟩ := abs_le.1 te
  norm_num at t1 t2 h1 h1000
  refine ⟨tf, ?_, ?_, ?_, ?_⟩
  · rw [show val a / √2 = val a * (1 / √2) by ring]
    refine h4.trans ((add_le_add te h3).trans ?_)
    norm_num
    linarith only [t1, h1, h1000]
  · linarith only [t1, h1, h1000]
  · linarith only [t2, h1, h1000]
  · linarith only [t1, h1, h1000]

/-! ## `Φ(-a)` -/

private theorem quart_spec : Fin64 (f64w wQuart) ∧ val (f64w wQuart) = 1 / 4 := by
  obtain ⟨f, v⟩ := of_decodes (w := wQuart) (q := 1 / 4) (by unfold wQuart; decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

/-- A quarter of a binary64 `2^-100 ≤ p` is exact. -/
private theorem quart_exact {p : Binary64} (fp : Fin64 p) (h0 : 1 / 2 ^ 100 ≤ val p)
    (h1 : val p ≤ 2 ^ 100) :
    Fin64 (p * f64w wQuart) ∧ val (p * f64w wQuart) = val p / 4 := by
  obtain ⟨hf, hv⟩ := quart_spec
  have hp0 : 0 < val p := lt_of_lt_of_le (by positivity) h0
  have hb : |val p * val (f64w wQuart)| ≤ 2 ^ (1023 : ℤ) := by
    rw [hv, abs_of_pos (by positivity)]
    have : (2 : ℝ) ^ 100 ≤ 2 ^ (1023 : ℤ) := by norm_num
    linarith only [this, h1, hp0]
  have f := mul_fin fp hf hb
  refine ⟨f, ?_⟩
  rw [mul_val f, hv]
  obtain ⟨n, e, hp, hn, he⟩ := onGrid_val fp
  have he' : -1072 ≤ e := by
    by_contra hc
    have h2 : |val p| < 2 ^ 53 * 2 ^ (-1072 : ℤ) := by
      rw [hp, abs_mul, abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
      have a1 : |(n : ℝ)| < 2 ^ 53 := by exact_mod_cast hn
      have a2 : (2 : ℝ) ^ e ≤ 2 ^ (-1072 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      exact mul_lt_mul a1 a2 (zpow_pos (by norm_num) _) (by norm_num)
    rw [abs_of_pos hp0] at h2
    have h3 : (2 : ℝ) ^ 53 * 2 ^ (-1072 : ℤ) ≤ 1 / 2 ^ 100 := by norm_num
    exact absurd (h2.trans_le h3) (not_lt.2 h0)
  have hg : OnGrid (val p * (1 / 4)) := by
    rw [hp, show (n : ℝ) * 2 ^ e * (1 / 4) = n * 2 ^ (e - 2) by
      rw [zpow_sub₀ (by norm_num)]; norm_num; ring]
    exact onGrid_of_int n _ hn (by omega)
  rw [Formats.BinaryInterchange.Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 hg)]
  ring

/-- `C = Ph + (Pl - Ph·(e/2))` against `X·e^(-e/2)`, on reals. -/
private theorem c_real {H L X Xt q g h k C : ℝ} (hH0 : 1 / 2 ^ 8 ≤ H)
    (hL : |L| ≤ H / 512) (hX : 0 < X) (hP : |H + L - X| ≤ 1 / 2 ^ 57 * X)
    (hXt : |Xt - X| ≤ 12 / 2 ^ 53 * X) (hq : |q| ≤ 1 / 2 ^ 43)
    (hg : |g - q| ≤ 1 / 2 ^ 53 * |q| + 1 / 2 ^ 1000)
    (hh : |h - H * g| ≤ 1 / 2 ^ 53 * |H * g| + 1 / 2 ^ 1000)
    (hk : |k - (L - h)| ≤ 1 / 2 ^ 53 * |L - h| + 1 / 2 ^ 1000)
    (hC : |C - (H + k)| ≤ 1 / 2 ^ 53 * |H + k| + 1 / 2 ^ 1000) :
    |C - Xt * Real.exp (-q)| ≤ 17 / 2 ^ 53 * (Xt * Real.exp (-q)) := by
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 110 := by norm_num
  have hHp : 0 < H := lt_of_lt_of_le (by norm_num) hH0
  have hga : |g| ≤ 1 / 2 ^ 42 := by
    have := abs_sub_abs_le_abs_sub g q; linarith only [this, hg, hq, h1000]
  have hHg : |H * g| ≤ H * (1 / 2 ^ 42) := by
    rw [abs_mul, abs_of_pos hHp]; exact mul_le_mul_of_nonneg_left hga hHp.le
  have hha : |h| ≤ H * (1 / 2 ^ 41) := by
    have := abs_sub_abs_le_abs_sub h (H * g); linarith only [this, hh, hHg, h1000, hH0]
  have hLh : |L - h| ≤ H / 500 := by
    have := abs_sub L h; linarith only [this, hL, hha, hHp]
  have hka : |k| ≤ H / 400 := by
    have := abs_sub_abs_le_abs_sub k (L - h); linarith only [this, hk, hLh, h1000, hH0]
  have hHk : |H + k| ≤ H * (401 / 400) := by
    have := abs_add_le H k
    rw [abs_of_pos hHp] at this; linarith only [this, hka]
  -- `C` against `(H + L) - H·q`
  have hHq : |H * g - H * q| ≤ H * (1 / 2 ^ 90) := by
    rw [← mul_sub, abs_mul, abs_of_pos hHp]
    exact mul_le_mul_of_nonneg_left (by linarith only [hg, hq, h1000]) hHp.le
  have h1 : |C - (H + L - H * q)| ≤ H * (11 / 10 / 2 ^ 53) := by
    rw [show C - (H + L - H * q) = (C - (H + k)) + (k - (L - h)) + -(h - H * g) +
      -(H * g - H * q) by ring]
    have a1 := abs_add_le ((C - (H + k)) + (k - (L - h)) + -(h - H * g)) (-(H * g - H * q))
    have a2 := abs_add_le ((C - (H + k)) + (k - (L - h))) (-(h - H * g))
    have a3 := abs_add_le (C - (H + k)) (k - (L - h))
    rw [abs_neg] at a1 a2
    linarith only [a1, a2, a3, hC, hHk, hk, hLh, hh, hHg, hHq, h1000, hH0]
  -- `H + L - H·q` against `X·(1 - q)`
  have hHX : |H - X| ≤ X * (1 / 400) := by
    have a1 := abs_sub_le H (H + L) X
    rw [show H - (H + L) = -L by ring, abs_neg] at a1
    have a2 := abs_sub_abs_le_abs_sub (H + L) X
    have a3 := abs_sub_abs_le_abs_sub H (-L)
    rw [abs_of_pos hX] at a2
    rw [abs_of_pos hHp, abs_neg, sub_neg_eq_add] at a3
    linarith only [a1, a2, a3, hP, hL, hX]
  have h2 : |(H + L - H * q) - X * (1 - q)| ≤ X * (3 / 2 ^ 53) := by
    rw [show (H + L - H * q) - X * (1 - q) = (H + L - X) - (H - X) * q by ring]
    have a1 := abs_sub (H + L - X) ((H - X) * q)
    have a2 : |(H - X) * q| ≤ X * (1 / 400) * (1 / 2 ^ 43) := by
      rw [abs_mul]; exact mul_le_mul hHX hq (abs_nonneg _) (by positivity)
    linarith only [a1, a2, hP, hX]
  -- `1 - q` against `e^(-q)`, `X` against `Xt`
  have he : |Real.exp (-q) - 1 + q| ≤ 1 / 2 ^ 86 := by
    have h3 := Real.abs_exp_sub_one_sub_id_le (x := -q) (by rw [abs_neg]; linarith only [hq])
    rw [sub_neg_eq_add] at h3
    refine h3.trans ?_
    have h4 := pow_le_pow_left₀ (abs_nonneg _) hq 2
    rw [sq_abs] at h4
    rw [neg_sq]
    exact h4.trans (by norm_num)
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  obtain ⟨d1, d2⟩ := abs_le.1 he
  have h3 : |X * (1 - q) - X * Real.exp (-q)| ≤ X * (1 / 2 ^ 86) := by
    rw [← mul_sub, abs_mul, abs_of_pos hX, abs_sub_comm,
      show Real.exp (-q) - (1 - q) = Real.exp (-q) - 1 + q by ring]
    exact mul_le_mul_of_nonneg_left he hX.le
  have hDp := Real.exp_pos (-q)
  have hD : Real.exp (-q) ≤ 1 + 1 / 2 ^ 42 := by linarith only [d2, q1]
  have hD1 : 1 - 1 / 2 ^ 42 ≤ Real.exp (-q) := by linarith only [d1, q2]
  have h4 : |X * Real.exp (-q) - Xt * Real.exp (-q)| ≤ X * (12 / 2 ^ 53 * (1 + 1 / 2 ^ 42)) := by
    rw [← sub_mul, abs_mul, abs_of_pos hDp, abs_sub_comm]
    refine (mul_le_mul hXt hD hDp.le (by positivity)).trans (le_of_eq (by ring))
  have hG : X * (1 - 1 / 2 ^ 40) ≤ Xt * Real.exp (-q) := by
    have a1 : X * (1 - 1 / 2 ^ 49) ≤ Xt := by linarith only [(abs_le.1 hXt).1, hX]
    refine le_trans ?_ (mul_le_mul a1 hD1 (by norm_num) (le_trans (by positivity) a1))
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (by norm_num) hX.le
  obtain ⟨p1, p2⟩ := abs_le.1 h1
  obtain ⟨r1, r2⟩ := abs_le.1 h2
  obtain ⟨u1, u2⟩ := abs_le.1 h3
  obtain ⟨w1, w2⟩ := abs_le.1 h4
  have hHX' := (abs_le.1 hHX).2
  rw [abs_le]
  constructor
  · linarith only [p1, r1, u1, w1, hG, hHX', hX]
  · linarith only [p2, r2, u2, w2, hG, hHX', hX]

set_option maxHeartbeats 1000000 in
/-- **`Φ(-a)`** for `z ≥ 7/16`, `a < 38.5`: a relative `26·2^-53`, and half the least subnormal. -/
theorem big64_spec {a : Binary64} (fa : Fin64 a) (h1 : 1 / 2 ^ 28 ≤ val a)
    (h2 : val a ≤ 77 / 2) (hz : 7 / 16 ≤ val (a * f64w wK))
    (hzw : 0x3fdc000000000000 ≤ ExecFloat.Binary.toNatBits (a * f64w wK)) :
    Fin64 (big64 a (a * f64w wK)) ∧ |val (big64 a (a * f64w wK)) - ndtr (-val a)| ≤
      26 / 2 ^ 53 * ndtr (-val a) + η := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  obtain ⟨zf, ze, z0, z1, -⟩ := z_spec fa (le_trans (by norm_num) h1) (by linarith only [h2])
  set z := a * f64w wK with hzd
  have hzhi : val z < 109 / 4 := by linarith only [z1, h2]
  -- the word of `z`
  have hw63 : ExecFloat.Binary.toNatBits z < 2 ^ 63 := by
    by_contra h; have := (val_word_sign z zf).2.1 (by omega); linarith only [this, z0]
  have hw2 : ExecFloat.Binary.toNatBits z < 0x403b400000000000 := by
    by_contra h
    have := le_mag zf z0.le (c := 0x403b400000000000) (by norm_num)
      (by unfold wordAbs; norm_num : wordAbs 0x403b400000000000 = 109 / 4)
      (by rw [Nat.mod_eq_of_lt hw63]; omega)
    linarith only [this, hzhi]
  obtain ⟨P1, P2, P3, P4, P5, P6⟩ := c64Cell_spec .nearest zf (Nat.mod_eq_of_lt hw63) hzw hw2
  rw [abs_of_pos z0] at P3
  unfold big64
  dsimp only
  rw [show bits64 z = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z) from rfl]
  set Ph := (c64CellM .nearest Erfc.F64.Data.words
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z))).1
  set Pl := (c64CellM .nearest Erfc.F64.Data.words
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z))).2
  -- `a² = p + e`
  obtain ⟨g1, g2, e1, e2⟩ := sqDD_spec fa h1 (by linarith only [h2])
  set p := (sqDD a).1
  set e := (sqDD a).2
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 120 := by norm_num
  have hs : val a ^ 2 ≤ 5929 / 4 := by
    have := pow_le_pow_left₀ ha0.le h2 2; norm_num at this ⊢; linarith only [this]
  have hl : 1 / 2 ^ 56 ≤ val a ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num) h1 2; norm_num at this ⊢; linarith only [this]
  have he : |val e| ≤ 1 / 2 ^ 42 := by linarith only [e2, hs, h1000]
  have he' : |val e| ≤ 1 / 2 ^ 53 * val a ^ 2 + 1 / 2 ^ 120 := by linarith only [e2, h1000]
  have hp1 : 1 / 2 ^ 57 ≤ val p := by
    have := (abs_le.1 he').2; norm_num at this hl ⊢; linarith only [this, hl, e1]
  have hp2 : val p ≤ 1483 := by
    have := (abs_le.1 he).1; norm_num at this ⊢; linarith only [this, hs, e1]
  -- `E`
  obtain ⟨q1, q2⟩ := quart_exact g1 (le_trans (by norm_num) hp1) (hp2.trans (by norm_num))
  have nv : val (-(p * f64w wQuart)) = -(val p / 4) := by rw [val_neg q1, q2]
  have hp0 : 0 ≤ val p / 4 := by linarith only [hp1, show (0 : ℝ) ≤ 1 / 2 ^ 57 by positivity]
  obtain ⟨E1, E2, E3⟩ := expE_spec tab512OK .nearest (neg_fin q1) (by
    rw [nv, abs_neg, abs_of_nonneg hp0]; linarith only [hp2])
  rw [nv] at E2 E3
  set E := expE T512 .nearest (-(p * f64w wQuart))
  set W := Real.exp (-(val p / 4)) with hWd
  have hW0 : 0 < W := Real.exp_pos _
  have hW1 : W ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [hp0])
  have hWl : (2 : ℝ) ^ (-540 : ℤ) ≤ W := by
    have e : (2 : ℝ) ^ (-540 : ℤ) = Real.exp (-(((540 : ℕ) : ℝ) * Real.log 2)) := by
      rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), zpow_neg]; norm_num
    rw [e]
    refine Real.exp_le_exp.2 ?_
    have := Real.log_two_gt_d9
    push_cast
    linarith only [this, hp2]
  -- `C`
  set X := erfcx (val z) with hXd
  set Xt := erfcx (val a / √2) with hXtd
  have hX0 : 0 < X := erfcx_pos _
  have hX1 : X ≤ 1 := erfcx_le_one z0.le
  have hB : (xB : ℝ) = 1 / 2 ^ 57 := by unfold xB; push_cast; ring
  rw [hB] at P3
  have hXt : |Xt - X| ≤ 12 / 2 ^ 53 * X := by
    have := abs_erfcx_add_sub_le (c := val z) (h := val a / √2 - val z) (δ := 3 / 2 ^ 53) hz
      (by norm_num) (by norm_num) (by rw [abs_sub_comm]; exact ze)
    rw [show val z + (val a / √2 - val z) = val a / √2 by ring] at this
    linarith only [this]
  have big : (100 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have hPh0 : 0 < val Ph := lt_of_lt_of_le (by norm_num) P5
  obtain ⟨hf, hv⟩ := half64_spec
  have hea : |val e * (1 / 2)| ≤ 1 / 2 ^ 43 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [he]
  obtain ⟨f1, -, k1⟩ := op_mul g2 hf (by rw [hv]; exact hea.trans (le_trans (by norm_num) big))
  rw [hv] at k1
  have b1 : |val (e * f64w wHalf64)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (e * f64w wHalf64)) (val e * (1 / 2))
    linarith only [this, k1, hea, h1000]
  have b2 : |val Ph * val (e * f64w wHalf64)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hPh0]
    have := mul_le_mul P6 b1 (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨f2, -, k2⟩ := op_mul P1 f1 (b2.trans (le_trans (by norm_num) big))
  have b3 : |val (Ph * (e * f64w wHalf64))| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (Ph * (e * f64w wHalf64)))
      (val Ph * val (e * f64w wHalf64))
    linarith only [this, k2, b2, h1000]
  have b4 : |val Pl| ≤ 1 := by linarith only [P4, P6]
  have b5 : |val Pl - val (Ph * (e * f64w wHalf64))| ≤ 4 := by
    have := abs_sub (val Pl) (val (Ph * (e * f64w wHalf64))); linarith only [this, b3, b4]
  obtain ⟨f3, -, k3⟩ := op_sub P2 f2 (b5.trans (le_trans (by norm_num) big))
  have b6 : |val (Pl - Ph * (e * f64w wHalf64))| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub (val (Pl - Ph * (e * f64w wHalf64)))
      (val Pl - val (Ph * (e * f64w wHalf64)))
    linarith only [this, k3, b5, h1000]
  have b7 : |val Ph + val (Pl - Ph * (e * f64w wHalf64))| ≤ 6 := by
    have := abs_add_le (val Ph) (val (Pl - Ph * (e * f64w wHalf64)))
    rw [abs_of_pos hPh0] at this; linarith only [this, b6, P6]
  obtain ⟨f4, -, k4⟩ := op_add P1 f3 (b7.trans (le_trans (by norm_num) big))
  have hC := c_real P5 P4 hX0 P3 hXt hea k1 k2 k3 k4
  set C := Ph + (Pl - Ph * (e * f64w wHalf64))
  set Q := Xt * Real.exp (-(val e * (1 / 2))) with hQd
  have hXt0 : 0 < Xt := erfcx_pos _
  have hQ0 : 0 < Q := mul_pos hXt0 (Real.exp_pos _)
  have hCa : |val C| ≤ 7 := by
    have := abs_sub_abs_le_abs_sub (val C) (val Ph + val (Pl - Ph * (e * f64w wHalf64)))
    linarith only [this, k4, b7, h1000]
  have hQl : 1 / 2 ^ 9 ≤ Q := by
    have a1 : Real.exp (-(val e * (1 / 2))) ≥ 9 / 10 := by
      have := Real.add_one_le_exp (-(val e * (1 / 2)))
      linarith only [this, (abs_le.1 hea).2]
    have a2 : 1 / 300 ≤ Xt := by
      have a3 := (abs_le.1 hXt).1
      have a4 := (abs_le.1 P3).2
      have a5 := (abs_le.1 P4).1
      linarith only [a3, a4, a5, P5, hX0]
    have := mul_le_mul a2 a1 (by norm_num) hXt0.le
    linarith only [this]
  -- the products
  have hEa : |val E| ≤ 2 := by
    have := abs_sub_abs_le_abs_sub (val E) W
    rw [abs_of_pos hW0] at this; linarith only [this, E2, hW1]
  have hWQ : (2 : ℝ) ^ (-540 : ℤ) * (1 / 2 ^ 9) ≤ W * Q := mul_le_mul hWl hQl (by norm_num) hW0.le
  have htiny : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 100 * (W * Q) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hWQ (by positivity)); norm_num
  have r1 := rel_mul hW0.le hQ0.le (by norm_num) E2 hC
  have c1 : |val E * val C| ≤ 14 := by
    rw [abs_mul]
    have := mul_le_mul hEa hCa (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨m1, -, m2⟩ := op_mul E1 f4 (c1.trans (le_trans (by norm_num) big))
  have hWQ0 : 0 < W * Q := mul_pos hW0 hQ0
  have r2 := rel_rnd hWQ0.le r1 m2
  have r3 : |val (E * C) - W * Q| ≤ 207 / 10 / 2 ^ 53 * (W * Q) := by
    norm_num at r2 htiny ⊢; linarith only [r2, htiny, hWQ0]
  have c2 : |val (E * C)| ≤ 15 := by
    have := abs_sub_abs_le_abs_sub (val (E * C)) (val E * val C)
    linarith only [this, m2, c1, h1000]
  obtain ⟨m3, -, m4⟩ := op_mul m1 hf (by
    rw [hv, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [c2, big])
  rw [hv] at m4
  have r4 : |val (E * C) * (1 / 2) - W * Q / 2| ≤ 207 / 10 / 2 ^ 53 * (W * Q / 2) := by
    rw [show val (E * C) * (1 / 2) - W * Q / 2 = (val (E * C) - W * Q) * (1 / 2) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [r3]
  have r5 := rel_rnd (by positivity) r4 m4
  have r6 : |val (E * C * f64w wHalf64) - W * Q / 2| ≤ 218 / 10 / 2 ^ 53 * (W * Q / 2) := by
    norm_num at r5 htiny ⊢; linarith only [r5, htiny, hWQ0]
  have r7 := rel_mul (by positivity : 0 ≤ W * Q / 2) hW0.le (by norm_num) r6 E2
  have c3 : |val (E * C * f64w wHalf64)| ≤ 9 := by
    have := abs_sub_abs_le_abs_sub (val (E * C * f64w wHalf64)) (val (E * C) * (1 / 2))
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at this m4
    linarith only [this, m4, c2, h1000]
  have c4 : |val (E * C * f64w wHalf64) * val E| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_mul]
    have := mul_le_mul c3 hEa (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num)
  have ff := mul_fin m3 E1 c4
  refine ⟨ff, ?_⟩
  have hG : ndtr (-val a) = W * Q / 2 * W := by
    rw [ndtr_neg_eq, hQd, hWd, ← hXtd]
    have : Real.exp (-(val a ^ 2 / 2)) = Real.exp (-(val p / 4)) * Real.exp (-(val p / 4)) *
        Real.exp (-(val e * (1 / 2))) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; linarith only [e1]
    rw [this]; ring
  have hl' := roundAt_err (val (E * C * f64w wHalf64) * val E)
  rw [← mul_val ff, show u = 1 / 2 ^ 53 by norm_num [u]] at hl'
  have hG0 : 0 < W * Q / 2 * W := by positivity
  have r8 := rel_rnd hG0.le r7 hl'
  rw [hG]
  refine r8.trans (add_le_add_left ?_ _)
  exact mul_le_mul_of_nonneg_right (by norm_num) hG0.le

end Mathri.Special.Ndtr
