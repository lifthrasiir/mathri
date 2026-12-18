/-
The binary64 `cosh` program of every mode (`Mathri.Sinh.chaF`) is faithful in round-down, round-up
and round-toward-zero on `|x| < 700` (`cha_spec`), path by path:

* `chaTiny`: `fma(x, x, 1)` lies in `[1, 1 + 2^-52]`, as does `cosh x`, for `|x| < 2^-26`;
* `chaSmall_spec`: `fixDD(1, a²·q)` (`Mathri.Sinh.chaSmall_real`);
* `chaMid_spec`: the kernels on `a` and `-a` (`Mathri.Exp.acKer_spec`), `D = 2^(ie2 - ie)` from the
  words, `N = th2·D` exact, `th - h` exact (`Mathri.F64.f2s_first_onGrid`, as `N ≤ th`), then
  `Mathri.Sinh.chaMid_real`;
* `chaBig_spec`: `fixDD(th, fl)`, `e^-a` dropped (`Mathri.Sinh.chaBig_real`);
* `chaOut`: the scalings by `2^ie` (the word) and by `1/2` are exact.
-/
module

public import Mathri.Sinh.F64.AnyMode.Fn
public import Mathri.Exp.F64.Kernel
public import Mathri.F64.EFT
import Mathri.Sinh.F64.AnyMode.CoshErr
import Mathri.Exp.F64.CR.AnyKer
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (E64eWords Ef64Inst acKer acKer_spec)

set_option exponentiation.threshold 2000

/-! ## Constants -/

private theorem one_spec : Fin64 (d64 wOneC) ∧ val (d64 wOneC) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOneC) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem half_spec : Fin64 (d64 wHalfC) ∧ val (d64 wHalfC) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalfC) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem c24_spec : Fin64 (d64 wC24) ∧ val (d64 wC24) = 6004799503160661 / 2 ^ 57 := by
  obtain ⟨f, v⟩ := of_decodes (w := wC24) (q := 6004799503160661 / 2 ^ 57) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem t22_spec : Fin64 (d64 wT22) ∧ val (d64 wT22) = 22 := by
  obtain ⟨f, v⟩ := of_decodes (w := wT22) (q := 22) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem wordAbs_t26 : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by
  unfold wordAbs; norm_num
private theorem wordAbs_t11 : wordAbs 0x3f40000000000000 = 1 / 2 ^ 11 := by
  unfold wordAbs; norm_num
private theorem wordAbs_700 : wordAbs 0x4085e00000000000 = 700 := by unfold wordAbs; norm_num

/-- The bounds of `log 2` used here. -/
private theorem log2_bounds : 6931 / 10000 < Real.log 2 ∧ Real.log 2 < 6932 / 10000 := by
  have h1 := Real.log_two_gt_d9
  have h2 := Real.log_two_lt_d9
  constructor <;> norm_num at h1 h2 ⊢ <;> linarith only [h1, h2]

private theorem two_pow_eq_exp (n : ℕ) : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ n), Real.log_pow]

/-! ## The kernel, against `e^x·2^-ie` -/

theorem chaKer {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 708) :
    ∃ ie : ℤ, ((acKer E m x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (acKer E m x).1 ∧ Fin64 (acKer E m x).2.1 ∧
      1 ≤ val (acKer E m x).1 ∧ val (acKer E m x).1 ≤ 2 ∧
      |val (acKer E m x).2.1| ≤ val (acKer E m x).1 / 2 ^ 12 ∧
      |val (acKer E m x).1 + val (acKer E m x).2.1 - Real.exp (val x) * 2 ^ (-ie)| ≤
        13 * val (acKer E m x).1 / 2 ^ 65 := by
  obtain ⟨ie, -, -, a3, a4, a5, a6, a7, a8, a9⟩ := acKer_spec hI m hx hxa
  refine ⟨ie, a3, a4, a5, a6, a7, a8, ?_⟩
  have e : (2 : ℝ) ^ (val x / Real.log 2 - ie) = Real.exp (val x) * 2 ^ (-ie) := by
    rw [Real.rpow_sub (by norm_num), ← Mathri.Real.exp_eq_two_rpow, Real.rpow_intCast, zpow_neg,
      div_eq_mul_inv]
  rwa [e] at a9

/-- The kernel's value lies in `[1/2, 3]`. -/
theorem ker_range {th fl A : ℝ} (h1 : 1 ≤ th) (h2 : th ≤ 2) (hfl : |fl| ≤ th / 2 ^ 12)
    (hA : |th + fl - A| ≤ 13 * th / 2 ^ 65) : 1 / 2 ≤ A ∧ A ≤ 3 := by
  have a := abs_le.1 hA
  have b := abs_le.1 hfl
  constructor <;> linarith only [a.1, a.2, b.1, b.2, h1, h2]

/-- The exponent of the kernel on `0 ≤ t ≤ 700`. -/
theorem ie_range {t : ℝ} {ie : ℤ} (ht0 : 0 ≤ t) (ht : t ≤ 700)
    (h1 : 1 / 2 ≤ Real.exp t * 2 ^ (-ie)) (h2 : Real.exp t * 2 ^ (-ie) ≤ 3) :
    -2 ≤ ie ∧ ie ≤ 1012 := by
  have hp : (0 : ℝ) < 2 ^ ie := by positivity
  have e : Real.exp t * 2 ^ (-ie) * 2 ^ ie = Real.exp t := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num), neg_add_cancel, zpow_zero, mul_one]
  have u1 : Real.exp t ≤ 3 * 2 ^ ie := by
    have := mul_le_mul_of_nonneg_right h2 hp.le; rwa [e] at this
  have u2 : (2 : ℝ) ^ ie ≤ 2 * Real.exp t := by
    have := mul_le_mul_of_nonneg_right h1 hp.le; rw [e] at this; linarith only [this]
  have e1 : 1 ≤ Real.exp t := Real.one_le_exp ht0
  have e2 : Real.exp t ≤ Real.exp 700 := Real.exp_le_exp.2 ht
  have hb := log2_bounds
  constructor
  · by_contra hc
    have : (2 : ℝ) ^ ie ≤ 2 ^ (-3 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, u1, e1]
  · by_contra hc
    have : (2 : ℝ) ^ (1013 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : (2 : ℝ) ^ (1013 : ℤ) = Real.exp ((1013 : ℕ) * Real.log 2) := by
      rw [← two_pow_eq_exp]; norm_num
    have h4 : Real.exp 700 * 2 < Real.exp ((1013 : ℕ) * Real.log 2) := by
      have : Real.exp 700 * 2 ≤ Real.exp 700 * Real.exp 1 :=
        mul_le_mul_of_nonneg_left (by have := Real.exp_one_gt_d9; linarith only [this])
          (Real.exp_pos _).le
      rw [← Real.exp_add] at this
      exact this.trans_lt (Real.exp_lt_exp.2 (by push_cast; linarith only [hb.1]))
    linarith only [this, u2, e2, h3, h4]

/-! ## The tiny path -/

/-- `cosh a` against `1 + a²`, for `|a| ≤ 1`. -/
private theorem cosh_le_sq {a : ℝ} (ha : |a| ≤ 1) : Real.cosh a ≤ 1 + a ^ 2 := by
  have h := (abs_le.1 (cosh_taylor4 ha)).2
  have h2 : a ^ 2 = |a| ^ 2 := (sq_abs a).symm
  have h4 : a ^ 4 = |a| ^ 2 * |a| ^ 2 := by rw [sq_abs]; ring
  have h6 : |a| ^ 6 = |a| ^ 2 * (|a| ^ 2 * |a| ^ 2) := by ring
  have s0 : 0 ≤ |a| ^ 2 := by positivity
  have s1 : |a| ^ 2 ≤ 1 := by have := abs_nonneg a; nlinarith only [this, ha]
  have q1 : |a| ^ 2 * |a| ^ 2 ≤ |a| ^ 2 := by nlinarith only [s0, s1]
  have q2 : |a| ^ 2 * (|a| ^ 2 * |a| ^ 2) ≤ |a| ^ 2 := by nlinarith only [s0, s1, q1]
  rw [h2, h4] at h; rw [h6] at h; rw [h2]
  linarith only [h, q1, q2, s0]

theorem chaTiny (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1 / 2 ^ 26) :
    Fin64 (ExecFloat.Binary.fma x x (d64 wOneC) m) ∧
      |val (ExecFloat.Binary.fma x x (d64 wOneC) m) - Real.cosh (val x)| ≤
        ulp (Real.cosh (val x)) := by
  obtain ⟨f1, v1⟩ := one_spec
  have hsq : val x * val x ≤ 1 / 2 ^ 52 := by
    have h0 := abs_nonneg (val x)
    have : |val x| * |val x| ≤ 1 / 2 ^ 26 * (1 / 2 ^ 26) :=
      mul_le_mul hxa.le hxa.le h0 (by norm_num)
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg _)] at this; linarith only [this]
  have hsq0 := mul_self_nonneg (val x)
  obtain ⟨f, v⟩ := fmaM_val m hx hx f1 (by
    rw [v1, abs_of_nonneg (by linarith only [hsq0])]
    exact le_trans (by linarith only [hsq]) (by norm_num : (2 : ℝ) ≤ 2 ^ (1023 : ℤ)))
  refine ⟨f, ?_⟩
  rw [v, v1]
  have g0 : OnGrid 1 := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
  have g1 : OnGrid (1 + 1 / 2 ^ 52) := ⟨2 ^ 52 + 1, -52, by norm_num, by norm_num, by norm_num⟩
  obtain ⟨r1, r2⟩ := roundAtM_between m (z := val x * val x + 1) g0 g1 (by linarith only [hsq0])
    (by linarith only [hsq])
  have c1 := Real.one_le_cosh (val x)
  have c2 := cosh_le_sq (show |val x| ≤ 1 by linarith only [hxa])
  have hsq' : val x ^ 2 ≤ 1 / 2 ^ 52 := by rw [sq]; exact hsq
  have hu : (2 : ℝ) ^ ((0 : ℤ) - 52) ≤ ulp (Real.cosh (val x)) :=
    ulp_ge_pow (by rw [abs_of_pos (by linarith only [c1])]; norm_num)
  norm_num at hu
  rw [abs_le]; constructor <;> linarith only [r1, r2, c1, c2, hsq', hu]

/-! ## The small path -/

theorem chaSmall_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {a : Binary64}
    (ha : Fin64 a) (h1 : 1 / 2 ^ 26 ≤ val a) (h2 : val a ≤ 1 / 2 ^ 11) :
    Fin64 (chaSmall m a) ∧ |val (chaSmall m a) - Real.cosh (val a)| ≤ ulp (Real.cosh (val a)) := by
  obtain ⟨f1, v1⟩ := one_spec
  obtain ⟨fh, vh⟩ := half_spec
  obtain ⟨fc, vc⟩ := c24_spec
  have ha1 : |val a| ≤ 1 := by rw [abs_of_pos (by linarith only [h1])]; linarith only [h2]
  obtain ⟨g2, e2, b2⟩ := rm_mul m ha ha ha1 ha1 (by norm_num)
  have bc : |val (d64 wC24)| ≤ 1 := by rw [vc]; norm_num
  have bh : |val (d64 wHalfC)| ≤ 1 := by rw [vh]; norm_num
  obtain ⟨gq, eq, bq⟩ := rm_fma m g2 fc fh (b2.trans (by norm_num : 2 * (1 * 1) + 1 ≤ (3 : ℝ)))
    bc bh (by norm_num)
  obtain ⟨gl, el, -⟩ := rm_mul m g2 gq (b2.trans (by norm_num : 2 * (1 * 1) + 1 ≤ (3 : ℝ)))
    (bq.trans (by norm_num : 2 * (3 * 1 + 1) + 1 ≤ (9 : ℝ))) (by norm_num)
  have hC : |val (d64 wC24) - 1 / 24| ≤ 1 / 2 ^ 56 := by rw [vc]; norm_num
  have e2' := weakM e2
  have eq' := weakM eq
  have el' := weakM el
  rw [vh] at eq'
  obtain ⟨hV, hl⟩ := chaSmall_real h1 h2 hC e2' eq' el'
  have c1 := Real.one_le_cosh (val a)
  unfold chaSmall
  dsimp only
  have hV' : |val (d64 wOneC) + val (ExecFloat.Binary.mul (ExecFloat.Binary.mul a a m)
      (ExecFloat.Binary.fma (ExecFloat.Binary.mul a a m) (d64 wC24) (d64 wHalfC) m) m) -
      Real.cosh (val a)| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Real.cosh (val a)| := by rw [v1]; exact hV
  have hl' : |val (ExecFloat.Binary.mul (ExecFloat.Binary.mul a a m)
      (ExecFloat.Binary.fma (ExecFloat.Binary.mul a a m) (d64 wC24) (d64 wHalfC) m) m)| ≤
      |val (d64 wOneC)| / 4 := by rw [v1]; exact hl
  exact fixDD_faithful hm f1 gl (by rw [v1]; norm_num) (by rw [v1]; norm_num) hl'
    (by rw [abs_of_pos (by linarith only [c1])]; exact le_trans (by norm_num) c1) hV'

/-! ## The scalings -/

theorem chaOut (m : Mode) {y : Binary64} (hy : Fin64 y) {sb : BitVec 64} {ie : ℤ}
    (hsc : (sb >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52)) {v : ℝ} (hv1 : 1 / 16 ≤ v)
    (hv2 : v ≤ 8) (hie1 : -2 ≤ ie) (hie2 : ie ≤ 1012) (hyv : |val y - v| ≤ ulp v) :
    Fin64 (ExecFloat.Binary.mul (scaleF y sb) (d64 wHalfC) m) ∧
      |val (ExecFloat.Binary.mul (scaleF y sb) (d64 wHalfC) m) - v * 2 ^ (ie - 1)| ≤
        ulp (v * 2 ^ (ie - 1)) := by
  obtain ⟨fh, vh⟩ := half_spec
  have hu : ulp v ≤ 2 ^ ((4 : ℤ) - 53) :=
    ulp_le_of_lt (by linarith only [hv1]) (by norm_num)
      (by rw [abs_of_pos (by linarith only [hv1])]; norm_num; linarith only [hv2])
  norm_num at hu
  have hy1 := abs_le.1 hyv
  have y1 : 1 / 32 ≤ val y := by linarith only [hy1.1, hu, hv1]
  have y2 : val y ≤ 9 := by linarith only [hy1.2, hu, hv2]
  have p1 : (2 : ℝ) ^ (-2 : ℤ) ≤ 2 ^ ie := zpow_le_zpow_right₀ (by norm_num) hie1
  have p2 : (2 : ℝ) ^ ie ≤ 2 ^ (1012 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hie2
  have hp : (0 : ℝ) < 2 ^ ie := by positivity
  have s0 : (1 : ℝ) / 128 ≤ val y * 2 ^ ie := by
    have := mul_le_mul y1 p1 (by norm_num) (by linarith only [y1])
    norm_num at this ⊢; linarith only [this]
  have s1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ val y * 2 ^ ie := le_trans (by norm_num) s0
  have s2 : val y * 2 ^ ie ≤ 9 * 2 ^ (1012 : ℤ) := mul_le_mul y2 p2 hp.le (by norm_num)
  have hsF : scaleF y sb = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits y) + BitVec.ofInt 64 (ie * 2 ^ 52)).toNat := by
    unfold scaleF; rw [hsc]
  obtain ⟨fs, vs⟩ := scale_word hy ie (le_trans (by norm_num) y1) s1
    (s2.trans_lt (by norm_num))
  rw [hsF]
  set s := (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) +
      BitVec.ofInt 64 (ie * 2 ^ 52)).toNat : Binary64)
  have hs0 : 0 < val s := by rw [vs]; positivity
  obtain ⟨fr, vr⟩ := mulM_spec m fs fh (by
    rw [vh, abs_of_pos (mul_pos hs0 (by norm_num)), vs]
    have : val y * 2 ^ ie * (1 / 2) ≤ 9 * 2 ^ (1012 : ℤ) * (1 / 2) := by linarith only [s2]
    exact this.trans (by norm_num))
  have hS1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val s| := by rw [abs_of_pos hs0, vs]; exact s1
  have hS2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val s * 2 ^ (-1 : ℤ)| := by
    rw [abs_of_pos (mul_pos hs0 (by positivity)), vs]
    have := mul_le_mul_of_nonneg_right s0 (by positivity : (0 : ℝ) ≤ 2 ^ (-1 : ℤ))
    exact le_trans (by norm_num) this
  have hr : val (ExecFloat.Binary.mul s (d64 wHalfC) m) = val y * 2 ^ (ie - 1) := by
    rw [vr, vh, show (1 : ℝ) / 2 = 2 ^ (-1 : ℤ) by norm_num, roundAtM_mul_two_zpow m (-1) hS1 hS2,
      roundAtM_of_onGrid m (onGrid_val fs), vs, mul_assoc, ← zpow_add₀ (by norm_num)]
    ring_nf
  refine ⟨fr, ?_⟩
  rw [hr, ← sub_mul, abs_mul, abs_of_pos (a := (2 : ℝ) ^ (ie - 1)) (by positivity)]
  have hv0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v| :=
    by rw [abs_of_pos (by linarith only [hv1])]; exact le_trans (by norm_num) hv1
  have hv' : (2 : ℝ) ^ (-1022 : ℤ) ≤ |v * 2 ^ (ie - 1)| := by
    rw [abs_of_pos (mul_pos (by linarith only [hv1]) (by positivity))]
    have : (2 : ℝ) ^ (-3 : ℤ) ≤ 2 ^ (ie - 1) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul hv1 this (by norm_num) (by linarith only [hv1])
    exact le_trans (by norm_num) this
  rw [ulp_mul_two_zpow (ie - 1) hv0 hv']
  exact mul_le_mul_of_nonneg_right hyv (by positivity)

end Mathri.Sinh
