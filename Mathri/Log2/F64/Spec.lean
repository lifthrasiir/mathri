/-
The binary64 `log2` against `log2 x`.

* `l64KerB_spec`: on a normal `x' = 2^k·z` and `a` (`1024`, or `1076` after scaling), the kernel
  around a body that keeps `L64BodyOK body c L` gives `h + l` within `1.1·c + 2^-80` of
  `y = log2 x' + 1024 - a`, relatively, and `|l| ≤ (1.5·L + 2^-30)·|y|`. Three cases
  (`l64_rel_far`, `l64_rel_mid`, `l64_rel_one`): `k ≠ 0` (`|y| ≥ 0.46`); `k = 0` away from the
  interval of `1` (`|y| ≥ 2^-9` and `|w| ≤ 1.08·|y|`); the interval of `1` (`R = 1`, no table
  error, `|y| ≥ 1.39·|w|`, and `h = l = 0` at `x' = 1`).
* `l64MainB_spec`: the same for `log2 x` on every finite `x > 0`, through the scaling;
  `l64Main_spec`: for `p0`'s and `cr`'s body (`c = 25·2^-69`, `L = 2^-14`), within `37·2^-69` and
  `|l| ≤ 2^-12·|y|`.
-/
module

public import Mathri.Log2.F64.Kernel
public import Mathri.F64.Sign
import Mathri.Exp2.F64.Spec
import Mathri.F64.Word
public import Mathri.Log2.F64.Red
public import Mathri.Log2.Spec
import Mathri.Log2.F64.Core

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Relative errors -/

/-- `k ≠ 0`. -/
private theorem l64_rel_far {y K lam ell lh ll hl lv zl th W c L a b m : ℝ} (hc : 0 ≤ c)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hy : y = K + lam + ell)
    (hK1 : 1 ≤ |K|) (hK : |K| ≤ 1074) (hlh : |lh| ≤ 52 / 100) (hll : |ll| ≤ 1 / 2 ^ 43)
    (hlam : |lh + ll - lam| ≤ 1 / 2 ^ 94) (hW : W ≤ 1 / 256)
    (hell : |ell| ≤ 1449 / 1000 * W) (hzl : |zl| ≤ 1 / 2 ^ 52)
    (hth : |th| ≤ 29 / 20 * (W + |zl|) + 1 / 2 ^ 200)
    (E1 : |hl - (K + lh + ll + ell)| ≤ c * W + |zl| / 2 ^ 48 + |K + lh + th| / 2 ^ 96 +
      |ll| / 2 ^ 48 + 1 / 2 ^ 188)
    (E2 : |lv| ≤ a * |K + lh + th| / 2 ^ 50 + L * W + b * |zl| + m * |ll| + 1 / 2 ^ 180) :
    |hl - y| ≤ (11 / 10 * c + 1 / 2 ^ 80) * |y| ∧
      |lv| ≤ (3 / 2 * L + a / 2 ^ 47 + b / 2 ^ 43 + m / 2 ^ 33 + 1 / 2 ^ 100) * |y| ∧ 46 / 100 ≤ |y| := by
  have hS : |K + lh + th| ≤ 1075 := by
    have := abs_add_le (K + lh) th; have := abs_add_le K lh
    linarith only [this, ‹|K + lh + th| ≤ |K + lh| + |th|›, hK, hlh, hth, hW, hzl]
  have hlam' : |lam| ≤ 53 / 100 := by
    have e : lam = (lh + ll) - (lh + ll - lam) := by ring
    rw [e]; have := abs_sub (lh + ll) (lh + ll - lam); have := abs_add_le lh ll
    linarith only [this, ‹|lh + ll - (lh + ll - lam)| ≤ |lh + ll| + |lh + ll - lam|›, hlh, hll,
      hlam]
  have hy1 : 46 / 100 ≤ |y| := by
    have := abs_sub_abs_le_abs_sub K y
    rw [show K - y = -(lam + ell) by rw [hy]; ring, abs_neg] at this
    have := abs_add_le lam ell
    linarith only [this, ‹|K| - |y| ≤ |lam + ell|›, hK1, hlam', hell, hW]
  have hd : |hl - y| ≤ |hl - (K + lh + ll + ell)| + |lh + ll - lam| := by
    rw [show hl - y = (hl - (K + lh + ll + ell)) + (lh + ll - lam) by rw [hy]; ring]
    exact abs_add_le _ _
  have h1 : c * W ≤ c * (1 / 256) := mul_le_mul_of_nonneg_left hW hc
  have h2 : c * (46 / 100) ≤ c * |y| := mul_le_mul_of_nonneg_left hy1 hc
  have h3 : L * W ≤ L * (1 / 256) := mul_le_mul_of_nonneg_left hW hL
  have h4 : L * (46 / 100) ≤ L * |y| := mul_le_mul_of_nonneg_left hy1 hL
  have h5 : m * |ll| ≤ m * (1 / 2 ^ 43) := mul_le_mul_of_nonneg_left hll hm
  have h6 : m * (46 / 100) ≤ m * |y| := mul_le_mul_of_nonneg_left hy1 hm
  have hSy : |K + lh + th| ≤ 103 / 100 * |y| := by
    have e : K + lh + th = y + ((lh + ll - lam) - ll - ell + th) := by rw [hy]; ring
    rw [e]
    have a1 := abs_add_le y ((lh + ll - lam) - ll - ell + th)
    have a2 := abs_add_le ((lh + ll - lam) - ll - ell) th
    have a3 := abs_sub ((lh + ll - lam) - ll) ell
    have a4 := abs_sub (lh + ll - lam) ll
    linarith only [a1, a2, a3, a4, hlam, hll, hell, hth, hW, hzl, hy1]
  have h7 : a * |K + lh + th| ≤ a * (103 / 100 * |y|) := mul_le_mul_of_nonneg_left hSy ha
  have h8 : b * |zl| ≤ b * (1 / 2 ^ 52) := mul_le_mul_of_nonneg_left hzl hb
  have h9 : b * (46 / 100) ≤ b * |y| := mul_le_mul_of_nonneg_left hy1 hb
  have hay : 0 ≤ a * |y| := mul_nonneg ha (abs_nonneg y)
  refine ⟨by linarith only [hd, E1, hlam, hzl, hS, hll, h1, h2, hy1, hc],
    by linarith only [E2, h3, h4, h5, h6, h7, h8, h9, hay, hy1, hL, hm, hb], hy1⟩

/-- `k = 0`, away from the interval of `1`. -/
private theorem l64_rel_mid {y lam ell lh ll hl lv zl th W c L a b m : ℝ} (hc : 0 ≤ c)
    (hL : 0 ≤ L) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hy : y = lam + ell)
    (hll : |ll| ≤ 1 / 2 ^ 43) (hlam : |lh + ll - lam| ≤ 1 / 2 ^ 94)
    (hWy : W ≤ 108 / 100 * |y|) (hy9 : 1 / 512 ≤ |y|) (hzl : |zl| ≤ 1 / 2 ^ 52)
    (hS : |lh + th| ≤ 54 / 100) (hell : |ell| ≤ 1449 / 1000 * W)
    (hth : |th| ≤ 29 / 20 * (W + |zl|) + 1 / 2 ^ 200)
    (E1 : |hl - (lh + ll + ell)| ≤ c * W + |zl| / 2 ^ 48 + |lh + th| / 2 ^ 96 +
      |ll| / 2 ^ 48 + 1 / 2 ^ 188)
    (E2 : |lv| ≤ a * |lh + th| / 2 ^ 50 + L * W + b * |zl| + m * |ll| + 1 / 2 ^ 180) :
    |hl - y| ≤ (11 / 10 * c + 1 / 2 ^ 80) * |y| ∧
      |lv| ≤ (3 / 2 * L + a / 2 ^ 47 + b / 2 ^ 43 + m / 2 ^ 33 + 1 / 2 ^ 100) * |y| := by
  have hd : |hl - y| ≤ |hl - (lh + ll + ell)| + |lh + ll - lam| := by
    rw [show hl - y = (hl - (lh + ll + ell)) + (lh + ll - lam) by rw [hy]; ring]
    exact abs_add_le _ _
  have h1 : c * W ≤ c * (108 / 100 * |y|) := mul_le_mul_of_nonneg_left hWy hc
  have h3 : L * W ≤ L * (108 / 100 * |y|) := mul_le_mul_of_nonneg_left hWy hL
  have hy0 := abs_nonneg y
  have hc0 : 0 ≤ c * |y| := mul_nonneg hc hy0
  have hL0 : 0 ≤ L * |y| := mul_nonneg hL hy0
  have h5 : m * |ll| ≤ m * (1 / 2 ^ 43) := mul_le_mul_of_nonneg_left hll hm
  have h6 : m * (1 / 512) ≤ m * |y| := mul_le_mul_of_nonneg_left hy9 hm
  have hSy : |lh + th| ≤ 43 / 10 * |y| := by
    have e : lh + th = y + ((lh + ll - lam) - ll - ell + th) := by rw [hy]; ring
    rw [e]
    have a1 := abs_add_le y ((lh + ll - lam) - ll - ell + th)
    have a2 := abs_add_le ((lh + ll - lam) - ll - ell) th
    have a3 := abs_sub ((lh + ll - lam) - ll) ell
    have a4 := abs_sub (lh + ll - lam) ll
    linarith only [a1, a2, a3, a4, hlam, hll, hell, hth, hWy, hzl, hy9]
  have h7 : a * |lh + th| ≤ a * (43 / 10 * |y|) := mul_le_mul_of_nonneg_left hSy ha
  have h8 : b * |zl| ≤ b * (1 / 2 ^ 52) := mul_le_mul_of_nonneg_left hzl hb
  have h9 : b * (1 / 512) ≤ b * |y| := mul_le_mul_of_nonneg_left hy9 hb
  have hay : 0 ≤ a * |y| := mul_nonneg ha hy0
  refine ⟨by linarith only [hd, E1, hlam, hzl, hS, hll, h1, hy9, hc0],
    by linarith only [E2, h3, h5, h6, h7, h8, h9, hay, hy9, hL0, hm, hb]⟩

/-- The interval of `1`, `x' ≠ 1`. -/
private theorem l64_rel_one {y hl lv th W c L a b m : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hm : 0 ≤ m)
    (hWy : 139 / 100 * W ≤ |y|) (hW53 : 1 / 2 ^ 53 ≤ W)
    (hth : |th| ≤ 29 / 20 * W + 1 / 2 ^ 200)
    (E1 : |hl - y| ≤ c * W + |th| / 2 ^ 96 + 1 / 2 ^ 188)
    (E2 : |lv| ≤ a * |th| / 2 ^ 50 + L * W + 1 / 2 ^ 180) :
    |hl - y| ≤ (11 / 10 * c + 1 / 2 ^ 80) * |y| ∧
      |lv| ≤ (3 / 2 * L + a / 2 ^ 47 + b / 2 ^ 43 + m / 2 ^ 33 + 1 / 2 ^ 100) * |y| ∧ 1 / 2 ^ 54 ≤ |y| := by
  have h1 : c * (139 / 100 * W) ≤ c * |y| := mul_le_mul_of_nonneg_left hWy hc
  have h3 : L * (139 / 100 * W) ≤ L * |y| := mul_le_mul_of_nonneg_left hWy hL
  have hcW : 0 ≤ c * W := mul_nonneg hc (le_trans (by norm_num) hW53)
  have hLW : 0 ≤ L * W := mul_nonneg hL (le_trans (by norm_num) hW53)
  have hmy : 0 ≤ m * |y| := mul_nonneg hm (abs_nonneg y)
  have hby : 0 ≤ b * |y| := mul_nonneg hb (abs_nonneg y)
  have hty : |th| ≤ 106 / 100 * |y| := by linarith only [hth, hWy, hW53]
  have h7 : a * |th| ≤ a * (106 / 100 * |y|) := mul_le_mul_of_nonneg_left hty ha
  refine ⟨by linarith only [E1, hth, hWy, hW53, h1, hcW],
    by linarith only [E2, h7, hWy, hW53, h3, hLW, hmy, hby, mul_nonneg ha (abs_nonneg y)],
    by linarith only [hWy, hW53]⟩

/-- A grid point from `1/2` up is `1` or at least `2^-53` away from it. -/
theorem near1_grid {v : ℝ} (hv : OnGrid v) (h : 1 / 2 ≤ v) (hne : v ≠ 1) : 1 / 2 ^ 53 ≤ |v - 1| := by
  obtain ⟨n, hn⟩ := exists_int_of_le hv (-1) (by
    rw [abs_of_pos (by linarith)]; norm_num; exact h)
  rw [show (-1 : ℤ) - 52 = -53 by norm_num] at hn
  have hd : v - 1 = ((n - 2 ^ 53 : ℤ) : ℝ) * (1 / 2 ^ 53) := by
    rw [hn]; push_cast; ring_nf
  have h0 : n - 2 ^ 53 ≠ 0 := by
    intro h0; apply hne; rw [sub_eq_zero.1 (show v - 1 = 0 by rw [hd, h0]; simp)]
  rw [hd, abs_mul, ← Int.cast_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 53)]
  have : (1 : ℝ) ≤ ((|n - 2 ^ 53| : ℤ) : ℝ) := by
    have := Int.one_le_abs h0; exact_mod_cast this
  calc (1 : ℝ) / 2 ^ 53 = 1 * (1 / 2 ^ 53) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right this (by norm_num)

/-! ## The kernel against `log2` -/

/-- What `l64KerB_specS` needs of a body: `L64BodyOK` for `(h + l)/κ` (a body in another base,
`κ = log 2` for the natural logarithm), with `2^-96` in place of `2^-104` and `2^-48` in place of `2^-52` for `Ll` (and `2^-50` for
`s0 + th` in `|l|`, with factors `a`, `b`, `m` on `s0 + th`, `zl` and `Ll` there), `h = l = 0` only at
`z = R = 1` and `s0 = ll = 0`, and with `o`, only on `s0 = 0` or `2·|z·R - 1| + 2^-40 ≤ |s0|`
(`l64OrdOK`). -/
def L64BodyOKS (o : Bool) (body : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64)
    (κ c L a b m : ℝ) : Prop :=
  ∀ {z r s0 ll : Binary64}, Fin64 z → Fin64 r → Fin64 s0 → Fin64 ll → 7 / 10 ≤ val z →
    val z ≤ 3 / 2 → 0 < val r → (∃ n : ℤ, val r = n / 2 ^ 28) → |val z * val r - 1| ≤ 1 / 256 →
    (∃ n : ℤ, val s0 = n * 2 ^ (-42 : ℤ)) → |val s0| ≤ 1100 → |val ll| ≤ 1 / 2 ^ 43 →
    (o = true → val s0 = 0 ∧ val r = 1 ∧ val ll = 0 ∨
      2 * |val z * val r - 1| + 1 / 2 ^ 40 ≤ |val s0|) →
    Fin64 (body z r s0 ll).1 ∧ Fin64 (body z r s0 ll).2 ∧
      ∃ zl th : ℝ, |zl| ≤ 1 / 2 ^ 52 ∧ (val r = 1 → zl = 0) ∧
        |th| ≤ 29 / 20 * (|val z * val r - 1| + |zl|) + 1 / 2 ^ 200 ∧
        |(val (body z r s0 ll).1 + val (body z r s0 ll).2) / κ -
            (val s0 + val ll + Real.logb 2 (val z * val r))| ≤
          c * |val z * val r - 1| + |zl| / 2 ^ 48 + |val s0 + th| / 2 ^ 96 +
            |val ll| / 2 ^ 48 + 1 / 2 ^ 188 ∧
        |val (body z r s0 ll).2 / κ| ≤ a * |val s0 + th| / 2 ^ 50 + L * |val z * val r - 1| +
          b * |zl| + m * |val ll| + 1 / 2 ^ 180 ∧
        (val z = 1 → val r = 1 → val s0 = 0 → val ll = 0 →
          val (body z r s0 ll).1 = 0 ∧ val (body z r s0 ll).2 = 0)

theorem L64BodyOK.toS {body : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64}
    {c L : ℝ} (hB : L64BodyOK body c L) : L64BodyOKS false body 1 c L 1 7 2 := by
  intro z r s0 ll fz fr fs fl h1 h2 h3 h4 h5 h6 h7 h8 _
  obtain ⟨g1, g2, zl, th, a1, a2, a3, E1, E2, Ez⟩ := hB fz fr fs fl h1 h2 h3 h4 h5 h6 h7 h8
  refine ⟨g1, g2, zl, th, a1, a2, a3, ?_, ?_, fun e1 e2 e3 e4 => ?_⟩
  · rw [div_one]
    have : |val s0 + th| / 2 ^ 104 ≤ |val s0 + th| / 2 ^ 96 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
    have : |val ll| / 2 ^ 52 ≤ |val ll| / 2 ^ 48 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
    linarith only [E1, this, ‹|val s0 + th| / 2 ^ 104 ≤ |val s0 + th| / 2 ^ 96›]
  · rw [div_one]
    have : |val s0 + th| / 2 ^ 52 ≤ |val s0 + th| / 2 ^ 50 :=
      div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) (by norm_num)
    linarith only [E2, this]
  · obtain ⟨b1, b2⟩ := Ez e1 e2
    exact ⟨b1.trans e3, b2.trans e4⟩

/-- Every entry but `iOne` has `2·|z·R - 1| + 2^-40 ≤ |Lh|` on its interval: a body that adds `wh` to a
multiple of `Lh` may use Fast2Sum. -/
def l64OrdOK (R Lh Ll : List (BitVec 64)) : Bool :=
  l2TabOKP (fun i r lh _ => i == iOne ||
    (decide (2 * |zLo i * r - 1| + 1 / 2 ^ 40 ≤ |lh|) &&
      decide (2 * |zHi i * r - 1| + 1 / 2 ^ 40 ≤ |lh|))) R Lh Ll

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **The kernel around a body** `body` (`L64BodyOKS o body κ c L`) on a normal `x' > 0` and
`a = A ∈ {1024, 1076}`, against `y = log2 x' + 1024 - A`: `(h + l)/κ` within `1.1·c + 2^-80` of `y`,
relatively. -/
theorem l64KerB_specS {o : Bool}
    {body : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64}
    {κ c L aS bZ m : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (ha : 0 ≤ aS) (hb : 0 ≤ bZ) (hm : 0 ≤ m)
    (hB : L64BodyOKS o body κ c L aS bZ m)
    {W : L64Words}
    (htab : l64TabOK W.R W.Lh W.Ll = true) (hord : o = true → l64OrdOK W.R W.Lh W.Ll = true)
    {x a : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-1022 : ℤ) ≤ val x) (fa : Fin64 a) {A : ℤ}
    (hA : val a = A) (hA' : A = 1024 ∨ A = 1076) :
    Fin64 (l64KerB body W x a).1 ∧ Fin64 (l64KerB body W x a).2 ∧
      |(val (l64KerB body W x a).1 + val (l64KerB body W x a).2) / κ -
          (Real.logb 2 (val x) + 1024 - A)| ≤
        (11 / 10 * c + 1 / 2 ^ 80) * |Real.logb 2 (val x) + 1024 - A| ∧
      |val (l64KerB body W x a).2 / κ| ≤
        (3 / 2 * L + aS / 2 ^ 47 + bZ / 2 ^ 43 + m / 2 ^ 33 + 1 / 2 ^ 100) *
          |Real.logb 2 (val x) + 1024 - A| ∧
      (Real.logb 2 (val x) + 1024 - A = 0 ∨ 1 / 2 ^ 54 ≤ |Real.logb 2 (val x) + 1024 - A|) := by
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l64_red hx hlo
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2TabP_spec htab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr1, ⟨nr, hnr⟩, ⟨nl, hnl⟩, hlh, hll, hwb, hlam, hone, hother⟩ :=
    l2EntryG_spec hE
  push_cast at hll hlam
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l64Tab T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab; rw [hTl, hjj]
  unfold l64KerB
  rw [hTab _ hRl, hTab _ hLhl, hTab _ hLll, hzw]
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  set z := wordAbs zw with hzd
  have hzlo : (zLo j : ℝ) ≤ z := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [hzd, show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : z ≤ (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz0 : (0 : ℝ) < z := by linarith
  -- `s0 = k + Lh`
  have hkn : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52).toNat < 2 ^ 53 := by
    omega
  obtain ⟨fkd, vkd⟩ := cvt_small hkn
  rw [hkk] at vkd
  have hkb : |(((q : ℤ) - A : ℤ) : ℝ)| ≤ 1074 := by
    rw [← Int.cast_abs]
    have : |(q : ℤ) - A| ≤ 1074 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have hkf : Fin64 (cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) - a) :=
    sub_fin fkd fa (by
      rw [vkd, hA, show ((q : ℝ) - (A : ℝ)) = (((q : ℤ) - A : ℤ) : ℝ) by push_cast; ring]
      exact hkb.trans (by norm_num))
  have hkv : val (cvt64F ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52) - a) =
      (((q : ℤ) - A : ℤ) : ℝ) := by
    rw [sub_exact hkf ?_, vkd, hA]
    · push_cast; ring
    rw [vkd, hA, show ((q : ℝ) - (A : ℝ)) = (((q : ℤ) - A : ℤ) : ℝ) by push_cast; ring]
    exact onGrid_int _ (by rw [abs_lt]; constructor <;> omega)
  obtain ⟨hs0f, hs0v⟩ := l2_s0 hkf hkv (K := 1074) (G := 42) hkb (by norm_num) fLh vLh hlh hnl
  set Kr : ℝ := (((q : ℤ) - A : ℤ) : ℝ) with hKr
  -- the order of `s0` and `z·R - 1`
  have hOrd : o = true → (Kr + lh = 0 ∧ (r : ℝ) = 1 ∧ (ll : ℝ) = 0) ∨
      2 * |z * r - 1| + 1 / 2 ^ 40 ≤ |Kr + lh| := by
    intro ho
    have hr0' : (0 : ℝ) ≤ r := by exact_mod_cast hr0.le
    have hW := hwb z hzlo hzhi
    by_cases hK : (q : ℤ) - A = 0
    · have hK0 : Kr = 0 := by rw [hKr, hK]; simp
      rw [hK0, zero_add]
      by_cases hjo : j = iOne
      · obtain ⟨hr1', hlh0, hll0⟩ := hone hjo
        left; exact ⟨by rw [hlh0]; norm_num, by rw [hr1']; norm_num, by rw [hll0]; norm_num⟩
      · right
        obtain ⟨-, -, -, hT2⟩ := l2TabP_spec (hord ho)
        obtain ⟨r', lh', ll', -, vR', -, vLh', -, -, hE'⟩ := hT2 j hj
        have er : (r' : ℝ) = r := vR'.symm.trans vR
        have elh : (lh' : ℝ) = lh := vLh'.symm.trans vLh
        simp only [Bool.or_eq_true, beq_iff_eq, hjo, false_or, Bool.and_eq_true,
          decide_eq_true_eq] at hE'
        obtain ⟨e1, e2⟩ := hE'
        have c1 : 2 * |(zLo j : ℝ) * r - 1| + 1 / 2 ^ 40 ≤ |(lh : ℝ)| := by
          rw [← er, ← elh]; have := (Rat.cast_le (K := ℝ)).2 e1; push_cast at this; exact this
        have c2 : 2 * |(zHi j : ℝ) * r - 1| + 1 / 2 ^ 40 ≤ |(lh : ℝ)| := by
          rw [← er, ← elh]; have := (Rat.cast_le (K := ℝ)).2 e2; push_cast at this; exact this
        have := abs_mul_sub_one_le_ends hr0' hzlo hzhi
        rcases le_total |(zLo j : ℝ) * r - 1| |(zHi j : ℝ) * r - 1| with h | h
        · rw [max_eq_right h] at this; linarith only [this, c2]
        · rw [max_eq_left h] at this; linarith only [this, c1]
    · right
      have hK1 : 1 ≤ |Kr| := by
        rw [hKr, ← Int.cast_abs]
        have := Int.one_le_abs hK; exact_mod_cast this
      have := abs_sub_abs_le_abs_sub Kr (-(lh : ℝ))
      rw [sub_neg_eq_add, abs_neg] at this
      linarith only [this, hK1, hlh, hW]
  -- the body
  have hwb' := hwb z hzlo hzhi
  obtain ⟨fh, fl, zl, th, hzl, hzl1, hth, E1, E2, Ez⟩ := hB fZ fR hs0f fLl
    (by rw [vZ]; exact hz7) (by rw [vZ]; linarith only [hzhi.trans zh141]) (by rw [vR]; exact_mod_cast hr0) ⟨nr, by rw [vR]; exact hnr⟩
    (by rw [vZ, vR]; exact hwb')
    ⟨((q : ℤ) - A) * 2 ^ 42 + nl, by
      rw [hs0v, hnl, hKr]; push_cast
      rw [show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]; ring⟩
    (by rw [hs0v]; exact (abs_add_le _ _).trans (by linarith)) (by rw [vLl]; exact hll)
    (fun ho => by rw [hs0v, vZ, vR, vLl]; exact hOrd ho)
  rw [vZ, vR, vLl, hs0v] at E1 E2 Ez
  rw [vZ, vR] at hth
  rw [vR] at hzl1
  refine ⟨fh, fl, ?_⟩
  -- `y = k + λ + log2 (z·R)`
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hdec := l2_decomp hz0 hr0' hzx (w := z * r - 1) rfl
  rw [show 1 + (z * r - 1) = z * r by ring] at hdec
  set lam := -Real.log r / Real.log 2 with hlamd
  set ell := Real.logb 2 (z * r) with hell
  have hy : Real.logb 2 (val x) + 1024 - A = Kr + lam + ell := by
    rw [hdec, hKr]; push_cast; ring
  rw [hy]
  have hell' : |ell| ≤ 1449 / 1000 * |z * r - 1| := by
    have := Mathri.Real.abs_logb2_one_add_le hwb'
    rwa [show 1 + (z * r - 1) = z * r by ring] at this
  have hW0 := abs_nonneg (z * r - 1)
  have hzl0 := abs_nonneg zl
  by_cases hK : (q : ℤ) - A = 0
  · have hK0 : Kr = 0 := by rw [hKr, hK]; simp
    rw [hK0, zero_add] at E1 E2 Ez ⊢
    -- `y = log2 z`
    have hyz : lam + ell = Real.logb 2 z := by
      rw [hlamd, hell, Real.logb_mul hz0.ne' hr0'.ne', Mathri.Real.logb2_eq r]; ring
    by_cases hjo : j = iOne
    · obtain ⟨hr1', hlh0, hll0⟩ := hone hjo
      have hR1 : (r : ℝ) = 1 := by rw [hr1']; norm_num
      have hLh0 : (lh : ℝ) = 0 := by rw [hlh0]; norm_num
      have hLl0 : (ll : ℝ) = 0 := by rw [hll0]; norm_num
      have hzl00 : zl = 0 := hzl1 hR1
      have hlam0 : lam = 0 := by rw [hlamd, hR1, Real.log_one]; simp
      have hell1 : ell = Real.logb 2 z := by rw [hell, hR1, mul_one]
      rw [hR1, mul_one] at E1 E2 hth hwb'
      rw [hLh0, hLl0, hzl00] at E1 E2
      rw [hLh0, hLl0] at Ez
      simp only [zero_add, abs_zero, zero_div, add_zero, mul_zero] at E1 E2
      rw [hzl00, abs_zero, add_zero] at hth
      rw [hlam0, zero_add]
      by_cases hz1 : z = 1
      · have := Ez hz1 hR1 rfl rfl
        rw [this.1, this.2, hell1, hz1, Real.logb_one]
        simp
      · have hW53 : 1 / 2 ^ 53 ≤ |z - 1| := by
          have := near1_grid (onGrid_val fZ) (by rw [vZ]; linarith) (by rw [vZ]; exact hz1)
          rwa [vZ] at this
        have hzn := Mathri.Real.logb2_near hz0 (by linarith [(abs_le.1 hwb').2])
        rw [← hell1] at hzn
        obtain ⟨r1, r2, r3⟩ := l64_rel_one hc hL ha hb hm hzn hW53 hth E1 E2
        exact ⟨r1, r2, Or.inr r3⟩
    · obtain ⟨h1, h2⟩ := hother hjo z hzlo hzhi
      have hy9 : 1 / 512 ≤ |lam + ell| ∧ |z * r - 1| ≤ 108 / 100 * |lam + ell| := by
        rw [hyz]
        by_cases hn : |z - 1| ≤ 1 / 32
        · have hzn := Mathri.Real.logb2_near hz0 (by linarith [(abs_le.1 hn).2])
          constructor <;> linarith
        · have hf := Mathri.Real.logb2_far hz0 (le_of_lt (not_le.1 hn))
          constructor <;> linarith
      have hS : |lh + th| ≤ 54 / 100 := by
        have := abs_add_le (lh : ℝ) th; linarith
      obtain ⟨r1, r2⟩ := l64_rel_mid hc hL ha hb hm rfl hll hlam hy9.2 hy9.1 hzl hS hell' hth E1 E2
      exact ⟨r1, r2, Or.inr (by linarith [hy9.1])⟩
  · have hK1 : 1 ≤ |Kr| := by
      rw [hKr, ← Int.cast_abs]
      have := Int.one_le_abs hK; exact_mod_cast this
    obtain ⟨r1, r2, r3⟩ := l64_rel_far hc hL ha hb hm rfl hK1 hkb hlh hll hlam (by linarith [hwb']) hell' hzl
      hth E1 E2
    exact ⟨r1, r2, Or.inr (by linarith)⟩

/-- **The kernel around a body** `body` (`L64BodyOK body c L`) on a normal `x' > 0` and
`a = A ∈ {1024, 1076}`, against `y = log2 x' + 1024 - A`. -/
theorem l64KerB_spec {body : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64}
    {c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (hB : L64BodyOK body c L) {W : L64Words}
    (htab : l64TabOK W.R W.Lh W.Ll = true)
    {x a : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-1022 : ℤ) ≤ val x) (fa : Fin64 a) {A : ℤ}
    (hA : val a = A) (hA' : A = 1024 ∨ A = 1076) :
    Fin64 (l64KerB body W x a).1 ∧ Fin64 (l64KerB body W x a).2 ∧
      |val (l64KerB body W x a).1 + val (l64KerB body W x a).2 - (Real.logb 2 (val x) + 1024 - A)| ≤
        (11 / 10 * c + 1 / 2 ^ 80) * |Real.logb 2 (val x) + 1024 - A| ∧
      |val (l64KerB body W x a).2| ≤ (3 / 2 * L + 1 / 2 ^ 30) * |Real.logb 2 (val x) + 1024 - A| ∧
      (Real.logb 2 (val x) + 1024 - A = 0 ∨ 1 / 2 ^ 54 ≤ |Real.logb 2 (val x) + 1024 - A|) := by
  obtain ⟨g1, g2, g3, g4, g5⟩ := l64KerB_specS hc hL (by norm_num) (by norm_num) (by norm_num) hB.toS htab (by simp) hx hlo fa hA hA'
  simp only [div_one] at g3 g4
  refine ⟨g1, g2, g3, g4.trans ?_, g5⟩
  have : (1 : ℝ) / 2 ^ 47 + 7 / 2 ^ 43 + 2 / 2 ^ 33 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 30 := by norm_num
  exact mul_le_mul_of_nonneg_right (by linarith only [this]) (abs_nonneg _)

/-! ## The main path -/

set_option maxRecDepth 8000 in
/-- `log2` of a positive finite binary64 is at most `1074` in magnitude. -/
theorem abs_logb2_le64 {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    |Real.logb 2 (val x)| ≤ 1074 := by
  have hlo := f64_pos_ge hx hpos
  have hhi : val x < 2 ^ (1024 : ℤ) := by
    have := (word_cmp hx (c := 2047 * 2 ^ 52) (by norm_num)).1 (sp64_fin_lt hx)
    have e : wordAbs (2047 * 2 ^ 52) = 2 ^ (1024 : ℤ) := by unfold wordAbs; norm_num
    rw [e, abs_of_pos hpos] at this; exact this
  have e : ∀ n : ℤ, Real.logb 2 ((2 : ℝ) ^ n) = n := fun n => by
    have := Mathri.Real.logb2_mul_zpow (z := 1) (by norm_num) n
    rw [mul_one, Real.logb_one, add_zero] at this; exact this
  have h1 := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hlo
  have h2 := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hhi.le
  rw [e] at h1 h2
  rw [abs_le]; constructor <;> push_cast at h1 h2 <;> linarith

/-- **The main path around a body** on a finite `x > 0`, against `log2 x`. -/
theorem l64MainB_spec {body : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64}
    {c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (hB : L64BodyOK body c L) {W : L64Words}
    (htab : l64TabOK W.R W.Lh W.Ll = true) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (l64KerB body W (l64Pre x).1 (l64Pre x).2.1).1 ∧
      Fin64 (l64KerB body W (l64Pre x).1 (l64Pre x).2.1).2 ∧
      |val (l64KerB body W (l64Pre x).1 (l64Pre x).2.1).1 +
          val (l64KerB body W (l64Pre x).1 (l64Pre x).2.1).2 - Real.logb 2 (val x)| ≤
        (11 / 10 * c + 1 / 2 ^ 80) * |Real.logb 2 (val x)| ∧
      |val (l64KerB body W (l64Pre x).1 (l64Pre x).2.1).2| ≤
        (3 / 2 * L + 1 / 2 ^ 30) * |Real.logb 2 (val x)| ∧
      (Real.logb 2 (val x) = 0 ∨ 1 / 2 ^ 54 ≤ |Real.logb 2 (val x)|) := by
  have hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x hx).2.1 (by omega); linarith
  obtain ⟨f1, hlo, fa, hcase⟩ := l64Pre_spec hx hpos hw63
  rcases hcase with ⟨va, vx, -⟩ | ⟨va, vx, -⟩
  · have hy : Real.logb 2 (val (l64Pre x).1) + 1024 - ((1024 : ℤ) : ℝ) = Real.logb 2 (val x) := by
      rw [vx]; push_cast; ring
    have := l64KerB_spec hc hL hB htab f1 hlo fa (A := 1024) (by rw [va]; norm_num) (Or.inl rfl)
    rwa [hy] at this
  · have hy : Real.logb 2 (val (l64Pre x).1) + 1024 - ((1076 : ℤ) : ℝ) = Real.logb 2 (val x) := by
      rw [vx, mul_comm, show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num,
        Mathri.Real.logb2_mul_zpow hpos]
      push_cast; ring
    have := l64KerB_spec hc hL hB htab f1 hlo fa (A := 1076) (by rw [va]; norm_num) (Or.inr rfl)
    rwa [hy] at this

/-- What `cr` and the powers need of a kernel, as `l64Main_spec` gives it: on a finite `x > 0`, `h + l`
within `37·2^-69·|log2 x|` of `log2 x`, with `|l| ≤ 2^-12·|log2 x|`. -/
def L64MainOK (ker : Binary64 → Binary64 → Binary64 × Binary64) : Prop :=
  ∀ {x : Binary64}, Fin64 x → 0 < val x →
    Fin64 (ker (l64Pre x).1 (l64Pre x).2.1).1 ∧ Fin64 (ker (l64Pre x).1 (l64Pre x).2.1).2 ∧
      |val (ker (l64Pre x).1 (l64Pre x).2.1).1 + val (ker (l64Pre x).1 (l64Pre x).2.1).2 -
        Real.logb 2 (val x)| ≤ 37 / 2 ^ 69 * |Real.logb 2 (val x)| ∧
      |val (ker (l64Pre x).1 (l64Pre x).2.1).2| ≤ 1 / 2 ^ 12 * |Real.logb 2 (val x)| ∧
      (Real.logb 2 (val x) = 0 ∨ 1 / 2 ^ 54 ≤ |Real.logb 2 (val x)|)

/-- **The main path** on a finite `x > 0`: `h + l` within `37·2^-69` of `log2 x`, relatively. -/
theorem l64Main_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (hx : Fin64 x)
    (hpos : 0 < val x) :
    Fin64 (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1 ∧ Fin64 (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2 ∧
      |val (l64Ker W (l64Pre x).1 (l64Pre x).2.1).1 + val (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2 -
        Real.logb 2 (val x)| ≤ 37 / 2 ^ 69 * |Real.logb 2 (val x)| ∧
      |val (l64Ker W (l64Pre x).1 (l64Pre x).2.1).2| ≤ 1 / 2 ^ 12 * |Real.logb 2 (val x)| ∧
      (Real.logb 2 (val x) = 0 ∨ 1 / 2 ^ 54 ≤ |Real.logb 2 (val x)|) := by
  rw [l64Ker_eqB]
  obtain ⟨g1, g2, e1, e2, e3⟩ := l64MainB_spec (by norm_num) (by norm_num) (l64Body_ok hI) hI.tab
    hx hpos
  have hy := abs_nonneg (Real.logb 2 (val x))
  exact ⟨g1, g2, e1.trans (mul_le_mul_of_nonneg_right (by norm_num) hy),
    e2.trans (mul_le_mul_of_nonneg_right (by norm_num) hy), e3⟩

/-! ## The shell -/

/-- The words of the positive finite binary64 values. -/
theorem word_pos64 {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000 := by
  obtain ⟨h1, h2, h3, h4⟩ := val_word_sign x hx
  have hf := sp64_fin_lt hx
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h; push Not at h; linarith [h2 h]
  have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := by
    intro h; linarith [h4 h]
  omega

/-- The first test of the program holds exactly on the positive finite words. -/
theorem l64Test (ux : ℕ) (hw : ux < 2 ^ 64) :
    (BitVec.ofNat 64 ux - 1#64).toNat < (0x7fefffffffffffff#64).toNat ↔
      1 ≤ ux ∧ ux < 0x7ff0000000000000 := by
  have c : (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff := rfl
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, c, Nat.mod_eq_of_lt hw]
  constructor
  · intro h
    by_contra h'
    rcases Nat.lt_or_ge ux 1 with h0 | h0
    · have : ux = 0 := by omega
      subst this; norm_num at h
    · have : 0x7ff0000000000000 ≤ ux := by omega
      have e : (2 ^ 64 - 1 % 2 ^ 64 + ux) % 2 ^ 64 = ux - 1 := by omega
      rw [e] at h; omega
  · rintro ⟨h1, h2⟩
    have e : (2 ^ 64 - 1 % 2 ^ 64 + ux) % 2 ^ 64 = ux - 1 := by omega
    rw [e]; omega

/-- The shell on a positive finite input: the main path. -/
theorem l64Shell_pos (main : Binary64 → Binary64) {x : Binary64} (hx : Fin64 x)
    (hpos : 0 < val x) : l64Shell main x = main x := by
  have ht := (l64Test _ (toNatBits_lt64 x)).2 (word_pos64 hx hpos)
  unfold l64Shell; simp only [ht, ite_true]

set_option maxRecDepth 8000 in
/-- **The ends and the non-finite inputs**, for any main path. -/
theorem l64Shell_ends (main : Binary64 → Binary64) : Log2SpecEnds64 (l64Shell main) := by
  have hw : ∀ x : Binary64, ExecFloat.Binary.toNatBits x < 2 ^ 64 := toNatBits_lt64
  have hmain : ∀ x : Binary64,
      ¬ (1 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 0x7ff0000000000000) →
      ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) - 1#64).toNat <
        (0x7fefffffffffffff#64).toNat :=
    fun x h h' => h ((l64Test _ (hw x)).1 h')
  have hne : ∀ x : Binary64, ExecFloat.Binary.isNaN x = true → ∀ c : BitVec 64,
      (ExecFloat.Binary.ofNatBits c.toNat : Binary64).isNaN = false →
      ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = c := by
    intro x hx c hc hxc
    have : x = ExecFloat.Binary.ofNatBits c.toNat := by
      rw [← hxc, Mathri.F64.word64_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
    rw [this, hc] at hx; exact Bool.false_ne_true hx
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx h0
    obtain ⟨-, -, h3, -⟩ := val_word_sign x hx
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 := by
      by_contra h; exact h3 h h0
    have ht := hmain x (by omega)
    have ha : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (1#64).toNat := by
      rw [Mathri.F64.word64_abs_toNat, hz]; decide
    unfold l64Shell; simp only [ht, ha, ite_false, ite_true]; rfl
  · intro x hx hneg
    obtain ⟨h1, -, h3, h4⟩ := val_word_sign x hx
    have hs : 2 ^ 63 ≤ ExecFloat.Binary.toNatBits x := by
      by_contra h; push Not at h; linarith [h1 h]
    have hz : ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 := by
      intro h; linarith [h4 h]
    have ht := hmain x (by omega)
    have ha : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (1#64).toNat := by
      rw [Mathri.F64.word64_abs_toNat]; simp only [BitVec.toNat_ofNat]; omega
    have hi : ¬ BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = 0x7ff0000000000000#64 := by
      intro h
      have := congrArg BitVec.toNat h
      rw [Mathri.F64.word64_toNat] at this
      simp only [BitVec.toNat_ofNat] at this; omega
    unfold l64Shell; simp only [ht, ha, hi, ite_false]; decide
  · intro x hx
    have hnf : ¬ Fin64 x := by
      intro hf
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans hf)
    have hfw : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 2047 := by
      by_contra h; exact hnf ((fin_iff_word64 x).2 h)
    have ht := hmain x (by have := hw x; omega)
    have ha : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat <
        (1#64).toNat := by
      rw [Mathri.F64.word64_abs_toNat]; simp only [BitVec.toNat_ofNat]; omega
    unfold l64Shell
    simp only [ht, ha, hne x hx 0x7ff0000000000000#64 (by decide), ite_false]
    decide
  · unfold l64Shell inf64; simp +decide only [ite_true, ite_false]
  · unfold l64Shell ninf64; simp +decide only [ite_false]

end Mathri.Log2
