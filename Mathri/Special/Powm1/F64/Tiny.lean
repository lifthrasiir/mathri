/-
The binary64 `powm1` where the exponent is tiny (`tiny_spec`): for `|X| ≤ 2^-29.9`, `X = y·log2 a`, `tiny` is
within an ulp of `2^X - 1`, whatever the size of `y` and of the result. With `G = log a`, `2^X - 1 = y·g'` for
`g' = G·(1 + yG/2)` to `2^-62` relatively, which the double-double `g + d` carries into the scaled product
`Mathri.F64.XLog.scaled`.
-/
module

public import Mathri.Special.Powm1.F64.Fn
public import Mathri.Log2.F64.Kernel
import Mathri.Special.Powm1.F64.Arg
import Mathri.Special.Powm1.F64.LogPair
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Err
import Mathri.Log.F64.Spec
import Mathri.Log2.F64.Spec
import Mathri.Special.F64.XLogDdSpec
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Powm1.F64

open Mathri.F64 Mathri.F64.XLog FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow Mathri.Log
open Mathri.Log2 (L64Words L64Inst)

/- The products of the tiny path, which is cold, are Dekker's in both builds. -/
attribute [local instance] FmaChoice.no

set_option exponentiation.threshold 2000

/-- `(e^t - 1)/y` for `t = y·G`. -/
theorem quot_real {y G : ℝ} (hy : y ≠ 0) (ht : |y * G| ≤ 1 / 2 ^ 30) :
    |(Real.exp (y * G) - 1) / y - G * (1 + y * G / 2)| ≤ 23 / 100 / 2 ^ 60 * |G| := by
  have h := Real.exp_bound (x := y * G) (ht.trans (by norm_num)) (n := 3) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.succ_eq_add_one] at h
  have h' : |Real.exp (y * G) - 1 - y * G * (1 + y * G / 2)| ≤ |y * G| ^ 3 * (23 / 100) := by
    refine le_trans (le_of_eq ?_) (h.trans ?_)
    · congr 1; push_cast; ring
    · refine mul_le_mul_of_nonneg_left ?_ (by positivity); push_cast; norm_num
  have e : (Real.exp (y * G) - 1) / y - G * (1 + y * G / 2) = (Real.exp (y * G) - 1 - y * G * (1 + y * G / 2)) / y := by
    field_simp
  rw [e, abs_div, div_le_iff₀ (abs_pos.2 hy)]
  refine h'.trans ?_
  have s : |y * G| ^ 2 ≤ 1 / 2 ^ 60 := (pow_le_pow_left₀ (abs_nonneg _) ht 2).trans (by norm_num)
  have k := mul_le_mul_of_nonneg_right s (abs_nonneg (y * G))
  rw [show 23 / 100 / 2 ^ 60 * |G| * |y| = 23 / 100 * (1 / 2 ^ 60 * |y * G|) by rw [abs_mul]; ring]
  linarith only [k]

/-- The pair that `scaled` takes. -/
private theorem pair_ok {g d y : Binary64} {G : ℝ} (fg : Fin64 g) (fd : Fin64 d) (fy : Fin64 y) (hy0 : val y ≠ 0)
    (e : |val g + val d - G| ≤ 1 / 2 ^ 63 * |G|) (hd : |val d| ≤ 1 / 2 ^ 50 * |G|) (h1 : 1 / 2 ^ 54 ≤ |G|)
    (h2 : |G| ≤ 800) (ht : |val y * G| ≤ 1 / 2 ^ 30) :
    Pair61 g (d + g * (d64 wHalf * (y * g))) ((Real.exp (val y * G) - 1) / val y) := by
  obtain ⟨fH, vH⟩ := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  change Fin64 (d64 wHalf) at fH
  change val (d64 wHalf) = _ at vH
  push_cast at vH
  have t0 := abs_nonneg G
  have big : ∀ {v : ℝ}, |v| ≤ 2000 → |v| ≤ 2 ^ (1023 : ℤ) := fun hv => hv.trans (by norm_num)
  have dg : |val g - G| ≤ 101 / 100 / 2 ^ 50 * |G| := by
    have := abs_add_le (val g + val d - G) (-val d)
    rw [show val g + val d - G + -val d = val g - G by ring, abs_neg] at this
    linarith only [this, e, hd, t0]
  have gu : |val g| ≤ 101 / 100 * |G| := by
    have := abs_sub_abs_le_abs_sub (val g) G; linarith only [this, dg, t0]
  have gl : 99 / 100 * |G| ≤ |val g| := by
    have := abs_sub_abs_le_abs_sub G (val g); rw [abs_sub_comm] at this; linarith only [this, dg, t0]
  -- `y·g`
  have k1 : |val y * val g - val y * G| ≤ 1 / 2 ^ 79 := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left dg (abs_nonneg (val y))
    rw [show |val y| * (101 / 100 / 2 ^ 50 * |G|) = 101 / 100 / 2 ^ 50 * |val y * G| by rw [abs_mul]; ring] at this
    linarith only [this, ht]
  have k1a : |val y * val g| ≤ 101 / 100 / 2 ^ 30 := by
    have := abs_sub_abs_le_abs_sub (val y * val g) (val y * G); linarith only [this, k1, ht]
  have f1 : Fin64 (y * g) := mul_fin fy fg (big (by linarith only [k1a]))
  have r1 := rn_err' (val y * val g); rw [← mul_val f1] at r1
  have b1 : |val (y * g) - val y * G| ≤ 1 / 2 ^ 78 := by
    have := abs_sub_le (val (y * g)) (val y * val g) (val y * G); linarith only [this, r1, k1, k1a]
  have b1a : |val (y * g)| ≤ 102 / 100 / 2 ^ 30 := by
    have := abs_sub_abs_le_abs_sub (val (y * g)) (val y * G); linarith only [this, b1, ht]
  have k2a : |1 / 2 * val (y * g)| ≤ 51 / 100 / 2 ^ 30 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; linarith only [b1a]
  have f2 : Fin64 (d64 wHalf * (y * g)) := mul_fin fH f1 (big (by rw [vH]; linarith only [k2a]))
  have r2 := rn_err' (val (d64 wHalf) * val (y * g)); rw [← mul_val f2, vH] at r2
  have b2 : |val (d64 wHalf * (y * g)) - val y * G / 2| ≤ 1 / 2 ^ 78 := by
    have := abs_sub_le (val (d64 wHalf * (y * g))) (1 / 2 * val (y * g)) (val y * G / 2)
    rw [show 1 / 2 * val (y * g) - val y * G / 2 = (val (y * g) - val y * G) / 2 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
    linarith only [this, r2, k2a, b1]
  have b2a : |val (d64 wHalf * (y * g))| ≤ 52 / 100 / 2 ^ 30 := by
    have := abs_sub_abs_le_abs_sub (val (d64 wHalf * (y * g))) (1 / 2 * val (y * g)); linarith only [this, r2, k2a]
  set w := d64 wHalf * (y * g)
  have k3a : |val g * val w| ≤ 53 / 100 / 2 ^ 30 * |G| := by
    rw [abs_mul]; have := mul_le_mul gu b2a (abs_nonneg _) (by positivity); linarith only [this, t0]
  have f3 : Fin64 (g * w) := mul_fin fg f2 (big (by linarith only [k3a, h2, t0]))
  have r3 := rn_err' (val g * val w); rw [← mul_val f3] at r3
  have b3 : |val g * val w - G * (val y * G / 2)| ≤ 1 / 2 ^ 76 * |G| := by
    have a1 := abs_add_le (val g * (val w - val y * G / 2)) ((val g - G) * (val y * G / 2))
    rw [show val g * (val w - val y * G / 2) + (val g - G) * (val y * G / 2) = val g * val w - G * (val y * G / 2) by
      ring, abs_mul, abs_mul] at a1
    have a2 := mul_le_mul gu b2 (abs_nonneg _) (by positivity)
    have a3 : |val y * G / 2| ≤ 1 / 2 ^ 31 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [ht]
    have a4 := mul_le_mul dg a3 (abs_nonneg _) (by positivity)
    linarith only [a1, a2, a4, t0]
  have b3a : |val (g * w)| ≤ 54 / 100 / 2 ^ 30 * |G| := by
    have := abs_sub_abs_le_abs_sub (val (g * w)) (val g * val w); linarith only [this, r3, k3a, h1]
  have dw := abs_add_le (val d) (val (g * w))
  have f4 : Fin64 (d + g * w) := add_fin fd f3 (big (by linarith only [dw, hd, b3a, h2, t0]))
  have r4 := rn_err' (val d + val (g * w)); rw [← add_val f4] at r4
  have q := quot_real hy0 ht
  set Z := (Real.exp (val y * G) - 1) / val y
  have GZ : |G * (1 + val y * G / 2) - G| ≤ 1 / 2 ^ 31 * |G| := by
    rw [show G * (1 + val y * G / 2) - G = val y * G / 2 * G by ring, abs_mul]
    refine mul_le_mul_of_nonneg_right ?_ t0
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith only [ht]
  have Zl : 99 / 100 * |G| ≤ |Z| := by
    have a1 := abs_sub_le Z (G * (1 + val y * G / 2)) G
    have a2 := abs_sub_abs_le_abs_sub G Z
    rw [abs_sub_comm] at a2; linarith only [a1, a2, q, GZ, t0]
  refine ⟨fg, f4, by linarith only [gl, h1], by linarith only [gu, h2], ?_, ?_⟩
  · have := abs_sub_abs_le_abs_sub (val (d + g * w)) (val d + val (g * w))
    linarith only [this, r4, dw, hd, b3a, gl, h1]
  · have q1 := abs_le.1 e; have q2 := abs_le.1 r3; have q3 := abs_le.1 b3; have q4 := abs_le.1 r4; have q5 := abs_le.1 q
    have e' : G * (1 + val y * G / 2) = G + G * (val y * G / 2) := by ring
    rw [e'] at q5
    generalize G * (val y * G / 2) = V at *
    have tot : |val g + val (d + g * w) - Z| ≤ 9 / 10 / 2 ^ 61 * |G| := by
      rw [abs_le]
      constructor <;> linarith only [q1.1, q1.2, q2.1, q2.2, q3.1, q3.2, q4.1, q4.2, q5.1, q5.2, k3a, dw, hd, b3a, h1]
    linarith only [tot, Zl, t0]

/-- **A tiny exponent.** -/
theorem tiny_spec {nf : Bool} {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hy0 : val y ≠ 0)
    (ht : |val y * Real.logb 2 (val (ofW64 ax))| ≤ 14 / 10 / 2 ^ 30) :
    Close64 (tiny nf L ax y) (val (ofW64 ax) ^ val y - 1) 0 := by
  unfold tiny
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  by_cases ha : ax = 0x3ff0000000000000#64
  · rw [ite_eq_left (decide_eq_true ha)]
    have e : val (ofW64 ax) = 1 := by rw [ha]; exact v1.trans (by norm_num)
    obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
    refine .inl ⟨f0, ?_⟩
    change |val (ExecFloat.Binary.ofNatBits 0) - _| ≤ _
    rw [v0, e, Real.one_rpow, Rat.cast_zero, sub_self, sub_zero, abs_zero]
    exact mul_nonneg (by positivity) (le_trans (two_zpow_pos _).le (ulp64_ge_min _))
  rw [ite_eq_right (fun h => ha (of_decide_eq_true h)), logP_eq]
  dsimp only
  have hne : val (ofW64 ax) ≠ 1 := fun h => ha (word_one hx hpos h)
  obtain ⟨fh, fl, hK, hln, -, -, -⟩ := pd_hn hI hx hpos (nf := nf)
  have lo := logb_far (onGrid_val hx) hpos hne
  have hi := Mathri.Log2.abs_logb2_le64 hx hpos
  have hη := η_le
  set Lg := Real.logb 2 (val (ofW64 ax)) with hLg
  have hl : |val (pdLn nf L ax)| ≤ 1 / 2 ^ 52 * |Lg| := by
    have := abs_sub_abs_le_abs_sub (val (pdHn nf L ax) + val (pdLn nf L ax)) Lg
    linarith only [this, hK, hln, hη, lo]
  obtain ⟨g1, g2, g3, g4⟩ := natPair_spec fh fl hK hl lo hi
  have l0 := Mathri.Real.log2_pos
  have l1 : Real.log 2 ≤ 6932 / 10000 := by have := Real.log_two_lt_d9; linarith only [this]
  have l2 : 6931 / 10000 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  have aG : |Lg * Real.log 2| = |Lg| * Real.log 2 := by rw [abs_mul, abs_of_pos l0]
  have G1 := mul_le_mul_of_nonneg_left l2 (abs_nonneg Lg)
  have G2 := mul_le_mul_of_nonneg_left l1 (abs_nonneg Lg)
  have hp := pair_ok g1 g2 fy hy0 g3 g4 (by rw [aG]; linarith only [G1, lo]) (by rw [aG]; linarith only [G2, hi]) (by
    rw [← mul_assoc, abs_mul, abs_of_pos l0]
    have := mul_le_mul ht l1 l0.le (by norm_num); linarith only [this])
  have k := scaled_spec hp fy hy0
  rw [mul_div_cancel₀ _ hy0, ← mul_assoc, ← Mathri.Real.two_rpow_eq] at k
  rwa [pd_rpow hpos]

end Mathri.Special.Powm1.F64
