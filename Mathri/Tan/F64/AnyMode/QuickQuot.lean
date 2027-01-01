/-
The quotient of the first stage of `tan` (`Mathri.Tan.F64.CR.QuickKernel`) with every operation in the
rounding mode `m`. From double-doubles `h1 + l1 ≈ s = sin X` and `h2 + l2 ≈ c = cos X`, within
`336·2^-69`, and cheap approximations `sA`, `cA`, within `5.3·10^-11`, all relatively (`tqMQ`):

    q0 = sA/cA;  inv = fma(q0, sA, cA)          close to 1/c, as s² + c² = 1
    t  = (fma(-q0, h2, h1) + fma(-q0, l2, l1))·inv

`q0 + t` is within `832·2^-69` of `s/c` in every mode (`tqMQ_spec`): the division starts before the
double-doubles are ready.
-/
module

public import Mathri.F64.Mode
public import Mathri.F64.ModeDiv
public import Mathri.IR.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.Sin.F64.AnyMode.Kernel

@[expose] public section

namespace Mathri.Tan

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- `(q0, rr, inv)`. -/
noncomputable def tqMQ (m : Mode) (sA cA h1 l1 h2 l2 : Binary64) : Binary64 × Binary64 × Binary64 :=
  let q0 := ExecFloat.Binary.div sA cA m
  (q0, ExecFloat.Binary.add (ExecFloat.Binary.fma (-q0) h2 h1 m) (ExecFloat.Binary.fma (-q0) l2 l1 m) m,
    ExecFloat.Binary.fma q0 sA cA m)

/-- `q0` from the approximations. -/
private theorem tqM_q0 {s c sA cA q0 : ℝ} (hs : 0 < |s|) (hc : 0 < |c|)
    (as : |sA - s| ≤ 53 / 10 ^ 12 * |s|) (ac : |cA - c| ≤ 53 / 10 ^ 12 * |c|)
    (hq : |q0 - sA / cA| ≤ 1 / 4503599627370496 * |sA / cA|) :
    |q0 * c - s| ≤ 107 / 10 ^ 12 * |s| := by
  have hcA : (1 - 53 / 10 ^ 12) * |c| ≤ |cA| := by
    have := abs_sub_abs_le_abs_sub c cA; rw [abs_sub_comm] at this; linarith only [this, ac]
  have hcAp : 0 < |cA| := by linarith only [hcA, hc]
  have hcA0 : cA ≠ 0 := abs_pos.1 hcAp
  have hsA : |sA| ≤ (1 + 53 / 10 ^ 12) * |s| := by have := abs_le_of_sub as; linarith only [this]
  have hr : |c / cA| ≤ 1 + 54 / 10 ^ 12 := by
    rw [abs_div, div_le_iff₀ hcAp]; linarith only [hcA, hc]
  -- `sA·c/cA - s = ((sA - s)·c - s·(cA - c))/cA`
  have e1 : sA / cA * c - s = (sA - s) * (c / cA) - s * ((cA - c) / cA) := by field_simp; ring
  have h2 : |(cA - c) / cA| ≤ 531 / 10 ^ 13 := by
    rw [abs_div, div_le_iff₀ hcAp]; linarith only [hcA, hc, ac]
  have h3 : |sA / cA * c - s| ≤ 10615 / 10 ^ 14 * |s| := by
    rw [e1]
    have a := pm as hr
    have b := pm (le_refl |s|) h2
    refine (abs_sub _ _).trans ?_; linarith only [a, b, hs]
  have h4 : |sA / cA| * |c| ≤ 2 * |s| := by
    rw [← abs_mul]; have := abs_le_of_sub h3; linarith only [this, hs]
  have h5 : |(q0 - sA / cA) * c| ≤ 1 / 4503599627370496 * (2 * |s|) := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right hq hc.le; linarith only [this, h4]
  rw [show q0 * c - s = (q0 - sA / cA) * c + (sA / cA * c - s) by ring]
  refine (abs_add_le _ _).trans ?_; linarith only [h3, h5, hs]

/-- `inv·c` from `q0`. -/
private theorem tqM_inv {s c sA cA q0 inv : ℝ} (h11 : s * s + c * c = 1)
    (as : |sA - s| ≤ 53 / 10 ^ 12 * |s|) (ac : |cA - c| ≤ 53 / 10 ^ 12 * |c|)
    (hq : |q0 * c - s| ≤ 107 / 10 ^ 12 * |s|) (hc1 : |c| ≤ 1)
    (hi : |inv - (q0 * sA + cA)| ≤ 1 / 4503599627370496 * |q0 * sA + cA| + 1 / 2 ^ 200) :
    |inv * c - 1| ≤ 162 / 10 ^ 12 := by
  have hs2 : |s| * |s| = s * s := abs_mul_abs_self s
  have hc2 : |c| * |c| = c * c := abs_mul_abs_self c
  have hs0 := mul_self_nonneg s
  have hc0 := mul_self_nonneg c
  have bq : |q0 * c| ≤ (1 + 107 / 10 ^ 12) * |s| := by have := abs_le_of_sub hq; linarith only [this]
  have a := pm bq as
  have b := pm hq (le_refl |s|)
  have d := pm ac (le_refl |c|)
  have e1 : (q0 * sA + cA) * c - 1 = q0 * c * (sA - s) + (q0 * c - s) * s + (cA - c) * c := by
    linear_combination h11
  have h1 : |(q0 * sA + cA) * c - 1| ≤ 1601 / 10 ^ 13 := by
    rw [e1]
    refine (abs_add_three _ _ _).trans ?_
    rw [show (1 + 107 / 10 ^ 12) * |s| * (53 / 10 ^ 12 * |s|) =
      (1 + 107 / 10 ^ 12) * (53 / 10 ^ 12) * (|s| * |s|) by ring, hs2] at a
    rw [show 107 / 10 ^ 12 * |s| * |s| = 107 / 10 ^ 12 * (|s| * |s|) by ring, hs2] at b
    rw [show 53 / 10 ^ 12 * |c| * |c| = 53 / 10 ^ 12 * (|c| * |c|) by ring, hc2] at d
    linarith only [a, b, d, h11, hs0, hc0]
  have h2 : |q0 * sA + cA| * |c| ≤ 2 := by
    rw [← abs_mul]; have := abs_le_of_sub h1; rw [abs_one] at this; linarith only [this]
  have h3 : |(inv - (q0 * sA + cA)) * c| ≤ 1 / 4503599627370496 * 2 + 1 / 2 ^ 200 := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right hi (abs_nonneg c)
    linarith only [this, h2, hc1]
  rw [show inv * c - 1 = (inv - (q0 * sA + cA)) * c + ((q0 * sA + cA) * c - 1) by ring]
  refine (abs_add_le _ _).trans ?_; linarith only [h1, h3]

/-- The remainder. -/
private theorem tqM_rem {s c h1 l1 h2 l2 q0 a b rr : ℝ} (hs0 : 1 / 2 ^ 61 ≤ |s|)
    (es : |h1 + l1 - s| ≤ 336 / 2 ^ 69 * |s|) (ls : |l1| ≤ 1 / 4000 * |s|)
    (ec : |h2 + l2 - c| ≤ 336 / 2 ^ 69 * |c|) (lc : |l2| ≤ 1 / 4000 * |c|)
    (hq : |q0 * c - s| ≤ 107 / 10 ^ 12 * |s|)
    (ha : |a - (h1 - q0 * h2)| ≤ 1 / 4503599627370496 * |h1 - q0 * h2| + 1 / 2 ^ 200)
    (hb : |b - (l1 - q0 * l2)| ≤ 1 / 4503599627370496 * |l1 - q0 * l2| + 1 / 2 ^ 200)
    (hr : |rr - (a + b)| ≤ 1 / 4503599627370496 * |a + b| + 1 / 2 ^ 200) :
    |rr - (s - q0 * c)| ≤ 805 / 2 ^ 69 * |s| := by
  have hs : 0 < |s| := lt_of_lt_of_le (by norm_num) hs0
  have bq : |q0| * |c| ≤ (1 + 107 / 10 ^ 12) * |s| := by
    rw [← abs_mul]; have := abs_le_of_sub hq; linarith only [this]
  have t1 : |q0 * (h2 + l2 - c)| ≤ 3361 / 10 / 2 ^ 69 * |s| := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left ec (abs_nonneg q0); linarith only [this, bq, hs]
  have t2 : |q0 * l2| ≤ 2501 / 10 ^ 7 * |s| := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_left lc (abs_nonneg q0); linarith only [this, bq, hs]
  have m2 : |l1 - q0 * l2| ≤ 5002 / 10 ^ 7 * |s| := (abs_sub _ _).trans (by linarith only [ls, t2, hs])
  have t3 : |(h1 + l1 - s) - q0 * (h2 + l2 - c)| ≤ 6721 / 10 / 2 ^ 69 * |s| :=
    (abs_sub _ _).trans (by linarith only [es, t1])
  have hq' : |s - q0 * c| ≤ 107 / 10 ^ 12 * |s| := by rw [abs_sub_comm]; exact hq
  have m1 : |h1 - q0 * h2| ≤ 5011 / 10 ^ 7 * |s| := by
    rw [show h1 - q0 * h2 = (s - q0 * c) + ((h1 + l1 - s) - q0 * (h2 + l2 - c)) - (l1 - q0 * l2) by ring]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [hq', t3, m2, hs]
  have k1 : |a + b - (s - q0 * c)| ≤ 804 / 2 ^ 69 * |s| := by
    rw [show a + b - (s - q0 * c) = (a - (h1 - q0 * h2)) + (b - (l1 - q0 * l2)) +
      ((h1 + l1 - s) - q0 * (h2 + l2 - c)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [ha, hb, t3, m1, m2, hs0]
  have k2 : |a + b| ≤ 2 / 10 ^ 10 * |s| := by
    have := abs_le_of_sub k1; linarith only [this, hq', hs]
  rw [show rr - (s - q0 * c) = (rr - (a + b)) + (a + b - (s - q0 * c)) by ring]
  refine (abs_add_le _ _).trans ?_; linarith only [hr, k1, k2, hs0]

/-- The sum, against `s/c`. -/
private theorem tqM_sum {s c q0 rr inv t : ℝ} (hs0 : 1 / 2 ^ 61 ≤ |s|) (hc : 0 < |c|) (hc1 : |c| ≤ 1)
    (hq : |q0 * c - s| ≤ 107 / 10 ^ 12 * |s|) (hi : |inv * c - 1| ≤ 162 / 10 ^ 12)
    (hr : |rr - (s - q0 * c)| ≤ 805 / 2 ^ 69 * |s|)
    (ht : |t - rr * inv| ≤ 1 / 4503599627370496 * |rr * inv| + 1 / 2 ^ 200) :
    (|q0 + t - s / c| ≤ 832 / 2 ^ 69 * |s / c| ∧ |t| ≤ 1 / 2 ^ 32 * |s / c|) ∧
      |q0 + rr * inv - s / c| ≤ 832 / 2 ^ 69 * |s / c| ∧ |rr * inv| ≤ 1 / 2 ^ 32 * |s / c| := by
  have hs : 0 < |s| := lt_of_lt_of_le (by norm_num) hs0
  have hc0 : c ≠ 0 := abs_pos.1 hc
  have hq' : |s - q0 * c| ≤ 107 / 10 ^ 12 * |s| := by rw [abs_sub_comm]; exact hq
  have br : |rr| ≤ 108 / 10 ^ 12 * |s| := by have := abs_le_of_sub hr; linarith only [this, hq', hs]
  have bi : |inv * c| ≤ 2 := by
    have := abs_le_of_sub hi; rw [abs_one] at this; linarith only [this]
  have p1 : |rr * inv| * |c| ≤ 109 / 10 ^ 12 * |s| := by
    have bi' : |inv * c| ≤ 1 + 162 / 10 ^ 12 := by
      have := abs_le_of_sub hi; rwa [abs_one] at this
    rw [← abs_mul, mul_assoc]
    have := pm br bi'; linarith only [this, hs]
  have p2 : |(t - rr * inv) * c| ≤ 1 / 2 ^ 80 * |s| := by
    rw [abs_mul]
    have := mul_le_mul_of_nonneg_right ht hc.le
    linarith only [this, p1, hc1, hs0]
  have p3 := pm hq' hi
  have p4 := pm hr bi
  have p5 : |(rr - (s - q0 * c)) * (inv * c)| ≤ 8051 / 10 / 2 ^ 69 * |s| := by
    have bi' : |inv * c| ≤ 1 + 162 / 10 ^ 12 := by
      have := abs_le_of_sub hi; rwa [abs_one] at this
    have := pm hr bi'; linarith only [this, hs]
  have k : |(q0 + t) * c - s| ≤ 832 / 2 ^ 69 * |s| := by
    rw [show (q0 + t) * c - s = (t - rr * inv) * c + (rr - (s - q0 * c)) * (inv * c) +
      (s - q0 * c) * (inv * c - 1) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [p2, p3, p5, hs]
  have k' : |(q0 + rr * inv) * c - s| ≤ 832 / 2 ^ 69 * |s| := by
    rw [show (q0 + rr * inv) * c - s = (rr - (s - q0 * c)) * (inv * c) + (s - q0 * c) * (inv * c - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [p3, p5, hs]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [show q0 + t - s / c = ((q0 + t) * c - s) / c by field_simp, abs_div, abs_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right k hc.le
  · rw [abs_div, ← mul_div_assoc, le_div_iff₀ hc, ← abs_mul]
    rw [show t * c = (t - rr * inv) * c + rr * inv * c by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul (rr * inv) c]; linarith only [p1, p2, hs]
  · rw [show q0 + rr * inv - s / c = ((q0 + rr * inv) * c - s) / c by field_simp, abs_div, abs_div,
      ← mul_div_assoc]
    exact div_le_div_of_nonneg_right k' hc.le
  · rw [abs_div, ← mul_div_assoc, le_div_iff₀ hc]; linarith only [p1, hs]

/-- **The quotient in any mode.** -/
theorem tqMQ_spec (m : Mode) {sA cA h1 l1 h2 l2 : Binary64} {s c : ℝ}
    (fsA : Fin64 sA) (fcA : Fin64 cA) (f1 : Fin64 h1) (g1 : Fin64 l1) (f2 : Fin64 h2) (g2 : Fin64 l2)
    (h11 : s * s + c * c = 1) (hs0 : 1 / 2 ^ 61 ≤ |s|) (hc0 : 1 / 2 ^ 61 ≤ |c|)
    (as : |val sA - s| ≤ 53 / 10 ^ 12 * |s|) (ac : |val cA - c| ≤ 53 / 10 ^ 12 * |c|)
    (es : |val h1 + val l1 - s| ≤ 336 / 2 ^ 69 * |s|) (ls : |val l1| ≤ 1 / 4000 * |s|)
    (ec : |val h2 + val l2 - c| ≤ 336 / 2 ^ 69 * |c|) (lc : |val l2| ≤ 1 / 4000 * |c|) :
    Fin64 (tqMQ m sA cA h1 l1 h2 l2).1 ∧
      Fin64 (ExecFloat.Binary.mul (tqMQ m sA cA h1 l1 h2 l2).2.1 (tqMQ m sA cA h1 l1 h2 l2).2.2 m) ∧
      |val (tqMQ m sA cA h1 l1 h2 l2).1 +
          val (ExecFloat.Binary.mul (tqMQ m sA cA h1 l1 h2 l2).2.1 (tqMQ m sA cA h1 l1 h2 l2).2.2 m) -
          s / c| ≤ 832 / 2 ^ 69 * |s / c| ∧
      |val (ExecFloat.Binary.mul (tqMQ m sA cA h1 l1 h2 l2).2.1 (tqMQ m sA cA h1 l1 h2 l2).2.2 m)| ≤
        1 / 2 ^ 32 * |s / c| ∧
      Fin64 (tqMQ m sA cA h1 l1 h2 l2).2.1 ∧ Fin64 (tqMQ m sA cA h1 l1 h2 l2).2.2 ∧
      |val (tqMQ m sA cA h1 l1 h2 l2).1 + val (tqMQ m sA cA h1 l1 h2 l2).2.1 *
          val (tqMQ m sA cA h1 l1 h2 l2).2.2 - s / c| ≤ 832 / 2 ^ 69 * |s / c| ∧
      |val (tqMQ m sA cA h1 l1 h2 l2).2.1 * val (tqMQ m sA cA h1 l1 h2 l2).2.2| ≤ 1 / 2 ^ 32 * |s / c| := by
  have big : (2 : ℝ) ^ 160 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 160 = 2 ^ (160 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hs : 0 < |s| := lt_of_lt_of_le (by norm_num) hs0
  have hc : 0 < |c| := lt_of_lt_of_le (by norm_num) hc0
  have hs1 : |s| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by linarith only [h11, mul_self_nonneg c])
  have hc1 : |c| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by linarith only [h11, mul_self_nonneg s])
  have bsA : |val sA| ≤ 2 := by have := abs_le_of_sub as; linarith only [this, hs1]
  have bsAl : 1 / 2 ^ 62 ≤ |val sA| := by
    have := abs_sub_abs_le_abs_sub s (val sA); rw [abs_sub_comm] at this; linarith only [this, as, hs0]
  have bcA : |val cA| ≤ 2 := by have := abs_le_of_sub ac; linarith only [this, hc1]
  have bcAl : 1 / 2 ^ 62 ≤ |val cA| := by
    have := abs_sub_abs_le_abs_sub c (val cA); rw [abs_sub_comm] at this; linarith only [this, ac, hc0]
  have bl1 : |val l1| ≤ 1 := by linarith only [ls, hs1]
  have bl2 : |val l2| ≤ 1 := by linarith only [lc, hc1]
  have bh1 : |val h1| ≤ 3 := by
    have a := abs_le_of_sub es
    have b := abs_sub (val h1 + val l1) (val l1); rw [add_sub_cancel_right] at b
    linarith only [a, b, bl1, hs1]
  have bh2 : |val h2| ≤ 3 := by
    have a := abs_le_of_sub ec
    have b := abs_sub (val h2 + val l2) (val l2); rw [add_sub_cancel_right] at b
    linarith only [a, b, bl2, hc1]
  have hcAp : 0 < |val cA| := lt_of_lt_of_le (by norm_num) bcAl
  have bqA : |val sA / val cA| ≤ 2 ^ 63 := by
    rw [abs_div, div_le_iff₀ hcAp]; linarith only [bsA, bcAl]
  have bqAl : 1 / 2 ^ 63 ≤ |val sA / val cA| := by
    rw [abs_div, le_div_iff₀ hcAp]; linarith only [bsAl, bcA]
  unfold tqMQ
  dsimp only
  obtain ⟨fq, hq⟩ := divM_relErr m fsA fcA (abs_pos.1 hcAp) (by
      refine le_trans ?_ bqAl
      rw [show (2 : ℝ) ^ (-1022 : ℤ) = 1 / 2 ^ 1022 by norm_num]; norm_num)
    (bqA.trans (le_trans (by norm_num) big))
  replace hq : |val (ExecFloat.Binary.div sA cA m) - val sA / val cA| ≤
      1 / 4503599627370496 * |val sA / val cA| :=
    hq.trans (mul_le_mul_of_nonneg_right (by rw [u_eq]; norm_num) (abs_nonneg _))
  have q1 := tqM_q0 hs hc as ac hq
  generalize ExecFloat.Binary.div sA cA m = q0 at fq hq q1 ⊢
  have bq : |val q0| ≤ 2 ^ 64 := by have := abs_le_of_sub hq; linarith only [this, bqA]
  obtain ⟨fi, vi⟩ := fmaM_val m fq fsA fcA (by
    have := pm bq bsA
    exact (abs_add_le _ _).trans (by linarith only [this, bcA, big]))
  have ei := weakenM (roundAtM_err m (val q0 * val sA + val cA))
  rw [← vi] at ei
  have i1 := tqM_inv h11 as ac q1 hc1 ei
  generalize ExecFloat.Binary.fma q0 sA cA m = inv at fi vi ei i1 ⊢
  have binv : |val inv| ≤ 2 ^ 67 := by
    have := pm bq bsA
    have h := abs_le_of_sub ei
    have h2 := abs_add_le (val q0 * val sA) (val cA)
    linarith only [this, h, h2, bcA]
  have step : ∀ {a b : Binary64}, Fin64 a → Fin64 b → |val a| ≤ 3 → |val b| ≤ 3 →
      Fin64 (ExecFloat.Binary.fma (-q0) a b m) ∧ |val (ExecFloat.Binary.fma (-q0) a b m)| ≤ 2 ^ 68 ∧
        |val (ExecFloat.Binary.fma (-q0) a b m) - (val b - val q0 * val a)| ≤
          1 / 4503599627370496 * |val b - val q0 * val a| + 1 / 2 ^ 200 := by
    intro a b fa fb ha hb
    have e : val (-q0) * val a + val b = val b - val q0 * val a := by rw [val_neg fq]; ring
    have k : |val b - val q0 * val a| ≤ 2 ^ 67 := by
      have := pm bq ha
      exact (abs_sub _ _).trans (by linarith only [this, hb])
    obtain ⟨f, v⟩ := fmaM_val m (neg_fin fq) fa fb (by rw [e]; linarith only [k, big])
    have h := weakenM (roundAtM_err m (val b - val q0 * val a))
    rw [e] at v
    rw [← v] at h
    exact ⟨f, by have := abs_le_of_sub h; linarith only [this, k], h⟩
  obtain ⟨fa, ba, ea⟩ := step f2 f1 bh2 bh1
  obtain ⟨fb, bb, eb⟩ := step g2 g1 (bl2.trans (by norm_num)) (bl1.trans (by norm_num))
  generalize ExecFloat.Binary.fma (-q0) h2 h1 m = a at fa ba ea ⊢
  generalize ExecFloat.Binary.fma (-q0) l2 l1 m = b at fb bb eb ⊢
  have bab : |val a + val b| ≤ 2 ^ 69 := (abs_add_le _ _).trans (by linarith only [ba, bb])
  obtain ⟨fr, vr⟩ := addM_spec m fa fb (by linarith only [bab, big])
  have er := weakenM (roundAtM_err m (val a + val b))
  rw [← vr] at er
  have r1 := tqM_rem hs0 es ls ec lc q1 ea eb er
  generalize ExecFloat.Binary.add a b m = rr at fr vr er r1 ⊢
  have brr : |val rr| ≤ 2 ^ 70 := by have := abs_le_of_sub er; linarith only [this, bab]
  obtain ⟨ft, vt⟩ := mulM_spec m fr fi (by have := pm brr binv; linarith only [this, big])
  have et := weakenM (roundAtM_err m (val rr * val inv))
  rw [← vt] at et
  obtain ⟨⟨z1, z2⟩, z3, z4⟩ := tqM_sum hs0 hc hc1 q1 i1 r1 et
  exact ⟨fq, ft, z1, z2, fr, fi, z3, z4⟩

end Mathri.Tan
