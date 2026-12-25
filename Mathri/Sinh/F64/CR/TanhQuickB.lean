/-
The kernel of `tanh` (`Mathri.Sinh.tqLF`) from 4 to 20 (`tqVB`), as `Mathri.Sinh.tqV` below: the
rounded quotient is within `4·2^-53` (`tqGF_specB`), and `Ts + l` within `1.45·2^-53·|l| + 10·2^-64` of
`tanh x`.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickFn
public import Mathri.Sinh.Spec
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Real.Tanh
import Mathri.Sinh.F64.CR.TanhQuickErr
import Mathri.Sinh.F64.CR.TanhQuickBErr
import Mathri.Sinh.F64.CR.TanhQuick
import Mathri.Sinh.F64.CR.TanhQuickRed
import Mathri.Sinh.F64.CR.TanhQuickTest

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The unit of the relative errors. -/
local notation "e₅₃" => (1 / 9007199254740992 : ℝ)

private theorem rnd_two {v : ℝ} (h : |v| ≤ 2) :
    |Model.roundAt fmt v - v| ≤ e₅₃ * (1001 / 1000) := by
  have h1 := rnd_binade v 0 (by norm_num) (by norm_num; exact h)
  have h2 := η_le
  norm_num at h1 h2 ⊢; linarith only [h1, h2]

private theorem rnd_m {v : ℝ} (m : ℕ) (hm : m ≤ 1000) (h : |v| ≤ 1 / 2 ^ m) {B : ℝ}
    (hB : 1 / 2 ^ (m + 54) + 1 / 2 ^ 200 ≤ B) : |Model.roundAt fmt v - v| ≤ B :=
  (rnd_lt m hm h).trans hB

/-- The polynomials `P` and `Q` for `|R| ≤ 1/4`. -/
theorem tqPQ_spec {w : Binary64} {R : ℝ} (hR : |R| ≤ 1 / 4) (fw : Fin64 w) (ew : |val w - R ^ 2| ≤ e₅₃ / 31) :
    (Fin64 (ExecFloat.Binary.fma w (d64 tqW1) (d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma w (d64 tqW1) (d64 wOne64)) - (1 + 2 / 21 * R ^ 2)| ≤ e₅₃ * (102 / 100)) ∧
    Fin64 (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (d64 tqW2) (d64 tqW3)) (d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma w (ExecFloat.Binary.fma w (d64 tqW2) (d64 tqW3)) (d64 wOne64)) -
        (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))| ≤ e₅₃ * (108 / 100) := by
  obtain ⟨⟨f1, k1⟩, ⟨f2, k2⟩, ⟨f3, k3⟩, -, -, fo, vo⟩ := tqW_spec
  obtain ⟨w0, w1, -, -, -⟩ := tq_partsB (T := 0) le_rfl zero_le_one hR
  have hR2 : |R ^ 2| ≤ 1 / 16 := by rw [abs_of_nonneg w0]; exact w1
  have hw : |val w| ≤ 626 / 10 ^ 4 := by have := abs_le_of_sub ew; linarith only [this, hR2]
  have b1 : |val (d64 tqW1)| ≤ 1 / 10 := by
    have := abs_le_of_sub k1; rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 21)] at this
    exact this.trans (by norm_num)
  have b2 : |val (d64 tqW2)| ≤ 1 / 100 := by
    have := abs_le_of_sub k2; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 105)] at this
    exact this.trans (by norm_num)
  have b3 : |val (d64 tqW3)| ≤ 43 / 100 := by
    have := abs_le_of_sub k3; rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 7)] at this
    exact this.trans (by norm_num)
  have bo : |val (d64 wOne64)| ≤ 1 := by rw [vo, abs_one]
  -- `P`
  obtain ⟨fP, -, -⟩ := rn_fma fw f1 fo hw b1 bo (by norm_num)
  have eP := rnd_two (v := val w * val (d64 tqW1) + val (d64 wOne64))
    ((abs_add_le _ _).trans ((add_le_add (pm hw b1) bo).trans (by norm_num)))
  rw [← fma_val fP] at eP
  have dP : |val (ExecFloat.Binary.fma w (d64 tqW1) (d64 wOne64)) - (1 + 2 / 21 * R ^ 2)| ≤
      e₅₃ * (102 / 100) := by
    have m1 := pm ew b1
    have m2 := pm hR2 k1
    have e : ∀ p : ℝ, p - (1 + 2 / 21 * R ^ 2) = (p - (val w * val (d64 tqW1) + 1)) +
      ((val w - R ^ 2) * val (d64 tqW1) + R ^ 2 * (val (d64 tqW1) - 2 / 21)) := fun p => by ring
    rw [vo] at eP
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a := abs_add_le ((val w - R ^ 2) * val (d64 tqW1)) (R ^ 2 * (val (d64 tqW1) - 2 / 21))
    norm_num [-abs_mul, -neg_add_rev] at m1 m2 eP ⊢; linarith only [a, m1, m2, eP]
  -- `Q`
  obtain ⟨fq, -, -⟩ := rn_fma fw f2 f3 hw b2 b3 (by norm_num)
  have eq := rnd_m 1 (by norm_num) (v := val w * val (d64 tqW2) + val (d64 tqW3))
    ((abs_add_le _ _).trans ((add_le_add (pm hw b2) b3).trans (by norm_num))) (B := e₅₃ / 3) (by norm_num)
  rw [← fma_val fq] at eq
  set q := ExecFloat.Binary.fma w (d64 tqW2) (d64 tqW3)
  have dq : |val q - (3 / 7 + 1 / 105 * R ^ 2)| ≤ e₅₃ := by
    have m1 := pm ew b2
    have m2 := pm hR2 k2
    rw [show val q - (3 / 7 + 1 / 105 * R ^ 2) = (val q - (val w * val (d64 tqW2) + val (d64 tqW3))) +
      (((val w - R ^ 2) * val (d64 tqW2) + R ^ 2 * (val (d64 tqW2) - 1 / 105)) +
        (val (d64 tqW3) - 3 / 7)) by ring]
    refine (abs_add_le _ _).trans ?_
    have a := abs_add_le ((val w - R ^ 2) * val (d64 tqW2) + R ^ 2 * (val (d64 tqW2) - 1 / 105))
      (val (d64 tqW3) - 3 / 7)
    have b := abs_add_le ((val w - R ^ 2) * val (d64 tqW2)) (R ^ 2 * (val (d64 tqW2) - 1 / 105))
    norm_num [-abs_mul, -neg_add_rev] at m1 m2 eq k3 ⊢; linarith only [a, b, m1, m2, eq, k3]
  have bq : |val q| ≤ 44 / 100 := by
    have := abs_le_of_sub dq
    rw [abs_of_nonneg (by positivity : 0 ≤ 3 / 7 + 1 / 105 * R ^ 2)] at this
    linarith only [this, w1]
  obtain ⟨fQ, -, -⟩ := rn_fma fw fq fo hw bq bo (by norm_num)
  have eQ := rnd_two (v := val w * val q + val (d64 wOne64))
    ((abs_add_le _ _).trans ((add_le_add (pm hw bq) bo).trans (by norm_num)))
  rw [← fma_val fQ, vo] at eQ
  have dQ : |val (ExecFloat.Binary.fma w q (d64 wOne64)) - (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))| ≤
      e₅₃ * (108 / 100) := by
    have m1 := pm ew bq
    have m2 := pm hR2 dq
    have e : ∀ p : ℝ, p - (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2)) = (p - (val w * val q + 1)) +
      ((val w - R ^ 2) * val q + R ^ 2 * (val q - (3 / 7 + 1 / 105 * R ^ 2))) := fun p => by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have a := abs_add_le ((val w - R ^ 2) * val q) (R ^ 2 * (val q - (3 / 7 + 1 / 105 * R ^ 2)))
    norm_num [-abs_mul, -neg_add_rev] at m1 m2 eQ ⊢; linarith only [a, m1, m2, eQ]
  exact ⟨⟨fP, dP⟩, fQ, dQ⟩

private theorem tqGF_specB {w v : Binary64} {T R : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hR : |R| ≤ 1 / 4)
    (fw : Fin64 w) (fv : Fin64 v) (ew : |val w - R ^ 2| ≤ e₅₃ / 31)
    (ev : |val v - T * R| ≤ e₅₃ / 7) :
    Fin64 (tqGF w v) ∧ |val (tqGF w v) - tqG T R| ≤ e₅₃ * 4 := by
  obtain ⟨-, -, -, ⟨f4, k4⟩, ⟨f5, k5⟩, -⟩ := tqW_spec
  obtain ⟨w0, w1, -, hD, hG⟩ := tq_partsB hT0 hT1 hR
  have hR2 : |R ^ 2| ≤ 1 / 16 := by rw [abs_of_nonneg w0]; exact w1
  have hw : |val w| ≤ 626 / 10 ^ 4 := by have := abs_le_of_sub ew; linarith only [this, hR2]
  have hTa : |T| ≤ 1 := by rw [abs_of_nonneg hT0]; exact hT1
  have hTR : |T * R| ≤ 1 / 4 := (pm hTa hR).trans (by norm_num)
  have hv : |val v| ≤ 251 / 1000 := by have := abs_le_of_sub ev; linarith only [this, hTR]
  have k4' : |val (d64 tqW4) - -(1 / 105)| ≤ 1 / 2 ^ 56 := by rw [sub_neg_eq_add]; exact k4.trans (by norm_num)
  have k5' : |val (d64 tqW5) - -(1 / 3)| ≤ 1 / 2 ^ 54 := by rw [sub_neg_eq_add]; exact k5.trans (by norm_num)
  have b4 : |val (d64 tqW4)| ≤ 1 / 100 := by
    have := abs_le_of_sub k4'; rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 105)] at this
    exact this.trans (by norm_num)
  have b5 : |val (d64 tqW5)| ≤ 34 / 100 := by
    have := abs_le_of_sub k5'; rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at this
    exact this.trans (by norm_num)
  obtain ⟨⟨fP, dP⟩, fQ, dQ⟩ := tqPQ_spec hR fw ew
  set q := ExecFloat.Binary.fma w (d64 tqW2) (d64 tqW3)
  -- `h`
  obtain ⟨fh1, -, -⟩ := rn_fma fw f4 f5 hw b4 b5 (by norm_num)
  have eh1 := rnd_m 1 (by norm_num) (v := val w * val (d64 tqW4) + val (d64 tqW5))
    ((abs_add_le _ _).trans ((add_le_add (pm hw b4) b5).trans (by norm_num))) (B := e₅₃ / 3) (by norm_num)
  rw [← fma_val fh1] at eh1
  set h1 := ExecFloat.Binary.fma w (d64 tqW4) (d64 tqW5)
  have dh1 : |val h1 - -(1 / 3 + 1 / 105 * R ^ 2)| ≤ e₅₃ := by
    have m1 := pm ew b4
    have m2 := pm hR2 k4'
    rw [show val h1 - -(1 / 3 + 1 / 105 * R ^ 2) = (val h1 - (val w * val (d64 tqW4) + val (d64 tqW5))) +
      (((val w - R ^ 2) * val (d64 tqW4) + R ^ 2 * (val (d64 tqW4) - -(1 / 105))) +
        (val (d64 tqW5) - -(1 / 3))) by ring]
    refine (abs_add_le _ _).trans ?_
    have a := abs_add_le ((val w - R ^ 2) * val (d64 tqW4) + R ^ 2 * (val (d64 tqW4) - -(1 / 105)))
      (val (d64 tqW5) - -(1 / 3))
    have b := abs_add_le ((val w - R ^ 2) * val (d64 tqW4)) (R ^ 2 * (val (d64 tqW4) - -(1 / 105)))
    have m1' := m1.trans (show e₅₃ / 31 * (1 / 100) ≤ e₅₃ / 1000 by norm_num)
    have m2' := m2.trans (show 1 / 16 * (1 / 2 ^ 56) ≤ e₅₃ / 100 by norm_num)
    have k5'' := k5'.trans (show 1 / 2 ^ 54 ≤ e₅₃ / 2 by norm_num)
    linarith only [a, b, m1', m2', eh1, k5'']
  have bh1 : |val h1| ≤ 34 / 100 := by
    have := abs_le_of_sub dh1
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / 3 + 1 / 105 * R ^ 2)] at this
    linarith only [this, w1]
  obtain ⟨fh, -, -⟩ := rn_mul fw fh1 hw bh1 (by norm_num)
  have eh := rnd_m 5 (by norm_num) (v := val w * val h1) ((pm hw bh1).trans (by norm_num))
    (B := e₅₃ / 60) (by norm_num)
  rw [← mul_val fh] at eh
  have dh : |val (w * h1) - -(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))| ≤ e₅₃ / 10 := by
    have m1 := pm ew bh1
    have m2 := pm hR2 dh1
    rw [show val (w * h1) - -(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2)) = (val (w * h1) - val w * val h1) +
      ((val w - R ^ 2) * val h1 + R ^ 2 * (val h1 - -(1 / 3 + 1 / 105 * R ^ 2))) by ring]
    refine (abs_add_le _ _).trans ?_
    have a := abs_add_le ((val w - R ^ 2) * val h1) (R ^ 2 * (val h1 - -(1 / 3 + 1 / 105 * R ^ 2)))
    have m1' := m1.trans (show e₅₃ / 31 * (34 / 100) ≤ e₅₃ / 80 by norm_num)
    have m2' := m2.trans (show 1 / 16 * e₅₃ ≤ e₅₃ / 16 by norm_num)
    linarith only [a, m1', m2', eh]
  have bh : |val (w * h1)| ≤ 22 / 1000 := by
    have := abs_le_of_sub eh
    have := pm hw bh1; norm_num [-abs_mul, -neg_add_rev] at this ⊢; linarith only [‹|val (w * h1)| ≤ _›, this]
  set P := ExecFloat.Binary.fma w (d64 tqW1) (d64 wOne64)
  set Q := ExecFloat.Binary.fma w q (d64 wOne64)
  set H := w * h1
  set p : ℝ := 1 + 2 / 21 * R ^ 2 with hp
  have bp : |p| ≤ 1006 / 1000 := by rw [hp, abs_of_nonneg (by positivity)]; linarith only [w1]
  have bP : |val P| ≤ 1007 / 1000 := by have := abs_le_of_sub dP; linarith only [this, bp]
  have bQ : |val Q| ≤ 103 / 100 := by
    have := abs_le_of_sub dQ
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))] at this
    nlinarith only [this, w0, w1]
  -- `v·P`
  have dvP : |val v * val P - T * R * p| ≤ e₅₃ * (4 / 10) := by
    have m1 := pm ev bP
    have m2 := pm hTR dP
    rw [show val v * val P - T * R * p = (val v - T * R) * val P + T * R * (val P - p) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num [-abs_mul, -neg_add_rev] at m1 m2 ⊢; linarith only [m1, m2]
  have hvn : |val (-v)| ≤ 251 / 1000 := by rw [val_neg fv, abs_neg]; exact hv
  -- the numerator and the denominator
  obtain ⟨fn, -, -⟩ := rn_fma (neg_fin fv) fP fh hvn bP bh (by norm_num)
  have en := rnd_m 1 (by norm_num) (v := val (-v) * val P + val H)
    ((abs_add_le _ _).trans ((add_le_add (pm hvn bP) bh).trans (by norm_num))) (B := e₅₃ / 3) (by norm_num)
  rw [← fma_val fn, val_neg fv] at en
  obtain ⟨fd, -, -⟩ := rn_fma fv fP fQ hv bP bQ (by norm_num)
  have ed := rnd_two (v := val v * val P + val Q)
    ((abs_add_le _ _).trans ((add_le_add (pm hv bP) bQ).trans (by norm_num)))
  rw [← fma_val fd] at ed
  set n := ExecFloat.Binary.fma (-v) P H
  set d := ExecFloat.Binary.fma v P Q
  set nn : ℝ := -(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2)) - T * R * p with hnn
  set dd : ℝ := 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) + T * R * p with hdd
  have dn : |val n - nn| ≤ e₅₃ * (84 / 100) := by
    rw [show val n - nn = (val n - (-val v * val P + val H)) +
      ((val H - -(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))) - (val v * val P - T * R * p)) by rw [hnn]; ring]
    refine (abs_add_le _ _).trans ?_
    have a := abs_sub (val H - -(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))) (val v * val P - T * R * p)
    linarith only [a, en, dh, dvP]
  have ddd : |val d - dd| ≤ e₅₃ * (25 / 10) := by
    rw [show val d - dd = (val d - (val v * val P + val Q)) +
      ((val Q - (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))) + (val v * val P - T * R * p)) by rw [hdd]; ring]
    refine (abs_add_le _ _).trans ?_
    have a := abs_add_le (val Q - (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))) (val v * val P - T * R * p)
    linarith only [a, ed, dQ, dvP]
  have hd1 : 747 / 1000 ≤ val d := by have := (abs_le.1 ddd).1; linarith only [this, hD]
  have hd0 : 0 < val d := by linarith only [hd1]
  have hGd : tqG T R * dd = nn := by
    unfold tqG; rw [div_mul_cancel₀]; exact ne_of_gt (lt_of_lt_of_le (by norm_num) hD)
  have hnb : |val n| ≤ 28 / 100 := by
    have h1 := abs_le_of_sub dn
    have h2 := abs_sub (-(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))) (T * R * p)
    have h3 := pm hTR bp
    have h4 : |-(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))| ≤ 209 / 10 ^ 4 := by
      rw [abs_neg, abs_of_nonneg (by positivity)]
      exact (mul_le_mul w1 (by linarith only [w1] : 1 / 3 + 1 / 105 * R ^ 2 ≤ 334 / 1000) (by positivity)
        (by norm_num)).trans (by norm_num)
    norm_num [-abs_mul, -neg_add_rev] at h3; linarith only [h1, h2, h3, h4]
  obtain ⟨fg, -, -⟩ := rn_div fn fd hnb (by linarith only [hd1]) (by norm_num)
  have hq1 : |val n / val d| ≤ 1 / 2 ^ 1 := by
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]; norm_num; linarith only [hnb, hd1]
  have eg := rnd_m 1 (by norm_num) hq1 (B := e₅₃ / 3) (by norm_num)
  rw [← div_val fd fg] at eg
  refine ⟨fg, ?_⟩
  have key : |val n / val d - tqG T R| ≤ e₅₃ * (24 / 10) := by
    rw [show val n / val d - tqG T R = ((val n - nn) - tqG T R * (val d - dd)) / val d by
      rw [eq_div_iff hd0.ne', sub_mul, div_mul_cancel₀ _ hd0.ne', mul_sub, hGd]; ring]
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    have a := abs_sub (val n - nn) (tqG T R * (val d - dd))
    have b := pm hG ddd
    norm_num [-abs_mul, -neg_add_rev] at b ⊢; linarith only [a, b, dn, hd1]
  have := abs_add_le (val (n / d) - val n / val d) (val n / val d - tqG T R)
  rw [sub_add_sub_cancel] at this
  change |val (n / d) - tqG T R| ≤ _
  linarith only [this, eg, key]

/-- **The kernel** from 4 to 20: `Ts + l ≈ tanh x`. -/
theorem tqVB {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true) {x : Binary64} (hx : Fin64 x)
    (h1 : 4 ≤ |val x|) (h2 : |val x| < 20) :
    Fin64 (a64Sgn (tqTabF T x 0#64) x) ∧ Fin64 (tqLF T x) ∧
      99 / 100 ≤ |val (a64Sgn (tqTabF T x 0#64) x)| ∧ |val (a64Sgn (tqTabF T x 0#64) x)| ≤ 1 ∧
      |val (tqLF T x)| ≤ 12 / 10 ^ 5 ∧
      |val (a64Sgn (tqTabF T x 0#64) x) + val (tqLF T x) - Real.tanh (val x)| ≤
        1 / 9007199254740992 * (145 / 100) * |val (tqLF T x)| + 10 / 2 ^ 64 := by
  obtain ⟨i, σ, hi, hi4, hidx, hσb, fr, hrc, hxe⟩ := tqRedW hx (le_trans (by norm_num) h1) h2
  have hi1 : 192 ≤ i := by
    by_contra hc
    exact absurd (hi4.2 (not_le.1 hc)) (not_lt.2 h1)
  have hlen := (tqTab_spec hT).1
  obtain ⟨fT, fTl, fA, fAl, t0, t1, tl, a0, a7, al, tT, tA⟩ := tqTabB_spec hlen hTB hi1 hi
  have hσ : σ = 1 ∨ σ = -1 := hσb.imp And.left And.left
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  unfold tqLF
  dsimp only
  rw [show (0#64) = BitVec.ofNat 64 0 from rfl, show (1#64) = BitVec.ofNat 64 1 from rfl,
    show (2#64) = BitVec.ofNat 64 2 from rfl, show (3#64) = BitVec.ofNat 64 3 from rfl,
    tqTabF_eq hlen hi hidx 0 (by norm_num), tqTabF_eq hlen hi hidx 1 (by norm_num),
    tqTabF_eq hlen hi hidx 2 (by norm_num), tqTabF_eq hlen hi hidx 3 (by norm_num)]
  set T0 := tqE T i 0
  set Tl := tqE T i 1
  set A := tqE T i 2
  set Al := tqE T i 3
  set r := x - tqMid x
  set c : ℝ := (tqM i : ℝ) / 1024 with hcd
  set R : ℝ := σ * val r with hRd
  have hRr : |R| = |val r| := by rw [hRd, abs_mul, hσa, one_mul]
  obtain ⟨hR, a1', hAR, hcv⟩ := slope_conv hi1 hi a0 a7 (R := R) (by rw [hRr]; exact hrc)
  have hr : |val r| ≤ 1 / 4 := by rw [← hRr]; exact hR
  have a1 : val A ≤ 1 := a1'.trans (by norm_num)
  have t1' : val T0 ≤ 1 := t1
  have t0' : 0 ≤ val T0 := by linarith only [t0]
  have bT : |val T0| ≤ 1 := by rw [abs_of_nonneg t0']; exact t1'
  have bA : |val A| ≤ 1 := by rw [abs_of_pos a0]; exact a1
  have bAl : |val Al| ≤ 1 / 2 ^ 53 := al.trans (div_le_div_of_nonneg_right a1 (by positivity))
  obtain ⟨fTs, vTs⟩ := sgn_spec fT hσb
  obtain ⟨fTls, vTls⟩ := sgn_spec fTl hσb
  obtain ⟨frs, vrs⟩ := sgn_spec fr hσb
  rw [← hRd] at vrs
  have bTls : |val (a64Sgn Tl x)| ≤ 1 / 2 ^ 54 := by rw [vTls, abs_mul, hσa, one_mul]; exact tl
  -- `w` and `v`
  obtain ⟨fw, -, -⟩ := rn_mul fr fr hr hr (by norm_num)
  have ew := rnd_m 4 (by norm_num) ((pm hr hr).trans (by norm_num)) (B := e₅₃ / 31) (by norm_num)
  rw [← mul_val fw, show val r * val r = R ^ 2 by
    rw [hRd, show (σ * val r) ^ 2 = σ * σ * (val r * val r) by ring, hσ2, one_mul]] at ew
  have hrs : |val (a64Sgn r x)| ≤ 1 / 4 := by rw [vrs]; exact hR
  obtain ⟨fv, -, -⟩ := rn_mul fT frs bT hrs (by norm_num)
  have ev := rnd_m 2 (by norm_num) ((pm bT hrs).trans (by norm_num)) (B := e₅₃ / 7) (by norm_num)
  rw [← mul_val fv, vrs] at ev
  obtain ⟨fg, eg⟩ := tqGF_specB t0' t1' hR fw fv ew ev
  set g := tqGF (r * r) (T0 * a64Sgn r x)
  -- `z`, `i`, `j` and `l`
  obtain ⟨fz, -, bz⟩ := rn_mul fA fr bA hr (by norm_num)
  have ez := weaken_η (roundAt_err (val A * val r))
  rw [← mul_val fz] at ez
  have bg : |val g| ≤ 1 := by
    have h1 := (tq_partsB t0' t1' hR).2.2.2.2
    have h2 := abs_le_of_sub eg
    linarith only [h1, h2]
  obtain ⟨fi, -, bi⟩ := rn_fma fr fAl fTls hr bAl bTls (by norm_num)
  have ei := rnd_m 53 (by norm_num) ((abs_add_le _ _).trans ((add_le_add (pm hr bAl) bTls).trans
    (by norm_num))) (B := 1 / 2 ^ 106) (by norm_num)
  rw [← fma_val fi] at ei
  set ii := ExecFloat.Binary.fma r Al (a64Sgn Tl x)
  obtain ⟨fj, -, bj⟩ := rn_fma fz fg fi bz bg bi (by norm_num)
  have ej := weaken_η (roundAt_err (val (A * r) * val g + val ii))
  rw [← fma_val fj] at ej
  set j := ExecFloat.Binary.fma (A * r) g ii
  obtain ⟨fl, -, -⟩ := rn_fma fA fr fj bA hr bj (by norm_num)
  have el := weaken_η (roundAt_err (val A * val r + val j))
  rw [← fma_val fl] at el
  set l := ExecFloat.Binary.fma A r j
  -- on the side of `|x|`
  have s1 : ∀ a : ℝ, |σ * a| = |a| := fun a => by rw [abs_mul, hσa, one_mul]
  obtain ⟨H1, H2⟩ := tq_errB (z := σ * val (A * r)) (i := σ * val ii) (j := σ * val j)
    (l := σ * val l) t0 t1' hR tl a0 a1' al hAR tT tA hcv eg
    (by rw [show σ * val (A * r) - val A * R = σ * (val (A * r) - val A * val r) by rw [hRd]; ring,
          show val A * R = σ * (val A * val r) by rw [hRd]; ring, s1, s1]; exact ez)
    (by rw [sgn_abs hσ, show σ * (R * val Al + val Tl) = σ * σ * (val r * val Al) + σ * val Tl by
          rw [hRd]; ring, hσ2, one_mul, ← vTls]; exact ei)
    (by rw [show σ * val j - (σ * val (A * r) * val g + σ * val ii) =
          σ * (val j - (val (A * r) * val g + val ii)) by ring,
          show σ * val (A * r) * val g + σ * val ii = σ * (val (A * r) * val g + val ii) by ring,
          s1, s1]; exact ej)
    (by rw [show σ * val l - (val A * R + σ * val j) = σ * (val l - (val A * val r + val j)) by
          rw [hRd]; ring,
          show val A * R + σ * val j = σ * (val A * val r + val j) by rw [hRd]; ring,
          s1, s1]; exact el)
  rw [s1] at H1 H2
  have hY : Real.tanh (val x) = σ * Real.tanh (c + R) := by
    have : val x = σ * (c + R) := by
      rw [hxe, hRd, mul_add, ← mul_assoc, hσ2, one_mul]
    rw [this]
    rcases hσ with h | h <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, Real.tanh_neg]
  refine ⟨fTs, fl, ?_, ?_, H2, ?_⟩
  · rw [vTs, s1, abs_of_nonneg t0']; exact t0
  · rw [vTs, s1]; exact bT
  · rw [vTs, hY, show σ * val T0 + val l - σ * Real.tanh (c + R) =
      σ * (val T0 + σ * val l - Real.tanh (c + R)) - (σ * σ - 1) * val l by ring, hσ2, sub_self,
      zero_mul, sub_zero, s1]
    exact H1

theorem wordAbs_tqW : wordAbs wQuickLoT.toNat = 1 / 16 ∧ wordAbs wWideHiT.toNat = 20 := by
  change wordAbs 0x3fb0000000000000 = 1 / 16 ∧ wordAbs 0x4034000000000000 = 20
  unfold wordAbs; norm_num

end Mathri.Sinh
