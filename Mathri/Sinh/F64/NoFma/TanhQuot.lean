/-
The quotient `g` of the FMA-free `tanh` kernel (`Mathri.Sinh.tqGN`) against `Mathri.Sinh.tqG`: within
`0.262·2^-53` for `|r| ≤ 1/32`.
-/
module

public import Mathri.Sinh.F64.CR.TanhQuickErr
public import Mathri.Sinh.F64.NoFma.TanhKerFn
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Sinh.F64.CR.TanhQuick
import Mathri.Sinh.F64.CR.TanhQuickB
import Mathri.Sinh.F64.CR.TanhQuickBErr
import Mathri.Sinh.F64.CR.TanhQuickRed

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

local notation "e₅₃" => (1 / 9007199254740992 : ℝ)

/-! ## The quotient -/

/-- `RN(RN(w·c) + k)` against `K0 + C0·R²`. -/
private theorem tqN_line {w c k : Binary64} {R C0 K0 δ : ℝ} (fw : Fin64 w) (hw : |val w| ≤ 1 / 1023)
    (ew : |val w - R ^ 2| ≤ e₅₃ / 1000) (hR2 : |R ^ 2| ≤ 1 / 1024)
    (fc : Fin64 c) (fk : Fin64 k) (hc : |val c| ≤ 1 / 2) (hk : |val k| ≤ 1) (hc0 : |val c - C0| ≤ e₅₃)
    (hk0 : |val k - K0| ≤ δ) :
    Fin64 (w * c + k) ∧ |val (w * c) + val k| ≤ 1 / 1023 * |val c| + e₅₃ + |val k| ∧
        |val (w * c + k) - (K0 + C0 * R ^ 2)| ≤
          |val (w * c + k) - (val (w * c) + val k)| + δ + e₅₃ * (2 / 1000) := by
  obtain ⟨g, -, -⟩ := rn_mul fw fc hw hc (by norm_num)
  have e1 := rnd_m 10 (by norm_num) (v := val w * val c) ((pm hw hc).trans (by norm_num))
    (B := e₅₃ / 2000) (by norm_num)
  rw [← mul_val g] at e1
  have h1 : |val (w * c)| ≤ 1 / 1023 * |val c| + e₅₃ := by
    have := abs_le_of_sub e1; have h2 := pm hw le_rfl (b := val c); linarith only [this, h2]
  obtain ⟨gs, -, -⟩ := rn_add g fk (h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left hc (by norm_num)) _))
    hk (by norm_num)
  refine ⟨gs, (abs_add_le _ _).trans (add_le_add h1 le_rfl), ?_⟩
  have m1 := pm ew hc
  have m2 := pm hR2 hc0
  rw [show val (w * c + k) - (K0 + C0 * R ^ 2) = (val (w * c + k) - (val (w * c) + val k)) + (val k - K0) +
    ((val (w * c) - val w * val c) + (val w - R ^ 2) * val c + R ^ 2 * (val c - C0)) by ring]
  have a1 := abs_add_le ((val (w * c + k) - (val (w * c) + val k)) + (val k - K0))
    ((val (w * c) - val w * val c) + (val w - R ^ 2) * val c + R ^ 2 * (val c - C0))
  have a2 := abs_add_le (val (w * c + k) - (val (w * c) + val k)) (val k - K0)
  have a3 := abs_add_le ((val (w * c) - val w * val c) + (val w - R ^ 2) * val c) (R ^ 2 * (val c - C0))
  have a4 := abs_add_le (val (w * c) - val w * val c) ((val w - R ^ 2) * val c)
  norm_num [-abs_mul] at m1 m2 e1 ⊢; linarith only [a1, a2, a3, a4, m1, m2, e1, hk0]

/-- `P`, `Q` and `h`. -/
private theorem tqN_poly {w : Binary64} {R : ℝ} (fw : Fin64 w) (hw : |val w| ≤ 1 / 1023)
    (ew : |val w - R ^ 2| ≤ e₅₃ / 1000) (hR2 : |R ^ 2| ≤ 1 / 1024) :
    (Fin64 (w * d64 tqW1 + d64 wOne64) ∧
      |val (w * d64 tqW1 + d64 wOne64) - (1 + 2 / 21 * R ^ 2)| ≤ e₅₃ * (1004 / 1000)) ∧
    (Fin64 (w * (w * d64 tqW2 + d64 tqW3) + d64 wOne64) ∧
      |val (w * (w * d64 tqW2 + d64 tqW3) + d64 wOne64) - (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))| ≤ e₅₃ * (1004 / 1000)) ∧
    Fin64 (w * (w * d64 tqW4 + d64 tqW5)) ∧
      |val (w * (w * d64 tqW4 + d64 tqW5)) - -(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))| ≤ e₅₃ * (2 / 1000) ∧
      |val (w * (w * d64 tqW4 + d64 tqW5))| ≤ 4 / 10000 := by
  obtain ⟨⟨f1, k1⟩, ⟨f2, k2⟩, ⟨f3, k3⟩, ⟨f4, k4⟩, ⟨f5, k5⟩, fo, vo⟩ := tqW_spec
  have w1 : R ^ 2 ≤ 1 / 1024 := (le_abs_self _).trans hR2
  have k4' : |val (d64 tqW4) - -(1 / 105)| ≤ 1 / 2 ^ 56 := by rw [sub_neg_eq_add]; exact k4.trans (by norm_num)
  have k5' : |val (d64 tqW5) - -(1 / 3)| ≤ 1 / 2 ^ 54 := by rw [sub_neg_eq_add]; exact k5.trans (by norm_num)
  have b1 : |val (d64 tqW1)| ≤ 1 / 10 := by
    have := abs_le_of_sub k1; rw [abs_of_pos (by norm_num : (0 : ℝ) < 2 / 21)] at this
    exact this.trans (by norm_num)
  have b2 : |val (d64 tqW2)| ≤ 1 / 100 := by
    have := abs_le_of_sub k2; rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 105)] at this
    exact this.trans (by norm_num)
  have b3 : |val (d64 tqW3)| ≤ 43 / 100 := by
    have := abs_le_of_sub k3; rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 7)] at this
    exact this.trans (by norm_num)
  have b4 : |val (d64 tqW4)| ≤ 1 / 100 := by
    have := abs_le_of_sub k4'; rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 105)] at this
    exact this.trans (by norm_num)
  have b5 : |val (d64 tqW5)| ≤ 34 / 100 := by
    have := abs_le_of_sub k5'; rw [abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)] at this
    exact this.trans (by norm_num)
  have bo : |val (d64 wOne64)| ≤ 1 := by rw [vo, abs_one]
  have k0 : |val (d64 wOne64) - 1| ≤ 0 := by rw [vo, sub_self, abs_zero]
  -- `P`
  obtain ⟨fP, sP, dP⟩ := tqN_line fw hw ew hR2 (C0 := 2 / 21) f1 fo (b1.trans (by norm_num)) bo (k1.trans (by norm_num)) k0
  have dP' : |val (w * d64 tqW1 + d64 wOne64) - (1 + 2 / 21 * R ^ 2)| ≤ e₅₃ * (1004 / 1000) := by
    have := rnd_two (sP.trans (by linarith only [b1, bo]))
    rw [← add_val fP] at this; linarith only [this, dP]
  -- `Q`
  obtain ⟨fq, sq', dq⟩ := tqN_line fw hw ew hR2 (C0 := 1 / 105) (δ := e₅₃ / 2) f2 f3 (b2.trans (by norm_num)) (b3.trans (by norm_num))
    (k2.trans (by norm_num)) (k3.trans (by norm_num))
  have dq' : |val (w * d64 tqW2 + d64 tqW3) - (3 / 7 + 1 / 105 * R ^ 2)| ≤ e₅₃ := by
    have := rnd_m 1 (by norm_num) (sq'.trans (by linarith only [b2, b3] : _ ≤ (1 / 2 ^ 1 : ℝ))) (B := e₅₃ / 3)
      (by norm_num)
    rw [← add_val fq] at this; linarith only [this, dq]
  have bq : |val (w * d64 tqW2 + d64 tqW3)| ≤ 1 / 2 := by
    have := abs_le_of_sub dq'
    rw [abs_of_nonneg (by positivity : 0 ≤ 3 / 7 + 1 / 105 * R ^ 2)] at this
    linarith only [this, w1]
  obtain ⟨fQ, sQ, dQ⟩ := tqN_line fw hw ew hR2 (C0 := 3 / 7 + 1 / 105 * R ^ 2) fq fo bq bo dq' k0
  have dQ' : |val (w * (w * d64 tqW2 + d64 tqW3) + d64 wOne64) - (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))| ≤
      e₅₃ * (1004 / 1000) := by
    have := rnd_two (sQ.trans (by linarith only [bq, bo]))
    rw [← add_val fQ] at this
    rw [show 1 + (3 / 7 + 1 / 105 * R ^ 2) * R ^ 2 = 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) by ring] at dQ
    linarith only [this, dQ]
  -- `h`
  obtain ⟨fh1, sh1, dh1⟩ := tqN_line fw hw ew hR2 (C0 := -(1 / 105)) (δ := e₅₃ / 2) f4 f5 (b4.trans (by norm_num)) (b5.trans (by norm_num))
    (k4'.trans (by norm_num)) (k5'.trans (by norm_num))
  have dh1' : |val (w * d64 tqW4 + d64 tqW5) - -(1 / 3 + 1 / 105 * R ^ 2)| ≤ e₅₃ := by
    have := rnd_m 1 (by norm_num) (sh1.trans (by linarith only [b4, b5] : _ ≤ (1 / 2 ^ 1 : ℝ))) (B := e₅₃ / 3)
      (by norm_num)
    rw [← add_val fh1] at this
    rw [show -(1 / 3) + -(1 / 105) * R ^ 2 = -(1 / 3 + 1 / 105 * R ^ 2) by ring] at dh1
    linarith only [this, dh1]
  have bh1 : |val (w * d64 tqW4 + d64 tqW5)| ≤ 34 / 100 := by
    have := abs_le_of_sub dh1'
    rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ 1 / 3 + 1 / 105 * R ^ 2)] at this
    linarith only [this, w1]
  obtain ⟨fh, -, -⟩ := rn_mul fw fh1 hw bh1 (by norm_num)
  have eh := rnd_m 10 (by norm_num) (v := val w * val (w * d64 tqW4 + d64 tqW5)) ((pm hw bh1).trans (by norm_num))
    (B := e₅₃ / 2000) (by norm_num)
  rw [← mul_val fh] at eh
  set h1 := w * d64 tqW4 + d64 tqW5
  have dh : |val (w * h1) - -(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))| ≤ e₅₃ * (2 / 1000) := by
    have m1 := pm ew bh1
    have m2 := pm hR2 dh1'
    rw [show val (w * h1) - -(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2)) = (val (w * h1) - val w * val h1) +
      ((val w - R ^ 2) * val h1 + R ^ 2 * (val h1 - -(1 / 3 + 1 / 105 * R ^ 2))) by ring]
    have a := abs_add_le (val (w * h1) - val w * val h1)
      ((val w - R ^ 2) * val h1 + R ^ 2 * (val h1 - -(1 / 3 + 1 / 105 * R ^ 2)))
    have b := abs_add_le ((val w - R ^ 2) * val h1) (R ^ 2 * (val h1 - -(1 / 3 + 1 / 105 * R ^ 2)))
    norm_num [-abs_mul, -neg_add_rev] at a b m1 m2 eh ⊢; linarith only [a, b, m1, m2, eh]
  have bh : |val (w * h1)| ≤ 4 / 10000 := by
    have h2 := abs_le_of_sub eh
    have := pm hw bh1; norm_num [-abs_mul] at this ⊢; linarith only [h2, this]
  exact ⟨⟨fP, dP'⟩, ⟨fQ, dQ'⟩, fh, dh, bh⟩

/-- The quotient on `|R| ≤ 1 / 32`. -/
theorem tqGN_spec {w v : Binary64} {T R : ℝ} (hT0 : 0 ≤ T) (hT1 : T ≤ 1) (hR : |R| ≤ 1 / 32)
    (fw : Fin64 w) (fv : Fin64 v) (ew : |val w - R ^ 2| ≤ e₅₃ / 1000) (ev : |val v - T * R| ≤ e₅₃ / 31) :
    Fin64 (tqGN w v) ∧ |val (tqGN w v) - tqG T R| ≤ e₅₃ * (262 / 1000) ∧ |val (tqGN w v)| ≤ 33 / 1000 := by
  have w0 : 0 ≤ R ^ 2 := sq_nonneg R
  have hR2 : |R ^ 2| ≤ 1 / 1024 := by
    rw [abs_pow]; have := pow_le_pow_left₀ (abs_nonneg R) hR 2; norm_num at this ⊢; exact this
  have w1 : R ^ 2 ≤ 1 / 1024 := (le_abs_self _).trans hR2
  have hw : |val w| ≤ 1 / 1023 := by have := abs_le_of_sub ew; linarith only [this, hR2]
  have hTR : |T * R| ≤ 1 / 32 := (pm (by rw [abs_of_nonneg hT0]; exact hT1 : |T| ≤ 1) hR).trans (by norm_num)
  have hv : |val v| ≤ 1 / 31 := by have := abs_le_of_sub ev; linarith only [this, hTR]
  obtain ⟨⟨fP, dP'⟩, ⟨fQ, dQ'⟩, fh, dh, bh⟩ := tqN_poly fw hw ew hR2
  unfold tqGN
  dsimp only
  set P := w * d64 tqW1 + d64 wOne64
  set Q := w * (w * d64 tqW2 + d64 tqW3) + d64 wOne64
  set H := w * (w * d64 tqW4 + d64 tqW5)
  set p : ℝ := 1 + 2 / 21 * R ^ 2 with hp
  have bp : |p| ≤ 1006 / 1000 := by rw [hp, abs_of_nonneg (by positivity)]; linarith only [w1]
  have bP : |val P| ≤ 1007 / 1000 := by have := abs_le_of_sub dP'; linarith only [this, bp]
  have bQ : |val Q| ≤ 103 / 100 := by
    have h2 := abs_le_of_sub dQ'
    rw [abs_of_nonneg (by positivity : 0 ≤ 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))] at h2
    have h3 := mul_le_mul_of_nonneg_left (show 3 / 7 + 1 / 105 * R ^ 2 ≤ 43 / 100 by linarith only [w1]) w0
    linarith only [h2, h3, w1]
  -- `v·P`
  obtain ⟨fvP, -, -⟩ := rn_mul fv fP hv bP (by norm_num)
  have evP := rnd_m 4 (by norm_num) (v := val v * val P) ((pm hv bP).trans (by norm_num)) (B := e₅₃ / 31)
    (by norm_num)
  rw [← mul_val fvP] at evP
  have dvP : |val (v * P) - T * R * p| ≤ e₅₃ * (97 / 1000) := by
    have m1 := pm ev bP
    have m2 := pm hTR dP'
    rw [show val (v * P) - T * R * p = (val (v * P) - val v * val P) +
      ((val v - T * R) * val P + T * R * (val P - p)) by ring]
    have a := abs_add_le (val (v * P) - val v * val P) ((val v - T * R) * val P + T * R * (val P - p))
    have b := abs_add_le ((val v - T * R) * val P) (T * R * (val P - p))
    norm_num [-abs_mul, -neg_add_rev] at m1 m2 evP ⊢; linarith only [a, b, m1, m2, evP]
  have bvP : |val (v * P)| ≤ 326 / 10000 := by
    have h2 := abs_le_of_sub evP
    have := pm hv bP; norm_num [-abs_mul] at this ⊢; linarith only [h2, this]
  -- the numerator and the denominator
  obtain ⟨fn, -, -⟩ := rn_sub fh fvP bh bvP (by norm_num)
  have en := rnd_m 4 (by norm_num) (v := val H - val (v * P))
    ((abs_sub _ _).trans ((add_le_add bh bvP).trans (by norm_num))) (B := e₅₃ / 31) (by norm_num)
  rw [← sub_val fn] at en
  obtain ⟨fd, -, -⟩ := rn_add fvP fQ bvP bQ (by norm_num)
  have ed := rnd_two (v := val (v * P) + val Q)
    ((abs_add_le _ _).trans ((add_le_add bvP bQ).trans (by norm_num)))
  rw [← add_val fd] at ed
  set n := H - v * P
  set d := v * P + Q
  set nn : ℝ := -(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2)) - T * R * p with hnn
  set dd : ℝ := 1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) + T * R * p with hdd
  have dn : |val n - nn| ≤ e₅₃ * (132 / 1000) := by
    rw [show val n - nn = (val n - (val H - val (v * P))) +
      ((val H - -(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))) - (val (v * P) - T * R * p)) by rw [hnn]; ring]
    refine (abs_add_le _ _).trans ?_
    have a := abs_sub (val H - -(R ^ 2 * (1 / 3 + 1 / 105 * R ^ 2))) (val (v * P) - T * R * p)
    linarith only [a, en, dh, dvP]
  have ddd : |val d - dd| ≤ e₅₃ * (2103 / 1000) := by
    rw [show val d - dd = (val d - (val (v * P) + val Q)) +
      ((val Q - (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))) + (val (v * P) - T * R * p)) by rw [hdd]; ring]
    refine (abs_add_le _ _).trans ?_
    have a := abs_add_le (val Q - (1 + R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2))) (val (v * P) - T * R * p)
    linarith only [a, ed, dQ', dvP]
  have hD : 967 / 1000 + 1 / 1000 ≤ dd := by
    have h2 := (abs_le.1 (pm hTR bp)).1
    have h3 : 0 ≤ R ^ 2 * (3 / 7 + 1 / 105 * R ^ 2) := by positivity
    rw [hdd]; norm_num at h2 ⊢; linarith only [h2, h3]
  have hd1 : 967 / 1000 ≤ val d := by have := (abs_le.1 ddd).1; linarith only [this, hD]
  have hd0 : 0 < val d := by linarith only [hd1]
  have hG : |tqG T R| ≤ 326 / 10 ^ 4 := tq_G_le hT0 hT1 hR
  have hGd : tqG T R * dd = nn := by
    unfold tqG; rw [div_mul_cancel₀]; exact ne_of_gt (lt_of_lt_of_le (by norm_num) hD)
  have hnb : |val n| ≤ 34 / 1000 := by
    have h1 := abs_le_of_sub en
    have h2 := abs_sub (val H) (val (v * P))
    linarith only [h1, h2, bh, bvP]
  obtain ⟨fg, -, -⟩ := rn_div fn fd hnb (by linarith only [hd1]) (by norm_num)
  have hq1 : |val n / val d| ≤ 1 / 2 ^ 4 := by
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]; norm_num; linarith only [hnb, hd1]
  have eg := rnd_m 4 (by norm_num) hq1 (B := e₅₃ / 31) (by norm_num)
  rw [← div_val fd fg] at eg
  have key : |val n / val d - tqG T R| ≤ e₅₃ * (262 / 1000 - 1 / 31) := by
    rw [show val n / val d - tqG T R = ((val n - nn) - tqG T R * (val d - dd)) / val d by
      rw [eq_div_iff hd0.ne', sub_mul, div_mul_cancel₀ _ hd0.ne', mul_sub, hGd]; ring]
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    have a := abs_sub (val n - nn) (tqG T R * (val d - dd))
    have b := pm hG ddd
    norm_num [-abs_mul, -neg_add_rev] at b ⊢; linarith only [a, b, dn, hd1]
  have tot : |val (n / d) - tqG T R| ≤ e₅₃ * (262 / 1000) := by
    have := abs_add_le (val (n / d) - val n / val d) (val n / val d - tqG T R)
    rw [sub_add_sub_cancel] at this
    linarith only [this, eg, key]
  refine ⟨fg, tot, ?_⟩
  have := abs_le_of_sub tot
  linarith only [this, hG]

end Mathri.Sinh
