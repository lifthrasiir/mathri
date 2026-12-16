/-
Rounding errors of the FMA-free binary64 kernels of `atanf`, `asinf` and `acosf`:

* `nf_addB`: one rounded addition on inexact operands, as `Mathri.Atan.sq_mulB` for the product:
  each value carries an exact value `X`, a bound `|X| ≤ M` and an error bound `|x - X| ≤ E`, the
  side conditions numerals;
* `nf_t`: the last step `t = RN(u + RN(RN(u·w)·p))`, with `p` within `EP` of `P`, is within
  `C·u + 2^-190` of `u + u·w·P` for `0 ≤ u, w ≤ 1`: the error is relative to `u`.
-/
module

public import Mathri.F64.Err
public import Mathri.Atan.F64.P0.SqPoly

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- One rounded addition on inexact operands. -/
theorem nf_addB {a b : Binary64} {A B EA EB MA MB M E : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (ea : |val a - A| ≤ EA) (eb : |val b - B| ≤ EB) (hA : |A| ≤ MA) (hB : |B| ≤ MB)
    (hM : MA + MB ≤ M) (hE : EA + EB + (MA + EA + (MB + EB)) / 2 ^ 53 + 1 / 2 ^ 200 ≤ E)
    (hbig : MA + EA + (MB + EB) ≤ 2 ^ 60) :
    Fin64 (a + b) ∧ |val (a + b) - (A + B)| ≤ E ∧ |A + B| ≤ M := by
  have ha : |val a| ≤ MA + EA := by have := abs_le_of_sub ea; linarith only [this, hA]
  have hb : |val b| ≤ MB + EB := by have := abs_le_of_sub eb; linarith only [this, hB]
  obtain ⟨f, e, -⟩ := rn_add fa fb ha hb (hbig.trans (by norm_num))
  have e' := weaken_η e
  have hs : |val a + val b| ≤ MA + EA + (MB + EB) := (abs_add_le _ _).trans (add_le_add ha hb)
  refine ⟨f, ?_, ((abs_add_le _ _).trans (add_le_add hA hB)).trans hM⟩
  have h1 := abs_sub_le (val (a + b)) (val a + val b) (A + B)
  have h2 : |val a + val b - (A + B)| ≤ EA + EB := by
    rw [show val a + val b - (A + B) = (val a - A) + (val b - B) by ring]
    exact (abs_add_le _ _).trans (add_le_add ea eb)
  have k : 1 / 9007199254740992 * |val a + val b| ≤
      1 / 9007199254740992 * (MA + EA + (MB + EB)) :=
    mul_le_mul_of_nonneg_left hs (by norm_num)
  linarith only [h1, h2, e', k, hE]

/-- **The last step without FMA**: `RN(u + RN(RN(u·w)·p))` within `C·u + 2^-190` of `u + u·w·P`. -/
theorem nf_t {u w p : Binary64} {P EP MP C : ℝ} (fu : Fin64 u) (fw : Fin64 w) (fp : Fin64 p)
    (hu0 : 0 ≤ val u) (hu1 : val u ≤ 1) (hw0 : 0 ≤ val w) {Wm : ℝ} (hw1 : val w ≤ Wm)
    (hWm : Wm ≤ 1) (ep : |val p - P| ≤ EP) (hP : |P| ≤ MP) (hMP : MP + EP ≤ 1)
    (hC : ((Wm * (MP + EP) / 2 ^ 53 + Wm * EP) * (1 + 1 / 2 ^ 53) + Wm * MP / 2 ^ 53) *
        (1 + 1 / 2 ^ 53) + (1 + Wm * MP) / 2 ^ 53 ≤ C) :
    Fin64 (u + u * w * p) ∧
      |val (u + u * w * p) - (val u + val u * val w * P)| ≤ C * val u + 1 / 2 ^ 190 := by
  have hEP : 0 ≤ EP := (abs_nonneg _).trans ep
  have hMP0 : 0 ≤ MP := (abs_nonneg _).trans hP
  have hW0 : 0 ≤ Wm := hw0.trans hw1
  have bu : |val u| ≤ 1 := by rw [abs_of_nonneg hu0]; exact hu1
  have bw : |val w| ≤ 1 := by rw [abs_of_nonneg hw0]; exact hw1.trans hWm
  have bp : |val p| ≤ MP + EP := by have := abs_le_of_sub ep; linarith only [this, hP]
  -- `m = RN(u·w)`
  obtain ⟨fm, em, -⟩ := rn_mul fu fw bu bw (by norm_num)
  have em' := weaken_η em
  have huw0 : 0 ≤ val u * val w := mul_nonneg hu0 hw0
  have huw : val u * val w ≤ val u * Wm := mul_le_mul_of_nonneg_left hw1 hu0
  rw [abs_of_nonneg huw0] at em'
  have bm : |val (u * w)| ≤ 2 := by
    have := abs_le_of_sub em'
    have : val u * val w ≤ 1 := by nlinarith only [hu0, hu1, hw0, hw1, hWm]
    rw [abs_of_nonneg huw0] at *; linarith
  -- `r = RN(m·p)`
  obtain ⟨fr, er, -⟩ := rn_mul fm fp bm (bp.trans hMP) (by norm_num)
  have er' := weaken_η er
  -- `t = RN(u + r)`
  set m := val (u * w)
  set q := val p
  set X := val u * val w * P
  have hmX : |m * q - X| ≤ val u * (Wm * (MP + EP) / 2 ^ 53 + Wm * EP) + 1 / 2 ^ 200 := by
    have e : m * q - X = (m - val u * val w) * q + val u * val w * (q - P) := by ring
    rw [e]
    have k1 : |(m - val u * val w) * q| ≤
        (1 / 9007199254740992 * (val u * val w) + 1 / 2 ^ 200) * (MP + EP) := by
      rw [abs_mul]; exact mul_le_mul em' bp (abs_nonneg _) (by positivity)
    have k2 : |val u * val w * (q - P)| ≤ val u * val w * EP := by
      rw [abs_mul, abs_of_nonneg huw0]; exact mul_le_mul_of_nonneg_left ep huw0
    have k3 : val u * val w * (MP + EP) ≤ val u * Wm * (MP + EP) :=
      mul_le_mul_of_nonneg_right huw (by linarith only [hEP, hMP0])
    have k4 : val u * val w * EP ≤ val u * Wm * EP := mul_le_mul_of_nonneg_right huw hEP
    have := abs_add_le ((m - val u * val w) * q) (val u * val w * (q - P))
    have k5 : 1 / 2 ^ 200 * (MP + EP) ≤ 1 / 2 ^ 200 := by nlinarith only [hMP]
    nlinarith only [this, k1, k2, k3, k4, k5]
  have hX : |X| ≤ val u * (Wm * MP) := by
    rw [abs_mul, abs_of_nonneg huw0]
    have := mul_le_mul huw hP (abs_nonneg _) (by positivity)
    linarith only [this]
  set r := val (u * w * p)
  have hmq : |m * q| ≤ val u * (Wm * MP) + (val u * (Wm * (MP + EP) / 2 ^ 53 + Wm * EP) +
      1 / 2 ^ 200) := by
    have := abs_le_of_sub hmX; linarith only [this, hX]
  have hrX : |r - X| ≤ (val u * (Wm * (MP + EP) / 2 ^ 53 + Wm * EP) + 1 / 2 ^ 200) *
      (1 + 1 / 2 ^ 53) + val u * (Wm * MP) / 2 ^ 53 + 1 / 2 ^ 199 := by
    have := abs_sub_le r (m * q) X
    have k : 1 / 9007199254740992 * |m * q| ≤ 1 / 9007199254740992 *
        (val u * (Wm * MP) + (val u * (Wm * (MP + EP) / 2 ^ 53 + Wm * EP) + 1 / 2 ^ 200)) :=
      mul_le_mul_of_nonneg_left hmq (by norm_num)
    linarith only [this, er', k, hmX]
  have bu' : |val u| ≤ 1 := bu
  have br : |r| ≤ 4 := by
    have := abs_le_of_sub hrX
    have hWMP : Wm * MP ≤ 1 := by nlinarith only [hWm, hW0, hMP, hEP, hMP0]
    have hWE : Wm * (MP + EP) / 2 ^ 53 + Wm * EP ≤ 2 := by
      nlinarith only [hWm, hW0, hMP, hEP, hMP0]
    have k1 : val u * (Wm * MP) ≤ 1 := by
      have := mul_le_mul hu1 hWMP (by positivity) zero_le_one; linarith only [this]
    have k2 : val u * (Wm * (MP + EP) / 2 ^ 53 + Wm * EP) ≤ 2 := by
      have := mul_le_mul hu1 hWE (by positivity) zero_le_one; linarith only [this]
    have k3 : val u * (Wm * MP) / 2 ^ 53 ≤ 1 := by linarith only [k1]
    have k4 : (val u * (Wm * (MP + EP) / 2 ^ 53 + Wm * EP) + 1 / 2 ^ 200) * (1 + 1 / 2 ^ 53) ≤
        (2 + 1 / 2 ^ 200) * (1 + 1 / 2 ^ 53) :=
      mul_le_mul_of_nonneg_right (by linarith only [k2]) (by norm_num)
    linarith only [this, hX, k1, k3, k4]
  obtain ⟨ft, et, -⟩ := rn_add fu fr bu br (by norm_num)
  have et' := weaken_η et
  refine ⟨ft, ?_⟩
  set t := val (u + u * w * p)
  have hux : |val u + r| ≤ val u * (1 + Wm * MP) + |r - X| := by
    have := abs_add_le (val u) X
    have k := abs_sub_le (val u + r) (val u + X) 0
    rw [show val u + r - (val u + X) = r - X by ring, sub_zero, sub_zero] at k
    rw [abs_of_nonneg hu0] at this; nlinarith only [this, k, hX]
  have k := mul_le_mul_of_nonneg_left hux (show (0 : ℝ) ≤ 1 / 9007199254740992 by norm_num)
  have tri := abs_sub_le t (val u + r) (val u + X)
  rw [show val u + r - (val u + X) = r - X by ring] at tri
  have hC' : val u * (((Wm * (MP + EP) / 2 ^ 53 + Wm * EP) * (1 + 1 / 2 ^ 53) + Wm * MP / 2 ^ 53) *
      (1 + 1 / 2 ^ 53) + (1 + Wm * MP) / 2 ^ 53) ≤ val u * C := mul_le_mul_of_nonneg_left hC hu0
  nlinarith only [tri, et', k, hrX, hC', hu0]

end Mathri.Atan
