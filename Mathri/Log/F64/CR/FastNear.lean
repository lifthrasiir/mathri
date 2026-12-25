/-
A kernel value `h + l` of a fast path near `Y` (`KNear`), and what it gives without a rounding test:

* `KNear.faithful`: `RN(h + l)` is within one ulp of `Y`, the fast path of a `p0`;
* `KNear.nbr`: the ends of an interval version by the neighbour test (`Mathri.F64.NbrS`), with the width
  `e` of the rounding test taken off half a unit of `h`:

      w = half a unit of h's binade - e;  lo = h + (l - w);  hi = h + (l + w)

`e` is small but on the few inputs where `v²` is large, so the test fails on about 0.1% of the inputs.
`LFKNear.knear` gets `KNear` from the end of the logarithm's kernel (`Mathri.Log.F64.CR.FastEnd`).
-/
module

public import Mathri.Log.F64.CR.FastEnd
public import Mathri.F64.NbrS
public import Mathri.F64.Directed
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `h + l` near `Y`, within the width `e` less the rounding of `l ∓ e`. -/
structure KNear (h l e : Binary64) (Y : ℝ) : Prop where
  fh : Fin64 h
  fl : Fin64 l
  fe : Fin64 e
  h0 : 1 / 2 ^ 61 ≤ |val h|
  h1 : |val h| ≤ 1102
  hl : |val l| ≤ |val h| / 64
  e0 : 0 ≤ val e
  he : val e ≤ 1245 / 10000 / 2 ^ 53 * |val h|
  near : |val h + val l - Y| + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val e

theorem LFKNear.knear {h l e : Binary64} {cE B W M Y : ℝ} (k : LFKNear h l e cE B W M Y)
    (hM : 1 / 2 ^ 60 ≤ M) (hc : cE * W ≤ 1241 / 10000 * M) (hB : B * W ≤ M / 100) : KNear h l e Y := by
  obtain ⟨m1, m2⟩ := abs_le.1 k.hh
  have hl := k.hl
  have e2 := k.e2
  refine ⟨k.fh, k.fl, k.fe, by linarith only [m1, hM], k.hH, ?_, k.e0, ?_, k.near⟩
  · linarith only [hl, hB, m1, hM]
  · linarith only [e2, hc, m1, hM]

theorem KNear.neg {h l e : Binary64} {Y : ℝ} (k : KNear h l e Y) : KNear (-h) (-l) e (-Y) := by
  refine ⟨neg_fin k.fh, neg_fin k.fl, k.fe, ?_, ?_, ?_, k.e0, ?_, ?_⟩
  · rw [val_neg k.fh, abs_neg]; exact k.h0
  · rw [val_neg k.fh, abs_neg]; exact k.h1
  · rw [val_neg k.fh, val_neg k.fl, abs_neg, abs_neg]; exact k.hl
  · rw [val_neg k.fh, abs_neg]; exact k.he
  · rw [val_neg k.fh, val_neg k.fl, abs_neg (val l),
      show -val h + -val l - -Y = -(val h + val l - Y) by ring, abs_neg]
    exact k.near

/-- **`RN(h + l)` is faithful.** -/
theorem KNear.faithful {h l e : Binary64} {Y : ℝ} (k : KNear h l e Y) :
    Fin64 (h + l) ∧ |val (h + l) - Y| ≤ ulp Y := by
  have hl := k.hl
  have h1 := k.h1
  have hs := abs_add_le (val h) (val l)
  obtain ⟨f, v⟩ := add_ok k.fh k.fl (by
    have : |val h + val l| ≤ 2 ^ 12 := by linarith only [hs, hl, h1]
    exact this.trans (by norm_num))
  refine ⟨f, ?_⟩
  rw [v]
  refine Mathri.F64.faithful ?_
  have h2 := ulp_ge Y
  rw [zpow_neg] at h2
  norm_num at h2
  have a1 := abs_sub_abs_le_abs_sub (val h) (-val l)
  rw [abs_neg, sub_neg_eq_add] at a1
  have a2 := abs_sub_abs_le_abs_sub (val h + val l) Y
  have hn := k.near
  have he := k.he
  linarith only [h2, a1, a2, hn, he, hl, k.e0, abs_nonneg (val l), abs_nonneg (val h)]

/-! ## The neighbour test -/

/-- `53·2^52 + 4`: `nbrHalf` is then half a unit, less `2^-51` of it. -/
def wNbrK : BitVec 64 := 0x0350000000000004#64

/-- `w`: half a unit of `h`'s binade less `e`. -/
def kwid (h e : Binary64) : Binary64 := nbrHalf wNbrK h - e

/-- The ends. -/
def kends (h l e : Binary64) : Binary64 × Binary64 := (h + (l - kwid h e), h + (l + kwid h e))

/-- **The ends enclose strictly** where they pass the neighbour test. -/
theorem KNear.nbr {h l e : Binary64} {Y : ℝ} (k : KNear h l e Y)
    (ht : nbrOKS (kends h l e).1 (kends h l e).2) : EnclX (kends h l e).1 (kends h l e).2 Y := by
  obtain ⟨fW, i, vW, i1, i2⟩ := nbrHalf_spec (K := wNbrK) (D := 4) (by decide) (by norm_num) (by norm_num)
    k.fh (le_trans (by
      rw [show (1 : ℝ) / 2 ^ 61 = 2 ^ (-61 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)) k.h0)
  have h0 := k.h0
  have h1 := k.h1
  have hl := k.hl
  have e0 := k.e0
  have he := k.he
  have hn := k.near
  have nn := abs_nonneg (val h + val l - Y)
  have ln := abs_nonneg (val l)
  have hi := two_zpow_pos i
  push_cast at vW
  set I : ℝ := 2 ^ i with hI
  -- `w`
  have bW : |val (nbrHalf wNbrK h) - val e| ≤ I := by
    rw [vW, abs_le]; constructor <;> linarith only [he, i1, i2, e0, hi]
  obtain ⟨fw, vw⟩ := sub_ok fW k.fe (bW.trans (by linarith only [i1, h1]))
  have rw' := rn_err (val (nbrHalf wNbrK h) - val e)
  rw [← vw] at rw'
  change Fin64 (kwid h e) at fw
  change |val (kwid h e) - _| ≤ _ at rw'
  rw [vW] at rw' bW
  unfold kends at ht ⊢
  dsimp only at ht ⊢
  set w := kwid h e
  obtain ⟨w1, w2⟩ := abs_le.1 rw'
  have wn : |val w| ≤ I * (1 + 1 / 2 ^ 50) := by
    have := abs_sub_abs_le_abs_sub (val w) (I * (1 - 4 / 2 ^ 53) - val e)
    linarith only [this, rw', bW, i2, h0]
  have w0 := abs_nonneg (val w)
  -- the ends
  have b1 : |val l - val w| ≤ |val l| + |val w| := abs_sub _ _
  have b2 : |val l + val w| ≤ |val l| + |val w| := abs_add_le _ _
  have wl : |val l| + |val w| ≤ |val h| / 32 := by linarith only [hl, wn, i1, h0]
  obtain ⟨f1, v1⟩ := sub_ok k.fl fw (b1.trans (by linarith only [wl, h1]))
  obtain ⟨f2, v2⟩ := add_ok k.fl fw (b2.trans (by linarith only [wl, h1]))
  have r1 := rn_err (val l - val w)
  have r2 := rn_err (val l + val w)
  rw [← v1] at r1
  rw [← v2] at r2
  have c1 := abs_sub_abs_le_abs_sub (val (l - w)) (val l - val w)
  have c2 := abs_sub_abs_le_abs_sub (val (l + w)) (val l + val w)
  have g1 : |val (l - w)| ≤ |val h| / 16 := by linarith only [c1, r1, b1, wl, h0]
  have g2 : |val (l + w)| ≤ |val h| / 16 := by linarith only [c2, r2, b2, wl, h0]
  obtain ⟨F1, V1⟩ := add_ok k.fh f1 ((abs_add_le _ _).trans (by linarith only [g1, h1]))
  obtain ⟨F2, V2⟩ := add_ok k.fh f2 ((abs_add_le _ _).trans (by linarith only [g2, h1]))
  have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val (h + (l - w))| := by
    have m : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 70 := by
      rw [show (1 : ℝ) / 2 ^ 70 = 2 ^ (-70 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have r3 := rn_err (val h + val (l - w))
    rw [← V1] at r3
    have q1 := abs_sub_abs_le_abs_sub (val h) (-val (l - w))
    rw [abs_neg, sub_neg_eq_add] at q1
    have q2 := abs_sub_abs_le_abs_sub (val h + val (l - w)) (val (h + (l - w)))
    rw [abs_sub_comm] at q2
    have q3 := abs_add_le (val h) (val (l - w))
    exact m.trans (by linarith only [r3, q1, q2, q3, g1, h0])
  refine (nbrS_core (V := val h + val l) (w := val w) (e := |val h + val l - Y|) (i := i)
    (ε := (|val l| + |val w|) / 2 ^ 53 + 1 / 2 ^ 200) (δ := 1 - val w / I) F1 F2 hlo ht V1 V2 ?_ ?_ ?_ ?_
    le_rfl ?_).1
  · rw [show val h + val (l - w) - (val h + val l - val w) = val (l - w) - (val l - val w) by ring]
    linarith only [r1, b1]
  · rw [show val h + val (l + w) - (val h + val l + val w) = val (l + w) - (val l + val w) by ring]
    linarith only [r2, b2]
  · rw [← hI]; field_simp; ring
  · have : 3 / 4 ≤ val w / I := by
      rw [le_div_iff₀ hi]; linarith only [w1, bW, he, i2, h0, hi]
    linarith only [this]
  · rw [← hI, sub_mul, one_mul, div_mul_cancel₀ _ hi.ne']
    linarith only [w2, bW, wn, hn, hi, i2, h0, e0]

end Mathri.Log
