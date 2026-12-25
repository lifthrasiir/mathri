/-
Two more ends for the fast paths of the binary64 correctly rounded logarithms (`Mathri.Log.LFPre`),
besides the rounding test of `Mathri.Log.F64.CR.FastEnd`, on their head `h` and tail `l`
(`Mathri.Log.lfHL`), for a `v²` small against `s + t` (`hvv`):

* `lfHL_p0`: `RN(h + l)` is faithful, with no test: the `p0` programs;
* `lfHL_in`: the neighbour test (`Mathri.F64.NbrS`), for the interval programs. The width

      w = fma(-v², cE·2^-53, w0),   w0 = 2^i·(1 - 2^-10), 2^i half the unit of `h`

  is less than half a unit by the error of `h + l`, which is proportional to `v²` but for a small part:
  a fixed width would have to leave out the largest error, 6% of a unit next to `1`, on every input.
-/
module

public import Mathri.Log.F64.CR.FastEnd
public import Mathri.F64.NbrS
import Mathri.F64.Exact
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The budget of `LFPoly`, on real numbers. -/
private theorem budget {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) :
    0 ≤ (B : ℝ) ∧ (B : ℝ) ≤ 3 / 4 ∧ 0 ≤ (cE : ℝ) ∧ (cE : ℝ) ≤ 16 ∧
      52 / 10 * (B : ℝ) + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE := by
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, hκ⟩, hc1⟩, hc⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace hc1 := cast hc1; replace hc := cast hc
  replace hφ := cast hφ; replace hκ := cast hκ
  push_cast at hB0 hB1 hc1 hc hφ hκ
  exact ⟨by linarith only [hB0], hB1, by linarith only [hc, hB0, hφ, hκ], hc1, hc⟩

/-- `h + l` against `Y`, with everything in units of `M = |s + t|`. -/
private theorem hl_real {B S cE L W M h l Y st : ℝ} (hB0 : 0 ≤ B) (hB1 : B ≤ 3 / 4)
    (hc0 : 0 ≤ cE) (hS : 52 / 10 * B + S + 1 / 100 ≤ 99 / 100 * cE) (hL : L ≤ 24 / 10)
    (hW0 : 0 ≤ W) (hvv : W ≤ 17 / 1000 * (M * L)) (hcL : cE * L ≤ 52 / 10) (hM : M = |st|)
    (hM0 : 1 / 2 ^ 60 ≤ M) (rh : Rnd h st)
    (c1 : |h + l - Y| ≤ (41 / 10 * B + S) / 2 ^ 53 * W + (9 / 10 / 2 ^ 70 + 1 / 2 ^ 75) * M)
    (c2 : |l| ≤ 102 / 100 * B * W + M / 2 ^ 23) :
    cE * W ≤ 885 / 10000 * M ∧ 99 / 100 * M ≤ |h| ∧ |h| ≤ 1001 / 1000 * M ∧
      |l| ≤ 4 / 100 * M ∧ |h + l - Y| ≤ M / 2 ^ 56 ∧ 94 / 100 * M ≤ |Y| := by
  have hMp : 0 ≤ M := by linarith only [hM0]
  have k1 : cE * W ≤ 885 / 10000 * M := by
    have h1 := mul_le_mul_of_nonneg_left hvv hc0
    have h2 := mul_le_mul_of_nonneg_left hcL hMp
    linarith only [h1, h2, hMp]
  have hWM : W ≤ 41 / 1000 * M := by
    have := mul_le_mul_of_nonneg_left hL hMp
    linarith only [hvv, this, hMp]
  have k2 : B * W ≤ 3 / 4 * W := mul_le_mul_of_nonneg_right hB1 hW0
  have k3 : (41 / 10 * B + S) * W ≤ cE * W := by
    refine mul_le_mul_of_nonneg_right ?_ hW0
    linarith only [hS, hB0, hc0]
  have r1 := abs_sub_abs_le_abs_sub h st
  have r2 := abs_sub_abs_le_abs_sub st h
  rw [abs_sub_comm st h] at r2
  rw [Rnd, ← hM] at rh
  rw [← hM] at r1 r2
  have hl : |l| ≤ 4 / 100 * M := by linarith only [c2, k2, hWM, hMp]
  have hd : |h + l - Y| ≤ M / 2 ^ 56 := by linarith only [c1, k3, k1, hMp]
  have h1 : 99 / 100 * M ≤ |h| := by linarith only [r2, rh, hM0]
  refine ⟨k1, h1, by linarith only [r1, rh, hM0], hl, hd, ?_⟩
  have a1 := abs_sub_abs_le_abs_sub h (-(l - (h + l - Y)))
  have a2 := abs_sub l (h + l - Y)
  rw [abs_neg, show h - -(l - (h + l - Y)) = Y by ring] at a1
  linarith only [a1, a2, hl, hd, h1, hMp]

/-- **The faithful end.** -/
theorem lfHL_p0 {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} {L : ℝ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v s t a : Binary64} {Y : ℝ}
    (H : LFPre G κ v s t a Y) (hL : L ≤ 24 / 10) (hcL : cE * L ≤ 52 / 10)
    (hvv : val v * val v ≤ 17 / 1000 * (|val s + val t| * L)) :
    Fin64 ((lfHL P v s t a).1 + (lfHL P v s t a).2) ∧
      |val ((lfHL P v s t a).1 + (lfHL P v s t a).2) - Y| ≤ ulp Y := by
  obtain ⟨-, -, -, fh, rh, fl, c1, c2⟩ := lfHL_spec hP H
  obtain ⟨hB0, hB1, hc0, -, hS⟩ := budget hP
  rw [add_assoc (41 / 10 * (B : ℝ))] at c1
  obtain ⟨-, -, h2, hl, hd, hY⟩ := hl_real hB0 hB1 hc0 hS hL (mul_self_nonneg _) hvv hcL rfl H.hM0
    rh c1 c2
  have hM1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [H.hsb, H.htb])
  have f := add_fin fh fl (big64 (by
    have := abs_add_le (val (lfHL P v s t a).1) (val (lfHL P v s t a).2)
    linarith only [this, h2, hl, hM1]))
  refine ⟨f, ?_⟩
  rw [add_val f]
  refine faithful (hd.trans ?_)
  have hu := ulp_ge Y
  rw [zpow_neg] at hu
  norm_num at hu ⊢
  linarith only [hu, hY, abs_nonneg (val s + val t)]

/-! ## The neighbour test -/

/-- `53·2^52 + δ·2^53` for `δ = 2^-10`. -/
def wNbrL : BitVec 64 := 0x0350080000000000#64

/-- The width `w`. -/
def lfNbrW (P : LFWords) (v h : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-(v * v)) (d64 P.cE) (nbrHalf wNbrL h)

/-- The ends `h + (l - w)` and `h + (l + w)`. -/
noncomputable def lfNbr (P : LFWords) (v s t a : Binary64) : Binary64 × Binary64 :=
  let hl := lfHL P v s t a
  (hl.1 + (hl.2 - lfNbrW P v hl.1), hl.1 + (hl.2 + lfNbrW P v hl.1))

/-- The width, on real numbers, `q` half the unit of `h`. -/
private theorem width_real {B S cE W v2 M h l q w0 w : ℝ} (hB0 : 0 ≤ B)
    (hc0 : 0 ≤ cE) (hc1 : cE ≤ 16) (hS : 52 / 10 * B + S + 1 / 100 ≤ 99 / 100 * cE)
    (hW0 : 0 ≤ W) (hM0 : 1 / 2 ^ 60 ≤ M) (k1 : cE * W ≤ 885 / 10000 * M)
    (h1 : 99 / 100 * M ≤ |h|) (hq2 : |h| < q * 2 ^ 54) (rv : Rnd v2 W) (hw0 : w0 = q * (1 - 1 / 2 ^ 10))
    (rw' : Rnd w (-v2 * (cE / 2 ^ 53) + w0))
    (c2 : |l| ≤ 102 / 100 * B * W + M / 2 ^ 23) :
    3 / 4 * q ≤ w ∧ w ≤ q ∧
      (41 / 10 * B + S) / 2 ^ 53 * W + (9 / 10 / 2 ^ 70 + 1 / 2 ^ 75) * M +
        ((|l| + q) / 2 ^ 53 + 1 / 2 ^ 200) < q - w := by
  have hq0 : 1 / 2 ^ 115 ≤ q := by linarith only [hq2, h1, hM0]
  have hMq : M ≤ 102 / 100 * 2 ^ 54 * q := by linarith only [h1, hq2, hq0]
  rw [Rnd, abs_of_nonneg hW0] at rv
  obtain ⟨v1, v3⟩ := abs_le.1 rv
  have m1 := mul_le_mul_of_nonneg_left v1 hc0
  have m2 := mul_le_mul_of_nonneg_left v3 hc0
  have hcW : 0 ≤ cE * W := mul_nonneg hc0 hW0
  -- the exact width
  have x1 : -v2 * (cE / 2 ^ 53) + w0 ≤ q * (1 - 1 / 2 ^ 10) - (cE * W - cE * W / 2 ^ 53 - 16 / 2 ^ 200) /
      2 ^ 53 := by
    rw [hw0]; linarith only [m1, hc1]
  have x2 : q * (1 - 1 / 2 ^ 10) - (cE * W + cE * W / 2 ^ 53 + 16 / 2 ^ 200) / 2 ^ 53 ≤
      -v2 * (cE / 2 ^ 53) + w0 := by
    rw [hw0]; linarith only [m2, hc1]
  have x3 : |-v2 * (cE / 2 ^ 53) + w0| ≤ q := by
    rw [abs_le]; constructor <;> linarith only [x1, x2, hcW, k1, hMq, hq0]
  obtain ⟨y1, y2⟩ := abs_le.1 (rw'.abs_le x3).1
  refine ⟨by linarith only [y1, x2, k1, hMq, hq0], by linarith only [y2, x1, hcW, hq0, k1, hMq], ?_⟩
  have s1 : (41 / 10 * B + S + 102 / 100 * B) * W ≤ (99 / 100 * cE) * W := by
    refine mul_le_mul_of_nonneg_right ?_ hW0
    linarith only [hS, hB0]
  linarith only [s1, y2, x1, c2, hMq, hq0, hcW, k1]

set_option maxHeartbeats 1000000 in
/-- **The interval end**: when `lfNbr`'s ends pass the neighbour test, they enclose `Y` strictly. -/
theorem lfHL_in {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} {L : ℝ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v s t a : Binary64} {Y : ℝ}
    (H : LFPre G κ v s t a Y) (hL : L ≤ 24 / 10) (hcL : cE * L ≤ 52 / 10)
    (hvv : val v * val v ≤ 17 / 1000 * (|val s + val t| * L))
    (ht : nbrOKS (lfNbr P v s t a).1 (lfNbr P v s t a).2) :
    EnclX (lfNbr P v s t a).1 (lfNbr P v s t a).2 Y := by
  obtain ⟨fv2, rv2, hW1, fh, rh, fl, c1, c2⟩ := lfHL_spec hP H
  obtain ⟨hB0, hB1, hc0, hc1, hS⟩ := budget hP
  rw [add_assoc (41 / 10 * (B : ℝ))] at c1
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hM0 := H.hM0
  obtain ⟨k1, h1, h2, hl, -, -⟩ := hl_real hB0 hB1 hc0 hS hL hW0 hvv hcL rfl hM0 rh c1 c2
  have hM1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [H.hsb, H.htb])
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨fE, wE⟩ := of_decodes hd.2
  push_cast at wE
  unfold lfNbr at ht ⊢
  dsimp only at ht ⊢
  set h := (lfHL P v s t a).1
  set l := (lfHL P v s t a).2
  set M := |val s + val t|
  have h900 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val h| := by
    have : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-61 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num] at this
    exact this.trans (by linarith only [h1, hM0])
  obtain ⟨fw0, i, vw0, i1, i2⟩ := nbrHalf_spec (K := wNbrL) (D := 2 ^ 43) (by decide) (by norm_num)
    (by norm_num) fh h900
  have vw0' : val (nbrHalf wNbrL h) = 2 ^ i * (1 - 1 / 2 ^ 10) := by rw [vw0]; norm_num
  have hq := two_zpow_pos i
  have hv2 : |val (v * v)| ≤ 1 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  have hq9 : (2 : ℝ) ^ i ≤ 1 := by linarith only [i1, h2, hM1]
  obtain ⟨fw, rw'⟩ := lf_fma (A := 1) (B := 1) (C := 1) (neg_fin fv2) fE fw0
    (by rw [val_neg fv2, abs_neg]; exact hv2)
    (by rw [wE, abs_of_nonneg (by positivity)]; linarith only [hc1])
    (by rw [vw0', abs_of_nonneg (mul_nonneg hq.le (by norm_num))]; linarith only [hq9, hq])
    (by norm_num)
  rw [val_neg fv2, wE] at rw'
  obtain ⟨g1, g2, g3⟩ := width_real hB0 hc0 hc1 hS hW0 hM0 k1 h1 i2 rv2 vw0' rw' c2
  change 3 / 4 * (2 : ℝ) ^ i ≤ val (lfNbrW P v h) at g1
  change val (lfNbrW P v h) ≤ (2 : ℝ) ^ i at g2
  change _ < (2 : ℝ) ^ i - val (lfNbrW P v h) at g3
  change Fin64 (lfNbrW P v h) at fw
  set w := lfNbrW P v h
  have hw0 : 0 ≤ val w := by linarith only [g1, hq]
  -- the two tails
  have b1 : |val l - val w| ≤ |val l| + 2 ^ i := by
    have := abs_sub (val l) (val w); rw [abs_of_nonneg hw0] at this; linarith only [this, g2]
  have b2 : |val l + val w| ≤ |val l| + 2 ^ i := by
    have := abs_add_le (val l) (val w); rw [abs_of_nonneg hw0] at this; linarith only [this, g2]
  have b3 : |val l| + 2 ^ i ≤ 5 / 100 * M := by linarith only [hl, i1, h2, hM0]
  have big : ∀ {x : ℝ}, |x| ≤ 2 ^ 13 → |x| ≤ 2 ^ 64 := fun h => h.trans (by norm_num)
  obtain ⟨f1, v1⟩ := sub_ok fl fw (big (by linarith only [b1, b3, hM1]))
  obtain ⟨f2, v2⟩ := add_ok fl fw (big (by linarith only [b2, b3, hM1]))
  have r1 := rn_err (val l - val w)
  have r2 := rn_err (val l + val w)
  rw [← v1] at r1
  rw [← v2] at r2
  have d1 := abs_sub_abs_le_abs_sub (val (l - w)) (val l - val w)
  have d2 := abs_sub_abs_le_abs_sub (val (l + w)) (val l + val w)
  have t1 : |val (l - w)| ≤ 6 / 100 * M := by linarith only [d1, r1, b1, b3, hM0]
  have t2 : |val (l + w)| ≤ 6 / 100 * M := by linarith only [d2, r2, b2, b3, hM0]
  have n1 := abs_add_le (val h) (val (l - w))
  have n2 := abs_add_le (val h) (val (l + w))
  obtain ⟨e1, w1⟩ := add_ok fh f1 (big (by linarith only [n1, t1, h2, hM1]))
  obtain ⟨e2, w2⟩ := add_ok fh f2 (big (by linarith only [n2, t2, h2, hM1]))
  have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val (h + (l - w))| := by
    have r3 := rn_err (val h + val (l - w))
    rw [← w1] at r3
    have n3 := abs_sub_abs_le_abs_sub (val h + val (l - w)) (val (h + (l - w)))
    rw [abs_sub_comm] at n3
    have n4 := abs_sub_abs_le_abs_sub (val h) (-val (l - w))
    rw [abs_neg, sub_neg_eq_add] at n4
    have : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-61 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 61 by norm_num] at this
    exact this.trans (by linarith only [r3, n1, n3, n4, t1, h1, h2, hM0])
  refine (nbrS_core (i := i) (δ := 1 - val w / 2 ^ i) (V := val h + val l) (w := val w)
    (ε := (|val l| + 2 ^ i) / 2 ^ 53 + 1 / 2 ^ 200) e1 e2 hn ht w1 w2 ?_ ?_ ?_ ?_ c1 ?_).1
  · rw [show val h + val (l - w) - (val h + val l - val w) = val (l - w) - (val l - val w) by ring]
    linarith only [r1, b1]
  · rw [show val h + val (l + w) - (val h + val l + val w) = val (l + w) - (val l + val w) by ring]
    linarith only [r2, b2]
  · field_simp; ring
  · have : 3 / 4 ≤ val w / 2 ^ i := by rw [le_div_iff₀ hq]; exact g1
    linarith only [this]
  · rw [sub_mul, one_mul, div_mul_cancel₀ _ hq.ne']; exact g3

end Mathri.Log
