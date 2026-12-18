/-
The polynomial of the binary64 `exp2` program of every rounding mode (`Mathri.Exp2.anyTQ`,
`anynTQ`): `q`, with and without FMA, every operation rounded in the mode `m`, is within
`47·2^-60` of `(2^r - 1) + tr` for `|r| ≤ 2^-9` (`anyQ_round`, `anynQ_round`). Each rounding is
within `2u·|z| + 2η` (twice round-to-nearest's); `exp2_p0`'s bound holds all the same, the
polynomial's error (`p1Approx`, `45·2^-60`) dominating.
-/
module

public import Mathri.Exp2.F64.AnyMode.Fn
public import Mathri.Exp2.F64.AnyMode.Table
public import Mathri.Exp2.F64.P1.Table
public import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Obligations for the program of every mode: `exp2_p0`'s coefficients, `p1PolyOK`, and
`anyTabOK`. -/
structure AnyInst (W : E64Words) (T : List (BitVec 64)) (c1 c2 c3 c4 : ℚ) : Prop where
  dec : (decodes W.wC1 c1 && decodes W.wC2 c2 && decodes W.wC3 c3 && decodes W.wC4 c4) = true
  bnd : |c1| ≤ 6931472 / 10000000 ∧ |c2| ≤ 1 / 4 ∧ |c3| ≤ 1 / 16 ∧ |c4| ≤ 1 / 64
  tab : anyTabOK T = true
  poly : p1PolyOK c1 c2 c3 c4 = true

/-- A rounding in any mode, with numbers. -/
theorem weakM {x z : ℝ} (h : |x - z| ≤ 2 * u * |z| + 2 * η) :
    |x - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 199 := by
  have := η_le; rw [u_eq] at h; linarith

private theorem anyQ_real {r c1 c2 c3 c4 tr r2 a b p q : ℝ} (hr : |r| ≤ 1 / 512)
    (h1 : |c1| ≤ 6931472 / 10000000) (h2 : |c2| ≤ 1 / 4) (h3 : |c3| ≤ 1 / 16) (h4 : |c4| ≤ 1 / 64)
    (htr : |tr| ≤ 1 / 2 ^ 53)
    (er2 : |r2 - r * r| ≤ 1 / 4503599627370496 * |r * r| + 1 / 2 ^ 199)
    (ea : |a - (r * c4 + c3)| ≤ 1 / 4503599627370496 * |r * c4 + c3| + 1 / 2 ^ 199)
    (eb : |b - (r * c2 + c1)| ≤ 1 / 4503599627370496 * |r * c2 + c1| + 1 / 2 ^ 199)
    (ep : |p - (r2 * a + b)| ≤ 1 / 4503599627370496 * |r2 * a + b| + 1 / 2 ^ 199)
    (eq : |q - (r * p + tr)| ≤ 1 / 4503599627370496 * |r * p + tr| + 1 / 2 ^ 199) :
    |q - (r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) + tr)| ≤ 2 / 2 ^ 60 := by
  have hrr : |r * r| ≤ 1 / 512 * (1 / 512) := pm hr hr
  have er2' : |r2 - r * r| ≤ 1 / 2 ^ 69 := by
    have := mul_le_mul_of_nonneg_left hrr (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [er2, this]
  have hr2 : |r2| ≤ 1 / 260000 := by have := abs_le_of_sub er2'; linarith only [this, hrr]
  have hA : |r * c4 + c3| ≤ 1 / 512 * (1 / 64) + 1 / 16 :=
    (abs_add_le _ _).trans (add_le_add (pm hr h4) h3)
  have ea' : |a - (r * c4 + c3)| ≤ 1 / 2 ^ 55 := by
    have := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ea, this]
  have ha : |a| ≤ 1 / 15 := by have := abs_le_of_sub ea'; linarith only [this, hA]
  have hB : |r * c2 + c1| ≤ 1 / 512 * (1 / 4) + 6931472 / 10000000 :=
    (abs_add_le _ _).trans (add_le_add (pm hr h2) h1)
  have eb' : |b - (r * c2 + c1)| ≤ 7 / 10 / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [eb, this]
  have hb : |b| ≤ 7 / 10 := by have := abs_le_of_sub eb'; linarith only [this, hB]
  have hP : |r2 * a + b| ≤ 1 / 260000 * (1 / 15) + 7 / 10 :=
    (abs_add_le _ _).trans (add_le_add (pm hr2 ha) hb)
  have ep' : |p - (r2 * a + b)| ≤ 71 / 100 / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [ep, this]
  have hp : |p| ≤ 71 / 100 := by have := abs_le_of_sub ep'; linarith only [this, hP]
  have hQ : |r * p + tr| ≤ 1 / 512 * (71 / 100) + 1 / 2 ^ 53 :=
    (abs_add_le _ _).trans (add_le_add (pm hr hp) htr)
  have eq' : |q - (r * p + tr)| ≤ 145 / 100 / 2 ^ 62 := by
    have := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    linarith only [eq, this]
  have m1 := pm er2' ha
  have m2 := pm hrr ea'
  have eP : |p - (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3)| ≤
      71 / 100 / 2 ^ 52 + 1 / 2 ^ 69 * (1 / 15) + 1 / 512 * (1 / 512) * (1 / 2 ^ 55) +
        7 / 10 / 2 ^ 52 := by
    have e : p - (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) =
        (p - (r2 * a + b)) + (r2 - r * r) * a + (r * r) * (a - (r * c4 + c3)) +
          (b - (r * c2 + c1)) := by
      ring
    rw [e]
    have a1 := abs_add_le ((p - (r2 * a + b)) + (r2 - r * r) * a + (r * r) * (a - (r * c4 + c3)))
      (b - (r * c2 + c1))
    have a2 := abs_add_le ((p - (r2 * a + b)) + (r2 - r * r) * a) ((r * r) * (a - (r * c4 + c3)))
    have a3 := abs_add_le (p - (r2 * a + b)) ((r2 - r * r) * a)
    linarith only [a1, a2, a3, ep', m1, m2, eb']
  have m3 := pm hr eP
  have e : q - (r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) + tr) =
      (q - (r * p + tr)) + r * (p - (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [eq', m3]

private theorem anynQ_real {r c1 c2 c3 c4 tr m1 r2 a3 b c d e p q : ℝ} (hr : |r| ≤ 1 / 512)
    (h1 : |c1| ≤ 6931472 / 10000000) (h2 : |c2| ≤ 1 / 4) (h3 : |c3| ≤ 1 / 16) (h4 : |c4| ≤ 1 / 64)
    (htr : |tr| ≤ 1 / 2 ^ 53)
    (em1 : |m1 - r * c1| ≤ 1 / 4503599627370496 * |r * c1| + 1 / 2 ^ 199)
    (er2 : |r2 - r * r| ≤ 1 / 4503599627370496 * |r * r| + 1 / 2 ^ 199)
    (ea3 : |a3 - r * c3| ≤ 1 / 4503599627370496 * |r * c3| + 1 / 2 ^ 199)
    (eb : |b - (c2 + a3)| ≤ 1 / 4503599627370496 * |c2 + a3| + 1 / 2 ^ 199)
    (ec : |c - r2 * c4| ≤ 1 / 4503599627370496 * |r2 * c4| + 1 / 2 ^ 199)
    (ed : |d - (b + c)| ≤ 1 / 4503599627370496 * |b + c| + 1 / 2 ^ 199)
    (ee : |e - r2 * d| ≤ 1 / 4503599627370496 * |r2 * d| + 1 / 2 ^ 199)
    (ep : |p - (m1 + e)| ≤ 1 / 4503599627370496 * |m1 + e| + 1 / 2 ^ 199)
    (eq : |q - (p + tr)| ≤ 1 / 4503599627370496 * |p + tr| + 1 / 2 ^ 199) :
    |q - (r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) + tr)| ≤ 2 / 2 ^ 60 := by
  have E0 : (0 : ℝ) ≤ 1 / 4503599627370496 := by norm_num
  have hrc1 : |r * c1| ≤ 1 / 512 * (6931472 / 10000000) := pm hr h1
  have em1' : |m1 - r * c1| ≤ 1 / 512 * (6931472 / 10000000) / 4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hrc1 E0; linarith only [em1, this]
  have hm1 : |m1| ≤ 1 / 512 * (6931472 / 10000000) + 1 / 2 ^ 60 := by
    have := abs_le_of_sub em1'; linarith only [this, hrc1]
  have hrr : |r * r| ≤ 1 / 512 * (1 / 512) := pm hr hr
  have er2' : |r2 - r * r| ≤ 1 / 2 ^ 69 := by
    have := mul_le_mul_of_nonneg_left hrr E0; linarith only [er2, this]
  have hr2 : |r2| ≤ 1 / 260000 := by have := abs_le_of_sub er2'; linarith only [this, hrr]
  have hrc3 : |r * c3| ≤ 1 / 512 * (1 / 16) := pm hr h3
  have ea3' : |a3 - r * c3| ≤ 1 / 2 ^ 60 := by
    have := mul_le_mul_of_nonneg_left hrc3 E0; linarith only [ea3, this]
  have ha3 : |a3| ≤ 1 / 8000 := by have := abs_le_of_sub ea3'; linarith only [this, hrc3]
  have hB : |c2 + a3| ≤ 1 / 4 + 1 / 8000 := (abs_add_le _ _).trans (add_le_add h2 ha3)
  have eb' : |b - (c2 + a3)| ≤ 1 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hB E0; linarith only [eb, this]
  have hb : |b| ≤ 1 / 4 + 1 / 4000 := by have := abs_le_of_sub eb'; linarith only [this, hB]
  have hrc4 : |r2 * c4| ≤ 1 / 260000 * (1 / 64) := pm hr2 h4
  have ec' : |c - r2 * c4| ≤ 1 / 2 ^ 70 := by
    have := mul_le_mul_of_nonneg_left hrc4 E0; linarith only [ec, this]
  have hc : |c| ≤ 1 / 16000000 := by have := abs_le_of_sub ec'; linarith only [this, hrc4]
  have hD : |b + c| ≤ 1 / 4 + 1 / 4000 + 1 / 16000000 := (abs_add_le _ _).trans (add_le_add hb hc)
  have ed' : |d - (b + c)| ≤ 1 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hD E0; linarith only [ed, this]
  have hd : |d| ≤ 1 / 3 := by have := abs_le_of_sub ed'; linarith only [this, hD]
  have hrd : |r2 * d| ≤ 1 / 260000 * (1 / 3) := pm hr2 hd
  have ee' : |e - r2 * d| ≤ 1 / 2 ^ 70 := by
    have := mul_le_mul_of_nonneg_left hrd E0; linarith only [ee, this]
  have he : |e| ≤ 1 / 700000 := by have := abs_le_of_sub ee'; linarith only [this, hrd]
  have hP : |m1 + e| ≤ 1 / 512 * (6931472 / 10000000) + 1 / 2 ^ 60 + 1 / 700000 :=
    (abs_add_le _ _).trans (add_le_add hm1 he)
  have ep' : |p - (m1 + e)| ≤ (1 / 512 * (6931472 / 10000000) + 1 / 2 ^ 60 + 1 / 700000) /
      4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hP E0; linarith only [ep, this]
  have hp : |p| ≤ 1 / 700 := by have := abs_le_of_sub ep'; linarith only [this, hP]
  have hQ : |p + tr| ≤ 1 / 700 + 1 / 2 ^ 53 := (abs_add_le _ _).trans (add_le_add hp htr)
  have eq' : |q - (p + tr)| ≤ (1 / 700 + 1 / 2 ^ 53) / 4503599627370496 + 1 / 2 ^ 199 := by
    have := mul_le_mul_of_nonneg_left hQ E0; linarith only [eq, this]
  -- `d` against `c2 + r·c3 + r²·c4`
  have m4 := pm hrr (show |c4| ≤ 1 / 64 from h4)
  have m5 := pm er2' h4
  have eD : |d - (c2 + c3 * r + c4 * (r * r))| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 53 + 1 / 2 ^ 60 +
      1 / 2 ^ 70 + 1 / 2 ^ 69 * (1 / 64) := by
    have ex : d - (c2 + c3 * r + c4 * (r * r)) = (d - (b + c)) + (b - (c2 + a3)) + (a3 - r * c3) +
        (c - r2 * c4) + (r2 - r * r) * c4 := by ring
    rw [ex]
    have a1 := abs_add_le ((d - (b + c)) + (b - (c2 + a3)) + (a3 - r * c3) + (c - r2 * c4))
      ((r2 - r * r) * c4)
    have a2 := abs_add_le ((d - (b + c)) + (b - (c2 + a3)) + (a3 - r * c3)) (c - r2 * c4)
    have a3' := abs_add_le ((d - (b + c)) + (b - (c2 + a3))) (a3 - r * c3)
    have a4 := abs_add_le (d - (b + c)) (b - (c2 + a3))
    linarith only [a1, a2, a3', a4, ed', eb', ea3', ec', m5]
  have m6 := pm er2' hd
  have m7 := pm hrr eD
  have eE : |e - r * r * (c2 + c3 * r + c4 * (r * r))| ≤ 1 / 2 ^ 70 + 1 / 2 ^ 69 * (1 / 3) +
      1 / 512 * (1 / 512) * (1 / 2 ^ 53 + 1 / 2 ^ 53 + 1 / 2 ^ 60 + 1 / 2 ^ 70 +
        1 / 2 ^ 69 * (1 / 64)) := by
    have ex : e - r * r * (c2 + c3 * r + c4 * (r * r)) = (e - r2 * d) + (r2 - r * r) * d +
        (r * r) * (d - (c2 + c3 * r + c4 * (r * r))) := by ring
    rw [ex]
    have a1 := abs_add_le ((e - r2 * d) + (r2 - r * r) * d) ((r * r) * (d - (c2 + c3 * r + c4 * (r * r))))
    have a2 := abs_add_le (e - r2 * d) ((r2 - r * r) * d)
    linarith only [a1, a2, ee', m6, m7]
  have ex : q - (r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) + tr) = (q - (p + tr)) +
      (p - (m1 + e)) + (m1 - r * c1) + (e - r * r * (c2 + c3 * r + c4 * (r * r))) := by ring
  rw [ex]
  have a1 := abs_add_le ((q - (p + tr)) + (p - (m1 + e)) + (m1 - r * c1))
    (e - r * r * (c2 + c3 * r + c4 * (r * r)))
  have a2 := abs_add_le ((q - (p + tr)) + (p - (m1 + e))) (m1 - r * c1)
  have a3' := abs_add_le (q - (p + tr)) (p - (m1 + e))
  linarith only [a1, a2, a3', eq', ep', em1', eE]

private theorem anyCoeffs {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : AnyInst W T c1 c2 c3 c4) :
    Fin64 (d64 W.wC1) ∧ Fin64 (d64 W.wC2) ∧ Fin64 (d64 W.wC3) ∧ Fin64 (d64 W.wC4) ∧
      val (d64 W.wC1) = c1 ∧ val (d64 W.wC2) = c2 ∧ val (d64 W.wC3) = c3 ∧ val (d64 W.wC4) = c4 ∧
      |(c1 : ℝ)| ≤ 6931472 / 10000000 ∧ |(c2 : ℝ)| ≤ 1 / 4 ∧ |(c3 : ℝ)| ≤ 1 / 16 ∧
      |(c4 : ℝ)| ≤ 1 / 64 := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  refine ⟨f1, f2, f3, f4, v1, v2, v3, v4, ?_, ?_, ?_, ?_⟩
  · have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  · have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this

set_option maxHeartbeats 1000000 in
/-- `q = fma(r, anyPF W m r, tr)` against `(2^r - 1) + tr`, in any mode. -/
theorem anyQ_round {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : AnyInst W T c1 c2 c3 c4) (m : Mode) {r tr : Binary64} (hrf : Fin64 r)
    (hr : |val r| ≤ 1 / 512) (htrf : Fin64 tr) (htr : |val tr| ≤ 1 / 2 ^ 53) :
    Fin64 (ExecFloat.Binary.fma r (anyPF W m r) tr m) ∧
      |val (ExecFloat.Binary.fma r (anyPF W m r) tr m) - (((2 : ℝ) ^ val r - 1) + val tr)| ≤
        47 / 2 ^ 60 := by
  obtain ⟨f1, f2, f3, f4, v1, v2, v3, v4, r1, r2, r3, r4⟩ := anyCoeffs hI
  have b1 : |val (d64 W.wC1)| ≤ 6931472 / 10000000 := by rw [v1]; exact r1
  have b2 : |val (d64 W.wC2)| ≤ 1 / 4 := by rw [v2]; exact r2
  have b3 : |val (d64 W.wC3)| ≤ 1 / 16 := by rw [v3]; exact r3
  have b4 : |val (d64 W.wC4)| ≤ 1 / 64 := by rw [v4]; exact r4
  obtain ⟨gr2, er2, ar2⟩ := rm_mul m hrf hrf hr hr (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rm_fma m hrf f4 f3 hr b4 b3 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rm_fma m hrf f2 f1 hr b2 b1 (by norm_num)
  obtain ⟨gp, ep, ap⟩ := rm_fma m gr2 ga gb ar2 aa ab (by norm_num)
  obtain ⟨gq, eq, -⟩ := rm_fma m hrf gp htrf hr ap htr (by norm_num)
  rw [v4, v3] at ea; rw [v2, v1] at eb
  have hR := anyQ_real hr r1 r2 r3 r4 htr (weakM er2) (weakM ea) (weakM eb) (weakM ep) (weakM eq)
  have hA := p1Approx hI.poly hr
  refine ⟨gq, ?_⟩
  unfold anyPF
  set q := ExecFloat.Binary.fma r (ExecFloat.Binary.fma (ExecFloat.Binary.mul r r m)
    (ExecFloat.Binary.fma r (d64 W.wC4) (d64 W.wC3) m) (ExecFloat.Binary.fma r (d64 W.wC2) (d64 W.wC1) m) m)
    tr m
  have e : val q - (((2 : ℝ) ^ val r - 1) + val tr) =
      (val q - (val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3) + val tr)) +
      (val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3) - ((2 : ℝ) ^ val r - 1)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [hR, hA]

set_option maxHeartbeats 1000000 in
/-- `q = anynPF W m r + tr` (without FMA) against `(2^r - 1) + tr`, in any mode. -/
theorem anynQ_round {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : AnyInst W T c1 c2 c3 c4) (m : Mode) {r tr : Binary64} (hrf : Fin64 r)
    (hr : |val r| ≤ 1 / 512) (htrf : Fin64 tr) (htr : |val tr| ≤ 1 / 2 ^ 53) :
    Fin64 (ExecFloat.Binary.add (anynPF W m r) tr m) ∧
      |val (ExecFloat.Binary.add (anynPF W m r) tr m) - (((2 : ℝ) ^ val r - 1) + val tr)| ≤
        47 / 2 ^ 60 := by
  obtain ⟨f1, f2, f3, f4, v1, v2, v3, v4, r1, r2, r3, r4⟩ := anyCoeffs hI
  have b1 : |val (d64 W.wC1)| ≤ 1 := by rw [v1]; linarith only [r1]
  have b2 : |val (d64 W.wC2)| ≤ 1 := by rw [v2]; linarith only [r2]
  have b3 : |val (d64 W.wC3)| ≤ 1 := by rw [v3]; linarith only [r3]
  have b4 : |val (d64 W.wC4)| ≤ 1 := by rw [v4]; linarith only [r4]
  have hr1 : |val r| ≤ 1 := hr.trans (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rm_mul m hrf f1 hr1 b1 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rm_mul m hrf hrf hr1 hr1 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rm_mul m hrf f3 hr1 b3 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rm_add m f2 g3 b2 a3 (by norm_num)
  obtain ⟨gc, ec, ac⟩ := rm_mul m g2 f4 a2 b4 (by norm_num)
  obtain ⟨gd, ed, ad⟩ := rm_add m gb gc ab ac (by norm_num)
  obtain ⟨ge, ee, ae⟩ := rm_mul m g2 gd a2 ad (by norm_num)
  obtain ⟨gp, ep, ap⟩ := rm_add m g1 ge a1 ae (by norm_num)
  obtain ⟨gq, eq, -⟩ := rm_add m gp htrf ap (htr.trans (by norm_num : (1 : ℝ) / 2 ^ 53 ≤ 1))
    (by norm_num)
  rw [v1] at e1; rw [v3] at e3; rw [v2] at eb; rw [v4] at ec
  have hR := anynQ_real (p := val (anynPF W m r)) (q := val (ExecFloat.Binary.add (anynPF W m r) tr m))
    hr r1 r2 r3 r4 htr (weakM e1) (weakM e2) (weakM e3) (weakM eb) (weakM ec)
    (weakM ed) (weakM ee) (weakM ep) (weakM eq)
  have hA := p1Approx hI.poly hr
  refine ⟨gq, ?_⟩
  set q := ExecFloat.Binary.add (anynPF W m r) tr m
  have e : val q - (((2 : ℝ) ^ val r - 1) + val tr) =
      (val q - (val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3) + val tr)) +
      (val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3) - ((2 : ℝ) ^ val r - 1)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [hR, hA]

end Mathri.Exp2
