/-
The polynomial of the CellPoly logarithm in any rounding mode: Estrin's scheme (`cpPolyM`) within
`|r|/2^56` of `cpPolyR` for `|r| ≤ 1/127` (`cpPolyM_err`), and `s = r + q` within `2.1·|r|/2^52`
of `log(1 + r)` on the polynomial's interval (`cpS_err`).

The inner sum `S = (pa + r²·pb) + r⁴·pc` is bounded absolutely (`2^-50`, every operation one
rounding of at most `2^-52` relatively, `Mathri.Asinh.addA`, `mulA`); `q = r²·S` then errs by
at most `r²·2^-49.6`.
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Poly
public import Mathri.Asinh.F32.CR.CellPoly.Fn
public import Mathri.Asinh.F32.AnyMode.Ops

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `a + r·b` for `|a|, |b| ≤ 1` and `|r| ≤ 1/127`: within `2^-51.9` of the exact value, at most
`1 + 1/127`. -/
private theorem cp_lin (m : Mode) {r a b : Binary64} (fr : Fin64 r) (fa : Fin64 a) (fb : Fin64 b)
    (hr : |val r| ≤ 1 / 127) (ha : |val a| ≤ 1) (hb : |val b| ≤ 1) :
    Fin64 (add64M m a (mul64M m r b)) ∧
      |val (add64M m a (mul64M m r b)) - (val a + val r * val b)| ≤ 102 / 100 / 2 ^ 52 ∧
      |val a + val r * val b| ≤ 1 + 1 / 127 := by
  have hrb : |val r * val b| ≤ 1 / 127 * 1 := pm hr hb
  obtain ⟨f1, e1⟩ := mulA m fr fb (ex0 r) hr (ex0 b) hb (S := 1 / 127) (by norm_num) (by norm_num)
  obtain ⟨f2, e2⟩ := addA m fa f1 (ex0 a) e1 (S := 1 + 1 / 127 + 1 / 2 ^ 50) (by
    norm_num at hrb e1 ⊢; linarith only [ha, hrb]) (by norm_num)
  refine ⟨f2, ?_, ?_⟩
  · norm_num at e2 ⊢; linarith only [e2]
  · have := abs_add_le (val a) (val r * val b); linarith only [this, ha, hrb]

/-- **Estrin's scheme in any mode.** -/
theorem cpPolyM_err (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hc : (Fin64 (f64w W.wC2) ∧ val (f64w W.wC2) = c2 ∧ |(c2 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC3) ∧ val (f64w W.wC3) = c3 ∧ |(c3 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC4) ∧ val (f64w W.wC4) = c4 ∧ |(c4 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC5) ∧ val (f64w W.wC5) = c5 ∧ |(c5 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC6) ∧ val (f64w W.wC6) = c6 ∧ |(c6 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC7) ∧ val (f64w W.wC7) = c7 ∧ |(c7 : ℝ)| ≤ 1))
    {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 1 / 127) :
    Fin64 (cpPolyM m W r) ∧
      |val (cpPolyM m W r) - cpPolyR c2 c3 c4 c5 c6 c7 (val r)| ≤ |val r| / 2 ^ 56 + 1 / 2 ^ 995 := by
  obtain ⟨⟨f2, v2, b2⟩, ⟨f3, v3, b3⟩, ⟨f4, v4, b4⟩, ⟨f5, v5, b5⟩, ⟨f6, v6, b6⟩, ⟨f7, v7, b7⟩⟩ := hc
  rw [← v2] at b2; rw [← v3] at b3; rw [← v4] at b4; rw [← v5] at b5; rw [← v6] at b6
  rw [← v7] at b7
  set R := val r with hRd
  have hR0 : 0 ≤ |R| := abs_nonneg R
  -- `r² ≈ R²`, relatively and absolutely
  have hRR : |R * R| ≤ 1 / 127 * (1 / 127) := pm hr hr
  have hsq : |R * R| = |R| * |R| := abs_mul R R
  have hsq1 : |R| * |R| ≤ |R| / 127 := by
    have := mul_le_mul_of_nonneg_left hr hR0; linarith only [this]
  obtain ⟨fr2, er2, -⟩ := mulS m fr fr (S := |R * R|) le_rfl (by linarith only [hRR])
  set r2 := mul64M m r r
  have hRRb : |R * R| ≤ 1 / 2 ^ 13 := hRR.trans (by norm_num)
  have er2' : |val r2 - R * R| ≤ 1 / 2 ^ 60 := by
    norm_num at hRR er2 ⊢; linarith only [hRR, er2]
  -- `r⁴ ≈ R⁴`
  obtain ⟨fr4, er4⟩ := mulA m fr2 fr2 er2' hRRb er2' hRRb (S := 1 / 2 ^ 25) (by norm_num)
    (by norm_num)
  set r4 := mul64M m r2 r2
  have er4' : |val r4 - R * R * (R * R)| ≤ 1 / 2 ^ 70 := by norm_num at er4 ⊢; linarith only [er4]
  have hR4 : |R * R * (R * R)| ≤ 1 / 2 ^ 13 * (1 / 2 ^ 13) := pm hRRb hRRb
  -- the three linear parts
  obtain ⟨fpa, epa, hpa⟩ := cp_lin m fr f2 f3 hr b2 b3
  obtain ⟨fpb, epb, hpb⟩ := cp_lin m fr f4 f5 hr b4 b5
  obtain ⟨fpc, epc, hpc⟩ := cp_lin m fr f6 f7 hr b6 b7
  set pa := add64M m (f64w W.wC2) (mul64M m r (f64w W.wC3))
  set pb := add64M m (f64w W.wC4) (mul64M m r (f64w W.wC5))
  set pc := add64M m (f64w W.wC6) (mul64M m r (f64w W.wC7))
  set A := val (f64w W.wC2) + R * val (f64w W.wC3)
  set B := val (f64w W.wC4) + R * val (f64w W.wC5)
  set C := val (f64w W.wC6) + R * val (f64w W.wC7)
  -- `r²·pb ≈ R²·B`, `r⁴·pc ≈ R⁴·C` (absolutely)
  obtain ⟨fm1, em1⟩ := mulA m fr2 fpb er2' hRRb epb hpb (S := 1 / 2 ^ 12) (by norm_num)
    (by norm_num)
  set m1 := mul64M m r2 pb
  obtain ⟨fm2, em2⟩ := mulA m fr4 fpc er4' hR4 epc hpc (S := 1 / 2 ^ 25) (by norm_num)
    (by norm_num)
  set m2 := mul64M m r4 pc
  have hm1 : |R * R * B| ≤ 1 / 2 ^ 13 * (1 + 1 / 127) := pm hRRb hpb
  have hm2 : |R * R * (R * R) * C| ≤ 1 / 2 ^ 13 * (1 / 2 ^ 13) * (1 + 1 / 127) := pm hR4 hpc
  -- the sums
  obtain ⟨ft1, et1⟩ := addA m fpa fm1 epa em1 (S := 102 / 100) (by
    norm_num at hpa hm1 em1 ⊢; linarith only [hpa, hm1]) (by norm_num)
  set t1 := add64M m pa m1
  obtain ⟨fS, eS⟩ := addA m ft1 fm2 et1 em2 (S := 103 / 100) (by
    have := abs_add_le A (R * R * B)
    norm_num at hpa hm1 hm2 em1 em2 this ⊢; linarith only [hpa, hm1, hm2, this]) (by norm_num)
  set Sv := add64M m t1 m2
  set Sx := A + R * R * B + R * R * (R * R) * C
  have eS' : |val Sv - Sx| ≤ 4 / 2 ^ 52 := by
    norm_num at em1 em2 eS ⊢; linarith only [em1, em2, eS]
  have hSx : |Sx| ≤ 102 / 100 := by
    have := abs_add_le (A + R * R * B) (R * R * (R * R) * C)
    have := abs_add_le A (R * R * B)
    linarith
  have hSv : |val Sv| ≤ 103 / 100 := by
    have := abs_le_of_sub eS'; norm_num at this ⊢; linarith only [this, hSx]
  -- `q = r²·S`, relative to `R²`
  have hr2a : |val r2| ≤ |R| * |R| * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000 := by
    have := abs_le_of_sub er2; rw [hsq] at this; linarith only [this]
  obtain ⟨fq, eq, -⟩ := mulS m fr2 fS (S := (|R| * |R| * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000) *
    (103 / 100)) ((pm hr2a hSv)) (by
      have : |R| * |R| ≤ 1 := by linarith only [hsq1, hr]
      nlinarith only [this])
  have hdiff : |val r2 * val Sv - R * R * Sx| ≤
      (|R| * |R| / 2 ^ 52 + 1 / 2 ^ 1000) * (103 / 100) + |R| * |R| * (4 / 2 ^ 52) := by
    have e1 : |val r2 - R * R| ≤ |R| * |R| / 2 ^ 52 + 1 / 2 ^ 1000 := by
      rw [hsq] at er2; exact er2
    have := err_mul e1 eS' (le_of_eq hsq) hSv
    linarith only [this]
  refine ⟨fq, ?_⟩
  have hpoly : cpPolyR c2 c3 c4 c5 c6 c7 R = R * R * Sx := by
    simp only [Sx, A, B, C, cpPolyR, v2, v3, v4, v5, v6, v7]; ring
  have hdef : cpPolyM m W r = mul64M m r2 Sv := rfl
  rw [hdef, hpoly]
  have k := abs_sub_le (val (mul64M m r2 Sv)) (val r2 * val Sv) (R * R * Sx)
  have eq' : |val (mul64M m r2 Sv) - val r2 * val Sv| ≤
      (|R| * |R| * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000) * (103 / 100) / 2 ^ 52 + 1 / 2 ^ 1000 := eq
  linarith only [eq', hdiff, k, hsq1, hR0]

/-- `|log(1 + R) - R| ≤ R²·127/126` for `|R| ≤ 1/127`. -/
private theorem cp_log_sub {R : ℝ} (hr : |R| ≤ 1 / 127) :
    |Real.log (1 + R) - R| ≤ |R| * |R| * (127 / 126) := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -R) (by rw [abs_neg]; linarith only [hr]) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_neg,
    sub_neg_eq_add] at h
  rw [show Real.log (1 + R) - R = -R + Real.log (1 + R) by ring]
  refine h.trans ?_
  have hR0 := abs_nonneg R
  rw [div_le_iff₀ (by linarith only [hr]), sq]
  have : |R| * |R| * |R| ≤ |R| * |R| * (1 / 127) := mul_le_mul_of_nonneg_left hr (by positivity)
  nlinarith only [this]

/-- **`s = r + q` in any mode**: within `2.1·|r|/2^52` of `log(1 + r)`. -/
theorem cpS_err (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hc : (Fin64 (f64w W.wC2) ∧ val (f64w W.wC2) = c2 ∧ |(c2 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC3) ∧ val (f64w W.wC3) = c3 ∧ |(c3 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC4) ∧ val (f64w W.wC4) = c4 ∧ |(c4 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC5) ∧ val (f64w W.wC5) = c5 ∧ |(c5 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC6) ∧ val (f64w W.wC6) = c6 ∧ |(c6 : ℝ)| ≤ 1) ∧
      (Fin64 (f64w W.wC7) ∧ val (f64w W.wC7) = c7 ∧ |(c7 : ℝ)| ≤ 1))
    (hP : CPPolyOK c2 c3 c4 c5 c6 c7) {r : Binary64} (fr : Fin64 r)
    (h1 : -(1 / 2 ^ 50 : ℝ) ≤ val r) (h2 : val r ≤ 1 / 128 + 1 / 2 ^ 50) :
    Fin64 (add64M m r (cpPolyM m W r)) ∧
      |val (add64M m r (cpPolyM m W r)) - Real.log (1 + val r)| ≤
        21 / 10 * |val r| / 2 ^ 52 + 1 / 2 ^ 990 ∧
      |val (add64M m r (cpPolyM m W r))| ≤ 102 / 100 * |val r| + 1 / 2 ^ 990 := by
  set R := val r with hRd
  have hr : |R| ≤ 1 / 127 := by
    rw [abs_le]; constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  have hR0 := abs_nonneg R
  have hsq1 : |R| * |R| ≤ |R| / 127 := by
    have := mul_le_mul_of_nonneg_left hr hR0; linarith only [this]
  obtain ⟨fq, eq⟩ := cpPolyM_err m hc fr hr
  set q := cpPolyM m W r
  have hp := cpPoly_real hP h1 h2
  have hl := cp_log_sub hr
  set P := cpPolyR (c2 : ℝ) c3 c4 c5 c6 c7 R
  have hq : |val q| ≤ |R| / 100 + 1 / 2 ^ 995 := by
    have k1 := abs_le_of_sub eq
    have k2 := abs_le_of_sub hp
    linarith only [k1, k2, hl, hsq1, hR0]
  have hRq : |R + val q| ≤ 1 := by
    have := abs_add_le R (val q); linarith only [this, hq, hr]
  obtain ⟨fs, es, bs⟩ := addS m fr fq (S := |R + val q|) le_rfl (by linarith only [hRq])
  have hRq2 : |R + val q| ≤ |R| + |val q| := abs_add_le R (val q)
  refine ⟨fs, ?_, ?_⟩
  · have es' : |val (add64M m r q) - (R + val q)| ≤ |R + val q| / 2 ^ 52 + 1 / 2 ^ 1000 := es
    have t1 := abs_sub_le (val (add64M m r q)) (R + val q) (R + P)
    have t2 := abs_sub_le (val (add64M m r q)) (R + P) (Real.log (1 + R))
    have e1 : |R + val q - (R + P)| = |val q - P| := by congr 1; ring
    have e2 : |R + P - Real.log (1 + R)| = |P - (Real.log (1 + R) - R)| := by congr 1; ring
    rw [e1] at t1
    rw [e2] at t2
    linarith only [t1, t2, es', eq, hp, hRq2, hq, hR0]
  · have bs' : |val (add64M m r q)| ≤ |R + val q| + |R + val q| / 2 ^ 52 + 1 / 2 ^ 1000 := bs
    linarith only [bs', hRq2, hq, hRq, hR0]

end Mathri.Asinh
