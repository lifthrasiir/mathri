/-
The polynomials of the FMA-free binary32 `sinh`, `cosh` and `tanh` in binary64: for `|r| ≤ 0.3467`,
`s = RN(r·r)` and `s2 = RN(s·s)`,

    nfCP s s2     within 2^-51 of the exact polynomial `nfCR r`          (`nfCP_spec`)
    nfSP r s s2   within |r|/2^52 + 2^-196 of the exact polynomial `nfSR r`   (`nfSP_spec`)

Each rounding is within `|z|/2^53 + 2^-200` (`st_mul`, `st_add`); the bounds go step by step.
-/
module

public import Mathri.Sinh.F32.P0.NoFma.Fn
public import Mathri.Sinh.F32.P0.NoFma.PolyR
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-! ## One rounded operation, with numerals -/

theorem st_mul {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h : |val a * val b| ≤ 2 ^ 1000) :
    Fin64 (a * b) ∧
      |val (a * b) - val a * val b| ≤ 1 / 9007199254740992 * |val a * val b| + 1 / 2 ^ 200 := by
  have hf : Fin64 (a * b) := mul_fin ha hb (h.trans (by norm_num))
  exact ⟨hf, weaken_η (by rw [mul_val hf]; exact roundAt_err _)⟩

theorem st_add {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h : |val a + val b| ≤ 2 ^ 1000) :
    Fin64 (a + b) ∧
      |val (a + b) - (val a + val b)| ≤ 1 / 9007199254740992 * |val a + val b| + 1 / 2 ^ 200 := by
  have hf : Fin64 (a + b) := add_fin ha hb (h.trans (by norm_num))
  exact ⟨hf, weaken_η (by rw [add_val hf]; exact roundAt_err _)⟩

theorem st_sub {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (h : |val a - val b| ≤ 2 ^ 1000) :
    Fin64 (a - b) ∧
      |val (a - b) - (val a - val b)| ≤ 1 / 9007199254740992 * |val a - val b| + 1 / 2 ^ 200 := by
  have hf : Fin64 (a - b) := sub_fin ha hb (h.trans (by norm_num))
  exact ⟨hf, weaken_η (by rw [sub_val hf]; exact roundAt_err _)⟩

/-- A rounded value against an exact one, through the exact operation's value. -/
private theorem st_chain {x z w a b : ℝ} (h1 : |x - z| ≤ 1 / 9007199254740992 * |z| + 1 / 2 ^ 200)
    (h2 : |z - w| ≤ a) (hz : |z| ≤ b) : |x - w| ≤ a + b / 9007199254740992 + 1 / 2 ^ 200 := by
  have e : x - w = (x - z) + (z - w) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [h1, h2, hz]

/-! ## The coefficients -/

theorem nfCoef :
    (Fin64 (f64w wOne64) ∧ val (f64w wOne64) = 1) ∧ (Fin64 (f64w nfC2) ∧ val (f64w nfC2) = nfqC2) ∧
      (Fin64 (f64w nfC4) ∧ val (f64w nfC4) = nfqC4) ∧ (Fin64 (f64w nfC6) ∧ val (f64w nfC6) = nfqC6) ∧
      (Fin64 (f64w nfS3) ∧ val (f64w nfS3) = nfqS3) ∧ (Fin64 (f64w nfS5) ∧ val (f64w nfS5) = nfqS5) ∧
      (Fin64 (f64w nfS7) ∧ val (f64w nfS7) = nfqS7) := by
  obtain ⟨f0, v0⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  obtain ⟨f1, v1⟩ := of_decodes (w := nfC2) (q := 4503599639518709 / 9007199254740992) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := nfC4) (q := 750596299792051 / 18014398509481984) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := nfC6) (q := 6425772833949077 / 4611686018427387904)
    (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := nfS3) (q := 6004799508557901 / 36028797018963968) (by decide +kernel)
  obtain ⟨f5, v5⟩ := of_decodes (w := nfS5) (q := 4803826671587273 / 576460752303423488) (by decide +kernel)
  obtain ⟨f6, v6⟩ := of_decodes (w := nfS7) (q := 3669245033645783 / 18446744073709551616)
    (by decide +kernel)
  refine ⟨⟨f0, by rw [v0]; norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]⟩, ⟨f1, by rw [v1]; norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]⟩, ⟨f2, by rw [v2]; norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]⟩,
    ⟨f3, by rw [v3]; norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]⟩, ⟨f4, by rw [v4]; norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]⟩, ⟨f5, by rw [v5]; norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]⟩,
    ⟨f6, by rw [v6]; norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]⟩⟩

/-! ## `s` and `s2` -/

/-- `s = RN(r²)` and `s2 = RN(s²)` against `X = r²` and `X²`. -/
theorem nf_s {r : Binary64} (fr : Fin64 r) (hR : |val r| ≤ 3467 / 10000) :
    Fin64 (r * r) ∧ |val (r * r) - val r * val r| ≤ 1 / 2 ^ 56 ∧
      0 ≤ val r * val r ∧ val r * val r ≤ 1203 / 10000 ∧ |val (r * r)| ≤ 1204 / 10000 ∧
      Fin64 (r * r * (r * r)) ∧
      |val (r * r * (r * r)) - val r * val r * (val r * val r)| ≤ 1 / 2 ^ 57 ∧
      |val (r * r * (r * r))| ≤ 146 / 10000 := by
  set R := val r
  have hX0 : 0 ≤ R * R := mul_self_nonneg R
  have hX1 : R * R ≤ 1203 / 10000 := by
    have := mul_le_mul hR hR (abs_nonneg _) (by norm_num)
    rw [← abs_mul, abs_of_nonneg hX0] at this; linarith only [this]
  have hXa : |R * R| ≤ 1203 / 10000 := by rw [abs_of_nonneg hX0]; exact hX1
  obtain ⟨fs, es⟩ := st_mul fr fr (hXa.trans (by norm_num))
  have es' : |val (r * r) - R * R| ≤ 1 / 2 ^ 56 := by linarith only [es, hXa]
  have hs : |val (r * r)| ≤ 1204 / 10000 := by
    have := abs_le_of_sub es'; linarith only [this, hXa]
  set s := r * r
  have hss : |val s * val s| ≤ 146 / 10000 := by
    have := pm hs hs; linarith only [this]
  obtain ⟨fs2, es2⟩ := st_mul fs fs (hss.trans (by norm_num))
  have hd : |val s * val s - R * R * (R * R)| ≤ 1 / 2 ^ 56 * (1204 / 10000 + 1203 / 10000) :=
    (err_mul es' es' hXa hs).trans (by linarith only)
  have es2' : |val (s * s) - R * R * (R * R)| ≤ 1 / 2 ^ 57 := by
    have := st_chain es2 hd hss; linarith only [this]
  have hs2 : |val (s * s)| ≤ 146 / 10000 := by
    have h1 := abs_le_of_sub es2
    have h2 : 1 / 9007199254740992 * |val s * val s| ≤ 1 / 9007199254740992 * (146 / 10000) :=
      mul_le_mul_of_nonneg_left hss (by norm_num)
    have hX2 : |R * R * (R * R)| ≤ 1203 / 10000 * (1203 / 10000) := pm hXa hXa
    have := abs_le_of_sub es2'; linarith only [this, hX2]
  exact ⟨fs, es', hX0, hX1, hs, fs2, es2', hs2⟩

/-! ## `cosh` -/

/-- **`cosh`'s polynomial in binary64**, within `2^-51` of the exact one. -/
theorem nfCP_spec{r : Binary64} (fr : Fin64 r) (hR : |val r| ≤ 3467 / 10000) :
    Fin64 (nfCP (r * r) (r * r * (r * r))) ∧
      |val (nfCP (r * r) (r * r * (r * r))) - nfCR (val r)| ≤ 1 / 2 ^ 51 := by
  obtain ⟨⟨f0, v0⟩, ⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, -⟩ := nfCoef
  obtain ⟨fs, es, hX0, hX1, hs, fs2, es2, hs2⟩ := nf_s fr hR
  set R := val r
  set X := R * R with hXd
  set s := r * r
  set s2 := s * s
  have hXa : |X| ≤ 1203 / 10000 := by rw [abs_of_nonneg hX0]; exact hX1
  have hX2 : |X * X| ≤ 1203 / 10000 * (1203 / 10000) := pm hXa hXa
  -- p1 = s·C2, q1 = 1 + p1
  have a1 : |val (f64w nfC2)| ≤ 1 / 2 + 1 / 2 ^ 28 := by rw [v1]; norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]
  have d1 : |val s * val (f64w nfC2) - X * nfqC2| ≤ 1 / 2 ^ 56 * (1 / 2 + 1 / 2 ^ 28) :=
    (err_mul es (by rw [v1, sub_self, abs_zero]) hXa a1).trans (by norm_num)
  have b1 : |val s * val (f64w nfC2)| ≤ 1204 / 10000 * (1 / 2 + 1 / 2 ^ 28) := pm hs a1
  obtain ⟨fp1, ep1⟩ := st_mul fs f1 (b1.trans (by norm_num))
  have ep1' := st_chain ep1 d1 b1
  set p1 := s * f64w nfC2
  have hp1 : |val p1| ≤ 61 / 1000 := by
    have := abs_le_of_sub ep1'
    have : |X * nfqC2| ≤ 1203 / 10000 * (1 / 2 + 1 / 2 ^ 28) := pm hXa (by norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7])
    linarith
  have d2 : |val (f64w wOne64) + val p1 - (1 + X * nfqC2)| ≤
      1 / 2 ^ 56 * (1 / 2 + 1 / 2 ^ 28) + 1204 / 10000 * (1 / 2 + 1 / 2 ^ 28) / 9007199254740992 +
        1 / 2 ^ 200 := by
    rw [v0, show (1 : ℝ) + val p1 - (1 + X * nfqC2) = val p1 - X * nfqC2 by ring]; exact ep1'
  have b2 : |val (f64w wOne64) + val p1| ≤ 1 + 61 / 1000 := by
    rw [v0]; refine (abs_add_le _ _).trans ?_; rw [abs_one]; linarith only [hp1]
  obtain ⟨fq1, eq1⟩ := st_add f0 fp1 (b2.trans (by norm_num))
  have eq1' := st_chain eq1 d2 b2
  set q1 := f64w wOne64 + p1
  have hq1 : |val q1| ≤ 107 / 100 := by
    have := abs_le_of_sub eq1
    have : 1 / 9007199254740992 * |val (f64w wOne64) + val p1| ≤ 1 / 9007199254740992 * 2 :=
      mul_le_mul_of_nonneg_left (b2.trans (by norm_num)) (by norm_num)
    linarith
  -- p2 = s·C6, q2 = C4 + p2
  have a3 : |val (f64w nfC6)| ≤ 14 / 10000 := by rw [v3]; norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]
  have d3 : |val s * val (f64w nfC6) - X * nfqC6| ≤ 1 / 2 ^ 56 * (14 / 10000) :=
    (err_mul es (by rw [v3, sub_self, abs_zero]) hXa a3).trans (by norm_num)
  have b3 : |val s * val (f64w nfC6)| ≤ 1204 / 10000 * (14 / 10000) := pm hs a3
  obtain ⟨fp2, ep2⟩ := st_mul fs f3 (b3.trans (by norm_num))
  have ep2' := st_chain ep2 d3 b3
  set p2 := s * f64w nfC6
  have hp2 : |val p2| ≤ 2 / 10000 := by
    have := abs_le_of_sub ep2'
    have : |X * nfqC6| ≤ 1203 / 10000 * (14 / 10000) := pm hXa (by norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7])
    linarith
  have d4 : |val (f64w nfC4) + val p2 - (nfqC4 + X * nfqC6)| ≤
      1 / 2 ^ 56 * (14 / 10000) + 1204 / 10000 * (14 / 10000) / 9007199254740992 + 1 / 2 ^ 200 := by
    rw [v2, show nfqC4 + val p2 - (nfqC4 + X * nfqC6) = val p2 - X * nfqC6 by ring]; exact ep2'
  have b4 : |val (f64w nfC4) + val p2| ≤ 42 / 1000 := by
    rw [v2]; refine (abs_add_le _ _).trans ?_
    have : |nfqC4| ≤ 4167 / 100000 := by norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]
    linarith only [hp2, this]
  obtain ⟨fq2, eq2⟩ := st_add f2 fp2 (b4.trans (by norm_num))
  have eq2' := st_chain eq2 d4 b4
  set q2 := f64w nfC4 + p2
  have hq2 : |val q2| ≤ 43 / 1000 := by
    have := abs_le_of_sub eq2
    have : 1 / 9007199254740992 * |val (f64w nfC4) + val p2| ≤ 1 / 9007199254740992 * 1 :=
      mul_le_mul_of_nonneg_left (b4.trans (by norm_num)) (by norm_num)
    linarith
  -- p3 = s2·q2
  have hC : |nfqC4 + X * nfqC6| ≤ 42 / 1000 := by
    refine (abs_add_le _ _).trans ?_
    have : |X * nfqC6| ≤ 1203 / 10000 * (14 / 10000) := pm hXa (by norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7])
    have : |nfqC4| ≤ 4167 / 100000 := by norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]
    linarith
  have d5 : |val s2 * val q2 - X * X * (nfqC4 + X * nfqC6)| ≤
      1 / 2 ^ 57 * (43 / 1000) + 1203 / 10000 * (1203 / 10000) * (1 / 2 ^ 55) :=
    err_mul es2 (eq2'.trans (by norm_num)) hX2 hq2
  have b5 : |val s2 * val q2| ≤ 146 / 10000 * (43 / 1000) := pm hs2 hq2
  obtain ⟨fp3, ep3⟩ := st_mul fs2 fq2 (b5.trans (by norm_num))
  have ep3' := st_chain ep3 d5 b5
  set p3 := s2 * q2
  have hp3 : |val p3| ≤ 7 / 10000 := by
    have := abs_le_of_sub ep3'
    have : |X * X * (nfqC4 + X * nfqC6)| ≤ 1203 / 10000 * (1203 / 10000) * (42 / 1000) := pm hX2 hC
    linarith
  -- C = q1 + p3
  have d6 : |val q1 + val p3 - nfCR R| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 55 := by
    have e : val q1 + val p3 - nfCR R =
        (val q1 - (1 + X * nfqC2)) + (val p3 - X * X * (nfqC4 + X * nfqC6)) := by
      unfold nfCR; ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have h1 := eq1'; have h2 := ep3'
    norm_num at h1 h2 ⊢; linarith only [h1, h2]
  have b6 : |val q1 + val p3| ≤ 108 / 100 := by
    refine (abs_add_le _ _).trans ?_; linarith only [hq1, hp3]
  obtain ⟨fC, eC⟩ := st_add fq1 fp3 (b6.trans (by norm_num))
  have := st_chain eC d6 b6
  exact ⟨fC, by unfold nfCP; norm_num at this ⊢; linarith only [this]⟩

/-! ## `sinh` -/

/-- **`sinh`'s polynomial in binary64**, within `|r|/2^52 + 2^-196` of the exact one. -/
theorem nfSP_spec{r : Binary64} (fr : Fin64 r) (hR : |val r| ≤ 3467 / 10000) :
    Fin64 (nfSP r (r * r) (r * r * (r * r))) ∧
      |val (nfSP r (r * r) (r * r * (r * r))) - nfSR (val r)| ≤ |val r| / 2 ^ 52 + 1 / 2 ^ 196 := by
  obtain ⟨-, -, -, -, ⟨f3, v3⟩, ⟨f5, v5⟩, ⟨f7, v7⟩⟩ := nfCoef
  obtain ⟨fs, es, hX0, hX1, hs, fs2, es2, hs2⟩ := nf_s fr hR
  set R := val r with hRd
  set X := R * R with hXd
  set s := r * r
  set s2 := s * s
  have hXa : |X| ≤ 1203 / 10000 := by rw [abs_of_nonneg hX0]; exact hX1
  have hX2 : |X * X| ≤ 1203 / 10000 * (1203 / 10000) := pm hXa hXa
  have hRa : 0 ≤ |R| := abs_nonneg R
  -- p4 = s·S5, q3 = S3 + p4
  have a5 : |val (f64w nfS5)| ≤ 84 / 10000 := by rw [v5]; norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]
  have d1 : |val s * val (f64w nfS5) - X * nfqS5| ≤ 1 / 2 ^ 56 * (84 / 10000) :=
    (err_mul es (by rw [v5, sub_self, abs_zero]) hXa a5).trans (by norm_num)
  have b1 : |val s * val (f64w nfS5)| ≤ 1204 / 10000 * (84 / 10000) := pm hs a5
  obtain ⟨fp4, ep4⟩ := st_mul fs f5 (b1.trans (by norm_num))
  have ep4' := st_chain ep4 d1 b1
  set p4 := s * f64w nfS5
  have hp4 : |val p4| ≤ 11 / 10000 := by
    have := abs_le_of_sub ep4'
    have : |X * nfqS5| ≤ 1203 / 10000 * (84 / 10000) := pm hXa (by norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7])
    linarith
  have d2 : |val (f64w nfS3) + val p4 - (nfqS3 + X * nfqS5)| ≤
      1 / 2 ^ 56 * (84 / 10000) + 1204 / 10000 * (84 / 10000) / 9007199254740992 + 1 / 2 ^ 200 := by
    rw [v3, show nfqS3 + val p4 - (nfqS3 + X * nfqS5) = val p4 - X * nfqS5 by ring]; exact ep4'
  have b2 : |val (f64w nfS3) + val p4| ≤ 168 / 1000 := by
    rw [v3]; refine (abs_add_le _ _).trans ?_
    have : |nfqS3| ≤ 16667 / 100000 := by norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]
    linarith only [hp4, this]
  obtain ⟨fq3, eq3⟩ := st_add f3 fp4 (b2.trans (by norm_num))
  have eq3' := st_chain eq3 d2 b2
  set q3 := f64w nfS3 + p4
  have hq3 : |val q3| ≤ 169 / 1000 := by
    have := abs_le_of_sub eq3
    have : 1 / 9007199254740992 * |val (f64w nfS3) + val p4| ≤ 1 / 9007199254740992 * 1 :=
      mul_le_mul_of_nonneg_left (b2.trans (by norm_num)) (by norm_num)
    linarith
  -- p5 = s2·S7, q4 = q3 + p5
  have a7 : |val (f64w nfS7)| ≤ 2 / 10000 := by rw [v7]; norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7]
  have d3 : |val s2 * val (f64w nfS7) - X * X * nfqS7| ≤ 1 / 2 ^ 57 * (2 / 10000) :=
    (err_mul es2 (by rw [v7, sub_self, abs_zero]) hX2 a7).trans (by norm_num)
  have b3 : |val s2 * val (f64w nfS7)| ≤ 146 / 10000 * (2 / 10000) := pm hs2 a7
  obtain ⟨fp5, ep5⟩ := st_mul fs2 f7 (b3.trans (by norm_num))
  have ep5' := st_chain ep5 d3 b3
  set p5 := s2 * f64w nfS7
  have hp5 : |val p5| ≤ 1 / 100000 := by
    have := abs_le_of_sub ep5'
    have : |X * X * nfqS7| ≤ 1203 / 10000 * (1203 / 10000) * (2 / 10000) := pm hX2 (by norm_num [nfqC2, nfqC4, nfqC6, nfqS3, nfqS5, nfqS7])
    linarith
  set P := (nfqS3 + X * nfqS5) + X * X * nfqS7
  have d4 : |val q3 + val p5 - P| ≤ 1 / 2 ^ 55 := by
    have e : val q3 + val p5 - P = (val q3 - (nfqS3 + X * nfqS5)) + (val p5 - X * X * nfqS7) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    have h1 := eq3'; have h2 := ep5'
    norm_num at h1 h2 ⊢; linarith only [h1, h2]
  have b4 : |val q3 + val p5| ≤ 17 / 100 := by
    refine (abs_add_le _ _).trans ?_; linarith only [hq3, hp5]
  obtain ⟨fq4, eq4⟩ := st_add fq3 fp5 (b4.trans (by norm_num))
  have eq4' := st_chain eq4 d4 b4
  set q4 := q3 + p5
  have hq4 : |val q4| ≤ 171 / 1000 := by
    have := abs_le_of_sub eq4
    have : 1 / 9007199254740992 * |val q3 + val p5| ≤ 1 / 9007199254740992 * 1 :=
      mul_le_mul_of_nonneg_left (b4.trans (by norm_num)) (by norm_num)
    linarith
  -- t1 = r·s
  have b5 : |R * val s| ≤ |R| * (1204 / 10000) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hs hRa
  have d5 : |R * val s - R * X| ≤ |R| * (1 / 2 ^ 56) := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left es hRa
  obtain ⟨ft1, et1⟩ := st_mul fr fs (b5.trans (by linarith only [hR, hRa]))
  set t1 := r * s
  rw [← hRd] at et1
  have et1' : |val t1 - R * X| ≤ |R| / 2 ^ 55 + 1 / 2 ^ 200 := by
    have h1 : 1 / 9007199254740992 * |R * val s| ≤ 1 / 9007199254740992 * (|R| * (1204 / 10000)) :=
      mul_le_mul_of_nonneg_left b5 (by norm_num)
    have e : val t1 - R * X = (val t1 - R * val s) + (R * val s - R * X) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [et1, d5, h1, hRa]
  -- t2 = t1·q4
  have hRX : |R * X| ≤ |R| * (1203 / 10000) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hXa hRa
  have d6 : |val t1 * val q4 - R * X * P| ≤
      (|R| / 2 ^ 55 + 1 / 2 ^ 200) * (171 / 1000) + |R| * (1203 / 10000) * (1 / 2 ^ 54) :=
    err_mul et1' (eq4'.trans (by norm_num)) hRX hq4
  have ht1 : |val t1| ≤ |R| * (1205 / 10000) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub et1'; linarith only [this, hRX, hRa]
  have b6 : |val t1 * val q4| ≤ (|R| * (1205 / 10000) + 1 / 2 ^ 200) * (171 / 1000) := pm ht1 hq4
  obtain ⟨ft2, et2⟩ := st_mul ft1 fq4 (b6.trans (by linarith only [hR, hRa]))
  set t2 := t1 * q4
  have et2' : |val t2 - R * X * P| ≤ |R| / 2 ^ 54 + 1 / 2 ^ 199 := by
    have h1 : 1 / 9007199254740992 * |val t1 * val q4| ≤
        1 / 9007199254740992 * ((|R| * (1205 / 10000) + 1 / 2 ^ 200) * (171 / 1000)) :=
      mul_le_mul_of_nonneg_left b6 (by norm_num)
    have e : val t2 - R * X * P = (val t2 - val t1 * val q4) + (val t1 * val q4 - R * X * P) := by
      ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [et2, d6, h1, hRa]
  -- S = r + t2
  have hP : |P| ≤ 171 / 1000 := by
    have := abs_le_of_sub (show |P - (val q3 + val p5)| ≤ 1 / 2 ^ 55 by rw [abs_sub_comm]; exact d4)
    linarith only [this, b4]
  have hRXP : |R * X * P| ≤ |R| * (1203 / 10000) * (171 / 1000) := pm hRX hP
  have d7 : |R + val t2 - nfSR R| ≤ |R| / 2 ^ 54 + 1 / 2 ^ 199 := by
    have e : R + val t2 - nfSR R = val t2 - R * X * P := by unfold nfSR; ring
    rw [e]; exact et2'
  have b7 : |R + val t2| ≤ |R| * (103 / 100) + 1 / 2 ^ 198 := by
    refine (abs_add_le _ _).trans ?_
    have := abs_le_of_sub et2'; linarith only [this, hRXP, hRa]
  obtain ⟨fS, eS⟩ := st_add fr ft2 (b7.trans (by linarith only [hR, hRa]))
  rw [← hRd] at eS
  refine ⟨fS, ?_⟩
  have h1 : 1 / 9007199254740992 * |R + val t2| ≤
      1 / 9007199254740992 * (|R| * (103 / 100) + 1 / 2 ^ 198) :=
    mul_le_mul_of_nonneg_left b7 (by norm_num)
  have e : val (nfSP r s s2) - nfSR R = (val (r + t2) - (R + val t2)) + (R + val t2 - nfSR R) := by
    unfold nfSP; ring
  rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [eS, d7, h1, hRa]

end Mathri.Sinh
