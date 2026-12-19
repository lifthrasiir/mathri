/-
**The two `q`s of Ziv's test of `pow_cr`'s fast path** (`Mathri.Pow.F64.LnCR.pzE`): the roundings
`r²·P + (r·E1 + (c ∓ E))` straddle `g·2^(r + tl)·2^-δ - 1` when `E` covers the error
(`pzCenter`, `pzZivReal`).
-/
module

public import Mathri.Pow.F64.CR.LnFn
import Mathri.Pow.F64.CR.LnCen
import Mathri.Pow.F64.CR.LnTay
import Mathri.Pow.F64.P0.LnExp
import Mathri.Real.Exp2
import Mathri.F64.Err
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Pow.F64.LnCR

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Pow.F64.Ln

set_option exponentiation.threshold 2000

private theorem big100 : (2 : ℝ) ^ 100 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ 100 = 2 ^ (100 : ℤ) by norm_num]
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem r_mul {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |val a * val b| ≤ 2 ^ 100) :
    Fin64 (a * b) ∧
      |val (a * b) - val a * val b| ≤ 1 / 9007199254740992 * |val a * val b| + 1 / 2 ^ 200 := by
  have f := mul_fin ha hb (h.trans big100)
  exact ⟨f, by rw [mul_val f]; exact weaken_η (roundAt_err _)⟩

private theorem r_add {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |val a + val b| ≤ 2 ^ 100) :
    Fin64 (a + b) ∧
      |val (a + b) - (val a + val b)| ≤ 1 / 9007199254740992 * |val a + val b| + 1 / 2 ^ 200 := by
  have f := add_fin ha hb (h.trans big100)
  exact ⟨f, by rw [add_val f]; exact weaken_η (roundAt_err _)⟩

private theorem r_sub {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b)
    (h : |val a - val b| ≤ 2 ^ 100) :
    Fin64 (a - b) ∧
      |val (a - b) - (val a - val b)| ≤ 1 / 9007199254740992 * |val a - val b| + 1 / 2 ^ 200 := by
  have f := sub_fin ha hb (h.trans big100)
  exact ⟨f, by rw [sub_val f]; exact weaken_η (roundAt_err _)⟩

private theorem r_fma {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| ≤ 2 ^ 100) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤
        1 / 9007199254740992 * |val a * val b + val c| + 1 / 2 ^ 200 := by
  have f := fma_fin ha hb hc (h.trans big100)
  exact ⟨f, by rw [fma_val f]; exact weaken_η (roundAt_err _)⟩

/-- Below `2^-9`, a rounding moves by at most `2^-63`. -/
private theorem rn_small {v : ℝ} (h : |v| < 1 / 2 ^ 9) : |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 63 := by
  by_cases hv : v = 0
  · subst hv
    have := weaken_η (roundAt_err (0 : ℝ))
    rw [abs_zero, mul_zero, zero_add] at this
    linarith only [this]
  · have h1 := Model.abs_roundAt_sub_le fmt v
    have hu := ulp_le_of_lt hv (E := -9) (by norm_num) (by rw [show (2 : ℝ) ^ (-9 : ℤ) = 1 / 2 ^ 9 by norm_num]; exact h)
    have e : Model.halfUlpAt fmt v = ulp v / 2 := rfl
    rw [e] at h1
    rw [show (2 : ℝ) ^ (-9 - 53 : ℤ) = 1 / 2 ^ 62 by norm_num] at hu
    linarith only [h1, hu]

/-- An FMA below `2^-9`: within `2^-63`. -/
private theorem r_fma_small {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h : |val a * val b + val c| < 1 / 2 ^ 9) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧
      |val (ExecFloat.Binary.fma a b c) - (val a * val b + val c)| ≤ 1 / 2 ^ 63 := by
  have f := fma_fin ha hb hc (h.le.trans (by norm_num))
  exact ⟨f, by rw [fma_val f]; exact rn_small h⟩


/-- The two `q`s of Ziv's test: `r²·P + (r·E1 + (c ∓ E))`. -/
def pzQ (r tr tl E : Binary64) : Binary64 × Binary64 :=
  let r2 := r * r
  let P := ExecFloat.Binary.fma r2 (ExecFloat.Binary.fma r (d64 wE5) (d64 wE4))
    (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2))
  let c := ExecFloat.Binary.fma (ExecFloat.Binary.fma tr r tl)
    (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) tr
  (ExecFloat.Binary.fma r2 P (ExecFloat.Binary.fma r (d64 wE1) (c - E)),
   ExecFloat.Binary.fma r2 P (ExecFloat.Binary.fma r (d64 wE1) (c + E)))

/-- The polynomial `P = r²·(r·E5 + E4) + (r·E3 + E2)`, one rounding per operation. -/
private theorem pz_poly {r : Binary64} (hrf : Fin64 r) (hr : |val r| ≤ 1 / 512) :
    Fin64 (r * r) ∧ |val (r * r) - val r * val r| ≤ 1 / 9007199254740992 * |val r * val r| + 1 / 2 ^ 200 ∧
    Fin64 (ExecFloat.Binary.fma r (d64 wE5) (d64 wE4)) ∧
    |val (ExecFloat.Binary.fma r (d64 wE5) (d64 wE4)) - (val r * qE5 + qE4)| ≤ 1 / 9007199254740992 * |val r * qE5 + qE4| + 1 / 2 ^ 200 ∧
    Fin64 (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2)) ∧
    |val (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2)) - (val r * qE3 + qE2)| ≤ 1 / 9007199254740992 * |val r * qE3 + qE2| + 1 / 2 ^ 200 ∧
    Fin64 (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma r (d64 wE5) (d64 wE4)) (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2))) ∧
    |val (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma r (d64 wE5) (d64 wE4)) (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2))) - (val (r * r) * val (ExecFloat.Binary.fma r (d64 wE5) (d64 wE4)) + val (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2)))| ≤
      1 / 9007199254740992 * |val (r * r) * val (ExecFloat.Binary.fma r (d64 wE5) (d64 wE4)) + val (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2))| + 1 / 2 ^ 200 ∧
    |val (r * r) * val (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma r (d64 wE5) (d64 wE4)) (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2)))| ≤ 1 / 2 ^ 18 := by
  obtain ⟨f1, v1⟩ := cE1
  obtain ⟨f2, v2⟩ := cE2
  obtain ⟨f3, v3⟩ := cE3
  obtain ⟨f4, v4⟩ := cE4
  obtain ⟨f5, v5⟩ := cE5
  obtain ⟨f22, v22⟩ := cE2X2
  push_cast at v22
  obtain ⟨c1b, c2b, c3b, c4b, c5b⟩ := pzCoef
  have hrr : |val r * val r| ≤ 1 / 2 ^ 18 := by
    have := pm hr hr; linarith only [this]
  obtain ⟨fr2, er2⟩ := r_mul hrf hrf (hrr.trans (by norm_num))
  set r2 := r * r with hr2d
  have hA0 : |val r * val (d64 wE5) + val (d64 wE4)| ≤ 1 := by
    rw [v5, v4]; have := abs_add_le (val r * (qE5 : ℝ)) qE4; have := pm hr c5b
    linarith only [this, ‹|val r * (qE5 : ℝ) + qE4| ≤ _›, c4b]
  obtain ⟨fA, eA⟩ := r_fma hrf f5 f4 (hA0.trans (by norm_num))
  set A := ExecFloat.Binary.fma r (d64 wE5) (d64 wE4) with hAd
  have hB0 : |val r * val (d64 wE3) + val (d64 wE2)| ≤ 1 := by
    rw [v3, v2]; have := abs_add_le (val r * (qE3 : ℝ)) qE2; have := pm hr c3b
    linarith only [this, ‹|val r * (qE3 : ℝ) + qE2| ≤ _›, c2b]
  obtain ⟨fB, eB⟩ := r_fma hrf f3 f2 (hB0.trans (by norm_num))
  set B := ExecFloat.Binary.fma r (d64 wE3) (d64 wE2) with hBd
  have hr2b : |val r2| ≤ 1 := by have := abs_le_of_sub er2; linarith only [this, hrr]
  have hAb : |val A| ≤ 2 := by have := abs_le_of_sub eA; linarith only [this, hA0]
  have hBb : |val B| ≤ 2 := by have := abs_le_of_sub eB; linarith only [this, hB0]
  have hP0 : |val r2 * val A + val B| ≤ 4 := by
    have := abs_add_le (val r2 * val A) (val B); have := pm hr2b hAb
    linarith only [this, ‹|val r2 * val A + val B| ≤ _›, hBb]
  obtain ⟨fP, eP⟩ := r_fma fr2 fA fB (hP0.trans (by norm_num))
  set P := ExecFloat.Binary.fma r2 A B with hPd
  rw [v5, v4] at eA
  rw [v3, v2] at eB
  have hPb : |val P| ≤ 1 / 4 := by
    have := abs_le_of_sub eP
    have h3 : |val r2 * val A + val B| ≤ 2407 / 10000 := by
      have := abs_add_le (val r2 * val A) (val B)
      have hA' : |val A| ≤ 99 / 10000 := by
        have := abs_le_of_sub eA; have := abs_add_le (val r * (qE5 : ℝ)) qE4; have := pm hr c5b
        linarith only [‹|val A| ≤ _›, ‹|val r * (qE5 : ℝ) + qE4| ≤ _›, ‹|val r * (qE5 : ℝ)| ≤ _›, c4b]
      have hB' : |val B| ≤ 2406 / 10000 := by
        have := abs_le_of_sub eB; have := abs_add_le (val r * (qE3 : ℝ)) qE2; have := pm hr c3b
        linarith only [‹|val B| ≤ _›, ‹|val r * (qE3 : ℝ) + qE2| ≤ _›, ‹|val r * (qE3 : ℝ)| ≤ _›, c2b]
      have hr2' : |val r2| ≤ 1 / 2 ^ 17 := by have := abs_le_of_sub er2; linarith only [this, hrr]
      have := pm hr2' hA'
      linarith only [‹|val r2 * val A + val B| ≤ _›, this, hB']
    linarith only [this, h3]
  have hr2P : |val r2 * val P| ≤ 1 / 2 ^ 18 := by
    have hr2' : |val r2| ≤ 1 / 2 ^ 17 := by have := abs_le_of_sub er2; linarith only [this, hrr]
    have := pm hr2' hPb; linarith only [this]
  exact ⟨fr2, er2, fA, eA, fB, eB, fP, eP, hr2P⟩

/-- The `c` side `c = (tr·r + tl)·(r·2E2 + E1) + tr`, one rounding per operation. -/
private theorem pz_c {r tr tl : Binary64} (hrf : Fin64 r) (ftr : Fin64 tr) (ftl : Fin64 tl)
    (hr : |val r| ≤ 1 / 512) (htr : |val tr| ≤ 1 / 2 ^ 53) (htl' : |val tl| ≤ 1 / 2 ^ 36) :
    Fin64 (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) ∧
    |val (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) - (val r * (2 * qE2) + qE1)| ≤ 1 / 9007199254740992 * |val r * (2 * qE2) + qE1| + 1 / 2 ^ 200 ∧
    Fin64 (ExecFloat.Binary.fma tr r tl) ∧
    |val (ExecFloat.Binary.fma tr r tl) - (val tr * val r + val tl)| ≤ 1 / 9007199254740992 * |val tr * val r + val tl| + 1 / 2 ^ 200 ∧
    Fin64 (ExecFloat.Binary.fma (ExecFloat.Binary.fma tr r tl) (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) tr) ∧
    |val (ExecFloat.Binary.fma (ExecFloat.Binary.fma tr r tl) (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) tr) - (val (ExecFloat.Binary.fma tr r tl) * val (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) + val tr)| ≤
      1 / 9007199254740992 * |val (ExecFloat.Binary.fma tr r tl) * val (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) + val tr| + 1 / 2 ^ 200 ∧
    |val (ExecFloat.Binary.fma (ExecFloat.Binary.fma tr r tl) (ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1)) tr)| ≤ 1 / 2 ^ 36 := by
  obtain ⟨f1, v1⟩ := cE1
  obtain ⟨f2, v2⟩ := cE2
  obtain ⟨f3, v3⟩ := cE3
  obtain ⟨f4, v4⟩ := cE4
  obtain ⟨f5, v5⟩ := cE5
  obtain ⟨f22, v22⟩ := cE2X2
  push_cast at v22
  obtain ⟨c1b, c2b, c3b, c4b, c5b⟩ := pzCoef
  have hm0 : |val r * val (d64 wE2X2) + val (d64 wE1)| ≤ 1 := by
    rw [v22, v1]; have := abs_add_le (val r * (2 * (qE2 : ℝ))) qE1
    have := pm hr (show |2 * (qE2 : ℝ)| ≤ 2 * (2403 / 10000) by rw [abs_mul, abs_two]; linarith only [c2b])
    linarith only [this, ‹|val r * (2 * (qE2 : ℝ)) + qE1| ≤ _›, c1b]
  obtain ⟨fm, em⟩ := r_fma hrf f22 f1 (hm0.trans (by norm_num))
  set m := ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1) with hmd
  have htrr : |val tr * val r + val tl| ≤ 1 := by
    have := abs_add_le (val tr * val r) (val tl); have := pm htr hr
    linarith only [this, ‹|val tr * val r + val tl| ≤ _›, htl']
  obtain ⟨ftl2, etl2⟩ := r_fma ftr hrf ftl (htrr.trans (by norm_num))
  set tl2 := ExecFloat.Binary.fma tr r tl with htl2d
  have hmb : |val m| ≤ 2 := by have := abs_le_of_sub em; linarith only [this, hm0]
  have htl2b : |val tl2| ≤ 2 := by have := abs_le_of_sub etl2; linarith only [this, htrr]
  have hc0 : |val tl2 * val m + val tr| ≤ 5 := by
    have := abs_add_le (val tl2 * val m) (val tr); have := pm htl2b hmb
    linarith only [this, ‹|val tl2 * val m + val tr| ≤ _›, htr]
  obtain ⟨fc, ec⟩ := r_fma ftl2 fm ftr (hc0.trans (by norm_num))
  set c := ExecFloat.Binary.fma tl2 m tr with hcd
  rw [v22, v1] at em
  have hcb : |val c| ≤ 1 / 2 ^ 36 := by
    have := abs_le_of_sub ec
    have h3 := pm (show |val tl2| ≤ 1 / 2 ^ 61 + 10001 / 10000 * (1 / 2 ^ 36) by
      have := abs_le_of_sub etl2
      have := abs_add_le (val tr * val r) (val tl); have := pm htr hr
      linarith only [‹|val tl2| ≤ _›, ‹|val tr * val r + val tl| ≤ _›, ‹|val tr * val r| ≤ _›, htl'])
      (show |val m| ≤ 6943 / 10000 by
        have := abs_le_of_sub em
        have := abs_add_le (val r * (2 * (qE2 : ℝ))) qE1
        have := pm hr (show |2 * (qE2 : ℝ)| ≤ 2 * (2403 / 10000) by rw [abs_mul, abs_two]; linarith only [c2b])
        linarith only [‹|val m| ≤ _›, ‹|val r * (2 * (qE2 : ℝ)) + qE1| ≤ _›, ‹|val r * (2 * (qE2 : ℝ))| ≤ _›, c1b])
    have := abs_add_le (val tl2 * val m) (val tr)
    linarith only [‹|val c| ≤ _›, ‹|val tl2 * val m + val tr| ≤ _›, h3, htr]
  exact ⟨fm, em, ftl2, etl2, fc, ec, hcb⟩

set_option maxHeartbeats 4000000 in
/-- **The two `q`s** straddle `g·2^(r + tl)·2^-δ - 1` once `E` covers the error. -/
theorem pz_q {r tr tl E : Binary64} {Θ δ g : ℝ} (hrf : Fin64 r) (ftr : Fin64 tr)
    (ftl : Fin64 tl) (fE : Fin64 E) (hr : |val r| ≤ 1 / 512) (htr : |val tr| ≤ 1 / 2 ^ 53)
    (htl : |val tl| ≤ 104 / 100 / 2 ^ 47 * Θ + 1 / 2 ^ 150) (htl' : |val tl| ≤ 1 / 2 ^ 36)
    (hδ : |δ| ≤ 111 / 100 / 2 ^ 65 * Θ + 1 / 2 ^ 150) (hXa : 0 ≤ Θ) (hΘ : Θ ≤ 1014)
    (hg : |g - (1 + val tr)| ≤ (1 + val tr) / 2 ^ 64)
    (hElo : 1624 / 1000 / 2 ^ 62 + 1124 / 1000 / 2 ^ 65 * Θ ≤ val E) (hEhi : val E ≤ 1 / 2 ^ 50) :
    Fin64 (pzQ r tr tl E).1 ∧ Fin64 (pzQ r tr tl E).2 ∧ |val (pzQ r tr tl E).1| ≤ 1 ∧
      |val (pzQ r tr tl E).2| ≤ 1 ∧
      val (pzQ r tr tl E).1 ≤ g * (2 : ℝ) ^ (val r + val tl) * (2 : ℝ) ^ (-δ) - 1 ∧
      g * (2 : ℝ) ^ (val r + val tl) * (2 : ℝ) ^ (-δ) - 1 ≤ val (pzQ r tr tl E).2 := by
  dsimp only [pzQ]
  obtain ⟨f1, v1⟩ := cE1
  obtain ⟨c1b, -, -, -, -⟩ := pzCoef
  obtain ⟨fr2, er2, fA, eA, fB, eB, fP, eP, hr2P⟩ := pz_poly hrf hr
  obtain ⟨fm, em, ftl2, etl2, fc, ec, hcb⟩ := pz_c hrf ftr ftl hr htr htl'
  set r2 := r * r with hr2d
  set A := ExecFloat.Binary.fma r (d64 wE5) (d64 wE4) with hAd
  set B := ExecFloat.Binary.fma r (d64 wE3) (d64 wE2) with hBd
  set P := ExecFloat.Binary.fma r2 A B with hPd
  set m := ExecFloat.Binary.fma r (d64 wE2X2) (d64 wE1) with hmd
  set tl2 := ExecFloat.Binary.fma tr r tl with htl2d
  set c := ExecFloat.Binary.fma tl2 m tr with hcd
  have hcen := pzCenter (r := val r) (tl := val tl) (tr := val tr) (g := g)
    (δ := δ) (Θ := Θ) (r2 := val r2) (A := val A) (B := val B) (P := val P)
    (m := val m) (tl2 := val tl2) (c := val c) hr htr htl htl' hδ hXa hΘ hg
    er2 eA eB eP em etl2 ec
  have hEa : |val E| ≤ 1 / 2 ^ 50 := by
    rw [abs_le]; constructor <;> linarith only [hElo, hEhi, hXa]
  have hcE1 : |val c - val E| ≤ 1 := by
    have := abs_sub (val c) (val E); linarith only [this, hcb, hEa]
  have hcE2 : |val c + val E| ≤ 1 := by
    have := abs_add_le (val c) (val E); linarith only [this, hcb, hEa]
  obtain ⟨fcl, ecl⟩ := r_sub fc fE (hcE1.trans (by norm_num))
  obtain ⟨fch, ech⟩ := r_add fc fE (hcE2.trans (by norm_num))
  set cl := c - E with hcld
  set ch := c + E with hchd
  have hrq : |val r * val (d64 wE1)| ≤ 6932 / 10000 / 512 := by
    rw [v1]; have := pm hr c1b; linarith only [this]
  have hclb : |val cl| ≤ 1 / 2 ^ 35 := by
    have := abs_le_of_sub ecl; have := abs_sub (val c) (val E)
    linarith only [‹|val cl| ≤ _›, this, hcb, hEa]
  have hchb : |val ch| ≤ 1 / 2 ^ 35 := by
    have := abs_le_of_sub ech; have := abs_add_le (val c) (val E)
    linarith only [‹|val ch| ≤ _›, this, hcb, hEa]
  have hw1 : |val r * val (d64 wE1) + val cl| < 1 / 2 ^ 9 := by
    have := abs_add_le (val r * val (d64 wE1)) (val cl); linarith only [this, hrq, hclb]
  have hw2 : |val r * val (d64 wE1) + val ch| < 1 / 2 ^ 9 := by
    have := abs_add_le (val r * val (d64 wE1)) (val ch); linarith only [this, hrq, hchb]
  obtain ⟨fwl, ewl⟩ := r_fma_small hrf f1 fcl hw1
  obtain ⟨fwh, ewh⟩ := r_fma_small hrf f1 fch hw2
  set wl := ExecFloat.Binary.fma r (d64 wE1) cl with hwld
  set wh := ExecFloat.Binary.fma r (d64 wE1) ch with hwhd
  have hq1 : |val r2 * val P + val wl| < 1 / 2 ^ 9 := by
    have := abs_add_le (val r2 * val P) (val wl)
    have := abs_add_le (val r * val (d64 wE1)) (val cl)
    have := abs_le_of_sub ewl
    linarith only [‹|val r2 * val P + val wl| ≤ _›, hr2P, ‹|val wl| ≤ _›, ‹|val r * val (d64 wE1) + val cl| ≤ _›, hrq, hclb]
  have hq2 : |val r2 * val P + val wh| < 1 / 2 ^ 9 := by
    have := abs_add_le (val r2 * val P) (val wh)
    have := abs_add_le (val r * val (d64 wE1)) (val ch)
    have := abs_le_of_sub ewh
    linarith only [‹|val r2 * val P + val wh| ≤ _›, hr2P, ‹|val wh| ≤ _›, ‹|val r * val (d64 wE1) + val ch| ≤ _›, hrq, hchb]
  obtain ⟨fql, eql⟩ := r_fma_small fr2 fP fwl hq1
  obtain ⟨fqh, eqh⟩ := r_fma_small fr2 fP fwh hq2
  set ql := ExecFloat.Binary.fma r2 P wl with hqld
  set qh := ExecFloat.Binary.fma r2 P wh with hqhd
  rw [v1] at ewl ewh
  obtain ⟨zl, zh⟩ := pzZivReal (Λ := g * (2 : ℝ) ^ (val r + val tl) * (2 : ℝ) ^ (-δ) - 1) (r2P := val r2 * val P) (rq := val r * qE1)
    (c := val c) (Ev := val E) (Θ := Θ) (cl := val cl) (ch := val ch) (wl := val wl)
    (wh := val wh) (ql := val ql) (qh := val qh) hcen
    hElo hEhi hcb hXa ecl ech ewl ewh eql eqh
  have hql1 : |val ql| ≤ 1 := by have := abs_le_of_sub eql; linarith only [this, hq1]
  have hqh1 : |val qh| ≤ 1 := by have := abs_le_of_sub eqh; linarith only [this, hq2]
  exact ⟨fql, fqh, hql1, hqh1, zl, zh⟩

end Mathri.Pow.F64.LnCR
