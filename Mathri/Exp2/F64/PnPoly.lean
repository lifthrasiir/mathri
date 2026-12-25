/-
The polynomial of the `pN` tiers of the binary64 `exp`, `exp10` and `exp2` (`Mathri.Exp2.F64.PnEnd`):
`q = s + z²·p(z)`, where `z` is the reduced argument without its low part and `s` the linear term,
which takes the low part (and the table's tail) in, so that no operation waits for it:

    q = fma(z², fma(z, fma(z, C4, C3), C2), s)       degree 4 (`pn4Q`), `p0` and `p1`
    q = fma(z², fma(z, C3, C2), s)                   degree 3 (`pn3Q`), `p4`

and the same without FMA (`pn4nQ`, `pn3nQ`).

* `pn4Q_round`, …: `q` is within `2^-64 + 2^-69` of `s + z²·p(z)` for `|z| ≤ 2^-10`;
* `pnQ_err`: then of `b^ζ - 1`, for the whole reduced argument `ζ` close to `z`;
* `pn3Approx`: the cubic against `e^(ζ·L) - 1`, its `c2` raised to `L²·(1/2 + 0.828·h²/24)`, which
  leaves `0.172·h⁴/24` of the missing `h⁴/24` on `|ζ·L| ≤ h`.
-/
module

public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.Exp2.F64.CR.QuickPoly
public import Mathri.F64.Ops
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The Lean models -/

/-- Degree 4, with FMA. -/
def pn4Q (W : QuickWords) (z s : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (z * z)
    (ExecFloat.Binary.fma z (ExecFloat.Binary.fma z (d64 W.wC4) (d64 W.wC3)) (d64 W.wC2)) s

/-- Degree 3, with FMA. -/
def pn3Q (W : QuickWords) (z s : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (z * z) (ExecFloat.Binary.fma z (d64 W.wC3) (d64 W.wC2)) s

/-- Degree 4, without FMA. -/
def pn4nQ (W : QuickWords) (z s : Binary64) : Binary64 :=
  s + (z * z) * (d64 W.wC2 + z * (d64 W.wC3 + z * d64 W.wC4))

/-- Degree 3, without FMA. -/
def pn3nQ (W : QuickWords) (z s : Binary64) : Binary64 :=
  s + (z * z) * (d64 W.wC2 + z * d64 W.wC3)

/-! ## The roundings -/

/-- The values of the coefficients. -/
structure PnCoef (W : QuickWords) (c1 c2 c3 c4 : ℚ) : Prop where
  dec : (decodes W.wC1 c1 && decodes W.wC2 c2 && decodes W.wC3 c3 && decodes W.wC4 c4) = true
  bnd : |c1| ≤ 3 ∧ |c2| ≤ 3 ∧ |c3| ≤ 3 ∧ |c4| ≤ 3

theorem PnCoef.vals {W : QuickWords} {c1 c2 c3 c4 : ℚ} (h : PnCoef W c1 c2 c3 c4) :
    (Fin64 (d64 W.wC1) ∧ val (d64 W.wC1) = c1 ∧ |(c1 : ℝ)| ≤ 3) ∧
    (Fin64 (d64 W.wC2) ∧ val (d64 W.wC2) = c2 ∧ |(c2 : ℝ)| ≤ 3) ∧
    (Fin64 (d64 W.wC3) ∧ val (d64 W.wC3) = c3 ∧ |(c3 : ℝ)| ≤ 3) ∧
    (Fin64 (d64 W.wC4) ∧ val (d64 W.wC4) = c4 ∧ |(c4 : ℝ)| ≤ 3) := by
  have hdec := h.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨b1, b2, b3, b4⟩ := h.bnd
  have g : ∀ {c : ℚ}, |c| ≤ 3 → |(c : ℝ)| ≤ 3 := fun h => by
    have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  exact ⟨⟨f1, v1, g b1⟩, ⟨f2, v2, g b2⟩, ⟨f3, v3, g b3⟩, f4, v4, g b4⟩

/-- Rounding below `4`. -/
private theorem rnd4 {v : ℝ} (h : |v| ≤ 7 / 2) : |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 50 := by
  have := round_err v
  rw [u_val] at this
  have := η_le
  linarith

/-- The end of `q`, `w ≈ z²`, `p ≈ P` and `m ≈ w·p` (`m = w·p` with FMA). -/
private theorem pnQ_end {z w p P m s q : ℝ} (hz : |z| ≤ 1 / 1024) (hw : |w - z * z| ≤ 1 / 2 ^ 73)
    (hp : |p - P| ≤ 1 / 2 ^ 49) (hpa : |p| ≤ 7 / 2) (hm : |m - w * p| ≤ 1 / 2 ^ 71)
    (hq : |q - (m + s)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 200) :
    |q - (s + z ^ 2 * P)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 68 := by
  have hzz : |z * z| ≤ 1 / 1024 * (1 / 1024) := pm hz hz
  have m1 := pm hw hpa
  have m2 := pm hzz hp
  have e : q - (s + z ^ 2 * P) =
      (q - (m + s)) + (m - w * p) + (w - z * z) * p + z * z * (p - P) := by ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  linarith only [hq, hm, m1, m2]

private theorem mul_small {a b : Binary64} {A B : ℝ} (n : ℕ) (hn : n ≤ 1000) (fa : Fin64 a)
    (fb : Fin64 b) (ha : |val a| ≤ A) (hb : |val b| ≤ B) (hAB : A * B ≤ 1 / 2 ^ n) :
    Fin64 (a * b) ∧ |val (a * b) - val a * val b| ≤ 1 / 2 ^ (n + 54) + 1 / 2 ^ 200 := by
  have h1 : (1 : ℝ) / 2 ^ n ≤ 1 :=
    (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
  obtain ⟨f, -, -⟩ := rn_mul fa fb ha hb (hAB.trans (h1.trans (by norm_num)))
  refine ⟨f, ?_⟩
  rw [mul_val f]
  exact rnd_lt n hn ((pm ha hb).trans hAB)

/-- `q` is finite, for the last addition of `m` and `s`. -/
private theorem sum_small {m s : ℝ} (hm : |m| ≤ 1 / 2 ^ 18) (hs : |s| ≤ 9 / 10000) :
    |m + s| ≤ 1 / 2 ^ 10 := (abs_add_le _ _).trans (by linarith only [hm, hs])

private theorem wBound {z w : ℝ} (hz : |z| ≤ 1 / 1024) (hw : |w - z * z| ≤ 1 / 2 ^ 73) :
    |w| ≤ 1001 / 1000 / 2 ^ 20 := by
  have := abs_le_of_sub hw
  have h2 : |z * z| ≤ 1 / 1024 * (1 / 1024) := pm hz hz
  linarith only [this, h2]

private theorem fma_c {z a c : Binary64} (fz : Fin64 z) (fa : Fin64 a) (fc : Fin64 c)
    (hz : |val z| ≤ 1 / 1024) (ha : |val a| ≤ 7 / 2) (hc : |val c| ≤ 3) :
    Fin64 (ExecFloat.Binary.fma z a c) ∧
      |val (ExecFloat.Binary.fma z a c) - (val z * val a + val c)| ≤ 1 / 2 ^ 50 ∧
      |val (ExecFloat.Binary.fma z a c)| ≤ 7 / 2 := by
  obtain ⟨g, -, -⟩ := rn_fma fz fa fc hz ha hc (by norm_num)
  have hm := pm hz ha
  have hA : |val z * val a + val c| ≤ 301 / 100 :=
    (abs_add_le _ _).trans (by linarith only [hm, hc])
  have e := rnd4 (hA.trans (by norm_num))
  rw [← fma_val g] at e
  exact ⟨g, e, by have := abs_le_of_sub e; linarith only [this, hA]⟩

private theorem mad_c {z a c : Binary64} (fz : Fin64 z) (fa : Fin64 a) (fc : Fin64 c)
    (hz : |val z| ≤ 1 / 1024) (ha : |val a| ≤ 7 / 2) (hc : |val c| ≤ 3) :
    Fin64 (c + z * a) ∧ |val (c + z * a) - (val z * val a + val c)| ≤ 1001 / 1000 / 2 ^ 50 ∧
      |val (c + z * a)| ≤ 7 / 2 := by
  obtain ⟨gm, em⟩ := mul_small 8 (by norm_num) fz fa hz ha (by norm_num)
  have hm := pm hz ha
  have hma : |val (z * a)| ≤ 1 / 256 := by have := abs_le_of_sub em; linarith only [this, hm]
  obtain ⟨g, -, -⟩ := rn_add fc gm hc hma (by norm_num)
  have hA : |val c + val (z * a)| ≤ 301 / 100 :=
    (abs_add_le _ _).trans (by linarith only [hma, hc])
  have e := rnd4 (hA.trans (by norm_num))
  rw [← add_val g] at e
  refine ⟨g, ?_, by have := abs_le_of_sub e; linarith only [this, hA]⟩
  rw [show val (c + z * a) - (val z * val a + val c) =
    (val (c + z * a) - (val c + val (z * a))) + (val (z * a) - val z * val a) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [e, em]

/-- Two steps of Horner's rule against the exact ones. -/
private theorem horner2 {z a p c2 c3 c4 : ℝ} (hz : |z| ≤ 1 / 1024)
    (ea : |a - (z * c4 + c3)| ≤ 1001 / 1000 / 2 ^ 50) (ep : |p - (z * a + c2)| ≤ 1001 / 1000 / 2 ^ 50) :
    |p - (c2 + z * (c3 + z * c4))| ≤ 1 / 2 ^ 49 := by
  have m := pm hz ea
  rw [show p - (c2 + z * (c3 + z * c4)) = (p - (z * a + c2)) + z * (a - (z * c4 + c3)) by ring]
  refine (abs_add_le _ _).trans ?_
  linarith only [ep, m]

private theorem q_fma {z p s : Binary64} {P : ℝ} (fz : Fin64 z) (fp : Fin64 p) (fs : Fin64 s)
    (hz : |val z| ≤ 1 / 1024) (hs : |val s| ≤ 9 / 10000) (hp : |val p - P| ≤ 1 / 2 ^ 49)
    (hpa : |val p| ≤ 7 / 2) :
    Fin64 (ExecFloat.Binary.fma (z * z) p s) ∧
      |val (ExecFloat.Binary.fma (z * z) p s) - (val s + val z ^ 2 * P)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 68 := by
  obtain ⟨fw, ew⟩ := mul_small 20 (by norm_num) fz fz hz hz (by norm_num)
  have ew' : |val (z * z) - val z * val z| ≤ 1 / 2 ^ 73 := ew.trans (by norm_num)
  have hw := wBound hz ew'
  obtain ⟨g, -, -⟩ := rn_fma fw fp fs hw hpa hs (by norm_num)
  have e := rnd_lt 10 (by norm_num) (sum_small ((pm hw hpa).trans (by norm_num)) hs)
  rw [← fma_val g] at e
  exact ⟨g, pnQ_end hz ew' hp hpa (by rw [sub_self, abs_zero]; positivity) e⟩

private theorem q_mad {z p s : Binary64} {P : ℝ} (fz : Fin64 z) (fp : Fin64 p) (fs : Fin64 s)
    (hz : |val z| ≤ 1 / 1024) (hs : |val s| ≤ 9 / 10000) (hp : |val p - P| ≤ 1 / 2 ^ 49)
    (hpa : |val p| ≤ 7 / 2) :
    Fin64 (s + z * z * p) ∧
      |val (s + z * z * p) - (val s + val z ^ 2 * P)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 68 := by
  obtain ⟨fw, ew⟩ := mul_small 20 (by norm_num) fz fz hz hz (by norm_num)
  have ew' : |val (z * z) - val z * val z| ≤ 1 / 2 ^ 73 := ew.trans (by norm_num)
  have hw := wBound hz ew'
  obtain ⟨fm, em⟩ := mul_small 18 (by norm_num) fw fp hw hpa (by norm_num)
  have em' : |val (z * z * p) - val (z * z) * val p| ≤ 1 / 2 ^ 71 := em.trans (by norm_num)
  have hm : |val (z * z * p)| ≤ 1 / 2 ^ 18 := by
    have h1 := abs_le_of_sub em'
    have h2 := pm hw hpa
    linarith only [h1, h2]
  obtain ⟨g, -, -⟩ := rn_add fs fm hs hm (by norm_num)
  have e := rnd_lt 10 (by norm_num) (sum_small hm hs)
  rw [add_comm (val (z * z * p)), ← add_val g, add_comm (val s)] at e
  exact ⟨g, pnQ_end hz ew' hp hpa em' e⟩

variable {W : QuickWords} {c1 c2 c3 c4 : ℚ} {z s : Binary64}

/-- **`pn4Q`** against `s + z²·p(z)`. -/
theorem pn4Q_round (hW : PnCoef W c1 c2 c3 c4) (fz : Fin64 z) (fs : Fin64 s)
    (hz : |val z| ≤ 1 / 1024) (hs : |val s| ≤ 9 / 10000) :
    Fin64 (pn4Q W z s) ∧ |val (pn4Q W z s) - (val s + val z ^ 2 * (c2 + val z * (c3 + val z * c4)))| ≤
      1 / 2 ^ 64 + 1 / 2 ^ 68 := by
  obtain ⟨-, ⟨f2, v2, b2⟩, ⟨f3, v3, b3⟩, f4, v4, b4⟩ := hW.vals
  rw [← v2] at b2; rw [← v3] at b3; rw [← v4] at b4
  obtain ⟨ga, ea, ba⟩ := fma_c fz f4 f3 hz (b4.trans (by norm_num)) b3
  obtain ⟨gp, ep, bp⟩ := fma_c fz ga f2 hz ba b2
  rw [← v2, ← v3, ← v4]
  exact q_fma fz gp fs hz hs (horner2 hz (ea.trans (by norm_num)) (ep.trans (by norm_num))) bp

/-- **`pn4nQ`** against `s + z²·p(z)`. -/
theorem pn4nQ_round (hW : PnCoef W c1 c2 c3 c4) (fz : Fin64 z) (fs : Fin64 s)
    (hz : |val z| ≤ 1 / 1024) (hs : |val s| ≤ 9 / 10000) :
    Fin64 (pn4nQ W z s) ∧
      |val (pn4nQ W z s) - (val s + val z ^ 2 * (c2 + val z * (c3 + val z * c4)))| ≤
        1 / 2 ^ 64 + 1 / 2 ^ 68 := by
  obtain ⟨-, ⟨f2, v2, b2⟩, ⟨f3, v3, b3⟩, f4, v4, b4⟩ := hW.vals
  rw [← v2] at b2; rw [← v3] at b3; rw [← v4] at b4
  obtain ⟨ga, ea, ba⟩ := mad_c fz f4 f3 hz (b4.trans (by norm_num)) b3
  obtain ⟨gp, ep, bp⟩ := mad_c fz ga f2 hz ba b2
  rw [← v2, ← v3, ← v4]
  exact q_mad fz gp fs hz hs (horner2 hz ea ep) bp

/-- **`pn3Q`** against `s + z²·p(z)`. -/
theorem pn3Q_round (hW : PnCoef W c1 c2 c3 c4) (fz : Fin64 z) (fs : Fin64 s)
    (hz : |val z| ≤ 1 / 1024) (hs : |val s| ≤ 9 / 10000) :
    Fin64 (pn3Q W z s) ∧ |val (pn3Q W z s) - (val s + val z ^ 2 * (c2 + val z * c3))| ≤
      1 / 2 ^ 64 + 1 / 2 ^ 68 := by
  obtain ⟨-, ⟨f2, v2, b2⟩, ⟨f3, v3, b3⟩, -⟩ := hW.vals
  rw [← v2] at b2; rw [← v3] at b3
  obtain ⟨gp, ep, bp⟩ := fma_c fz f3 f2 hz (b3.trans (by norm_num)) b2
  rw [← v2, ← v3]
  exact q_fma fz gp fs hz hs (by
    rw [add_comm (val (d64 W.wC2)) (val z * val (d64 W.wC3))]; exact ep.trans (by norm_num)) bp

/-- **`pn3nQ`** against `s + z²·p(z)`. -/
theorem pn3nQ_round (hW : PnCoef W c1 c2 c3 c4) (fz : Fin64 z) (fs : Fin64 s)
    (hz : |val z| ≤ 1 / 1024) (hs : |val s| ≤ 9 / 10000) :
    Fin64 (pn3nQ W z s) ∧ |val (pn3nQ W z s) - (val s + val z ^ 2 * (c2 + val z * c3))| ≤
      1 / 2 ^ 64 + 1 / 2 ^ 68 := by
  obtain ⟨-, ⟨f2, v2, b2⟩, ⟨f3, v3, b3⟩, -⟩ := hW.vals
  rw [← v2] at b2; rw [← v3] at b3
  obtain ⟨gp, ep, bp⟩ := mad_c fz f3 f2 hz (b3.trans (by norm_num)) b2
  rw [← v2, ← v3]
  exact q_mad fz gp fs hz hs (by
    rw [add_comm (val (d64 W.wC2)) (val z * val (d64 W.wC3))]; exact ep.trans (by norm_num)) bp

/-! ## Against `b^ζ - 1` -/

/-- **`q` against `E + R`**: `s ≈ c1·ζ + R`, `z` within `e` of `ζ`, and the polynomial at `ζ` within `B`
of `E`. -/
theorem pnQ_err {q s z ζ c1 c2 c3 c4 E R σ e K B ρ : ℝ}
    (hq : |q - (s + z ^ 2 * (c2 + z * (c3 + z * c4)))| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 68)
    (hs : |s - (c1 * ζ + R)| ≤ σ) (hz : |z| ≤ ρ) (hζ : |ζ| ≤ ρ) (he : |z - ζ| ≤ e)
    (hK : 2 * ρ * |c2| + 3 * ρ ^ 2 * |c3| + 4 * ρ ^ 3 * |c4| ≤ K)
    (hB : |ζ * (c1 + c2 * ζ + c3 * ζ ^ 2 + c4 * ζ ^ 3) - E| ≤ B) :
    |q - (E + R)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 68 + σ + e * K + B := by
  have h0 : 0 ≤ ρ := (abs_nonneg _).trans hz
  have hzz : |z * z| ≤ ρ * ρ := pm hz hz
  have hζζ : |ζ * ζ| ≤ ρ * ρ := pm hζ hζ
  have hs1 : |z + ζ| ≤ 2 * ρ := (abs_add_le _ _).trans (by linarith only [hz, hζ])
  have hs2 : |z * z + ζ * ζ| ≤ 2 * (ρ * ρ) := (abs_add_le _ _).trans (by linarith only [hzz, hζζ])
  have hs3 : |z * z + z * ζ + ζ * ζ| ≤ 3 * ρ ^ 2 := by
    have h1 := abs_add_le (z * z + z * ζ) (ζ * ζ)
    have h2 := abs_add_le (z * z) (z * ζ)
    have h3 : |z * ζ| ≤ ρ * ρ := pm hz hζ
    linarith only [h1, h2, h3, hzz, hζζ]
  have hs4 : |(z + ζ) * (z * z + ζ * ζ)| ≤ 4 * ρ ^ 3 := (pm hs1 hs2).trans (le_of_eq (by ring))
  have hD : |(z + ζ) * c2 + (z * z + z * ζ + ζ * ζ) * c3 + (z + ζ) * (z * z + ζ * ζ) * c4| ≤ K := by
    refine le_trans ?_ hK
    have h1 := abs_add_le ((z + ζ) * c2 + (z * z + z * ζ + ζ * ζ) * c3)
      ((z + ζ) * (z * z + ζ * ζ) * c4)
    have h2 := abs_add_le ((z + ζ) * c2) ((z * z + z * ζ + ζ * ζ) * c3)
    have g1 := pm hs1 (le_refl |c2|)
    have g2 := pm hs3 (le_refl |c3|)
    have g3 := pm hs4 (le_refl |c4|)
    linarith only [h1, h2, g1, g2, g3]
  have m := pm he hD
  have e : q - (E + R) = (q - (s + z ^ 2 * (c2 + z * (c3 + z * c4)))) + (s - (c1 * ζ + R)) +
      (z - ζ) * ((z + ζ) * c2 + (z * z + z * ζ + ζ * ζ) * c3 + (z + ζ) * (z * z + ζ * ζ) * c4) +
      (ζ * (c1 + c2 * ζ + c3 * ζ ^ 2 + c4 * ζ ^ 3) - E) := by ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  linarith only [hq, hs, m, hB]

/-! ## The cubic -/

private theorem quartic {t h : ℝ} (ht : |t| ≤ h) :
    |t ^ 2 * (828 / 1000 * h ^ 2) - t ^ 4| ≤ 172 / 1000 * h ^ 4 := by
  have h2 : t ^ 2 ≤ h ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ht 2
  have h0 : 0 ≤ t ^ 2 := sq_nonneg t
  rw [show t ^ 4 = t ^ 2 * t ^ 2 by ring, show h ^ 4 = h ^ 2 * h ^ 2 by ring]
  set a := t ^ 2
  set b := h ^ 2
  have hb : 0 ≤ b := h0.trans h2
  rw [abs_le]; constructor
  · have := mul_nonneg (sub_nonneg.2 h2) (by linarith only [h0, hb] : 0 ≤ a + 172 / 1000 * b)
    linarith only [this]
  · have h3 := sq_nonneg (a - 414 / 1000 * b)
    have h4 := mul_nonneg hb hb
    linarith only [h3, h4]

/-- What the quadratic coefficient of `e^t` has above `1/2`, for `|t| ≤ h`. -/
def pnKap (h : ℚ) : ℚ := 828 / 1000 * h ^ 2 / 24

/-- The coefficients of the cubic `(e^(r·L) - 1)/r`, for `L` in `[lo, hi]` and `|r| ≤ ρ`, with its
error, to `B`. -/
def pn3PolyOK (lo hi ρ B c1 c2 c3 : ℚ) : Bool :=
  decide (0 ≤ lo) && decide (0 ≤ ρ) && decide (hi * ρ ≤ 1) &&
  decide (ρ * coefD lo hi c1 1 1 +
    ρ ^ 2 * (coefD lo hi (c2 - pnKap (hi * ρ) * lo ^ 2) 2 2 +
      pnKap (hi * ρ) * (hi ^ 2 - lo ^ 2)) +
    ρ ^ 3 * coefD lo hi c3 3 6 + 172 / 24000 * (hi * ρ) ^ 4 + (hi * ρ) ^ 5 / 120 +
      (hi * ρ) ^ 6 * (7 / 4320) ≤ B)

/-- **The cubic** against `e^(z·L) - 1`. -/
theorem pn3Approx {lo hi ρ B c1 c2 c3 : ℚ} (h : pn3PolyOK lo hi ρ B c1 c2 c3 = true)
    {L : ℝ} (hL : L ∈ Set.Icc (lo : ℝ) hi) {z : ℝ} (hz : |z| ≤ ρ) :
    |z * ((c1 : ℝ) + c2 * z + c3 * z ^ 2) - (Real.exp (z * L) - 1)| ≤ (B : ℝ) := by
  unfold pn3PolyOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h0, hρ⟩, hh1⟩, hB⟩ := h
  have h' := (Rat.cast_le (K := ℝ)).2 hB
  push_cast at h'
  have h0' : (0 : ℝ) ≤ lo := by exact_mod_cast h0
  have hL0 : 0 ≤ L := h0'.trans hL.1
  have hta : |z * L| ≤ (hi : ℝ) * ρ := by
    rw [abs_mul, abs_of_nonneg hL0, mul_comm]
    exact mul_le_mul hL.2 hz (abs_nonneg _) (hL0.trans hL.2)
  have hT := Mathri.Real.exp_taylor5 (t := z * L) (hta.trans (by exact_mod_cast hh1))
  have q4 := quartic hta
  have q5 : |(z * L) ^ 5| ≤ ((hi : ℝ) * ρ) ^ 5 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hta 5
  have q6 : |z * L| ^ 6 ≤ ((hi : ℝ) * ρ) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hta 6
  have hκ : (pnKap (hi * ρ) : ℝ) = 828 / 1000 * ((hi : ℝ) * ρ) ^ 2 / 24 := by
    unfold pnKap; push_cast; ring
  have hκ0 : (0 : ℝ) ≤ pnKap (hi * ρ) := by rw [hκ]; positivity
  have d2 := coefD_spec (c2 - pnKap (hi * ρ) * lo ^ 2) 2 2 (by norm_num) h0 hL
  push_cast at d2
  generalize (pnKap (hi * ρ) : ℝ) = κ at *
  have c2' : |(c2 : ℝ) - L ^ 2 * (1 / 2 + κ)| ≤
      (coefD lo hi (c2 - pnKap (hi * ρ) * lo ^ 2) 2 2 : ℝ) + κ * ((hi : ℝ) ^ 2 - (lo : ℝ) ^ 2) := by
    have m1 := pow_le_pow_left₀ h0' hL.1 2
    have m2 := pow_le_pow_left₀ hL0 hL.2 2
    have m3 : |κ * (L ^ 2 - (lo : ℝ) ^ 2)| ≤ κ * ((hi : ℝ) ^ 2 - (lo : ℝ) ^ 2) := by
      rw [abs_of_nonneg (mul_nonneg hκ0 (sub_nonneg.2 m1))]
      exact mul_le_mul_of_nonneg_left (sub_le_sub_right m2 _) hκ0
    rw [show (c2 : ℝ) - L ^ 2 * (1 / 2 + κ) =
      ((c2 : ℝ) - κ * (lo : ℝ) ^ 2 - L ^ 2 / 2) - κ * (L ^ 2 - (lo : ℝ) ^ 2) by ring]
    exact (abs_sub _ _).trans (add_le_add d2 m3)
  have d1 := coefD_spec c1 1 1 (by norm_num) h0 hL
  have d3 := coefD_spec c3 3 6 (by norm_num) h0 hL
  simp only [pow_one, Nat.cast_one, div_one, Nat.cast_ofNat] at d1 d3
  have t1 := quickTerm hz (i := 1) d1
  have t2 := quickTerm hz (i := 2) c2'
  have t3 := quickTerm hz (i := 3) d3
  simp only [pow_one] at t1
  set t := z * L with ht
  have e : z * ((c1 : ℝ) + c2 * z + c3 * z ^ 2) - (Real.exp t - 1) =
      z * ((c1 : ℝ) - L) + z ^ 2 * ((c2 : ℝ) - L ^ 2 * (1 / 2 + κ)) +
        z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6) +
      ((t ^ 2 * (828 / 1000 * ((hi : ℝ) * ρ) ^ 2) - t ^ 4) / 24 - t ^ 5 / 120 -
        (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120))) := by
    rw [hκ, ht]; ring
  rw [e]
  have a1 := abs_add4 (z * ((c1 : ℝ) - L)) (z ^ 2 * ((c2 : ℝ) - L ^ 2 * (1 / 2 + κ)))
    (z ^ 3 * ((c3 : ℝ) - L ^ 3 / 6))
    ((t ^ 2 * (828 / 1000 * ((hi : ℝ) * ρ) ^ 2) - t ^ 4) / 24 - t ^ 5 / 120 -
        (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)))
  have a2 := abs_sub ((t ^ 2 * (828 / 1000 * ((hi : ℝ) * ρ) ^ 2) - t ^ 4) / 24 - t ^ 5 / 120)
    (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120))
  have a3 := abs_sub ((t ^ 2 * (828 / 1000 * ((hi : ℝ) * ρ) ^ 2) - t ^ 4) / 24) (t ^ 5 / 120)
  rw [abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24),
    abs_of_pos (by norm_num : (0 : ℝ) < 120)] at a3
  linarith only [a1, a2, a3, t1, t2, t3, q4, q5, q6, hT, h']

end Mathri.Exp2
