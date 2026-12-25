/-
What the kernels of the fast paths of the binary64 `exp2m1` and `exp10m1` share (`Mathri.Expm1.M1Ker`;
`expm1`'s own is `Mathri.Expm1.kerE`). They take `t` and `lam` with `2^(k/512) = t·(1 + lam)`, `t` with
42 bits, and

    q = fma(r, P(r), l),   l = fma(lam, r·D1, lam) ≈ lam·(1 + r·log b)

* `kerB_lam`: `l` against `lam·e^z`, `z = r·log b`: `lam·z²/2` is `0.49·2^-63`;
* `kerB_l`: `l` with its roundings;
* `kerB_V`: `t + t·q` against `b^x`, for `q` within `δ·2^-63` of `e^z - 1 + l`.
-/
module

public import Mathri.F64.Ops
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `|e^z - 1 - z| ≤ 2.293·10^-7`, `z²/2`. -/
private theorem expz {z : ℝ} (hz : |z| ≤ 67691 / 10 ^ 8) : |Real.exp z - 1 - z| ≤ 2293 / 10 ^ 10 := by
  have h := quickE_poly hz
  have hzz : |z ^ 2| ≤ 67691 / 10 ^ 8 * (67691 / 10 ^ 8) := by rw [sq]; exact pm hz hz
  have hc : |z * (750599952838479 / 4503599627370496 + z * (6004799503160661 / 144115188075855872))| ≤
      2 / 10 ^ 4 := by
    have h4 := pm hz (abs_of_pos (by norm_num : (0 : ℝ) < 6004799503160661 / 144115188075855872)).le
    refine (pm hz ((abs_add_le _ _).trans (add_le_add
      (abs_of_pos (by norm_num : (0 : ℝ) < 750599952838479 / 4503599627370496)).le h4))).trans ?_
    norm_num
  have hP : |1 / 2 + z * (750599952838479 / 4503599627370496 +
      z * (6004799503160661 / 144115188075855872))| ≤ 5002 / 10000 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    norm_num at hc ⊢; linarith only [hc]
  have m := pm hzz hP
  rw [show Real.exp z - 1 - z = z ^ 2 * (1 / 2 + z * (750599952838479 / 4503599627370496 +
      z * (6004799503160661 / 144115188075855872))) - (z + z ^ 2 * (1 / 2 +
      z * (750599952838479 / 4503599627370496 + z * (6004799503160661 / 144115188075855872))) -
      (Real.exp z - 1)) by ring]
  refine (abs_sub _ _).trans ?_
  norm_num at m h ⊢; linarith only [m, h]

/-- `l = fma(lam, r·c, lam)` with its roundings, for `|r·c| ≤ 7/10^4`. -/
theorem kerB_l {lam r c : Binary64} {z : ℝ} (fl : Fin64 lam) (fr : Fin64 r) (fc : Fin64 c)
    (hlam : |val lam| ≤ 1 / 2 ^ 42) (hr : |val r| ≤ 1 / 1000) (hc : |val c| ≤ 3)
    (hz : |z| ≤ 67691 / 10 ^ 8) (hrc : |val r * val c - z| ≤ 1 / 2 ^ 55) :
    Fin64 (ExecFloat.Binary.fma lam (r * c) lam) ∧
      |val (ExecFloat.Binary.fma lam (r * c) lam) - val lam * (1 + z)| ≤ 1 / 2 ^ 90 ∧
      |val (ExecFloat.Binary.fma lam (r * c) lam)| ≤ 1 / 2 ^ 41 := by
  obtain ⟨gm, -, -⟩ := rn_mul fr fc hr hc (by norm_num)
  have h0 : |val r * val c| ≤ 7 / 10 ^ 4 := by
    have := abs_le_of_sub hrc; norm_num at this hz ⊢; linarith only [this, hz]
  have em := rnd_lt (v := val r * val c) 10 (by norm_num) (h0.trans (by norm_num))
  rw [← mul_val gm] at em
  have hm : |val (r * c)| ≤ 1 / 1000 := by
    have := abs_le_of_sub em; norm_num at this h0 ⊢; linarith only [this, h0]
  obtain ⟨gl, -, -⟩ := rn_fma fl gm fl hlam hm hlam (by norm_num)
  have hL : |val lam * val (r * c) + val lam| ≤ 1 / 2 ^ 41 :=
    (abs_add_le _ _).trans ((add_le_add (pm hlam hm) hlam).trans (by norm_num))
  have el := rnd_lt 41 (by norm_num) hL
  rw [← fma_val gl] at el
  set l := ExecFloat.Binary.fma lam (r * c) lam
  have e1 : |val l - val lam * (1 + z)| ≤ 1 / 2 ^ 90 := by
    have e : val l - val lam * (1 + z) = (val l - (val lam * val (r * c) + val lam)) +
        val lam * (val (r * c) - val r * val c) + val lam * (val r * val c - z) := by ring
    rw [e]
    have a1 := abs_add_le ((val l - (val lam * val (r * c) + val lam)) +
      val lam * (val (r * c) - val r * val c)) (val lam * (val r * val c - z))
    have a2 := abs_add_le (val l - (val lam * val (r * c) + val lam))
      (val lam * (val (r * c) - val r * val c))
    have m1 := pm hlam em
    have m2 := pm hlam hrc
    linarith only [a1, a2, el, m1, m2]
  refine ⟨gl, e1, ?_⟩
  have hz1 : |1 + z| ≤ 1001 / 1000 := (abs_add_le _ _).trans (by
    rw [abs_one]; norm_num at hz ⊢; linarith only [hz])
  have := abs_le_of_sub e1
  have m := pm hlam hz1
  norm_num at this m ⊢; linarith only [this, m]

/-- `q` against `E + lam·(1 + E)`, `E = e^z - 1`. -/
theorem kerB_lam {q l lam z δ : ℝ} (hlam : |lam| ≤ 1 / 2 ^ 42) (hz : |z| ≤ 67691 / 10 ^ 8)
    (hl : |l - lam * (1 + z)| ≤ 1 / 2 ^ 90) (hq : |q - ((Real.exp z - 1) + l)| ≤ δ / 2 ^ 63) :
    |q - (Real.exp z - 1 + lam * (1 + (Real.exp z - 1)))| ≤ (δ + 49 / 100) / 2 ^ 63 := by
  have m := pm hlam (expz hz)
  have e : q - (Real.exp z - 1 + lam * (1 + (Real.exp z - 1))) =
      (q - ((Real.exp z - 1) + l)) + (l - lam * (1 + z)) + -(lam * (Real.exp z - 1 - z)) := by ring
  rw [e]
  have a1 := abs_add_le ((q - ((Real.exp z - 1) + l)) + (l - lam * (1 + z)))
    (-(lam * (Real.exp z - 1 - z)))
  have a2 := abs_add_le (q - ((Real.exp z - 1) + l)) (l - lam * (1 + z))
  rw [abs_neg] at a1
  linarith only [a1, a2, m, hl, hq]

/-- `t + t·q` against `t·(1 + lam)·e^z`, for a table entry `h·(1 + lam) ≈ A`. -/
theorem kerB_V {s h lam q z A δ : ℝ} (hs : 0 < s) (h1 : 1 ≤ h) (hlam : |lam| ≤ 1 / 2 ^ 42)
    (hT : |h * (1 + lam) - A| ≤ h * (1 + lam) / 2 ^ 74) (hz : |z| ≤ 67691 / 10 ^ 8)
    (hδ : δ ≤ 100)
    (hq : |q - (Real.exp z - 1 + lam * (1 + (Real.exp z - 1)))| ≤ δ / 2 ^ 63) :
    |q| ≤ 679 / 10 ^ 6 ∧
      |s * h * q + s * h - s * A * Real.exp z| ≤ (δ + 1 / 200) / 2 ^ 63 * (s * h) := by
  have hh : 0 < h := by linarith only [h1]
  have hE := quickEE hz
  set E := Real.exp z - 1 with hEd
  have hE1 : |1 + E| ≤ 1001 / 1000 :=
    (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hE])
  have hEt : |E + lam * (1 + E)| ≤ 678 / 1000000 + 1 / 2 ^ 42 * (1001 / 1000) :=
    (abs_add_le _ _).trans (add_le_add hE (pm hlam hE1))
  refine ⟨by have := abs_le_of_sub hq; linarith only [this, hEt, hδ], ?_⟩
  have hT' : |h * (1 + lam) - A| ≤ 2 / 2 ^ 74 * h := by
    have := (abs_le.1 hlam).2
    nlinarith only [hT, this, hh]
  have m1 := pm hT' hE1
  have m2 := pm (abs_of_pos hh).le hq
  have e : s * h * q + s * h - s * A * Real.exp z =
      s * ((h * (1 + lam) - A) * (1 + E) + h * (q - (E + lam * (1 + E)))) := by rw [hEd]; ring
  rw [e, abs_mul, abs_of_pos hs]
  have a1 := abs_add_le ((h * (1 + lam) - A) * (1 + E)) (h * (q - (E + lam * (1 + E))))
  have hsum : |(h * (1 + lam) - A) * (1 + E) + h * (q - (E + lam * (1 + E)))| ≤
      (δ + 1 / 200) / 2 ^ 63 * h := by linarith only [a1, m1, m2, hh]
  have := mul_le_mul_of_nonneg_left hsum hs.le
  linarith only [this]

end Mathri.Expm1
