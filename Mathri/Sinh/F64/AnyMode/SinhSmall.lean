/-
The small path of the binary64 `sinh` program of every mode (`Mathri.Sinh.shaF`) on real numbers,
every operation within `2^-52·|v| + 2^-199` of its exact result `v` (`Mathri.F64.weakM`):
`shaSmall_real`, `a + l` against `sinh a` on `[2^-26, 1/8]`, `l` within `2^-50·a³` of `a³·P(a²)`
(`P` with `p0`'s coefficients; `shaSmall_q`, `shaSmall_l`) and that within `2^-55·a` of `sinh a - a`
(`Mathri.Real.sinh_taylor9`).
-/
module

public import Mathri.F64.Err
import Mathri.Real.Sinh

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64

/-- The small path up to `q`: `s` against `a²` relatively, `q` against `P(a²)` absolutely. -/
private theorem shaSmall_q {a s q3 q2 q C3 C5 C7 C9 : ℝ} (ha1 : 1 / 2 ^ 26 ≤ a) (ha2 : a ≤ 1 / 8)
    (hC3 : |C3 - 1 / 6| ≤ 1 / 2 ^ 56) (hC5 : |C5 - 1 / 120| ≤ 1 / 2 ^ 62)
    (hC7 : |C7 - 1 / 5040| ≤ 1 / 2 ^ 72) (hC9 : |C9 - 1 / 362880| ≤ 1 / 2 ^ 72)
    (es : |s - a * a| ≤ 1 / 4503599627370496 * |a * a| + 1 / 2 ^ 199)
    (e3 : |q3 - (s * C9 + C7)| ≤ 1 / 4503599627370496 * |s * C9 + C7| + 1 / 2 ^ 199)
    (e2 : |q2 - (s * q3 + C5)| ≤ 1 / 4503599627370496 * |s * q3 + C5| + 1 / 2 ^ 199)
    (eq : |q - (s * q2 + C3)| ≤ 1 / 4503599627370496 * |s * q2 + C3| + 1 / 2 ^ 199) :
    |s - a * a| ≤ a * a / 2 ^ 51 ∧ |q - (C3 + a * a * (C5 + a * a * (C7 + a * a * C9)))| ≤ 1 / 2 ^ 53 ∧
      |q| ≤ 1 / 3 ∧ |C3 + a * a * (C5 + a * a * (C7 + a * a * C9))| ≤ 1 / 4 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  set a2 := a * a with ha2d
  have a2p : 1 / 2 ^ 52 ≤ a2 := by
    have := mul_le_mul ha1 ha1 (by norm_num) ha0.le; norm_num at this ⊢; linarith only [this]
  have a2u : a2 ≤ 1 / 2 ^ 6 := by
    have := mul_le_mul ha2 ha2 ha0.le (by norm_num); norm_num at this ⊢; linarith only [this]
  have a2a : |a2| = a2 := abs_of_pos (by linarith only [a2p])
  -- `s`, relatively
  have ds : |s - a2| ≤ a2 / 2 ^ 51 := by
    rw [a2a] at es; linarith only [es, a2p]
  have ds' : |s - a2| ≤ 1 / 2 ^ 57 := by linarith only [ds, a2u]
  have hs : |s| ≤ 1 / 2 ^ 5 := by
    have := abs_le_of_sub ds'; rw [a2a] at this; linarith only [this, a2u]
  -- the polynomial, absolutely
  have c9 : |C9| ≤ 1 / 2 ^ 18 := by have := abs_le_of_sub hC9; norm_num at this ⊢; linarith only [this]
  have c7 : |C7| ≤ 1 / 2 ^ 12 := by have := abs_le_of_sub hC7; norm_num at this ⊢; linarith only [this]
  have c5 : |C5| ≤ 1 / 2 ^ 6 := by have := abs_le_of_sub hC5; norm_num at this ⊢; linarith only [this]
  have c3 : |C3| ≤ 1 / 5 := by have := abs_le_of_sub hC3; norm_num at this ⊢; linarith only [this]
  set r3 := C7 + a2 * C9 with hr3
  set r2 := C5 + a2 * r3 with hr2
  set P := C3 + a2 * r2 with hP
  have a2b : |a2| ≤ 1 / 2 ^ 6 := by rw [a2a]; exact a2u
  have br3 : |r3| ≤ 1 / 2 ^ 11 := (abs_add_le _ _).trans (by
    have := pm a2b c9; linarith only [this, c7])
  have br2 : |r2| ≤ 1 / 2 ^ 5 := (abs_add_le _ _).trans (by
    have := pm a2b br3; linarith only [this, c5])
  have b3 : |s * C9 + C7| ≤ 1 / 2 ^ 11 := (abs_add_le _ _).trans (by
    have := pm hs c9; linarith only [this, c7])
  have d3 : |q3 - r3| ≤ 1 / 2 ^ 61 := by
    have x1 : |q3 - (s * C9 + C7)| ≤ 1 / 2 ^ 62 := by
      have := mul_le_mul_of_nonneg_left b3 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
      linarith only [e3, this]
    have x2 := pm ds' c9
    have e : q3 - r3 = (q3 - (s * C9 + C7)) + (s - a2) * C9 := by rw [hr3]; ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [x1, x2])
  have hq3 : |q3| ≤ 1 / 2 ^ 10 := by have := abs_le_of_sub d3; linarith only [this, br3]
  have b2 : |s * q3 + C5| ≤ 1 / 2 ^ 5 := (abs_add_le _ _).trans (by
    have := pm hs hq3; linarith only [this, c5])
  have d2 : |q2 - r2| ≤ 1 / 2 ^ 56 := by
    have x1 : |q2 - (s * q3 + C5)| ≤ 1 / 2 ^ 57 + 1 / 2 ^ 199 := by
      have := mul_le_mul_of_nonneg_left b2 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
      linarith only [e2, this]
    have x2 := pm hs d3
    have x3 := pm ds' br3
    have e : q2 - r2 = (q2 - (s * q3 + C5)) + s * (q3 - r3) + (s - a2) * r3 := by rw [hr2]; ring
    rw [e]
    have := abs_add_le ((q2 - (s * q3 + C5)) + s * (q3 - r3)) ((s - a2) * r3)
    have := abs_add_le (q2 - (s * q3 + C5)) (s * (q3 - r3))
    linarith only [x1, x2, x3, ‹|q2 - (s * q3 + C5) + s * (q3 - r3) + (s - a2) * r3| ≤ _›,
      ‹|q2 - (s * q3 + C5) + s * (q3 - r3)| ≤ _›]
  have hq2 : |q2| ≤ 1 / 2 ^ 4 := by have := abs_le_of_sub d2; linarith only [this, br2]
  have b1 : |s * q2 + C3| ≤ 1 / 4 := (abs_add_le _ _).trans (by
    have := pm hs hq2; linarith only [this, c3])
  have bP : |P| ≤ 1 / 4 := (abs_add_le _ _).trans (by
    have := pm a2b br2; linarith only [this, c3])
  have dq : |q - P| ≤ 1 / 2 ^ 53 := by
    have x1 : |q - (s * q2 + C3)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 199 := by
      have := mul_le_mul_of_nonneg_left b1 (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
      linarith only [eq, this]
    have x2 := pm hs d2
    have x3 := pm ds' br2
    have e : q - P = (q - (s * q2 + C3)) + s * (q2 - r2) + (s - a2) * r2 := by rw [hP]; ring
    rw [e]
    have := abs_add_le ((q - (s * q2 + C3)) + s * (q2 - r2)) ((s - a2) * r2)
    have := abs_add_le (q - (s * q2 + C3)) (s * (q2 - r2))
    linarith only [x1, x2, x3, ‹|q - (s * q2 + C3) + s * (q2 - r2) + (s - a2) * r2| ≤ _›,
      ‹|q - (s * q2 + C3) + s * (q2 - r2)| ≤ _›]
  have hq : |q| ≤ 1 / 3 := by have := abs_le_of_sub dq; linarith only [this, bP]
  exact ⟨ds, dq, hq, bP⟩

/-- The small path from `q` on: `l = a·(s·q)`, against `a³·P` relatively. -/
private theorem shaSmall_l {a s q t l P : ℝ} (ha1 : 1 / 2 ^ 26 ≤ a)
    (ds : |s - a * a| ≤ a * a / 2 ^ 51) (dq : |q - P| ≤ 1 / 2 ^ 53) (hq : |q| ≤ 1 / 3)
    (bP : |P| ≤ 1 / 4)
    (et : |t - s * q| ≤ 1 / 4503599627370496 * |s * q| + 1 / 2 ^ 199)
    (el : |l - a * t| ≤ 1 / 4503599627370496 * |a * t| + 1 / 2 ^ 199) :
    |l - a * (a * a * P)| ≤ a * (a * a) / 2 ^ 50 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  set a2 := a * a with ha2d
  have a2p : 1 / 2 ^ 52 ≤ a2 := by
    have := mul_le_mul ha1 ha1 (by norm_num) ha0.le; norm_num at this ⊢; linarith only [this]
  have a2a : |a2| = a2 := abs_of_pos (by linarith only [a2p])
  -- `t` against `a²·P`, relatively
  have hsa : |s| ≤ 2 * a2 := by have := abs_le_of_sub ds; linarith only [this, a2a, a2p]
  have dt : |t - a2 * P| ≤ a2 / 2 ^ 51 := by
    have x1 : |t - s * q| ≤ 2 * a2 * (1 / 3) / 4503599627370496 + 1 / 2 ^ 199 := by
      have := pm hsa hq
      have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
      linarith only [et, this]
    have x2 := pm ds hq
    have x3 : |a2 * (q - P)| ≤ a2 * (1 / 2 ^ 53) := by
      rw [abs_mul, a2a]; exact mul_le_mul_of_nonneg_left dq (by linarith only [a2p])
    have e : t - a2 * P = (t - s * q) + (s - a2) * q + a2 * (q - P) := by ring
    rw [e]
    have := abs_add_le ((t - s * q) + (s - a2) * q) (a2 * (q - P))
    have := abs_add_le (t - s * q) ((s - a2) * q)
    have tiny : (1 : ℝ) / 2 ^ 199 ≤ a2 / 2 ^ 100 := by linarith only [a2p]
    linarith only [x1, x2, x3, tiny, ‹|t - s * q + (s - a2) * q + a2 * (q - P)| ≤ _›,
      ‹|t - s * q + (s - a2) * q| ≤ _›]
  have ht : |t| ≤ a2 / 2 := by
    have h1 := abs_le_of_sub dt
    have h' : |a2 * P| ≤ a2 * (1 / 4) := by
      rw [abs_mul, a2a]; exact mul_le_mul_of_nonneg_left bP (by linarith only [a2p])
    linarith only [h1, h', a2p]
  -- `l` against `a³·P`
  have a3p : 1 / 2 ^ 78 ≤ a * a2 := by
    have := mul_le_mul ha1 a2p (by norm_num) ha0.le; norm_num at this ⊢; linarith only [this]
  have dl : |l - a * (a2 * P)| ≤ a * a2 / 2 ^ 50 := by
    have x1 : |l - a * t| ≤ a * (a2 / 2) / 4503599627370496 + 1 / 2 ^ 199 := by
      have : |a * t| ≤ a * (a2 / 2) := by
        rw [abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left ht ha0.le
      have := mul_le_mul_of_nonneg_left this (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
      linarith only [el, this]
    have x2 : |a * (t - a2 * P)| ≤ a * (a2 / 2 ^ 51) := by
      rw [abs_mul, abs_of_pos ha0]; exact mul_le_mul_of_nonneg_left dt ha0.le
    have e : l - a * (a2 * P) = (l - a * t) + a * (t - a2 * P) := by ring
    rw [e]
    have := abs_add_le (l - a * t) (a * (t - a2 * P))
    have tiny : (1 : ℝ) / 2 ^ 199 ≤ a * a2 / 2 ^ 100 := by linarith only [a3p]
    have e2 : a * (a2 / 2) / 4503599627370496 = a * a2 / 2 ^ 53 := by ring
    have e3 : a * (a2 / 2 ^ 51) = a * a2 / 2 ^ 51 := by ring
    linarith only [x1, x2, this, tiny, e2, e3]
  exact dl

/-- **The small path**: `s = a·a`, `q3 = fma(s, C9, C7)`, `q2 = fma(s, q3, C5)`,
`q = fma(s, q2, C3)`, `t = s·q`, `l = a·t`, each rounded, against `sinh a`, on
`2^-26 ≤ a ≤ 1/8`. -/
theorem shaSmall_real {a s q3 q2 q t l C3 C5 C7 C9 : ℝ} (ha1 : 1 / 2 ^ 26 ≤ a) (ha2 : a ≤ 1 / 8)
    (hC3 : |C3 - 1 / 6| ≤ 1 / 2 ^ 56) (hC5 : |C5 - 1 / 120| ≤ 1 / 2 ^ 62)
    (hC7 : |C7 - 1 / 5040| ≤ 1 / 2 ^ 72) (hC9 : |C9 - 1 / 362880| ≤ 1 / 2 ^ 72)
    (es : |s - a * a| ≤ 1 / 4503599627370496 * |a * a| + 1 / 2 ^ 199)
    (e3 : |q3 - (s * C9 + C7)| ≤ 1 / 4503599627370496 * |s * C9 + C7| + 1 / 2 ^ 199)
    (e2 : |q2 - (s * q3 + C5)| ≤ 1 / 4503599627370496 * |s * q3 + C5| + 1 / 2 ^ 199)
    (eq : |q - (s * q2 + C3)| ≤ 1 / 4503599627370496 * |s * q2 + C3| + 1 / 2 ^ 199)
    (et : |t - s * q| ≤ 1 / 4503599627370496 * |s * q| + 1 / 2 ^ 199)
    (el : |l - a * t| ≤ 1 / 4503599627370496 * |a * t| + 1 / 2 ^ 199) :
    |a + l - Real.sinh a| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |Real.sinh a| ∧ |l| ≤ |a| / 4 := by
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) ha1
  obtain ⟨ds, dq, hq, bP⟩ := shaSmall_q ha1 ha2 hC3 hC5 hC7 hC9 es e3 e2 eq
  have dl := shaSmall_l ha1 ds dq hq bP et el
  set a2 := a * a with ha2d
  have a2p : 1 / 2 ^ 52 ≤ a2 := by
    have := mul_le_mul ha1 ha1 (by norm_num) ha0.le; norm_num at this ⊢; linarith only [this]
  have a2u : a2 ≤ 1 / 2 ^ 6 := by
    have := mul_le_mul ha2 ha2 ha0.le (by norm_num); norm_num at this ⊢; linarith only [this]
  have a2a : |a2| = a2 := abs_of_pos (by linarith only [a2p])
  have a2b : |a2| ≤ 1 / 2 ^ 6 := by rw [a2a]; exact a2u
  set r3 := C7 + a2 * C9 with hr3
  set r2 := C5 + a2 * r3 with hr2
  set P := C3 + a2 * r2 with hP
  -- the coefficients and the series
  have dc : |a * (a2 * P) - (a ^ 3 / 6 + a ^ 5 / 120 + a ^ 7 / 5040 + a ^ 9 / 362880)| ≤
      a * a2 / 2 ^ 55 := by
    have e : a * (a2 * P) - (a ^ 3 / 6 + a ^ 5 / 120 + a ^ 7 / 5040 + a ^ 9 / 362880) =
        a * a2 * ((C3 - 1 / 6) + a2 * (C5 - 1 / 120) + a2 * a2 * (C7 - 1 / 5040) +
          a2 * a2 * a2 * (C9 - 1 / 362880)) := by rw [hP, hr2, hr3, ha2d]; ring
    rw [e, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < a * a2)]
    have y2 := pm a2b hC5
    have y3 := pm (pm a2b a2b) hC7
    have y4 := pm (pm (pm a2b a2b) a2b) hC9
    have := abs_add4 (C3 - 1 / 6) (a2 * (C5 - 1 / 120)) (a2 * a2 * (C7 - 1 / 5040))
      (a2 * a2 * a2 * (C9 - 1 / 362880))
    have hk : |(C3 - 1 / 6) + a2 * (C5 - 1 / 120) + a2 * a2 * (C7 - 1 / 5040) +
        a2 * a2 * a2 * (C9 - 1 / 362880)| ≤ 1 / 2 ^ 55 := by
      linarith only [this, hC3, y2, y3, y4]
    have := mul_le_mul_of_nonneg_left hk (by positivity : (0 : ℝ) ≤ a * a2)
    linarith only [this]
  have hT := Mathri.Real.sinh_taylor9 ha0.le (by linarith only [ha2])
  have h11 : a ^ 11 / 2 ^ 25 ≤ a / 2 ^ 55 := by
    have p : a ^ 10 ≤ (1 / 8) ^ 10 := pow_le_pow_left₀ ha0.le ha2 10
    have := mul_le_mul_of_nonneg_left p ha0.le
    rw [show a * a ^ 10 = a ^ 11 by ring] at this
    norm_num at this ⊢; linarith only [this]
  have aa : a * a2 ≤ a / 2 ^ 6 := by
    have := mul_le_mul_of_nonneg_left a2u ha0.le; linarith only [this]
  have hs0 : a ≤ Real.sinh a := Real.self_le_sinh_iff.2 ha0.le
  constructor
  · rw [abs_of_pos (a := Real.sinh a) (by linarith only [hs0, ha0])]
    have e : a + l - Real.sinh a = (l - a * (a2 * P)) +
        (a * (a2 * P) - (a ^ 3 / 6 + a ^ 5 / 120 + a ^ 7 / 5040 + a ^ 9 / 362880)) -
        (Real.sinh a - (a + a ^ 3 / 6 + a ^ 5 / 120 + a ^ 7 / 5040 + a ^ 9 / 362880)) := by ring
    rw [e]
    have := abs_sub ((l - a * (a2 * P)) +
        (a * (a2 * P) - (a ^ 3 / 6 + a ^ 5 / 120 + a ^ 7 / 5040 + a ^ 9 / 362880)))
      (Real.sinh a - (a + a ^ 3 / 6 + a ^ 5 / 120 + a ^ 7 / 5040 + a ^ 9 / 362880))
    have := abs_add_le (l - a * (a2 * P))
      (a * (a2 * P) - (a ^ 3 / 6 + a ^ 5 / 120 + a ^ 7 / 5040 + a ^ 9 / 362880))
    linarith only [‹|l - a * (a2 * P) + _ - _| ≤ _›, this, dl, dc, hT, h11, aa, hs0, ha0]
  · rw [abs_of_pos ha0]
    have := abs_le_of_sub dl
    have h' : |a * (a2 * P)| ≤ a * (a2 * (1 / 4)) := by
      rw [abs_mul, abs_mul, abs_of_pos ha0, a2a]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bP (by linarith only [a2p]))
        ha0.le
    have e : a * (a2 * (1 / 4)) = a * a2 / 4 := by ring
    linarith only [this, h', e, aa, ha0]

end Mathri.Sinh
