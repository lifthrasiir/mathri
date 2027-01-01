/-
The errors of the two sides `S + C·τ` and `C - S·τ` of the quotient of `Mathri.Pi.F64.AnyMode.TauKernel`, over real
numbers (`tauM_side`), and of its approximate sides (`tauM_apx`): `Mathri.Pi.F64.TauSide` with a unit of `2^-52`.
-/
module

public import Mathri.Real.PiBounds
public import Mathri.Pi.F64.TauReal
import Mathri.F64.Err
import Mathri.Sin.F32.CR.Poly
import Mathri.Real.CosTaylor
import Mathri.Pi.F64.RowReal

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.Real

set_option maxRecDepth 20000

/-- **A side in two parts**, `h + l ≈ A + B·T`. -/
theorem tauM_side {A B A0 A1 B0 B1 rh tl T R Y u u' h h' m1 m2 m l : ℝ} (hA1 : |A1| ≤ 1 / 2 ^ 52 * |A0|)
    (hB1 : |B1| ≤ 1 / 2 ^ 52 * |B0|) (tA : |A0 + A1 - A| ≤ 1 / 2 ^ 100 * |A|)
    (tB : |B0 + B1 - B| ≤ 1 / 2 ^ 100 * |B|) (hB : |B| ≤ 1) (hR0 : 0 ≤ R) (hY0 : 0 ≤ Y) (hY1 : Y ≤ 1507 / 10000000)
    (brh : |rh| ≤ (1 + 1 / 2 ^ 50) * R + 1 / 2 ^ 134)
    (dt : |tl - (T - rh)| ≤ 1 / 4503599627370496 * (328 / 100 * (R * Y)) + 1 / 2 ^ 95 * R + 1 / 2 ^ 134)
    (bt : |tl| ≤ 3346 / 10000 * (R * Y) + 1 / 2 ^ 50 * R + 1 / 2 ^ 134)
    (bT : |T - rh| ≤ 3345 / 10000 * (R * Y) + 1 / 2 ^ 50 * R + 1 / 2 ^ 134)
    (eu : |u - B0 * rh| ≤ 1 / 4503599627370496 * |B0 * rh| + 1 / 2 ^ 200) (eu' : u' = B0 * rh - u)
    (eh : |h - (A0 + u)| ≤ 1 / 4503599627370496 * |A0 + u| + 1 / 2 ^ 200) (eh' : |h' - (A0 + u - h)| ≤ 1 / 4503599627370496 * |A0 + u - h| + 1 / 2 ^ 200)
    (e1 : |m1 - (h' + A1)| ≤ 1 / 4503599627370496 * |h' + A1| + 1 / 2 ^ 200)
    (e2 : |m2 - (B1 * rh + u')| ≤ 1 / 4503599627370496 * |B1 * rh + u'| + 1 / 2 ^ 200)
    (em : |m - (m1 + m2)| ≤ 1 / 4503599627370496 * |m1 + m2| + 1 / 2 ^ 200)
    (el : |l - (B0 * tl + m)| ≤ 1 / 4503599627370496 * |B0 * tl + m| + 1 / 2 ^ 200) :
    |h + l - (A + B * T)| ≤ 1 / 4503599627370496 * (430 / 100 * (|B| * R * Y)) + 1 / 2 ^ 93 * (|A| + R) + 1 / 2 ^ 132 ∧
      |l| ≤ 3347 / 10000 * (|B| * R * Y) + 1 / 2 ^ 48 * (|A| + R) + 1 / 2 ^ 132 := by
  have hA0 := abs_nonneg A
  have hB0' := abs_nonneg B
  have hBR : |B| * R ≤ R := mul_le_of_le_one_left hR0 hB
  have hBR0 : 0 ≤ |B| * R := mul_nonneg hB0' hR0
  have hZ0 : 0 ≤ |B| * R * Y := mul_nonneg hBR0 hY0
  have hZ1 : |B| * R * Y ≤ 1507 / 10000000 * R := by
    have := mul_le_mul hBR hY1 hY0 hR0; linarith only [this]
  have hi : ∀ {a a' x : ℝ}, |a'| ≤ 1 / 2 ^ 52 * |a| → |a + a' - x| ≤ 1 / 2 ^ 100 * |x| →
      |a| ≤ (1 + 1 / 2 ^ 51) * |x| ∧ |a - x| ≤ 201 / 100 / 2 ^ 52 * |x| := by
    intro a a' x h1 h2
    have k1 := abs_le_of_sub h2
    have k2 : |a| ≤ |a + a'| + |a'| := by have := abs_sub (a + a') a'; rwa [add_sub_cancel_right] at this
    have k3 : |a| ≤ (1 + 1 / 2 ^ 51) * |x| := by linarith only [k1, k2, h1, abs_nonneg a, abs_nonneg x]
    refine ⟨k3, ?_⟩
    rw [show a - x = (a + a' - x) - a' by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [h2, h1, k3, abs_nonneg x]
  obtain ⟨bA, dA⟩ := hi hA1 tA
  obtain ⟨bB, dB⟩ := hi hB1 tB
  have bBr : |B0 * rh| ≤ (1 + 1 / 2 ^ 49) * (|B| * R) + 1 / 2 ^ 133 := by
    have := pm bB brh; linarith only [this, hBR0, hB]
  have bu : |u| ≤ (1 + 1 / 2 ^ 48) * (|B| * R) + 1 / 2 ^ 132 := by
    have := abs_le_of_sub eu; linarith only [this, bBr, hBR0]
  have bu' : |u'| ≤ 101 / 100 / 2 ^ 52 * (|B| * R) + 1 / 2 ^ 184 := by
    rw [eu', abs_sub_comm]; linarith only [eu, bBr, hBR0]
  have bh' : |h'| ≤ 101 / 100 / 2 ^ 52 * (|A| + |B| * R) + 1 / 2 ^ 183 := by
    have k0 := abs_le_of_sub eh'
    rw [abs_sub_comm (A0 + u) h] at k0
    have := abs_add_le A0 u
    linarith only [k0, eh, this, bA, bu, hA0, hBR0]
  have bd' : |h' - (A0 + u - h)| ≤ 2 / 2 ^ 104 * (|A| + |B| * R) + 1 / 2 ^ 199 := by
    have k0 := eh'
    rw [abs_sub_comm (A0 + u) h] at k0
    have := abs_add_le A0 u
    linarith only [k0, eh, this, bA, bu, hA0, hBR0]
  have bA1 : |A1| ≤ 201 / 100 / 2 ^ 52 * |A| := by linarith only [hA1, bA, hA0]
  have bB1 : |B1 * rh| ≤ 201 / 100 / 2 ^ 52 * (|B| * R) + 1 / 2 ^ 183 := by
    have k : |B1| ≤ 2005 / 1000 / 2 ^ 52 * |B| := by linarith only [hB1, bB, hB0']
    have := pm k brh; linarith only [this, hBR0, hB]
  have b1 : |h' + A1| ≤ 303 / 100 / 2 ^ 52 * |A| + 101 / 100 / 2 ^ 52 * (|B| * R) + 1 / 2 ^ 183 := by
    refine (abs_add_le _ _).trans ?_; linarith only [bh', bA1, hA0, hBR0]
  have b2 : |B1 * rh + u'| ≤ 303 / 100 / 2 ^ 52 * (|B| * R) + 1 / 2 ^ 182 := by
    refine (abs_add_le _ _).trans ?_; linarith only [bB1, bu', hBR0]
  have b3 : |m1 + m2| ≤ 305 / 100 / 2 ^ 52 * |A| + 406 / 100 / 2 ^ 52 * (|B| * R) + 1 / 2 ^ 180 := by
    have h1 := abs_le_of_sub e1
    have h2 := abs_le_of_sub e2
    refine (abs_add_le _ _).trans ?_
    linarith only [b1, b2, h1, h2, hA0, hBR0]
  have b4 : |m| ≤ 307 / 100 / 2 ^ 52 * |A| + 408 / 100 / 2 ^ 52 * (|B| * R) + 1 / 2 ^ 179 := by
    have := abs_le_of_sub em; linarith only [this, b3, hA0, hBR0]
  have dm : |m - (h' + A1 + (B1 * rh + u'))| ≤ 10 / 2 ^ 104 * (|A| + |B| * R) + 1 / 2 ^ 198 := by
    rw [show m - (h' + A1 + (B1 * rh + u')) =
      (m - (m1 + m2)) + ((m1 - (h' + A1)) + (m2 - (B1 * rh + u'))) by ring]
    have h1 := abs_add_le (m1 - (h' + A1)) (m2 - (B1 * rh + u'))
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, em, e1, e2, b1, b2, b3, hA0, hBR0]
  have bBt : |B0 * tl| ≤ 33465 / 100000 * (|B| * R * Y) + 405 / 100 / 2 ^ 52 * (|B| * R) + 1 / 2 ^ 133 := by
    have := pm bB bt; linarith only [this, hZ0, hBR0, hB]
  have bl0 : |B0 * tl + m| ≤ 33465 / 100000 * (|B| * R * Y) + 9 / 2 ^ 52 * (|A| + |B| * R) + 101 / 100 / 2 ^ 133 := by
    refine (abs_add_le _ _).trans ?_; linarith only [bBt, b4, hA0, hBR0]
  constructor
  · have k1 := pm bB dt
    have k2 := pm dB bT
    have k3 := pm tB brh
    rw [show h + l - (A + B * T) = (A0 + A1 - A) + (B0 + B1 - B) * rh + (l - (B0 * tl + m)) +
      (m - (h' + A1 + (B1 * rh + u'))) + B0 * (tl - (T - rh)) + (h' - (A0 + u - h)) + (B0 - B) * (T - rh) by
        rw [eu']; ring]
    have a1 := abs_add_le (A0 + A1 - A) ((B0 + B1 - B) * rh)
    have a2 := abs_add_le (A0 + A1 - A + (B0 + B1 - B) * rh) (l - (B0 * tl + m))
    generalize A0 + A1 - A + (B0 + B1 - B) * rh + (l - (B0 * tl + m)) = z1 at a2 ⊢
    have a3 := abs_add_le z1 (m - (h' + A1 + (B1 * rh + u')))
    generalize z1 + (m - (h' + A1 + (B1 * rh + u'))) = z2 at a3 ⊢
    have a4 := abs_add_le z2 (B0 * (tl - (T - rh)))
    generalize z2 + B0 * (tl - (T - rh)) = z3 at a4 ⊢
    have a5 := abs_add_le z3 (h' - (A0 + u - h))
    generalize z3 + (h' - (A0 + u - h)) = z4 at a5 ⊢
    refine (abs_add_le _ _).trans ?_
    linarith only [a1, a2, a3, a4, a5, bd', k1, k2, k3, tA, el, bl0, dm, hZ0, hZ1, hBR, hBR0, hA0, hR0, hB]
  · have := abs_le_of_sub el
    linarith only [this, bl0, hZ0, hZ1, hBR, hBR0, hA0, hR0]

/-- **A side roughly**: `sA ≈ A + B·T`. -/
theorem tauM_apx {A B A0 B0 ra T R sA : ℝ} (dA : |A0 - A| ≤ 1 / 2 ^ 51 * |A|) (dB : |B0 - B| ≤ 1 / 2 ^ 51 * |B|)
    (hB : |B| ≤ 1) (hR0 : 0 ≤ R) (bT : |T| ≤ 10001 / 10000 * R)
    (da : |ra - T| ≤ 195 / 10 ^ 15 * R + 1 / 2 ^ 134)
    (es : |sA - (B0 * ra + A0)| ≤ 1 / 4503599627370496 * |B0 * ra + A0| + 1 / 2 ^ 200) :
    |sA - (A + B * T)| ≤ 197 / 10 ^ 15 * R + 1 / 2 ^ 50 * |A| + 1 / 2 ^ 133 := by
  have hA0 := abs_nonneg A
  have bB : |B0| ≤ 1 + 1 / 2 ^ 51 := by have := abs_le_of_sub dB; linarith only [this, hB]
  have bA : |A0| ≤ (1 + 1 / 2 ^ 51) * |A| := by have := abs_le_of_sub dA; linarith only [this]
  have k1 := pm bB da
  have k2 := pm (dB.trans (mul_le_of_le_one_right (by norm_num) hB)) bT
  have k3 : |B0 * ra| ≤ 11 / 10 * R + 1 / 2 ^ 133 := by
    have h1 : |ra| ≤ 105 / 100 * R + 1 / 2 ^ 134 := by have := abs_le_of_sub da; linarith only [this, bT, hR0]
    have := pm bB h1; linarith only [this, hR0]
  have k4 := abs_add_le (B0 * ra) A0
  rw [show sA - (A + B * T) = (sA - (B0 * ra + A0)) + B0 * (ra - T) + (B0 - B) * T + (A0 - A) by ring]
  have a1 := abs_add_le (sA - (B0 * ra + A0)) (B0 * (ra - T))
  have a2 := abs_add_le (sA - (B0 * ra + A0) + B0 * (ra - T)) ((B0 - B) * T)
  refine (abs_add_le _ _).trans ?_
  linarith only [a1, a2, k1, k2, k3, k4, es, dA, bA, hR0, hA0]

end Mathri.Pi
