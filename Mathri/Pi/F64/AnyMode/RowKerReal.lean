/-
The error of the kernel of `Mathri.Pi.F64.RowKernel` with every operation rounded in some mode, over real numbers
(`rowKerM_real`): as `Mathri.Pi.rowKer_real`, with a unit `U = 2^-52` in place of `2^-53`, and the error of the sum
`h = S + u` itself rounded once (`h0`).
-/
module

public import Mathri.Real.PiBounds
import Mathri.F64.Err
import Mathri.Sin.F64.CR.QuickReal

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.Real

set_option maxRecDepth 20000

/-- The error of `h + l` as eleven terms, each of one operation or one constant. -/
private theorem rowKerM_split {S P C ρ t X s c d sh sl ph pl u u' h h' f m l : ℝ} (hP : P = Real.pi * C)
    (hρ : ρ = t * Real.pi) (eh' : h' = sh + u - h) (eu' : u' = ph * t - u) (cρ sρ : ℝ) :
    h + l - (S * cρ + C * sρ) =
      (sh + sl - S) + (ph + pl - P) * t + (l - (s * f + m)) + (m - (h' + sl + (pl * t + u'))) +
      s * (f - (u * d + sh * c)) + (s - X) * (sh * c) + X * (sh - S) * c + S * (X * c - (cρ - 1)) +
      (s - X) * (u * d) + X * (u - ρ * C) * d + C * (ρ * X * d - (sρ - ρ)) := by
  rw [eh', eu', hP, hρ]; ring

private theorem abs_sum11 (a b c d e f g h i j k : ℝ) : |a + b + c + d + e + f + g + h + i + j + k| ≤
    |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| + |i| + |j| + |k| := by
  repeat refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact le_rfl

/-- The parts of the kernel, up to its last two sums. -/
theorem rowKerM_parts {S P C ρ t X s c d sh sl ph pl u u' h h' g f : ℝ} (hP : P = Real.pi * C)
    (hρ : ρ = t * Real.pi) (hX : X = t * t) (ht : |t| ≤ 1 / 256) (hS : |S| ≤ 1) (hC : |C| ≤ 1)
    (hsl : |sl| ≤ 1 / 2 ^ 52 * |sh|) (tS : |sh + sl - S| ≤ 1 / 2 ^ 100 * |S|)
    (hpl : |pl| ≤ 1 / 2 ^ 51) (tP : |ph + pl - P| ≤ 1 / 2 ^ 97)
    (es : |s - t * t| ≤ 1 / 4503599627370496 * |t * t| + 1 / 2 ^ 200)
    (bc : |c| ≤ 49401 / 10000) (bd : |d| ≤ 16463 / 10000)
    (eu : |u - ph * t| ≤ 1 / 4503599627370496 * |ph * t| + 1 / 2 ^ 200) (eu' : u' = ph * t - u)
    (eh : |h - (sh + u)| ≤ 1 / 4503599627370496 * |sh + u| + 1 / 2 ^ 200) (eh' : h' = sh + u - h)
    (eg : |g - sh * c| ≤ 1 / 4503599627370496 * |sh * c| + 1 / 2 ^ 200)
    (ef : |f - (u * d + g)| ≤ 1 / 4503599627370496 * |u * d + g| + 1 / 2 ^ 200) :
    |sh| ≤ (1 + 1 / 2 ^ 50) * |S| ∧
      |sh - S| ≤ 201 / 100 * (1 / 4503599627370496) * |S| ∧
      |pl * t| ≤ 13 / 10 * (1 / 4503599627370496) * |ρ| ∧
      |u'| ≤ 1005 / 1000 * (1 / 4503599627370496) * |ρ| + 1 / 2 ^ 200 ∧
      |u - ρ * C| ≤ 24 / 10 * (1 / 4503599627370496) * |ρ| + 1 / 2 ^ 200 ∧
      |h'| ≤ 1007 / 1000 * (1 / 4503599627370496) * (|S| + |ρ|) + 1 / 2 ^ 199 ∧
      |sh * c| ≤ 4941 / 1000 * |S| ∧
      |u * d| ≤ 1647 / 1000 * |ρ| + 1 / 2 ^ 199 ∧
      |f - (u * d + sh * c)| ≤ 1 / 4503599627370496 * (989 / 100 * |S| + 167 / 100 * |ρ|) + 1 / 2 ^ 198 ∧
      |s - X| ≤ 1 / 4503599627370496 * X + 1 / 2 ^ 200 ∧
      |s| ≤ (1 + 1 / 2 ^ 50) * X + 1 / 2 ^ 200 ∧
      |s * f| ≤ 4944 / 1000 * (|S| * X) + 1649 / 1000 * (|ρ| * X) + 1 / 2 ^ 190 := by
  have hX0 : 0 ≤ X := hX ▸ mul_self_nonneg t
  have hX1 : X ≤ 1 / 65536 := by
    rw [hX, ← abs_mul_abs_self]
    exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d4
  have hS0 := abs_nonneg S
  have hR0 := abs_nonneg ρ
  have hTR : |t| ≤ 318311 / 1000000 * |ρ| := by
    rw [hρ, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left hpi.le (abs_nonneg t); linarith only [this, abs_nonneg t]
  have hR1 : |ρ| ≤ 1 / 81 := by
    rw [hρ, abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul ht hpi'.le Real.pi_pos.le (by norm_num)).trans (by norm_num)
  have hA0 : 0 ≤ |S| * X := mul_nonneg hS0 hX0
  have hB0 : 0 ≤ |ρ| * X := mul_nonneg hR0 hX0
  -- the row
  have bsh : |sh| ≤ (1 + 1 / 2 ^ 50) * |S| := by
    have h1 := abs_le_of_sub tS
    have h2 : |sh| ≤ |sh + sl| + |sl| := by have := abs_sub (sh + sl) sl; rwa [add_sub_cancel_right] at this
    linarith only [h1, h2, hsl, hS0, abs_nonneg sh]
  have dsh : |sh - S| ≤ 201 / 100 * (1 / 4503599627370496) * |S| := by
    rw [show sh - S = (sh + sl - S) - sl by ring]
    refine (abs_sub _ _).trans ?_
    linarith only [tS, hsl, bsh, hS0]
  have bph : |ph| ≤ 31417 / 10000 := by
    have h1 : |P| ≤ 31416 / 10000 := by
      rw [hP, abs_mul, abs_of_pos Real.pi_pos]
      exact (mul_le_mul hpi'.le hC (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have h2 := abs_le_of_sub tP
    have h3 : |ph| ≤ |ph + pl| + |pl| := by have := abs_sub (ph + pl) pl; rwa [add_sub_cancel_right] at this
    linarith only [h1, h2, h3, hpl]
  have bpt : |ph * t| ≤ 10001 / 10000 * |ρ| := by
    have := pm bph hTR; linarith only [this, hR0]
  have bplt : |pl * t| ≤ 13 / 10 * (1 / 4503599627370496) * |ρ| := by
    have := pm hpl hTR; linarith only [this, hR0]
  have bu : |u| ≤ 10002 / 10000 * |ρ| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eu; linarith only [this, bpt, hR0]
  have bu' : |u'| ≤ 1005 / 1000 * (1 / 4503599627370496) * |ρ| + 1 / 2 ^ 200 := by
    rw [eu', abs_sub_comm]; linarith only [eu, bpt, hR0]
  have dPt : |u - ρ * C| ≤ 24 / 10 * (1 / 4503599627370496) * |ρ| + 1 / 2 ^ 200 := by
    have h1 := pm tP hTR
    rw [show u - ρ * C = (u - ph * t) - (pl * t - (ph + pl - P) * t) by rw [hP, hρ]; ring]
    refine (abs_sub _ _).trans ?_
    have h2 := abs_sub (pl * t) ((ph + pl - P) * t)
    linarith only [h1, h2, eu, bpt, bplt, hR0]
  -- `h`
  have bh' : |h'| ≤ 1007 / 1000 * (1 / 4503599627370496) * (|S| + |ρ|) + 1 / 2 ^ 199 := by
    rw [eh', abs_sub_comm]
    have := abs_add_le sh u
    linarith only [eh, this, bsh, bu, hS0, hR0]
  -- the products
  have bg0 : |sh * c| ≤ 4941 / 1000 * |S| := by have := pm bsh bc; linarith only [this, hS0]
  have bg : |g| ≤ 4942 / 1000 * |S| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eg; linarith only [this, bg0, hS0]
  have bud : |u * d| ≤ 1647 / 1000 * |ρ| + 1 / 2 ^ 199 := by have := pm bu bd; linarith only [this, hR0]
  have bfg : |u * d + g| ≤ 4942 / 1000 * |S| + 1647 / 1000 * |ρ| + 1 / 2 ^ 198 := by
    have := abs_add_le (u * d) g; linarith only [this, bud, bg]
  have df : |f - (u * d + sh * c)| ≤ 1 / 4503599627370496 * (989 / 100 * |S| + 167 / 100 * |ρ|) + 1 / 2 ^ 198 := by
    rw [show f - (u * d + sh * c) = (f - (u * d + g)) + (g - sh * c) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [ef, eg, bfg, bg0, hS0, hR0]
  have bf : |f| ≤ 4943 / 1000 * |S| + 1648 / 1000 * |ρ| + 1 / 2 ^ 197 := by
    have := abs_le_of_sub ef; linarith only [this, bfg, hS0, hR0]
  have ds : |s - X| ≤ 1 / 4503599627370496 * X + 1 / 2 ^ 200 := by rw [hX]; rwa [abs_of_nonneg (mul_self_nonneg t)] at es
  have bs : |s| ≤ (1 + 1 / 2 ^ 50) * X + 1 / 2 ^ 200 := by
    have := abs_le_of_sub ds; rw [abs_of_nonneg hX0] at this; linarith only [this, hX0]
  have bsf : |s * f| ≤ 4944 / 1000 * (|S| * X) + 1649 / 1000 * (|ρ| * X) + 1 / 2 ^ 190 := by
    have := pm bs bf; linarith only [this, hA0, hB0, hS, hR1, hX1]
  exact ⟨bsh, dsh, bplt, bu', dPt, bh', bg0, bud, df, ds, bs, bsf⟩

/-- **The kernel's error**, on real numbers: only the parts of size `X = t²` are rounded. -/
theorem rowKerM_real {S P C ρ t X s c d sh sl ph pl u u' h h' h0 g f m1 m2 m l : ℝ} (hP : P = Real.pi * C)
    (hρ : ρ = t * Real.pi) (hX : X = t * t) (ht : |t| ≤ 1 / 256) (hS : |S| ≤ 1) (hC : |C| ≤ 1)
    (hsl : |sl| ≤ 1 / 2 ^ 52 * |sh|) (tS : |sh + sl - S| ≤ 1 / 2 ^ 100 * |S|)
    (hpl : |pl| ≤ 1 / 2 ^ 51) (tP : |ph + pl - P| ≤ 1 / 2 ^ 97)
    (es : |s - t * t| ≤ 1 / 4503599627370496 * |t * t| + 1 / 2 ^ 200)
    (kc : |X * c - (Real.cos ρ - 1)| ≤ 89 / 10 * (1 / 4503599627370496) * X)
    (kd : |ρ * X * d - (Real.sin ρ - ρ)| ≤ 46 / 10 * (1 / 4503599627370496) * (|ρ| * X))
    (bc : |c| ≤ 49401 / 10000) (bd : |d| ≤ 16463 / 10000)
    (eu : |u - ph * t| ≤ 1 / 4503599627370496 * |ph * t| + 1 / 2 ^ 200) (eu' : u' = ph * t - u)
    (eh : |h - (sh + u)| ≤ 1 / 4503599627370496 * |sh + u| + 1 / 2 ^ 200) (eh' : h' = sh + u - h)
    (e0 : |h0 - h'| ≤ 1 / 4503599627370496 * |h'| + 1 / 2 ^ 200)
    (eg : |g - sh * c| ≤ 1 / 4503599627370496 * |sh * c| + 1 / 2 ^ 200)
    (ef : |f - (u * d + g)| ≤ 1 / 4503599627370496 * |u * d + g| + 1 / 2 ^ 200)
    (e1 : |m1 - (h0 + sl)| ≤ 1 / 4503599627370496 * |h0 + sl| + 1 / 2 ^ 200)
    (e2 : |m2 - (pl * t + u')| ≤ 1 / 4503599627370496 * |pl * t + u'| + 1 / 2 ^ 200)
    (em : |m - (m1 + m2)| ≤ 1 / 4503599627370496 * |m1 + m2| + 1 / 2 ^ 200)
    (el : |l - (s * f + m)| ≤ 1 / 4503599627370496 * |s * f + m| + 1 / 2 ^ 200) :
    |h + l - (S * Real.cos ρ + C * Real.sin ρ)| ≤
        1 / 4503599627370496 * (614 / 100 * (|S| * (ρ * ρ)) + 258 / 100 * (|ρ| * (ρ * ρ)) +
          511 / 100 * |(0 : ℝ)|) + 1 / 2 ^ 94 * (|S| + |ρ|) + 1 / 2 ^ 170 ∧
      |l| ≤ 502 / 1000 * (|S| * (ρ * ρ)) + 168 / 1000 * (|ρ| * (ρ * ρ)) + 101 / 100 * |(0 : ℝ)| +
        1 / 2 ^ 45 * (|S| + |ρ|) + 1 / 2 ^ 170 := by
  have hX0 : 0 ≤ X := hX ▸ mul_self_nonneg t
  have hX1 : X ≤ 1 / 65536 := by
    rw [hX, ← abs_mul_abs_self]
    exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hpi := Real.pi_gt_d6
  have hpi' := Real.pi_lt_d4
  have hS0 := abs_nonneg S
  have hR0 := abs_nonneg ρ
  have hTR : |t| ≤ 318311 / 1000000 * |ρ| := by
    rw [hρ, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left hpi.le (abs_nonneg t); linarith only [this, abs_nonneg t]
  have hR1 : |ρ| ≤ 1 / 81 := by
    rw [hρ, abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul ht hpi'.le Real.pi_pos.le (by norm_num)).trans (by norm_num)
  have hρX : 98695 / 10000 * X ≤ ρ * ρ := by
    have h1 : ρ * ρ = Real.pi ^ 2 * X := by rw [hρ, hX]; ring
    have h2 : 98695 / 10000 ≤ Real.pi ^ 2 := by nlinarith only [hpi]
    rw [h1]; exact mul_le_mul_of_nonneg_right h2 hX0
  -- `A = |S|·X`, `B = |ρ|·X`
  have hA := mul_le_mul_of_nonneg_left hρX hS0
  have hB := mul_le_mul_of_nonneg_left hρX hR0
  have hA0 : 0 ≤ |S| * X := mul_nonneg hS0 hX0
  have hB0 : 0 ≤ |ρ| * X := mul_nonneg hR0 hX0
  have hA1 : |S| * X ≤ |S| := by have := mul_le_mul_of_nonneg_left hX1 hS0; linarith only [this, hS0]
  have hB1 : |ρ| * X ≤ |ρ| := by have := mul_le_mul_of_nonneg_left hX1 hR0; linarith only [this, hR0]
  obtain ⟨bsh, dsh, bplt, bu', dPt, bh', bg0, bud, df, ds, bs, bsf⟩ :=
    rowKerM_parts hP hρ hX ht hS hC hsl tS hpl tP es bc bd eu eu' eh eh' eg ef
  -- the tail
  have bh0 : |h0| ≤ 1008 / 1000 * (1 / 4503599627370496) * (|S| + |ρ|) + 1 / 2 ^ 198 := by
    have := abs_le_of_sub e0; linarith only [this, bh', hS0, hR0]
  have b1 : |h0 + sl| ≤ 1 / 4503599627370496 * (302 / 100 * |S| + 101 / 100 * |ρ|) + 1 / 2 ^ 198 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bh0, hsl, bsh, hS0, hR0]
  have b2 : |pl * t + u'| ≤ 1 / 4503599627370496 * (231 / 100 * |ρ|) + 1 / 2 ^ 200 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bplt, bu', hR0]
  have b3 : |m1 + m2| ≤ 1 / 4503599627370496 * (303 / 100 * |S| + 334 / 100 * |ρ|) + 1 / 2 ^ 197 := by
    have h1 := abs_le_of_sub e1
    have h2 := abs_le_of_sub e2
    refine (abs_add_le _ _).trans ?_
    linarith only [b1, b2, h1, h2, hS0, hR0]
  have b4 : |m| ≤ 1 / 4503599627370496 * (304 / 100 * |S| + 336 / 100 * |ρ|) + 1 / 2 ^ 196 := by
    have := abs_le_of_sub em
    linarith only [b3, this, hS0, hR0]
  have dm : |m - (h' + sl + (pl * t + u'))| ≤ 1 / 2 ^ 100 * (|S| + |ρ|) + 1 / 2 ^ 195 := by
    rw [show m - (h' + sl + (pl * t + u')) =
      (m - (m1 + m2)) + ((m1 - (h0 + sl)) + (h0 - h') + (m2 - (pl * t + u'))) by ring]
    have h1 := abs_add_le (m1 - (h0 + sl) + (h0 - h')) (m2 - (pl * t + u'))
    have h2 := abs_add_le (m1 - (h0 + sl)) (h0 - h')
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, h2, em, e0, bh', e1, e2, b1, b2, b3, hS0, hR0]
  have bl0 : |s * f + m| ≤ 4944 / 1000 * (|S| * X) + 1649 / 1000 * (|ρ| * X) +
      (1 / 4503599627370496) * (304 / 100 * |S| + 336 / 100 * |ρ|) + 1 / 2 ^ 189 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bsf, b4]
  have bl : |l| ≤ 4945 / 1000 * (|S| * X) + 1650 / 1000 * (|ρ| * X) +
      (1 / 4503599627370496) * (305 / 100 * |S| + 337 / 100 * |ρ|) + 1 / 2 ^ 188 := by
    have := abs_le_of_sub el
    linarith only [this, bl0, hA0, hB0, hS0, hR0]
  constructor
  · -- the parts of size `X`
    have hsf := pm bs df
    have hs1 := pm ds bg0
    have hs2 := pm (pm (le_of_eq (abs_of_nonneg hX0)) dsh) bc
    have hs3 := pm (le_refl |S|) kc
    have hp1 := pm ds bud
    have hp2 := pm (pm (le_of_eq (abs_of_nonneg hX0)) dPt) bd
    have hp3 := pm hC kd
    have hplt := pm tP hTR
    rw [rowKerM_split (X := X) (s := s) (c := c) (d := d) (sl := sl) (pl := pl) (f := f) (m := m) hP hρ
      eh' eu' (Real.cos ρ) (Real.sin ρ)]
    refine (abs_sum11 _ _ _ _ _ _ _ _ _ _ _).trans ?_
    rw [abs_zero]
    linarith only [hsf, hs1, hs2, hs3, hp1, hp2, hp3, hplt, tS, el, bl0,
      dm, hA, hB, hA0, hB0, hA1, hB1, hS0, hR0, hS, hR1, hX0, hX1]
  · rw [abs_zero]
    linarith only [bl, hA, hB, hA0, hB0, hS0, hR0]

end Mathri.Pi
