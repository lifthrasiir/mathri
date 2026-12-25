/-
The error of the kernel of `Mathri.Pi.F64.NoFma.RowKernel` over real numbers (`rowKerN_real`), and
relatively (`rowKerN_rel`): `h + l` within `109·2^-69` of `sin(a + πt)`.
-/
module

public import Mathri.Pi.F64.RowKerReal
import Mathri.F64.Err
import Mathri.Sin.F64.CR.QuickKernel

@[expose] public section

namespace Mathri.Pi

open Mathri.Sin Mathri.F64 Mathri.Real

/-- The error of `h + l` as thirteen terms, each of one operation or one constant. -/
private theorem rowKerN_split {S P C ρ t X s c d sh sl ph pl u u' q h h' f sf m l : ℝ} (hP : P = Real.pi * C)
    (hρ : ρ = t * Real.pi) (eh' : h' = sh + u - h) (cρ sρ : ℝ) :
    h + l - (S * cρ + C * sρ) =
      (sh + sl - S) + (ph + pl - P) * t + (l - (sf + m)) + (m - (h' + sl + (pl * t + u'))) +
      (u' - (ph * t - u)) + (sf - s * f) +
      s * (f - (q * d + sh * c)) + (s - X) * (sh * c) + X * (sh - S) * c + S * (X * c - (cρ - 1)) +
      (s - X) * (q * d) + X * (q - ρ * C) * d + C * (ρ * X * d - (sρ - ρ)) := by
  rw [eh', hP, hρ]; ring

private theorem abs_sum13 (a b c d e f g h i j k l m : ℝ) :
    |a + b + c + d + e + f + g + h + i + j + k + l + m| ≤
      |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| + |i| + |j| + |k| + |l| + |m| := by
  repeat refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
  exact le_rfl

/-- **The kernel's error**, on real numbers: only the parts of size `X = t²` are rounded, and the sum
of the small parts, below `2^-22·|ρ|`. `u` is the exact product of the heads of `ph` and `t`, `u'` the
rest of `ph·t`, `q` its rounding. -/
theorem rowKerN_real {S P C ρ t X s c d sh sl ph pl u u' q h h' g1 g2 f sf p m1 m2 m l : ℝ} (hP : P = Real.pi * C)
    (hρ : ρ = t * Real.pi) (hX : X = t * t) (ht : |t| ≤ 1 / 256) (hS : |S| ≤ 1) (hC : |C| ≤ 1)
    (hsl : |sl| ≤ 1 / 2 ^ 52 * |sh|) (tS : |sh + sl - S| ≤ 1 / 2 ^ 100 * |S|)
    (hpl : |pl| ≤ 1 / 2 ^ 51) (tP : |ph + pl - P| ≤ 1 / 2 ^ 97)
    (es : |s - t * t| ≤ 1 / 9007199254740992 * |t * t| + 1 / 2 ^ 200)
    (kc : |X * c - (Real.cos ρ - 1)| ≤ 77 / 10 * (1 / 9007199254740992) * X)
    (kd : |ρ * X * d - (Real.sin ρ - ρ)| ≤ 46 / 10 * (1 / 9007199254740992) * (|ρ| * X))
    (bc : |c| ≤ 494 / 100) (bd : |d| ≤ 16462 / 10000)
    (ep : |ph * t - u| ≤ 1 / 2 ^ 23 * |ph * t|)
    (eu' : |u' - (ph * t - u)| ≤ 1 / 2 ^ 73 * |ph * t| + 1 / 2 ^ 190)
    (eq : |q - ph * t| ≤ 1 / 9007199254740992 * |ph * t| + 1 / 2 ^ 200)
    (eh : |h - (sh + u)| ≤ 1 / 9007199254740992 * |sh + u| + 1 / 2 ^ 200) (eh' : h' = sh + u - h)
    (eg1 : |g1 - q * d| ≤ 1 / 9007199254740992 * |q * d| + 1 / 2 ^ 200)
    (eg2 : |g2 - sh * c| ≤ 1 / 9007199254740992 * |sh * c| + 1 / 2 ^ 200)
    (ef : |f - (g1 + g2)| ≤ 1 / 9007199254740992 * |g1 + g2| + 1 / 2 ^ 200)
    (esf : |sf - s * f| ≤ 1 / 9007199254740992 * |s * f| + 1 / 2 ^ 200)
    (e1 : |m1 - (h' + sl)| ≤ 1 / 9007199254740992 * |h' + sl| + 1 / 2 ^ 200)
    (epl : |p - pl * t| ≤ 1 / 9007199254740992 * |pl * t| + 1 / 2 ^ 200)
    (e2 : |m2 - (p + u')| ≤ 1 / 9007199254740992 * |p + u'| + 1 / 2 ^ 200)
    (em : |m - (m1 + m2)| ≤ 1 / 9007199254740992 * |m1 + m2| + 1 / 2 ^ 200)
    (el : |l - (sf + m)| ≤ 1 / 9007199254740992 * |sf + m| + 1 / 2 ^ 200) :
    |h + l - (S * Real.cos ρ + C * Real.sin ρ)| ≤
        1 / 9007199254740992 * (424 / 10 * (|S| * X) + 169 / 10 * (|ρ| * X)) +
          1 / 2 ^ 72 * (|S| + |ρ|) + 1 / 2 ^ 170 ∧
      |l| ≤ 495 / 100 * (|S| * X) + 165 / 100 * (|ρ| * X) + 1 / 2 ^ 21 * (|S| + |ρ|) + 1 / 2 ^ 170 := by
  have hX0 : 0 ≤ X := hX ▸ mul_self_nonneg t
  have hX1 : X ≤ 1 / 65536 := by
    rw [hX, ← abs_mul_abs_self]
    exact (mul_le_mul ht ht (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hpi := Real.pi_gt_d6
  have hS0 := abs_nonneg S
  have hR0 := abs_nonneg ρ
  have hTR : |t| ≤ 318311 / 1000000 * |ρ| := by
    rw [hρ, abs_mul, abs_of_pos Real.pi_pos]
    have := mul_le_mul_of_nonneg_left hpi.le (abs_nonneg t); linarith only [this, abs_nonneg t]
  have hR1 : |ρ| ≤ 1 / 81 := by
    rw [hρ, abs_mul, abs_of_pos Real.pi_pos]
    exact (mul_le_mul ht Real.pi_lt_d4.le Real.pi_pos.le (by norm_num)).trans (by norm_num)
  have hA0 : 0 ≤ |S| * X := mul_nonneg hS0 hX0
  have hB0 : 0 ≤ |ρ| * X := mul_nonneg hR0 hX0
  have hA1 : |S| * X ≤ 1 / 65536 * |S| := by have := mul_le_mul_of_nonneg_left hX1 hS0; linarith only [this]
  have hB1 : |ρ| * X ≤ 1 / 65536 * |ρ| := by have := mul_le_mul_of_nonneg_left hX1 hR0; linarith only [this]
  -- the parts the kernel with FMA has too, with `g2` exact and `f` near `q·d + sh·c`
  obtain ⟨bsh, dsh, bplt, -, dPt, -, bg0, bqd, -, ds, bs, -⟩ :=
    rowKer_parts (g := sh * c) (f := q * d + sh * c) hP hρ hX ht hS hC hsl tS hpl tP es bc bd eq
      (rfl : ph * t - q = _) (h := sh + q) (by rw [sub_self, abs_zero]; positivity) rfl
      (by rw [sub_self, abs_zero]; positivity) (by rw [sub_self, abs_zero]; positivity)
  have bpt : |ph * t| ≤ 1001 / 1000 * |ρ| + 1 / 2 ^ 198 := by
    have a := abs_add_le (-(q - ph * t)) (q - ρ * C + ρ * C)
    have b := abs_add_le (q - ρ * C) (ρ * C)
    rw [abs_neg, show -(q - ph * t) + (q - ρ * C + ρ * C) = ph * t by ring] at a
    have h4 : |ρ * C| ≤ |ρ| := by have := pm (le_refl |ρ|) hC; rwa [mul_one] at this
    have h5 := abs_nonneg (ph * t)
    linarith only [a, b, h4, h5, eq, dPt, hR0]
  have bu : |u| ≤ 1002 / 1000 * |ρ| + 1 / 2 ^ 197 := by
    have a := abs_sub (ph * t) (ph * t - u)
    rw [sub_sub_cancel] at a
    linarith only [a, bpt, ep, hR0]
  have bu' : |u'| ≤ 1002 / 1000 / 2 ^ 23 * |ρ| + 1 / 2 ^ 188 := by
    have := abs_le_of_sub eu'; linarith only [this, bpt, ep, hR0]
  -- `h'` and the products
  have bh' : |h'| ≤ 101 / 100 * (1 / 9007199254740992) * (|S| + |ρ|) + 1 / 2 ^ 199 := by
    rw [eh', abs_sub_comm]
    have := abs_add_le sh u
    linarith only [eh, this, bsh, bu, hS0, hR0]
  have bg1 : |g1| ≤ 1648 / 1000 * |ρ| + 1 / 2 ^ 198 := by
    have := abs_le_of_sub eg1; linarith only [this, bqd, hR0]
  have bg2 : |g2| ≤ 4942 / 1000 * |S| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eg2; linarith only [this, bg0, hS0]
  have bg : |g1 + g2| ≤ 4942 / 1000 * |S| + 1648 / 1000 * |ρ| + 1 / 2 ^ 197 := by
    have := abs_add_le g1 g2; linarith only [this, bg1, bg2]
  have df : |f - (q * d + sh * c)| ≤ 1 / 9007199254740992 * (989 / 100 * |S| + 330 / 100 * |ρ|) + 1 / 2 ^ 196 := by
    rw [show f - (q * d + sh * c) = (f - (g1 + g2)) + ((g1 - q * d) + (g2 - sh * c)) by ring]
    have := abs_add_le (g1 - q * d) (g2 - sh * c)
    refine (abs_add_le _ _).trans ?_
    linarith only [this, ef, eg1, eg2, bg, bg0, bqd, hS0, hR0]
  have bf : |f| ≤ 4943 / 1000 * |S| + 1649 / 1000 * |ρ| + 1 / 2 ^ 196 := by
    have := abs_le_of_sub ef; linarith only [this, bg, hS0, hR0]
  have bsf : |s * f| ≤ 4944 / 1000 * (|S| * X) + 16491 / 10000 * (|ρ| * X) + 1 / 2 ^ 190 := by
    have := pm bs bf; linarith only [this, hA0, hB0, hS, hR1, hX1]
  have bsf' : |sf| ≤ 4945 / 1000 * (|S| * X) + 16492 / 10000 * (|ρ| * X) + 1 / 2 ^ 189 := by
    have := abs_le_of_sub esf; linarith only [this, bsf, hA0, hB0]
  -- the tail
  have b1 : |h' + sl| ≤ 1 / 9007199254740992 * (302 / 100 * |S| + 102 / 100 * |ρ|) + 1 / 2 ^ 199 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bh', hsl, bsh, hS0, hR0]
  have bp : |p| ≤ 14 / 10 * (1 / 9007199254740992) * |ρ| + 1 / 2 ^ 200 := by
    have := abs_le_of_sub epl; linarith only [this, bplt, hR0]
  have b2 : |p + u'| ≤ 1003 / 1000 / 2 ^ 23 * |ρ| + 1 / 2 ^ 187 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bp, bu', hR0]
  have b3 : |m1 + m2| ≤ 1 / 2 ^ 50 * |S| + 1004 / 1000 / 2 ^ 23 * |ρ| + 1 / 2 ^ 186 := by
    have h1 := abs_le_of_sub e1
    have h2 := abs_le_of_sub e2
    refine (abs_add_le _ _).trans ?_
    linarith only [b1, b2, h1, h2, hS0, hR0]
  have b4 : |m| ≤ 1 / 2 ^ 49 * |S| + 1005 / 1000 / 2 ^ 23 * |ρ| + 1 / 2 ^ 185 := by
    have := abs_le_of_sub em
    linarith only [b3, this, hS0, hR0]
  have dm : |m - (h' + sl + (pl * t + u'))| ≤ 1 / 2 ^ 74 * (|S| + |ρ|) + 1 / 2 ^ 195 := by
    rw [show m - (h' + sl + (pl * t + u')) =
      (m - (m1 + m2)) + ((m1 - (h' + sl)) + ((m2 - (p + u')) + (p - pl * t))) by ring]
    have h1 := abs_add_le (m1 - (h' + sl)) ((m2 - (p + u')) + (p - pl * t))
    have h2 := abs_add_le (m2 - (p + u')) (p - pl * t)
    refine (abs_add_le _ _).trans ?_
    linarith only [h1, h2, em, e1, e2, epl, bplt, b1, b2, b3, hS0, hR0]
  have bl0 : |sf + m| ≤ 4945 / 1000 * (|S| * X) + 16492 / 10000 * (|ρ| * X) +
      1 / 2 ^ 49 * |S| + 1005 / 1000 / 2 ^ 23 * |ρ| + 1 / 2 ^ 184 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [bsf', b4]
  constructor
  · have hsf := pm bs df
    have hs1 := pm ds bg0
    have hs2 := pm (pm (le_of_eq (abs_of_nonneg hX0)) dsh) bc
    have hs3 := pm (le_refl |S|) kc
    have hp1 := pm ds bqd
    have hp2 := pm (pm (le_of_eq (abs_of_nonneg hX0)) dPt) bd
    have hp3 := pm hC kd
    have hplt := pm tP hTR
    rw [rowKerN_split (X := X) (s := s) (c := c) (d := d) (sl := sl) (ph := ph) (pl := pl) (q := q) (u' := u')
      (f := f) (sf := sf) (m := m) hP hρ eh' (Real.cos ρ) (Real.sin ρ)]
    refine (abs_sum13 _ _ _ _ _ _ _ _ _ _ _ _ _).trans ?_
    linarith only [hsf, hs1, hs2, hs3, hp1, hp2, hp3, hplt, tS, el, bl0, eu', bpt, esf, bsf,
      dm, hA0, hB0, hA1, hB1, hS0, hR0, hS, hX0, hX1]
  · have := abs_le_of_sub el
    linarith only [this, bl0, hA0, hB0, hS0, hR0]

/-- **The kernel's error, relative**: `h + l` within `109·2^-69` of `v = sin(Kπ/128 + r)`. -/
theorem rowKerN_rel {K : ℤ} {r X v y l : ℝ} (hX : X = (r / Real.pi) * (r / Real.pi))
    (hr : |r| ≤ Real.pi / 256) (hv : v = Real.sin (K * Real.pi / 128 + r)) (hlow : 1 / 2 ^ 61 ≤ |v|)
    (e : |y - (Real.sin (K * Real.pi / 128) * Real.cos r + Real.cos (K * Real.pi / 128) * Real.sin r)| ≤
      1 / 9007199254740992 * (424 / 10 * (|Real.sin (K * Real.pi / 128)| * X) + 169 / 10 * (|r| * X)) +
        1 / 2 ^ 72 * (|Real.sin (K * Real.pi / 128)| + |r|) + 1 / 2 ^ 170)
    (el : |l| ≤ 495 / 100 * (|Real.sin (K * Real.pi / 128)| * X) + 165 / 100 * (|r| * X) +
      1 / 2 ^ 21 * (|Real.sin (K * Real.pi / 128)| + |r|) + 1 / 2 ^ 170) :
    |y - v| ≤ 109 / 2 ^ 69 * |v| ∧ |l| ≤ 1 / 2 ^ 12 * |v| := by
  have hπ := Real.pi_pos
  have hge := qk_sin_ge K (hr.trans (by linarith only [hπ]))
  rw [← hv] at hge
  have hv0 := abs_nonneg v
  rw [← Real.sin_add, ← hv] at e
  have hS : |Real.sin (K * Real.pi / 128)| ≤ 2011 / 1000 * |v| := by
    have h1 := Real.abs_sin_sub_sin_le (K * Real.pi / 128) (K * Real.pi / 128 + r)
    rw [show K * Real.pi / 128 - (K * Real.pi / 128 + r) = -r by ring, abs_neg, ← hv] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin (K * Real.pi / 128)) v
    linarith only [h1, h2, hge, hv0]
  have hρ : |r| ≤ 1011 / 1000 * |v| := by linarith only [hge, hv0]
  have hX0 : 0 ≤ X := hX ▸ mul_self_nonneg _
  have hX1 : X ≤ 1 / 65536 := by
    have h : |r / Real.pi| ≤ 1 / 256 := by
      rw [abs_div, abs_of_pos hπ, div_le_iff₀ hπ]; linarith only [hr]
    rw [hX, ← abs_mul_abs_self]
    exact (mul_le_mul h h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  generalize |Real.sin (K * Real.pi / 128)| = S at *
  have q1 : S * X ≤ 2011 / 1000 * |v| * (1 / 65536) := mul_le_mul hS hX1 hX0 (by positivity)
  have q2 : |r| * X ≤ 1011 / 1000 * |v| * (1 / 65536) := mul_le_mul hρ hX1 hX0 (by positivity)
  exact ⟨by linarith only [e, q1, q2, hS, hρ, hlow, hv0], by linarith only [el, q1, q2, hS, hρ, hlow, hv0]⟩

end Mathri.Pi
