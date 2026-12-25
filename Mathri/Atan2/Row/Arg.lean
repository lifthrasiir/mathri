/-
The arguments of the kernels on the rows of `Mathri.Atan2.Row` (docs/atan2f.md, "Rows"), whatever the
format and the accuracy: `RowArg κ F H A₀ C₀ a b c t C g` holds what the quotient's row `c, t` and the
row `C, g` of the signs give for `F = κ·atan2(y, x)`, `H = (a/b - c)/(1 + c·a/b)`. `rowArg` proves it
from the tables' checks (`TabOK`) and the ends of the quotient's row.
-/
module

public import Mathri.Atan2.F32.CR.Row.Spec
import Mathri.Atan2.F32.Spec
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan2.Row

open Mathri.F64 FloatLib.Floats _root_.Real

theorem two_neg600 : (1 : ℝ) / 2 ^ 600 = 2 ^ (-600 : ℤ) := by
  rw [show (-600 : ℤ) = -((600 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast, one_div]

theorem two_600 : (2 : ℝ) ^ 600 = 2 ^ (600 : ℤ) := (zpow_natCast _ _).symm

/-- The arguments of a kernel for `F = C₀ + g·κ·(A₀ + arctan H)`. In `cases`, either the row is that
of the centre `0` in the octant of the constant `0`, or `|H|` is small against `F`. -/
structure RowArg (κ F H A₀ C₀ : ℝ) (a b c t C g : Binary64) : Prop where
  fa : Fin64 a
  fb : Fin64 b
  fc : Fin64 c
  ft : Fin64 t
  fC : Fin64 C
  fg : Fin64 g
  a0 : 0 ≤ val a
  ab : val a ≤ val b
  b0 : 1 / 2 ^ 600 ≤ val b
  b1 : val b ≤ 2 ^ 600
  c0 : 0 ≤ val c
  c1 : val c ≤ 1
  t0 : 0 ≤ val t
  t1 : val t ≤ 1
  g1 : |val g| = 1
  C4 : |val C| ≤ 4
  κ0 : 1 / 4 ≤ κ
  κ1 : κ ≤ 1
  eH : H = (val a - val c * val b) / (val c * val a + val b)
  H0 : |H| ≤ 0.0387
  eA : A₀ = arctan (val c)
  eF : F = C₀ + val g * (κ * (A₀ + arctan H))
  F0 : 1 / 2 ^ 40 ≤ |F|
  F4 : |F| ≤ 7
  et : |val t - κ * A₀| ≤ val t / 2 ^ 52
  eC : |val C - C₀| ≤ 1 / 2 ^ 53 * |C₀|
  cases : (val c = 0 ∧ val t = 0 ∧ C₀ = 0 ∧ |H| ≤ 1 / 32 ∧ κ * |H| ≤ 1.001 * |F|) ∨
    (κ * |H| ≤ 0.136 * |F| ∧ 2 * val t + |C₀| ≤ 4.02 * |F|)

/-- **The arguments** of a quotient `a/b` in the row `i`, with the words `uy`, `ux` (the high ones in
binary64) for the signs of `y` and `x`. -/
theorem rowArg {K : Tab} {κ : ℝ} (hK : TabOK K κ) {i uy ux : BitVec 32} {inv : Bool}
    {a b : Binary64} (hi : i.toNat < 401) (fa : Fin64 a) (fb : Fin64 b) (ha : 0 < val a)
    (hab : val a ≤ val b) (hb0 : 1 / 2 ^ 600 ≤ val b) (hb1 : val b ≤ 2 ^ 600)
    (r1 : (qlo i.toNat : ℝ) ≤ val a / val b) (r2 : val a / val b ≤ (qhi i.toNat : ℝ)) :
    ∃ H A₀ C₀ : ℝ, RowArg κ ((if uy.toNat < 2 ^ 31 then 1 else -1) *
        (κ * a2fG (decide (ux.toNat < 2 ^ 31)) inv (val a / val b))) H A₀ C₀ a b
      (at2 K.T i 0) (at2 K.T i 1) (at2 K.O (octW uy ux inv) 0) (at2 K.O (octW uy ux inv) 1) := by
  have hκ : 1 / 4 ≤ κ := hK.poly.pos
  have hκ0 : 0 < κ := by linarith only [hκ]
  have hκ1 := hK.poly.le
  have hR := hK.rows _ hi
  obtain ⟨t0, t1⟩ := at2_eq K.T (i := i) (by omega)
  rw [← t0, ← t1] at hR
  have hbp : 0 < val b := lt_of_lt_of_le ha hab
  have hQ1 : val a / val b ≤ 1 := (div_le_one hbp).2 hab
  have hQ0 : 0 < val a / val b := div_pos ha hbp
  obtain ⟨n1, n2, n3⟩ := hR.near _ r1 r2 hQ1
  have hS := hR.split
  have hQl : 1 / 2 ^ 25 ≤ val a / val b := by
    refine le_trans ?_ r1
    have : (1 : ℚ) / 2 ^ 25 ≤ qlo i.toNat := by
      unfold qlo
      have hk : ((i.toNat % 16 : ℕ) : ℚ) ≤ 15 := by exact_mod_cast (by omega : i.toNat % 16 ≤ 15)
      have hk0 : (0 : ℚ) ≤ ((i.toNat % 16 : ℕ) : ℚ) := Nat.cast_nonneg _
      refine (div_le_div_of_nonneg_left (by norm_num) (by positivity)
        (pow_le_pow_right₀ (by norm_num) (Nat.sub_le 25 (i.toNat / 16)))).trans
        (div_le_div_of_nonneg_right ?_ (by positivity))
      rw [le_div_iff₀ (by linarith only [hk])]; linarith only [hk0]
    have := (Rat.cast_le (K := ℝ)).2 this
    push_cast at this; exact this
  have eH : (val a / val b - val (at2 K.T i 0)) / (1 + val (at2 K.T i 0) * (val a / val b)) =
      (val a - val (at2 K.T i 0) * val b) / (val (at2 K.T i 0) * val a + val b) := by
    field_simp; ring
  have hc0 := hR.c0
  have eA : arctan (val (at2 K.T i 0)) + arctan ((val a / val b - val (at2 K.T i 0)) /
      (1 + val (at2 K.T i 0) * (val a / val b))) = arctan (val a / val b) := by
    have := Mathri.Real.arctan_sub_eq (q := val a / val b) (t := val (at2 K.T i 0))
      (by have := mul_nonneg hQ0.le hc0; linarith only [this])
    rw [mul_comm (val a / val b)] at this; linarith only [this]
  have cl := hR.close
  have hcA : val (at2 K.T i 0) ≤ 1 := hR.c1
  have hA00 : 0 ≤ arctan (val (at2 K.T i 0)) := arctan_nonneg.2 hc0
  have hA04 : arctan (val (at2 K.T i 0)) ≤ π / 4 := by
    rw [← arctan_one]; exact arctan_strictMono.monotone hcA
  have hlip := Mathri.Real.abs_arctan_le ((val a / val b - val (at2 K.T i 0)) /
      (1 + val (at2 K.T i 0) * (val a / val b)))
  have hSs : (val (at2 K.T i 0) = 0 ∧ val (at2 K.T i 1) = 0 ∧ |(val a / val b - val (at2 K.T i 0)) /
        (1 + val (at2 K.T i 0) * (val a / val b))| ≤ 1 / 32) ∨
      |(val a / val b - val (at2 K.T i 0)) / (1 + val (at2 K.T i 0) * (val a / val b))| ≤
        0.135 * arctan (val a / val b) := by
    rcases hS with ⟨s1, s2, s3⟩ | s
    · refine .inl ⟨s1, s2, ?_⟩
      rw [s1, sub_zero, zero_mul, add_zero, div_one, abs_of_pos hQ0]; exact r2.trans s3
    · exact .inr (s _ r1 r2 hQ1)
  rw [eH] at n1 n2 eA hlip hSs
  clear hS
  generalize hH : (val a - val (at2 K.T i 0) * val b) / (val (at2 K.T i 0) * val a + val b) = H at *
  have hAA := Mathri.Real.div_one_add_sq_le_arctan hQ0.le
  have hA2 : val a / val b / 2 ≤ arctan (val a / val b) := le_trans
    (div_le_div_of_nonneg_left hQ0.le (by positivity) (by nlinarith only [hQ0, hQ1])) hAA
  have hA4 : arctan (val a / val b) ≤ π / 4 := by
    rw [← arctan_one]; exact arctan_strictMono.monotone hQ1
  have hA0 : 0 ≤ arctan (val a / val b) := arctan_nonneg.2 hQ0.le
  obtain ⟨C₀, o0, o1, o2, o3, o4, o5, o6, o7⟩ := oct_spec hK uy ux inv
  obtain ⟨g1, g2, g3⟩ := o6 _ hA4 hA0
  rw [← o7, ← eA]
  rw [← eA] at g1 g2 g3 hA2 hA4 hA0 n2 hSs
  have ft := hR.ft
  have t0' := hR.t0
  have t1' := hR.t1
  have fc := hR.fc
  clear hR hAA o6 o7 r1 r2 t0 t1 n3
  generalize at2 K.T i 0 = c at *
  generalize at2 K.T i 1 = t at *
  generalize at2 K.O (octW uy ux inv) 0 = C at *
  generalize at2 K.O (octW uy ux inv) 1 = g at *
  have hp := pi_gt_d2
  have hp2 := pi_lt_d2
  refine ⟨H, arctan (val c), C₀, fa, fb, fc, ft, o0, o1, ha.le, hab, hb0, hb1, hc0, hcA, t0', t1', o2,
    o3, hκ, hκ1, hH.symm, n1, rfl, rfl, ?_, ?_, cl, o4, ?_⟩
  · refine le_trans ?_ g2
    have : 1 / 4 * (1 / 2 ^ 25 / 2) ≤ κ * (arctan (val c) + arctan H) :=
      mul_le_mul hκ (by linarith only [hQl, hA2]) (by positivity) hκ0.le
    exact le_trans (by norm_num) this
  · have h1 : κ * (arctan (val c) + arctan H) ≤ 1 * (π / 4) := mul_le_mul hκ1 hA4 hA0 (by norm_num)
    have h2 : κ * π ≤ 1 * π := mul_le_mul_of_nonneg_right hκ1 pi_pos.le
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, o2, one_mul, abs_of_nonneg (mul_nonneg hκ0.le hA0)]
    linarith only [h1, h2, o5, hp2]
  · have h1 : κ * (arctan (val c) + arctan H) ≤ |C₀ + val g * (κ * (arctan (val c) + arctan H))| := g2
    set F := C₀ + val g * (κ * (arctan (val c) + arctan H))
    obtain ⟨-, c2⟩ := abs_le.1 cl
    have hH0 := abs_nonneg H
    rcases g3 with g3 | g3
    · rcases hSs with ⟨s1, s2, s3⟩ | s
      · refine .inl ⟨s1, s2, g3, s3, ?_⟩
        have := mul_le_mul_of_nonneg_left n2 hκ0.le
        linarith only [this, h1]
      · refine .inr ?_
        have e1 := mul_le_mul_of_nonneg_left s hκ0.le
        have e2 := mul_le_mul_of_nonneg_left hlip hκ0.le
        have e3 := mul_le_mul_of_nonneg_left (abs_le.1 (le_refl |arctan H|)).1 hκ0.le
        rw [g3, abs_zero]
        have e4 := abs_nonneg F
        constructor
        · linarith only [e1, h1, e4]
        · linarith only [e1, e2, e3, h1, c2, t0', e4]
    · refine .inr ⟨?_, ?_⟩
      · have e1 := mul_le_mul_of_nonneg_left n1 hκ0.le
        have e2 := mul_le_mul_of_nonneg_left hp.le hκ0.le
        linarith only [e1, e2, g3, hκ0]
      · have e1 := mul_le_mul_of_nonneg_left hA04 hκ0.le
        have e4 := abs_nonneg F
        linarith only [e1, g1, g3, c2, t0', e4]

end Mathri.Atan2.Row
