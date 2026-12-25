/-
The kernel in binary64 arithmetic of the binary32 `expm1`, `exp2m1` and `exp10m1`, for
round-to-nearest: the reduction and the table of the binary64 `p9` tiers (`Mathri.Expm1.F64.P9`),
with a polynomial of degree 3,

    y = fma(t·r, fma(r, fma(r, c3, c2), c1), t - 1),  t = 2^k·RN(2^(j/512)),

within `2^-36·|b^x - 1|` of `b^x - 1` (`wide_fin`), down to the least inputs of the fast path: with
`k = j = 0`, `t = 1` and `x = r`.

* `y` rounded once is faithful (`wide_faithful`): the `p0` tiers, whose other inputs are in
  `Mathri.Expm1.F32.Ends`.

The interval versions and the FMA-free `cr` are in `Mathri.Expm1.F32.WideFn`.
-/
module

public import Mathri.Exp2.F32.CR.FastM
public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.Expm1.F64.P9.Rough
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp2.F32.CR.M1
import Mathri.F32.Class
import Mathri.F32.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.FastM FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The kernel -/

/-- The end of the kernel, from the shifted argument `s` and the reduced one `r`. -/
def wideF (T : List (BitVec 64)) (c1 c2 c3 : Nat) (s r : Binary64) : Binary64 :=
  let t := quickTF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
  ExecFloat.Binary.fma (t * r) (ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 c3) (d64 c2)) (d64 c1))
    (t - d64 wOne64)

/-- The same as a program, on `[v, r, …]`, `v` the word of `s`. -/
def wideIR (T : List (BitVec 64)) (c1 c2 c3 : Nat) {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) .f64 :=
  -- [t, i, v, r, …]
  tab1IR T (.note (.rem "\n(t - 1) + t*r*P(r), P(r) = (b^r - 1)/r of degree 2") <|
    .fma64 (.mul64 (v# 0) (v# 3))
    (.fma64 (v# 3) (.fma64 (v# 3) (.f64 c3) (.f64 c2)) (.f64 c1)) (.sub64 (v# 0) (.f64 wOne64)))

/-- `fma(r, fma(r, c3, c2), c1)` with its roundings. -/
theorem wide_poly {r : Binary64} {w1 w2 w3 : Nat} {c1 c2 c3 : ℝ} (fr : Fin64 r)
    (hr : |val r| ≤ 1 / 1000) (f1 : Fin64 (d64 w1) ∧ val (d64 w1) = c1)
    (f2 : Fin64 (d64 w2) ∧ val (d64 w2) = c2) (f3 : Fin64 (d64 w3) ∧ val (d64 w3) = c3)
    (h1 : |c1| ≤ 24 / 10) (h2 : |c2| ≤ 27 / 10) (h3 : |c3| ≤ 21 / 10) :
    Fin64 (ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 w3) (d64 w2)) (d64 w1)) ∧
      |val (ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 w3) (d64 w2)) (d64 w1)) -
        (c1 + c2 * val r + c3 * val r ^ 2)| ≤ 1 / 2 ^ 50 ∧
      |val (ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 w3) (d64 w2)) (d64 w1))| ≤ 25 / 10 := by
  obtain ⟨f1, v1⟩ := f1
  obtain ⟨f2, v2⟩ := f2
  obtain ⟨f3, v3⟩ := f3
  have b1 := v1.symm ▸ h1
  have b2 := v2.symm ▸ h2
  have b3 := v3.symm ▸ h3
  obtain ⟨ga, ea, aa⟩ := rn_fma fr f3 f2 hr b3 b2 (by norm_num)
  obtain ⟨gp, ep, -⟩ := rn_fma fr ga f1 hr aa b1 (by norm_num)
  rw [v3, v2, u_val] at ea
  rw [v1, u_val] at ep
  have hη := η_le
  set a := ExecFloat.Binary.fma r (d64 w3) (d64 w2)
  have hA : |val r * c3 + c2| ≤ 271 / 100 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr h3) h2).trans (by norm_num))
  have ea' : |val a - (val r * c3 + c2)| ≤ 3 / 2 ^ 53 := by linarith only [ea, hA, hη]
  have ha : |val a| ≤ 272 / 100 := (abs_le_of_sub ea').trans (by linarith only [hA])
  have hP : |val r * val a + c1| ≤ 241 / 100 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr ha) h1).trans (by norm_num))
  have ep' : |val (ExecFloat.Binary.fma r a (d64 w1)) - (val r * val a + c1)| ≤ 3 / 2 ^ 53 := by
    linarith only [ep, hP, hη]
  refine ⟨gp, ?_, (abs_le_of_sub ep').trans (by linarith only [hP])⟩
  rw [show val (ExecFloat.Binary.fma r a (d64 w1)) - (c1 + c2 * val r + c3 * val r ^ 2) =
    (val (ExecFloat.Binary.fma r a (d64 w1)) - (val r * val a + c1)) +
      val r * (val a - (val r * c3 + c2)) by ring]
  have m := pm hr ea'
  refine (abs_add_le _ _).trans ?_
  linarith only [ep', m]

/-- The error over the reals: `V = t·r·P + (t - 1)`. -/
private theorem wide_real {t τ z ρ U κ E : ℝ} (ht0 : 0 < t) (hτ : |τ| ≤ 1 / 2 ^ 52)
    (hU : t * (1 + τ) * Real.exp z = Real.exp U) (hz : |z| ≤ 67691 / 10 ^ 8)
    (hzU : z = U ∧ ρ = z ∨ 6768 / 10 ^ 7 ≤ |U| ∧ |ρ - z| ≤ κ * (|U| + 7 / 10 ^ 4))
    (hU0 : 0 < |U|) (hκ0 : 0 ≤ κ) (hκ : κ * (1 + |U|) ≤ 190 / 2 ^ 53)
    (hE : |E - (Real.exp ρ - 1)| ≤ 133 / 10 ^ 13 * |ρ|)
    (htail : t * |τ| * (1 + (Real.exp z - 1)) ≤ 261 / 2 ^ 53 * |Real.exp U - 1|) :
    |t * E + (t - 1) - (Real.exp U - 1)| ≤ 137 / 10 ^ 13 * |Real.exp U - 1| ∧
      t * |ρ| ≤ 101 / 100 * |Real.exp U - 1| ∧ |t - 1| ≤ 3 * |Real.exp U - 1| := by
  have hz1 := Mathri.Exp.quickEE hz
  obtain ⟨E1, E2⟩ := abs_le.1 hz1
  have hτ1 := (abs_le.1 hτ).1
  have hU1 : U ≠ 0 := abs_pos.1 hU0
  have hM := exp_le_expm1 hU1
  set Y := Real.exp U - 1 with hY
  have hY0 := abs_nonneg Y
  have hP : 999 / 1000 ≤ (1 + τ) * Real.exp z := by
    have := pm hτ hz1; have := (abs_le.1 this).1
    norm_num at hτ1 this E1 ⊢; linarith only [hτ1, this, E1]
  have ht : t ≤ 1002 / 1000 * Real.exp U := by
    have := mul_le_mul_of_nonneg_left hP ht0.le
    rw [← mul_assoc, hU] at this
    linarith only [this, ht0]
  -- `t·a ≤ 1.002·(a + a/|U|)·|Y|`
  have key : ∀ a c : ℝ, 0 ≤ a → a * (1 + 1 / |U|) ≤ c → t * a ≤ 1002 / 1000 * c * |Y| := by
    intro a c ha hc
    have h1 := mul_le_mul_of_nonneg_right ht ha
    have h2 := mul_le_mul_of_nonneg_left hM ha
    have h3 := mul_le_mul_of_nonneg_right hc hY0
    rw [← mul_assoc] at h2
    linarith only [h1, h2.trans h3]
  have hzU' : |z| ≤ 1001 / 1000 * |U| := by
    rcases hzU with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; linarith only [hU0]
    · exact hz.trans (by linarith only [h])
  have b1 : t * |z| ≤ 1005 / 1000 * |Y| := by
    have h1 : |z| * (1 + 1 / |U|) ≤ 1002 / 1000 := by
      have : |z| * (1 / |U|) ≤ 1001 / 1000 := by
        rw [mul_one_div]; exact (div_le_iff₀ hU0).2 hzU'
      rw [mul_add, mul_one]; linarith only [this, hz]
    have := key _ _ (abs_nonneg z) h1
    linarith only [this, hY0]
  -- the reduction
  obtain ⟨e, he⟩ : ∃ e, e = |ρ - z| := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; exact abs_nonneg _
  have he2 : e ≤ 204 / 100 * κ * |U| := by
    rcases hzU with ⟨-, h⟩ | ⟨h3, h⟩
    · rw [he, h, sub_self, abs_zero]; positivity
    · have := mul_le_mul_of_nonneg_left h3 hκ0
      rw [he]; linarith only [this, h, hκ0]
  have b2 : t * e ≤ 390 / 2 ^ 53 * |Y| := by
    have h1 : e * (1 + 1 / |U|) ≤ 388 / 2 ^ 53 := by
      have h2 := mul_le_mul_of_nonneg_right he2 (by positivity : 0 ≤ 1 + 1 / |U|)
      have h3 : 204 / 100 * κ * |U| * (1 + 1 / |U|) = 204 / 100 * (κ * (1 + |U|)) := by
        field_simp; ring
      rw [h3] at h2
      linarith only [h2, hκ]
    have := key _ _ he0 h1
    linarith only [this, hY0]
  have he3 : e ≤ 1 / 2 ^ 40 := by
    have h3 : κ * |U| ≤ 190 / 2 ^ 53 := by linarith only [hκ, hκ0]
    linarith only [he2, h3]
  have hρz : |Real.exp ρ - Real.exp z| ≤ 1001 / 1000 * e := by
    have h3 := Real.abs_exp_sub_one_sub_id_le (x := ρ - z) (by rw [← he]; linarith only [he3])
    have h4 : (ρ - z) ^ 2 ≤ 1 / 2 ^ 40 * e := by
      rw [← sq_abs, ← he, sq]; exact mul_le_mul_of_nonneg_right he3 he0
    have h5 := abs_le_of_sub (y := ρ - z) h3
    rw [← he] at h5
    have h6 : Real.exp ρ - Real.exp z = Real.exp z * (Real.exp (ρ - z) - 1) := by
      rw [mul_sub, ← Real.exp_add, add_sub_cancel, mul_one]
    have h7 : |Real.exp z| ≤ 10007 / 10000 := by
      have := abs_add_le (Real.exp z - 1) 1
      rw [sub_add_cancel, abs_one] at this
      linarith only [this, hz1]
    rw [h6]
    refine (pm h7 h5).trans ?_
    linarith only [h4, he0]
  have hρa : |ρ| ≤ |z| + e := by rw [he]; exact abs_le_of_sub (le_refl |ρ - z|)
  have b3 : t * |ρ| ≤ 101 / 100 * |Y| := by
    have := mul_le_mul_of_nonneg_left hρa ht0.le
    linarith only [this, b1, b2, hY0]
  refine ⟨?_, b3, ?_⟩
  · have e1 : t * E + (t - 1) - Y = t * (E - (Real.exp ρ - 1)) + t * (Real.exp ρ - Real.exp z) -
        t * τ * (1 + (Real.exp z - 1)) := by rw [hY, ← hU]; ring
    rw [e1]
    have a1 := abs_sub (t * (E - (Real.exp ρ - 1)) + t * (Real.exp ρ - Real.exp z))
      (t * τ * (1 + (Real.exp z - 1)))
    have a2 := abs_add_le (t * (E - (Real.exp ρ - 1))) (t * (Real.exp ρ - Real.exp z))
    rw [abs_mul t, abs_mul t (Real.exp ρ - _), abs_of_pos ht0] at a2
    rw [abs_mul (t * τ), abs_mul t τ, abs_of_pos ht0,
      abs_of_pos (by linarith only [E1] : 0 < 1 + (Real.exp z - 1))] at a1
    have h1 := mul_le_mul_of_nonneg_left hE ht0.le
    have h2 := mul_le_mul_of_nonneg_left hρz ht0.le
    linarith only [a1, a2, h1, h2, b2, b3, htail, hY0]
  · have hz2 : |Real.exp z - 1| ≤ 1001 / 1000 * |z| := by
      have h1 := Real.abs_exp_sub_one_sub_id_le (x := z) (hz.trans (by norm_num))
      have h2 : z ^ 2 ≤ 67691 / 10 ^ 8 * |z| := by
        rw [← sq_abs, sq]; exact mul_le_mul_of_nonneg_right hz (abs_nonneg z)
      have h3 := abs_add_le (Real.exp z - 1 - z) z
      rw [sub_add_cancel] at h3
      norm_num at h2 ⊢; linarith only [h1, h2, h3, abs_nonneg z]
    have e2 : t - 1 = Y - t * (Real.exp z - 1) - t * τ * (1 + (Real.exp z - 1)) := by
      rw [hY, ← hU]; ring
    rw [e2]
    have a1 := abs_sub (Y - t * (Real.exp z - 1)) (t * τ * (1 + (Real.exp z - 1)))
    have a2 := abs_sub Y (t * (Real.exp z - 1))
    rw [abs_mul (t * τ), abs_mul t τ, abs_of_pos ht0,
      abs_of_pos (by linarith only [E1] : 0 < 1 + (Real.exp z - 1))] at a1
    rw [abs_mul, abs_of_pos ht0] at a2
    have h1 := mul_le_mul_of_nonneg_left hz2 ht0.le
    linarith only [a1, a2, h1, b1, htail, hY0]

/-- **The kernel's end** is within `2^-36·|e^U - 1|` of `e^U - 1`, with FMA and without. -/
theorem wide_fin {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {t r b : Binary64} {j : ℕ} {k : ℤ} {U z ρ κ L P : ℝ} (hj : j < 512)
    (hk2 : k ≤ 200) (ft : Fin64 t) (fr : Fin64 r) (fb : Fin64 b)
    (vt : val t = val (quickH T j) * 2 ^ k)
    (hU : Real.exp U = 2 ^ k * 2 ^ ((j : ℝ) / 512) * Real.exp z) (hz : |z| ≤ 67691 / 10 ^ 8)
    (hzU : z = U ∧ ρ = z ∨ 6768 / 10 ^ 7 ≤ |U| ∧ |ρ - z| ≤ κ * (|U| + 7 / 10 ^ 4))
    (hU0 : 1 / 2 ^ 122 ≤ |U|) (hκ0 : 0 ≤ κ)
    (hκ : κ * (1 + |U|) ≤ 190 / 2 ^ 53) (hL : 69 / 100 ≤ L) (hρ : ρ = val r * L)
    (hr : |val r| ≤ 1 / 1000) (hP : |val r * P - (Real.exp ρ - 1)| ≤ 133 / 10 ^ 13 * |ρ|)
    (hb : |val b - P| ≤ 1 / 2 ^ 50) (hba : |val b| ≤ 25 / 10) :
    (Fin64 (ExecFloat.Binary.fma (t * r) b (t - d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma (t * r) b (t - d64 wOne64)) - (Real.exp U - 1)| ≤
        1 / 2 ^ 36 * |Real.exp U - 1|) ∧
    Fin64 ((t - d64 wOne64) + t * r * b) ∧
      |val ((t - d64 wOne64) + t * r * b) - (Real.exp U - 1)| ≤ 1 / 2 ^ 36 * |Real.exp U - 1| := by
  have hE := Mathri.Exp.quickEE hz
  obtain ⟨τ, hA, hτ, h1, h2, htail⟩ := rough_tail (k := k) hT hl hj (E := Real.exp z - 1)
    (hE.trans (by norm_num))
  have hk := two_zpow_pos k
  have hU' : (2 ^ k * val (quickH T j)) * (1 + τ) * (1 + (Real.exp z - 1)) = Real.exp U := by
    rw [hU, hA]; ring
  rw [hU', mul_comm (2 ^ k), ← vt] at htail
  rw [mul_comm (2 ^ k), ← vt, add_sub_cancel] at hU'
  have ht0 : 0 < val t := by rw [vt]; exact mul_pos (by linarith only [h1]) hk
  obtain ⟨hR, hρt, hA1⟩ := wide_real ht0 hτ hU' hz hzU (lt_of_lt_of_le (by norm_num) hU0) hκ0 hκ hP
    htail
  -- magnitudes
  have ht2 : val t ≤ 2 ^ (201 : ℤ) := by
    rw [vt, show (201 : ℤ) = 1 + 200 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    exact mul_le_mul h2 (zpow_le_zpow_right₀ (by norm_num) hk2) hk.le (by norm_num)
  have hbig : (2 : ℝ) ^ (201 : ℤ) * 100 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = 201 + 822 by norm_num, zpow_add₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have h201 : (1 : ℝ) ≤ 2 ^ (201 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨f1, v1⟩ : Fin64 (d64 wOne64) ∧ val (d64 wOne64) = 1 := by
    have := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
    exact_mod_cast this
  have hη := η_le
  have hta : |val t| = val t := abs_of_pos ht0
  have m1 : |val t * val r| ≤ val t * (1 / 1000) := pm hta.le hr
  have fm : Fin64 (t * r) := mul_fin ft fr (by linarith only [m1, ht2, hbig, h201, ht0])
  have em := roundAt_err (val t * val r)
  rw [← mul_val fm, u_val] at em
  have fA : Fin64 (t - d64 wOne64) := sub_fin ft f1 (by
    rw [v1, abs_le]; constructor <;> linarith only [ht0, ht2, hbig, h201])
  have eA := roundAt_err (val t - val (d64 wOne64))
  rw [← sub_val fA, u_val, v1] at eA
  set A := t - d64 wOne64
  set g := t * r
  have hga : |val g| ≤ val t / 500 + 1 := by
    have := abs_le_of_sub em; linarith only [this, m1, ht0, hη]
  have hAa : |val A| ≤ 2 * val t + 2 := by
    have h3 : |val t - 1| ≤ val t + 1 := by
      rw [abs_le]; constructor <;> linarith only [ht0]
    have := abs_le_of_sub eA; linarith only [this, h3, hη, ht0]
  have m2 := pm hga hba
  have fy : Fin64 (ExecFloat.Binary.fma g b A) := fma_fin fm fb fA (by
    refine (abs_add_le _ _).trans ?_
    linarith only [m2, hAa, ht2, hbig, h201, ht0])
  have ey := roundAt_err (val g * val b + val A)
  rw [← fma_val fy, u_val] at ey
  -- the errors against `|Y|`
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Real.exp U - 1 := ⟨_, rfl⟩
  rw [← hY] at hR hρt hA1 ⊢
  have hY0 := abs_nonneg Y
  have hYlo : 1 / 2 ^ 125 ≤ |Y| := by
    have h3 := exp_le_expm1 (abs_pos.1 (lt_of_lt_of_le (by norm_num) hU0 : 0 < |U|))
    rw [← hY] at h3
    rcases le_total Y (-(1 / 2)) with h | h
    · refine le_trans ?_ (neg_le_abs Y); norm_num; linarith only [h]
    · have h4 : 1 / 2 ≤ Real.exp U := by rw [show Real.exp U = Y + 1 by rw [hY]; ring]; linarith only [h]
      have h5 : 1 / |U| ≤ 2 ^ 122 := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hU0)]
        have := mul_le_mul_of_nonneg_left hU0 (by norm_num : (0 : ℝ) ≤ 2 ^ 122)
        norm_num at this ⊢; linarith only [this]
      have h6 := mul_le_mul_of_nonneg_right (by linarith only [h5] : 1 + 1 / |U| ≤ 1 + 2 ^ 122) hY0
      linarith only [h3, h4, h6]
  have htr : val t * |val r| ≤ 147 / 100 * |Y| := by
    have h3 : |ρ| = |val r| * L := by rw [hρ, abs_mul, abs_of_pos (show (0 : ℝ) < L by linarith only [hL])]
    rw [h3] at hρt
    have h4 := mul_le_mul_of_nonneg_left hL (mul_nonneg ht0.le (abs_nonneg (val r)))
    linarith only [hρt, h4, hY0]
  have m3 : |(val g - val t * val r) * val b| ≤ (1 / 2 ^ 53 * (val t * |val r|) + 1 / 2 ^ 200) * (25 / 10) :=
    pm (em.trans (by rw [abs_mul, hta]; linarith only [hη])) hba
  have m4 : |val t * val r * (val b - P)| ≤ val t * |val r| * (1 / 2 ^ 50) :=
    pm (by rw [abs_mul, hta]) hb
  have hV : |val g * val b + val A - Y| ≤ 138 / 10 ^ 13 * |Y| := by
    rw [show val g * val b + val A - Y = (val g - val t * val r) * val b +
      val t * val r * (val b - P) + (val A - (val t - 1)) +
      (val t * (val r * P) + (val t - 1) - Y) by ring]
    refine (abs_add4 _ _ _ _).trans ?_
    linarith only [m3, m4, eA, hR, htr, hA1, hYlo, hη, hY0]
  have hVa := abs_le_of_sub hV
  refine ⟨⟨fy, ?_⟩, ?_⟩
  · have a1 := abs_add_le (val (ExecFloat.Binary.fma g b A) - (val g * val b + val A))
      (val g * val b + val A - Y)
    rw [sub_add_sub_cancel] at a1
    linarith only [a1, ey, hV, hVa, hYlo, hη, hY0]
  -- the product rounded
  have fp : Fin64 (g * b) := mul_fin fm fb (by linarith only [m2, ht2, hbig, h201, ht0])
  have ep := roundAt_err (val g * val b)
  rw [← mul_val fp, u_val] at ep
  have hpa := abs_le_of_sub ep
  have fz : Fin64 (A + g * b) := add_fin fA fp (by
    refine (abs_add_le _ _).trans ?_
    linarith only [m2, hAa, hpa, ht2, hbig, h201, ht0, hη])
  have ez := roundAt_err (val A + val (g * b))
  rw [← add_val fz, u_val] at ez
  refine ⟨fz, ?_⟩
  have hAY : |val A| ≤ 4 * |Y| := by
    have := abs_le_of_sub eA
    linarith only [this, hA1, hYlo, hη, hY0]
  have hgb : |val g * val b| ≤ 6 * |Y| := by
    have := abs_sub (val g * val b + val A) (val A)
    rw [add_sub_cancel_right] at this
    linarith only [this, hVa, hAY, hY0]
  have h1 : |val A + val (g * b)| ≤ 11 * |Y| := by
    have := abs_add_le (val A) (val (g * b))
    linarith only [this, hAY, hgb, hpa, hYlo, hη, hY0]
  rw [show val (A + g * b) - Y = (val (A + g * b) - (val A + val (g * b))) +
    (val (g * b) - val g * val b) + (val g * val b + val A - Y) by ring]
  have a1 := abs_add_le ((val (A + g * b) - (val A + val (g * b))) + (val (g * b) - val g * val b))
    (val g * val b + val A - Y)
  have a2 := abs_add_le (val (A + g * b) - (val A + val (g * b))) (val (g * b) - val g * val b)
  linarith only [a1, a2, ez, ep, hV, h1, hgb, hYlo, hη, hY0]

/-- **The kernel rounded once is faithful.** -/
theorem wide_faithful {y : Binary64} {Y : ℝ} (fy : Fin64 y) (h : |val y - Y| ≤ 1 / 2 ^ 36 * |Y|)
    (hY : |Y| ≤ 5 / 2 * 2 ^ (126 : ℤ)) :
    F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - Y| ≤ F32.ulp Y := by
  have hy := abs_le_of_sub h
  obtain ⟨f, v⟩ := rnd_spec_max fy (by
    rw [F32.posMax_eq]
    refine hy.trans ((by linarith only [hY] : _ ≤ 5 / 2 * (2 : ℝ) ^ (126 : ℤ) * (1 + 1 / 2 ^ 36)).trans ?_)
    norm_num)
  refine ⟨f, ?_⟩
  rw [v]
  refine F32.faithful ?_
  have := F32.ulp_ge Y
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at this
  have := abs_nonneg Y
  linarith only [h, this, ‹1 / 2 ^ 24 * |Y| ≤ F32.ulp Y›]

end Mathri.Expm1
