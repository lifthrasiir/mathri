/-
The kernel in binary64 arithmetic of the binary32 `expm1`, `exp2m1` and `exp10m1`, for
round-to-nearest: the reduction and the table of the binary64 `p9` tiers (`Mathri.Expm1.F64.P9`),
with a polynomial of degree 3,

    y = fma(t·r, fma(r, fma(r, c3, c2), c1), t - 1),  t = 2^k·RN(2^(j/512)),

within `2^-36·|b^x - 1|` of `b^x - 1` (`wide_fin`), down to the least inputs of the fast path: with
`k = j = 0`, `t = 1` and `x = r`.

* `Mathri.FastM.fastFn` puts it in front of a faithful program, and `y` rounded once is faithful
  (`wide_faithful`): the `p0` tiers;
* `wideInFn`: the neighbour test of `Mathri.F32.Nbr` on `y`, in front of an interval program, which
  also runs in the other rounding modes: the interval versions (`wideInFn_or`, `wideInFn_runM`).
-/
module

public import Mathri.Exp2.F32.CR.FastM
public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.Expm1.F64.P9.Rough
public import Mathri.F32.NbrIR
public import Mathri.IR.ModeIn
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp2.F32.CR.M1
import Mathri.F32.Class
import Mathri.F32.Dual
import Mathri.F32.EFT
import Mathri.F32.Word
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
  tab1IR T (.fma64 (.mul64 (v# 0) (v# 3))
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
    (hU0 : 1 / 2 ^ 60 ≤ |U|) (hκ0 : 0 ≤ κ)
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
  have hYlo : 1 / 2 ^ 63 ≤ |Y| := by
    have h3 := exp_le_expm1 (abs_pos.1 (lt_of_lt_of_le (by norm_num) hU0 : 0 < |U|))
    rw [← hY] at h3
    rcases le_total Y (-(1 / 2)) with h | h
    · refine le_trans ?_ (neg_le_abs Y); norm_num; linarith only [h]
    · have h4 : 1 / 2 ≤ Real.exp U := by rw [show Real.exp U = Y + 1 by rw [hY]; ring]; linarith only [h]
      have h5 : 1 / |U| ≤ 2 ^ 60 := by
        rw [div_le_iff₀ (lt_of_lt_of_le (by norm_num) hU0)]
        have := mul_le_mul_of_nonneg_left hU0 (by norm_num : (0 : ℝ) ≤ 2 ^ 60)
        norm_num at this ⊢; linarith only [this]
      have h6 := mul_le_mul_of_nonneg_right (by linarith only [h5] : 1 + 1 / |U| ≤ 1 + 2 ^ 60) hY0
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

/-- `2^-35`. -/
def wTest35 : Nat := 0x3dc0000000000000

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

/-- **The rounding test**: when `y ∓ y·2^-35` round alike, they round as `Y`. -/
theorem wide_test {y : Binary64} {Y : ℝ} (fy : Fin64 y) (h : |val y - Y| ≤ 1 / 2 ^ 36 * |Y|)
    (hY1 : 1 / 2 ^ 100 ≤ |Y|) (hY : |Y| ≤ 5 / 2 * 2 ^ (126 : ℤ))
    (ht : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (y - y * d64 wTest35))) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (y + y * d64 wTest35)))) :
    F32.IsRound .nearest Y (rndF (y - y * d64 wTest35)) := by
  obtain ⟨fD, vD⟩ : Fin64 (d64 wTest35) ∧ val (d64 wTest35) = 1 / 2 ^ 35 := by
    have := of_decodes (w := wTest35) (q := 1 / 2 ^ 35) (by decide +kernel)
    push_cast at this; exact this
  have hη := η_le
  have hY0 := abs_nonneg Y
  have hy := abs_le_of_sub h
  have h127 : (5 / 2 * 2 ^ (126 : ℤ) : ℝ) * 2 ≤ 2 ^ (1000 : ℤ) := by
    rw [show (1000 : ℤ) = 126 + 874 by norm_num, zpow_add₀ (by norm_num)]
    have := two_zpow_pos 126
    have h3 : (5 : ℝ) ≤ 2 ^ (874 : ℤ) := le_trans (by norm_num : (5 : ℝ) ≤ 2 ^ (3 : ℤ))
      (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    have := mul_le_mul_of_nonneg_left h3 this.le
    linarith only [this]
  have h1000 : (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hyb : |val y| ≤ 11 / 10 * |Y| := by linarith only [hy, hY0]
  have fw : Fin64 (y * d64 wTest35) := mul_fin fy fD (by
    rw [vD, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 35)]
    linarith only [hyb, hY, h127, h1000, hY0])
  have ew := roundAt_err (val y * (1 / 2 ^ 35))
  rw [← vD, ← mul_val fw, vD, u_val, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 35)] at ew
  set w := y * d64 wTest35
  have hw : |val w| ≤ 1 / 2 ^ 34 * |Y| := by
    have := abs_le_of_sub ew
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 35)] at this
    linarith only [this, hyb, hη, hY1, hY0]
  have b1 := (abs_sub (val y) (val w)).trans (add_le_add hyb hw)
  have b2 := (abs_add_le (val y) (val w)).trans (add_le_add hyb hw)
  have fa : Fin64 (y - w) := sub_fin fy fw (by linarith only [b1, hY, h127, h1000, hY0])
  have fb : Fin64 (y + w) := add_fin fy fw (by linarith only [b2, hY, h127, h1000, hY0])
  have ea := roundAt_err (val y - val w)
  have eb := roundAt_err (val y + val w)
  rw [← sub_val fa, u_val] at ea
  rw [← add_val fb, u_val] at eb
  have hmax : (11 / 10 * (5 / 2 * 2 ^ (126 : ℤ)) + 1 / 2 ^ 34 * (5 / 2 * 2 ^ (126 : ℤ))) * (1 + 1 / 2 ^ 50) ≤
      (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq]; norm_num
  obtain ⟨ga, va⟩ := rnd_spec_max fa (by
    have := abs_le_of_sub ea; linarith only [this, b1, hY, hmax, hη, two_zpow_pos 126, hY0])
  obtain ⟨gb, vb⟩ := rnd_spec_max fb (by
    have := abs_le_of_sub eb; linarith only [this, b2, hY, hmax, hη, two_zpow_pos 126, hY0])
  have hab : F32.val (rndF (y - w)) = F32.val (rndF (y + w)) := by
    have h0 := congrArg BitVec.toNat ht
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt _),
      Nat.mod_eq_of_lt (F32.bits32_lt _)] at h0
    rw [show rndF (y - w) = rndF (y + w) by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndF (y - w)), h0, ExecFloat.Binary.ofNatBits_toNatBits]]
  rw [va, vb] at hab
  refine F32.isRound_nearest_of_rn ga ?_ (lt_of_lt_of_le ?_ hY1)
  · rw [va]
    obtain ⟨h1, h2⟩ := abs_le.1 h
    obtain ⟨w1, w2⟩ := abs_le.1 ew
    obtain ⟨a1, a2⟩ := abs_le.1 ea
    obtain ⟨c1, c2⟩ := abs_le.1 eb
    rcases le_abs.1 (le_refl |Y|) with hs | hs
    · have hY2 : |Y| = Y := le_antisymm hs (le_abs_self Y)
      rw [hY2] at h1 h2 hY0 hY1 b1 b2
      have hy0 : 0 ≤ val y := by linarith only [h1, hY0]
      rw [abs_of_nonneg hy0] at w1 w2
      have l1 : val (y - w) ≤ Y := by linarith only [h1, h2, w1, a2, b1, hη, hY1, hY0]
      have l2 : Y ≤ val (y + w) := by linarith only [h1, h2, w1, c1, b2, hη, hY1, hY0]
      have m1 := Model.roundAt_mono F32.fmt l1 .nearest
      have m2 := Model.roundAt_mono F32.fmt l2 .nearest
      exact le_antisymm m1 (m2.trans hab.ge)
    · have hY2 : |Y| = -Y := le_antisymm hs (neg_le_abs Y)
      rw [hY2] at h1 h2 hY0 hY1 b1 b2
      have hy0 : val y ≤ 0 := by linarith only [h2, hY0]
      rw [abs_of_nonpos hy0] at w1 w2
      have l1 : Y ≤ val (y - w) := by linarith only [h1, h2, w2, a1, b1, hη, hY1, hY0]
      have l2 : val (y + w) ≤ Y := by linarith only [h1, h2, w2, c2, b2, hη, hY1, hY0]
      have m1 := Model.roundAt_mono F32.fmt l1 .nearest
      have m2 := Model.roundAt_mono F32.fmt l2 .nearest
      exact le_antisymm (hab.le.trans m2) m1
  · rw [show (1 : ℝ) / 2 ^ 100 = 2 ^ (-100 : ℤ) by norm_num]
    exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)

/-! ## The interval programs -/

/-- `24·2^52 + 2^44`: half a binary32 unit of `y`'s binade, less `2^-9` of itself. -/
def wNbrW : BitVec 64 := 0x0180100000000000#64

/-- The words of `|x|` from `R.lo` on that a kernel takes: to `R.hi`, to `hn` for a negative `x`, and none
in a mode other than round-to-nearest. -/
def wideSpanIR (R : Range) (hn : Nat) : Exp [.f32] .u32 :=
  .ite .isRn (.ite (.ult (.word 0x7fffffff#32) (.bits (v# 0))) (.word (BitVec.ofNat 32 (hn - R.lo)))
    (.word (BitVec.ofNat 32 (R.hi - R.lo)))) (.word 0#32)

/-- `fast` where the word of `|x|` is less than `span` words past `R.lo`, `slow` elsewhere: in place, since a cold call runs lane by lane in SPMD code
and the inputs of a vector often lie on both sides, and with no `expect`, which would have the compiler
treat it as cold. -/
def wideShellIR {τ : Ty} (R : Range) (span : Exp [.f32] .u32) (fast slow : Exp [.f32] τ) : Exp [.f32] τ :=
  .ite (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 R.lo))) span)
    fast slow

/-- The neighbour test on the kernel `ker` (on `[ux, x]`) in round-to-nearest, `slow` elsewhere. For a
negative `x` past `hn` the result is next to `-1` and the test fails. -/
def wideInFn (R : Range) (hn : Nat) (ker : Exp [.u32, .f32] .f64) (slow : Fn1I) (slowName name : String) : Fn1I :=
  ⟨name, wideShellIR R (wideSpanIR R hn)
    -- ux: [ux, x]
    (.let_ (.bits (v# 0))
      -- y: [y, ux, x]
      (.let_ ker (Mathri.F32.nbrF32IR wNbrW .zero (slow.cold slowName (v# 5)))))
    slow.body⟩

/-- `wideShellIR` in round-to-nearest. -/
theorem wideShell_run {τ : Ty} {R : Range} {hn : ℕ} (hN : R.lo ≤ hn ∧ hn ≤ R.hi) (hR : R.ok)
    (fast slow : Exp [.f32] τ) (x : Binary32) :
    R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) ∧
        (wideShellIR R (wideSpanIR R hn) fast slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
          fast.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) ∨
      (wideShellIR R (wideSpanIR R hn) fast slow).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
        slow.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := by
  obtain ⟨r1, r2, r3⟩ := hR
  unfold wideShellIR wideSpanIR Range.mag
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, ite_true]
  split_ifs with h1 h2 h2
  · refine .inl ⟨lt_of_lt_of_le h2 ?_, rfl⟩
    simp only [BitVec.toNat_ofNat]
    omega
  · exact .inr rfl
  · exact .inl ⟨h2, rfl⟩
  · exact .inr rfl

/-- In the other modes the program is `slow`. -/
theorem wideInFn_runM {m : Mode} (hm : m ≠ .nearest) (R : Range) (hn : Nat) (ker : Exp [.u32, .f32] .f64)
    (slow : Fn1I) (slowName name : String) (x : Binary32) :
    (wideInFn R hn ker slow slowName name).runM m x = slow.runM m x := by
  simp only [Fn1I.runM, wideInFn, wideShellIR, wideSpanIR, Exp.evalM, hm, decide_false]
  simp

/-- The inputs of `R`, from its test. -/
private theorem range_mag {R : Range} (hR : R.ok) {x : Binary32}
    (h : R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) :
    F32.Fin32 x ∧ F32.wordAbs32 R.lo ≤ |F32.val x| ∧ |F32.val x| < F32.wordAbs32 R.hi := by
  have hw := F32.bits32_lt x
  obtain ⟨r1, r2, r3⟩ := hR
  unfold Range.mag at h
  rw [BitVec.toNat_sub, F32.word_abs_toNat _ hw] at h
  simp only [BitVec.toNat_ofNat] at h
  have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
  refine ⟨hx, ?_, (F32.word_cmp32 hx (r1.trans r2.le)).1 (by omega)⟩
  obtain ⟨-, c2, c3⟩ := F32.word_cmp32 hx r1
  rcases eq_or_lt_of_le (show R.lo ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 by omega) with h' | h'
  · exact (c2 h'.symm).ge
  · exact (c3 h').le

/-- **In round-to-nearest** it gives the ends of the kernel's value, when they pass the neighbour
test, on the inputs of `R`, or `slow`. -/
theorem wideInFn_or {R : Range} {hn : ℕ} (hN : R.lo ≤ hn ∧ hn ≤ R.hi) (hR : R.ok) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slow : Fn1I) (slowName name : String) (x : Binary32) :
    F32.Fin32 x ∧ F32.wordAbs32 R.lo ≤ |F32.val x| ∧ |F32.val x| < F32.wordAbs32 R.hi ∧
      (wideInFn R hn ker slow slowName name).run x = F32.nbrSel32 (F32.nbrF32 wNbrW (K x)) (slow.run x) ∨
    (wideInFn R hn ker slow slowName name).run x = slow.run x := by
  unfold wideInFn Fn1I.run Exp.eval
  rcases wideShell_run hN hR (.let_ (.bits (v# 0))
    (.let_ ker (F32.nbrF32IR wNbrW .zero (slow.cold slowName (v# 5))))) slow.body x with ⟨h, e⟩ | e
  · left
    obtain ⟨h1, h2, h3⟩ := range_mag hR h
    refine ⟨h1, h2, h3, ?_⟩
    dsimp only
    rw [e]
    simp only [Exp.evalP]
    rw [F32.nbrF32IR_eval (z := slow.run x) wNbrW _ _ (fun a b c => rfl)]
    simp only [Env.get, hK]
    rfl
  · right
    dsimp only
    rw [e]

/-- **The ends of the kernel's value** enclose strictly when they pass the test. -/
theorem wide_encl {y : Binary64} {Y : ℝ} {z : Binary32 × Binary32} (fy : Fin64 y)
    (h : |val y - Y| ≤ 1 / 2 ^ 36 * |Y|) (hY1 : 1 / 2 ^ 100 ≤ |Y|) (hY2 : |Y| ≤ 5 / 2 * 2 ^ (126 : ℤ))
    (hz : F32.EnclX z.1 z.2 Y) :
    F32.EnclX (F32.nbrSel32 (F32.nbrF32 wNbrW y) z).1 (F32.nbrSel32 (F32.nbrF32 wNbrW y) z).2 Y := by
  have h1 := abs_le_of_sub h
  have h2 : |Y| ≤ |val y| + 1 / 2 ^ 36 * |Y| := abs_le_of_sub (by rw [abs_sub_comm]; exact h)
  have hp := two_zpow_pos 126
  refine F32.nbrSel32_enclX (fun hn => F32.nbr_enclX32 (D := 2 ^ 44) (ε := 1 / 2 ^ 35) (by decide)
    (by norm_num) (by norm_num) fy ?_ ?_ (h.trans ?_) (by norm_num) hn) hz
  · refine le_trans (by norm_num : (2 : ℝ) ^ (-125 : ℤ) ≤ 1 / 2 ^ 101) ?_
    norm_num at h2 hY1 ⊢; linarith only [h2, hY1]
  · linarith only [h1, hY2, hp]
  · linarith only [h2, abs_nonneg Y]

/-! ## The correctly rounded program -/

/-- The rounding test on the kernel `ker` (on `[ux, x]`) in round-to-nearest, `slow` elsewhere. A negative `x` has no limit of its own: the
test passes next to `-1`. -/
def wideCRFn (R : Range) (ker : Exp [.u32, .f32] .f64) (slow : Fn1) (slowName name : String) : Fn1 :=
  ⟨name, wideShellIR R (.ite .isRn (.word (BitVec.ofNat 32 (R.hi - R.lo))) (.word 0#32))
    -- ux: [ux, x]
    (.let_ (.bits (v# 0))
      -- y: [y, ux, x]
      (.let_ ker
      -- w: [w, y, ux, x]
      (.let_ (.mul64 (v# 0) (.f64 wTest35))
      -- a: [a, w, y, ux, x]
      (.let_ (.rnd (.sub64 (v# 1) (v# 0)))
        (.ite (.expect (.eq (.bits (v# 0)) (.bits (.rnd (.add64 (v# 2) (v# 1))))) true) (v# 0)
          (slow.cold slowName (v# 4)))))))
    slow.body⟩

/-- In the other modes the program is `slow`. -/
theorem wideCRFn_runM {m : Mode} (hm : m ≠ .nearest) (R : Range) (ker : Exp [.u32, .f32] .f64)
    (slow : Fn1) (slowName name : String) (x : Binary32) :
    (wideCRFn R ker slow slowName name).runM m x = slow.runM m x := by
  simp only [Fn1.runM, wideCRFn, wideShellIR, Exp.evalM, hm, decide_false]
  simp

/-- **In round-to-nearest** it gives a value that passed the rounding test, or `slow`. -/
theorem wideCRFn_or {R : Range} (hR : R.ok) {ker : Exp [.u32, .f32] .f64} {K : Binary32 → Binary64}
    (hK : ∀ ux x, ker.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = K x)
    (slow : Fn1) (slowName name : String) (x : Binary32) :
    F32.Fin32 x ∧ F32.wordAbs32 R.lo ≤ |F32.val x| ∧ |F32.val x| < F32.wordAbs32 R.hi ∧
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (K x - K x * d64 wTest35))) =
        BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (K x + K x * d64 wTest35))) ∧
      (wideCRFn R ker slow slowName name).run x = rndF (K x - K x * d64 wTest35) ∨
    (wideCRFn R ker slow slowName name).run x = slow.run x := by
  have e : (wideCRFn R ker slow slowName name).run x =
      if R.mag (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      then (if BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (K x - K x * d64 wTest35))) =
          BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (K x + K x * d64 wTest35)))
        then rndF (K x - K x * d64 wTest35) else slow.run x) else slow.run x := by
    unfold wideCRFn wideShellIR Fn1.run Exp.eval Range.mag
    simp only [Exp.evalP, Env.get, decide_eq_true_eq, ite_true, hK]
    rfl
  rw [e]
  split_ifs with h ht
  · left
    obtain ⟨h1, h2, h3⟩ := range_mag hR h
    exact ⟨h1, h2, h3, ht, rfl⟩
  · exact .inr rfl
  · exact .inr rfl

end Mathri.Expm1
