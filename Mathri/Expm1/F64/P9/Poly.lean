/-
The kernels of the `p9` tiers of the binary64 `b^x - 1` (`Mathri.Expm1.F64.P9.Rough`), apart from their
constants:

* `rel_poly`: a polynomial of degree 4 against `e^(r·T) - 1`, relatively to `r`;
* `rough_PF`: `fma(r², fma(r, c4, c3), fma(r, c2, c1))` with its roundings (`exp2m1`, `exp10m1`), and
  `rough_mul`: `r` times it;
* `rough_fin`: the end, from the error of `q` against the reduced argument that the program has and that
  of the reduction, which drops its second step.
-/
module

public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.Expm1.F64.P9.Rough
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Err
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The polynomial against `e^(r·T) - 1`: the coefficients are within `d1`, …, `d4` of Taylor's. -/
theorem rel_poly {r T R c1 c2 c3 c4 d1 d2 d3 d4 A : ℝ} (hr : |r| ≤ R) (hT : |T| ≤ 24 / 10)
    (hrT : |r * T| ≤ 68 / 10 ^ 5) (h1 : |c1 - T| ≤ d1) (h2 : |c2 - T ^ 2 / 2| ≤ d2)
    (h3 : |c3 - T ^ 3 / 6| ≤ d3) (h4 : |c4 - T ^ 4 / 24| ≤ d4)
    (hA : d1 + R * d2 + R * R * d3 + R * R * R * d4 + 2 / 10 ^ 15 * |T| + 1 / 10 ^ 17 ≤ A) :
    |r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) - (Real.exp (r * T) - 1)| ≤ A * |r| := by
  set t := r * T with ht
  have hs := Mathri.Real.exp_taylor5 (t := t) (hrT.trans (by norm_num))
  have e : r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) - (Real.exp t - 1) =
      r * ((c1 - T) + r * (c2 - T ^ 2 / 2) + r * r * (c3 - T ^ 3 / 6) +
        r * r * r * (c4 - T ^ 4 / 24)) - r * (T * (t * t * (t * t)) / 120) -
      (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120)) := by
    rw [ht]; ring
  have hrr : |r * r| ≤ R * R := pm hr hr
  have hrrr : |r * r * r| ≤ R * R * R := pm hrr hr
  have hS : |(c1 - T) + r * (c2 - T ^ 2 / 2) + r * r * (c3 - T ^ 3 / 6) +
      r * r * r * (c4 - T ^ 4 / 24)| ≤ d1 + R * d2 + R * R * d3 + R * R * R * d4 :=
    (abs_add4 _ _ _ _).trans (add_le_add (add_le_add (add_le_add h1 (pm hr h2)) (pm hrr h3))
      (pm hrrr h4))
  have htt : |t * t| ≤ 4624 / 10 ^ 10 := (pm hrT hrT).trans (by norm_num)
  have h5 : |T * (t * t * (t * t)) / 120| ≤ 2 / 10 ^ 15 * |T| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 120)]
    have := pm (le_refl |T|) (pm htt htt)
    refine (div_le_div_of_nonneg_right this (by norm_num)).trans ?_
    have := abs_nonneg T
    norm_num; linarith only [this]
  have h6 : |t| ^ 6 * (7 / 4320) ≤ |r| * (1 / 10 ^ 17) := by
    have a : |t| ^ 5 ≤ (68 / 10 ^ 5) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hrT 5
    have b : |t| ≤ |r| * (24 / 10) := by
      rw [ht, abs_mul]; exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)
    have c := mul_le_mul a b (abs_nonneg _) (by positivity)
    rw [pow_succ]
    refine (mul_le_mul_of_nonneg_right c (by norm_num)).trans ?_
    have := abs_nonneg r
    norm_num; linarith only [this]
  rw [e]
  have a1 := abs_sub (r * ((c1 - T) + r * (c2 - T ^ 2 / 2) + r * r * (c3 - T ^ 3 / 6) +
    r * r * r * (c4 - T ^ 4 / 24)) - r * (T * (t * t * (t * t)) / 120))
    (Real.exp t - (1 + t + t ^ 2 / 2 + t ^ 3 / 6 + t ^ 4 / 24 + t ^ 5 / 120))
  have a2 := abs_sub (r * ((c1 - T) + r * (c2 - T ^ 2 / 2) + r * r * (c3 - T ^ 3 / 6) +
    r * r * r * (c4 - T ^ 4 / 24))) (r * (T * (t * t * (t * t)) / 120))
  have m1 := pm (le_refl |r|) hS
  have m2 := pm (le_refl |r|) h5
  have m3 := mul_le_mul_of_nonneg_left hA (abs_nonneg r)
  have := abs_nonneg r
  linarith only [a1, a2, m1, m2, m3, hs, h6, this]

/-- The polynomial of `exp2_cr` and `exp10_cr` with its roundings. -/
theorem rough_PF {W : QuickWords} {r : Binary64} {c1 c2 c3 c4 : ℝ} (fr : Fin64 r)
    (hr : |val r| ≤ 1 / 1000) (f1 : Fin64 (d64 W.wC1) ∧ val (d64 W.wC1) = c1)
    (f2 : Fin64 (d64 W.wC2) ∧ val (d64 W.wC2) = c2) (f3 : Fin64 (d64 W.wC3) ∧ val (d64 W.wC3) = c3)
    (f4 : Fin64 (d64 W.wC4) ∧ val (d64 W.wC4) = c4) (h1 : |c1| ≤ 24 / 10) (h2 : |c2| ≤ 27 / 10)
    (h3 : |c3| ≤ 21 / 10) (h4 : |c4| ≤ 12 / 10) :
    Fin64 (quickPF W r) ∧
      |val (quickPF W r) - (c1 + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3)| ≤ 1 / 2 ^ 50 ∧
      |val (quickPF W r)| ≤ 25 / 10 := by
  obtain ⟨f1, v1⟩ := f1
  obtain ⟨f2, v2⟩ := f2
  obtain ⟨f3, v3⟩ := f3
  obtain ⟨f4, v4⟩ := f4
  have b1 := v1.symm ▸ h1
  have b2 := v2.symm ▸ h2
  have b3 := v3.symm ▸ h3
  have b4 := v4.symm ▸ h4
  obtain ⟨gw, -, aw⟩ := rn_mul fr fr hr hr (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rn_fma fr f4 f3 hr b4 b3 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rn_fma fr f2 f1 hr b2 b1 (by norm_num)
  obtain ⟨gp, ep, -⟩ := rn_fma gw ga gb aw aa ab (by norm_num)
  have ew := rnd_lt (v := val r * val r) 19 (by norm_num) ((pm hr hr).trans (by norm_num))
  rw [← mul_val gw] at ew
  rw [v4, v3, u_val] at ea
  rw [v2, v1, u_val] at eb
  rw [u_val] at ep
  unfold quickPF
  set w := r * r
  set a := ExecFloat.Binary.fma r (d64 W.wC4) (d64 W.wC3)
  set b := ExecFloat.Binary.fma r (d64 W.wC2) (d64 W.wC1)
  have hη := η_le
  have hrr : |val r * val r| ≤ 1 / 10 ^ 6 := (pm hr hr).trans (by norm_num)
  have hw : |val w| ≤ 2 / 10 ^ 6 := by
    have := abs_le_of_sub ew
    refine this.trans ((add_le_add_left hrr _).trans (by norm_num))
  have hA : |val r * c4 + c3| ≤ 22 / 10 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr h4) h3).trans (by norm_num))
  have hB : |val r * c2 + c1| ≤ 241 / 100 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr h2) h1).trans (by norm_num))
  have ea' : |val a - (val r * c4 + c3)| ≤ 3 / 2 ^ 53 := by linarith only [ea, hA, hη]
  have eb' : |val b - (val r * c2 + c1)| ≤ 5 / 2 / 2 ^ 53 := by linarith only [eb, hB, hη]
  have ha : |val a| ≤ 23 / 10 := (abs_le_of_sub ea').trans (by linarith only [hA])
  have hb : |val b| ≤ 242 / 100 := (abs_le_of_sub eb').trans (by linarith only [hB])
  have hP : |val w * val a + val b| ≤ 243 / 100 :=
    (abs_add_le _ _).trans ((add_le_add (pm hw ha) hb).trans (by norm_num))
  have ep' : |val (ExecFloat.Binary.fma w a b) - (val w * val a + val b)| ≤ 5 / 2 / 2 ^ 53 := by
    linarith only [ep, hP, hη]
  refine ⟨gp, ?_, (abs_le_of_sub ep').trans (by linarith only [hP])⟩
  have e : val (ExecFloat.Binary.fma w a b) - (c1 + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3) =
      (val (ExecFloat.Binary.fma w a b) - (val w * val a + val b)) + (val w - val r * val r) * val a +
        (val r * val r) * (val a - (val r * c4 + c3)) + (val b - (val r * c2 + c1)) := by ring
  rw [e]
  have a1 := abs_add4 (val (ExecFloat.Binary.fma w a b) - (val w * val a + val b))
    ((val w - val r * val r) * val a) ((val r * val r) * (val a - (val r * c4 + c3)))
    (val b - (val r * c2 + c1))
  have m1 := pm ew ha
  have m2 := pm hrr ea'
  linarith only [a1, ep', eb', m1, m2]

/-- `q = r·P`. -/
theorem rough_mul {r p : Binary64} {S : ℝ} (fr : Fin64 r) (fp : Fin64 p) (hr : |val r| ≤ 1 / 1000)
    (hp : |val p| ≤ 25 / 10) (hS : |val p - S| ≤ 1 / 2 ^ 50) :
    Fin64 (r * p) ∧ |val (r * p) - val r * S| ≤ 1 / 2 ^ 49 * |val r| + 1 / 2 ^ 200 := by
  obtain ⟨gq, eq, -⟩ := rn_mul fr fp hr hp (by norm_num)
  refine ⟨gq, ?_⟩
  rw [u_val] at eq
  have m1 := pm (le_refl |val r|) hp
  have m2 := pm (le_refl |val r|) hS
  have e : val (r * p) - val r * S = (val (r * p) - val r * val p) + val r * (val p - S) := by ring
  rw [e]
  have a1 := abs_add_le (val (r * p) - val r * val p) (val r * (val p - S))
  have := abs_nonneg (val r)
  linarith only [a1, eq, m1, m2, η_le, this]

/-- **The end of a `p9` kernel**: `U = x·log b`, `z` its reduced value, `ρ` that of the program. -/
theorem rough_fin {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true)
    (hl : tailOK T = true) {t q : Binary64} {j : ℕ} {k : ℤ} {U z ρ κ : ℝ} (hj : j < 512)
    (hk2 : k ≤ 1000) (ft : Fin64 t) (fq : Fin64 q)
    (vt : val t = val (quickH T j) * 2 ^ k)
    (hU : Real.exp U = 2 ^ k * 2 ^ ((j : ℝ) / 512) * Real.exp z) (hz : |z| ≤ 67691 / 10 ^ 8)
    (hzU : z = U ∧ ρ = z ∨ 6768 / 10 ^ 7 ≤ |U| ∧ |ρ - z| ≤ κ * (|U| + 7 / 10 ^ 4))
    (hU0 : 1 / 2 ^ 60 ≤ |U|) (hκ0 : 0 ≤ κ) (hκ1 : κ ≤ 48 / 100 / 2 ^ 53)
    (hκ : κ * (1 + |U|) ≤ 190 / 2 ^ 53)
    (hq : |val q - (Real.exp ρ - 1)| ≤ 9 / 10 / 2 ^ 47 * |ρ| + 1 / 2 ^ 190) :
    (Fin64 (ExecFloat.Binary.fma t q (t - d64 wOne64)) ∧
      |val (ExecFloat.Binary.fma t q (t - d64 wOne64)) - (Real.exp U - 1)| ≤
        2 ^ (9 : ℤ) * ulp (Real.exp U - 1)) ∧
    Fin64 ((t - d64 wOne64) + t * q) ∧
      |val ((t - d64 wOne64) + t * q) - (Real.exp U - 1)| ≤ 2 ^ (9 : ℤ) * ulp (Real.exp U - 1) := by
  have hE := Mathri.Exp.quickEE hz
  obtain ⟨τ, hA, hτ, h1, h2, htail⟩ := rough_tail (k := k) hT hl hj (E := Real.exp z - 1)
    (hE.trans (by norm_num))
  have hk := two_zpow_pos k
  have hU' : (2 ^ k * val (quickH T j)) * (1 + τ) * (1 + (Real.exp z - 1)) = Real.exp U := by
    rw [hU, hA]; ring
  rw [hU', mul_comm (2 ^ k), ← vt] at htail
  rw [mul_comm (2 ^ k), ← vt, add_sub_cancel] at hU'
  have hU1 : 0 < |U| := lt_of_lt_of_le (by norm_num) hU0
  -- the error of the reduction
  obtain ⟨e, he⟩ : ∃ e, e = |ρ - z| := ⟨_, rfl⟩
  have he0 : 0 ≤ e := by rw [he]; exact abs_nonneg _
  have he1 : e ≤ κ * (|U| + 7 / 10 ^ 4) := by
    rcases hzU with ⟨-, h⟩ | ⟨-, h⟩
    · rw [he, h, sub_self, abs_zero]; positivity
    · rw [he]; exact h
  have he2 : e ≤ 204 / 100 * κ * |U| := by
    rcases hzU with ⟨-, h⟩ | ⟨h3, -⟩
    · rw [he, h, sub_self, abs_zero]; positivity
    · have := mul_le_mul_of_nonneg_left h3 hκ0
      linarith only [this, he1, hκ0]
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
      linarith only [this, hE]
    rw [h6]
    refine (pm h7 h5).trans ?_
    linarith only [h4, he0]
  have hρa : |ρ| ≤ |z| + e := by rw [he]; have := abs_le_of_sub (le_refl |ρ - z|); exact this
  obtain ⟨β, hβ⟩ : ∃ β, β = (1002 / 1000 * e + 1 / 2 ^ 190) / |U| := ⟨_, rfl⟩
  have hβU : β * |U| = 1002 / 1000 * e + 1 / 2 ^ 190 := by rw [hβ]; field_simp
  have hβ0 : 0 ≤ β := by rw [hβ]; positivity
  have hβ2 : β ≤ 1 / 2 ^ 53 := by
    rw [hβ, div_le_iff₀ hU1]
    have := mul_le_mul_of_nonneg_right hκ1 hU1.le
    linarith only [he2, this, hU0]
  refine rough_end (τ := τ) (z := z) (β := β) ft fq ?_ ?_ ?_ hτ hU' hz ?_ hU0 ?_ hβ0 hβ2 ?_ htail
  · rw [vt]; exact mul_pos (by linarith only [h1]) hk
  · rw [vt]
    have h3 : (2 : ℝ) ^ k ≤ 2 ^ (1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    rw [show (1001 : ℤ) = 1 + 1000 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    exact mul_le_mul h2 h3 hk.le (by norm_num)
  · have h3 := abs_le_of_sub hq
    have h4 : |Real.exp ρ - 1| ≤ |Real.exp z - 1| + 1001 / 1000 * e :=
      abs_le_of_sub (by rw [sub_sub_sub_cancel_right]; exact hρz)
    linarith only [h3, h4, hE, he3, hρa, hz]
  · rcases hzU with ⟨h, -⟩ | ⟨h, -⟩
    · rw [h]; linarith only [hU1]
    · exact hz.trans (by linarith only [h])
  · rw [hβU]
    have h3 := abs_sub_le (val q) (Real.exp ρ) (Real.exp z)
    have h4 : |val q - (Real.exp z - 1)| ≤ |val q - (Real.exp ρ - 1)| + |Real.exp ρ - Real.exp z| := by
      have := abs_add_le (val q - (Real.exp ρ - 1)) (Real.exp ρ - Real.exp z)
      rwa [show val q - (Real.exp ρ - 1) + (Real.exp ρ - Real.exp z) = val q - (Real.exp z - 1) by
        ring] at this
    have := abs_nonneg z
    linarith only [h4, hq, hρz, hρa, he0, this]
  · rcases le_total |U| 1 with h | h
    · have := mul_le_mul hβ2 (by linarith only [h] : 1 + |U| ≤ 2) (by positivity) (by norm_num)
      linarith only [this]
    · have h3 : β ≤ β * |U| := le_mul_of_one_le_right hβ0 h
      have h4 := mul_le_mul_of_nonneg_right hκ1 (by positivity : 0 ≤ |U|)
      rw [mul_add, mul_one]
      have h5 : β ≤ 1 / 2 ^ 53 := hβ2
      linarith only [h5, hβU, he1, hκ, hκ0, hκ1]

end Mathri.Expm1
