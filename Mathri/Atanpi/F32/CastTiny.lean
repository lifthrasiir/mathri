/-
The binary64 programs under the FMA-free binary32 `asinpif` and `acospif` (`Mathri.Atanpi.F32.P0.NoFma`,
`Mathri.Atanpi.F32.IN.NoFma`): one with a branch for a tiny `x` in front, `x·RN(1/π)` and `1/2 - x·RN(1/π)`.
Most binary32 values of `[-1, 1]` are tiny.
-/
module

public import Mathri.Atanpi.Spec64
public import Mathri.Atanpi.F64.Fn
public import Mathri.F64.Word
public import Mathri.IR.Cold
import Mathri.Atan.F64.FnEval
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.P0.SqCore
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Sign
import Mathri.Real.ArcsinTaylor
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- `t x` where the word of `|x|` is below `tw`, `g x` elsewhere. -/
def tinyF (tw : BitVec 64) (t g : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < tw.toNat then t x else g x

/-- `x·RN(1/π)`. -/
def asinTiny (x : Binary64) : Binary64 := x * d64 wIPh

/-- `1/2 - x·RN(1/π)`. -/
def acosTiny (x : Binary64) : Binary64 := d64 wHalf64 - x * d64 wIPh

/-- The program of `tinyF`, `t` that of the arm on `[x]`. -/
def tinyFn (tw : BitVec 64) (t : Exp [.f64] .f64) (inner : String) (g : Fn1D) (name : String) : Fn1D :=
  ⟨name, .ite (.expect (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word tw)) false) t
    (.call (ps := [.f64]) inner .hot g.body (.tcons (v# 0) .tnil))⟩

/-- `x·RN(1/π)`, on `[x]`. -/
def asinTinyIR : Exp [.f64] .f64 := .mul64 (v# 0) (.f64 wIPh)

/-- `1/2 - x·RN(1/π)`, on `[x]`. -/
def acosTinyIR : Exp [.f64] .f64 := .sub64 (.f64 wHalf64) (.mul64 (v# 0) (.f64 wIPh))

theorem tinyFn_run {tw : BitVec 64} {t : Exp [.f64] .f64} {tm : Binary64 → Binary64}
    (ht : ∀ (pool : Nat → Binary32) x, t.evalP pool (.cons x .nil) = tm x) (inner : String) (g : Fn1D)
    (name : String) : (tinyFn tw t inner g name).run = tinyF tw tm g.run := by
  funext x
  unfold tinyF
  by_cases h : (absW x).toNat < tw.toNat
  · rw [ite_eq_left h]
    exact (a64ite_T _ (by exact decide_eq_true h)).trans (ht _ x)
  · rw [ite_eq_right h]
    exact a64ite_F _ (by exact decide_eq_false h)

/-! ## The arms -/

set_option exponentiation.threshold 2000

private theorem abs_asin {x : ℝ} (h0 : x ≠ 0) (h : |x| ≤ 1 / 4096) :
    ∃ t : ℝ, |Real.arcsin x - x| ≤ |x| * t ∧ 0 ≤ t ∧ t ≤ 3 / 2 ^ 28 ∧ |x| ≤ |Real.arcsin x| := by
  have hp := abs_pos.2 h0
  obtain ⟨l, r⟩ := Mathri.Real.arcsin_taylor3 hp h
  have h2 : |x| ^ 2 ≤ 1 / 2 ^ 24 := (pow_le_pow_left₀ hp.le h 2).trans (by norm_num)
  have k3 := mul_le_mul_of_nonneg_left h2 hp.le
  have k5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg |x|) h2 2) hp.le
  rw [show |x| * |x| ^ 2 = |x| ^ 3 by ring] at k3
  rw [show |x| * (|x| ^ 2) ^ 2 = |x| ^ 5 by ring] at k5
  have c3 : 0 ≤ |x| ^ 3 := by positivity
  have hs : ∀ y : ℝ, y = |x| → |Real.arcsin y - y| ≤ |x| * (3 / 2 ^ 28) ∧ |x| ≤ |Real.arcsin y| := by
    rintro y rfl
    refine ⟨by rw [abs_le]; constructor <;> linarith only [l, r, k3, k5, c3], ?_⟩
    exact le_trans (by linarith only [l, c3]) (le_abs_self _)
  refine ⟨3 / 2 ^ 28, ?_⟩
  rcases abs_cases x with ⟨h1, -⟩ | ⟨h1, -⟩
  · obtain ⟨a, b⟩ := hs x h1.symm
    exact ⟨a, by norm_num, le_rfl, b⟩
  · obtain ⟨a, b⟩ := hs (-x) h1.symm
    rw [Real.arcsin_neg, show -Real.arcsin x - -x = -(Real.arcsin x - x) by ring, abs_neg] at a
    rw [Real.arcsin_neg, abs_neg] at b
    exact ⟨a, by norm_num, le_rfl, b⟩

/-- The word of a tiny `|x|`. -/
private theorem tiny_abs {x : Binary64} (hx : Fin64 x) (h : (absW x).toNat < (0x3f30000000000000#64).toNat) :
    |val x| ≤ 1 / 4096 := by
  rw [sp64_absW] at h
  refine ((word_cmp hx (c := 0x3f30000000000000) (by norm_num)).1 h).le.trans ?_
  unfold wordAbs; norm_num

private theorem tiny_fin {x : Binary64} (h : (absW x).toNat < (0x3f30000000000000#64).toNat) : Fin64 x := by
  have l : (0x3f30000000000000#64).toNat = 0x3f30000000000000 := rfl
  rw [sp64_absW, l] at h
  exact (fin_iff_word64 x).2 (by omega)

private theorem half_val : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 := by
  obtain ⟨f, v⟩ := of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel)
  exact ⟨f, by rw [show val (d64 wHalf64) = _ from v]; norm_num⟩

/-- `RN(x·RN(1/π))` near `arcsin(x)/π`. -/
private theorem mul_near {x : Binary64} (hx : Fin64 x) (h0 : val x ≠ 0) (h : |val x| ≤ 1 / 4096) :
    Fin64 (x * d64 wIPh) ∧ |asinpiR (val x)| ≤ 1 / 4096 ∧
      |val (x * d64 wIPh) - asinpiR (val x)| ≤ |asinpiR (val x)| * (4 / 5 / 2 ^ 26) + η := by
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fK, -, bK, bL, hK⟩ := ap64_K
  obtain ⟨fy, ey, -⟩ := rn_mul hx fK h bK (by norm_num)
  obtain ⟨t, h1, t0, t1, h2⟩ := abs_asin h0 h
  have hF : asinpiR (val x) = 1 / Real.pi * Real.arcsin (val x) := by unfold asinpiR; ring
  have hKn : |val (d64 wIPh) - 1 / Real.pi| ≤ 1 / 2 ^ 53 := by
    rw [show val (d64 wIPh) - 1 / Real.pi =
      (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) - val (d64 wIPl) by ring]
    have := abs_sub (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) (val (d64 wIPl))
    linarith only [this, hK, bL]
  have hx0 := abs_nonneg (val x)
  have h1' : |Real.arcsin (val x) - val x| ≤ |val x| * (3 / 2 ^ 28) :=
    h1.trans (mul_le_mul_of_nonneg_left t1 hx0)
  have ha : |Real.arcsin (val x)| ≤ |val x| * (1001 / 1000) := by
    have := abs_le_of_sub h1'; linarith only [this, hx0]
  have hκ : |1 / Real.pi| ≤ 319 / 1000 := by rw [abs_of_nonneg (by linarith only [i0])]; exact i1
  have l1 : 318 / 1000 * |val x| ≤ |1 / Real.pi * Real.arcsin (val x)| := by
    rw [abs_mul, abs_of_nonneg (a := 1 / Real.pi) (by linarith only [i0])]
    exact mul_le_mul i0 h2 hx0 (by linarith only [i0])
  have l2 := pm hκ ha
  rw [hF]
  refine ⟨fy, by linarith only [l2, h], ?_⟩
  have k1 := pm (le_refl |val x|) hKn
  have k2 := pm hκ h1'
  have k3 := pm (le_refl |val x|) bK
  have e : val (x * d64 wIPh) - 1 / Real.pi * Real.arcsin (val x) = (val (x * d64 wIPh) - val x * val (d64 wIPh)) +
      val x * (val (d64 wIPh) - 1 / Real.pi) - 1 / Real.pi * (Real.arcsin (val x) - val x) := by ring
  rw [e]
  have s1 := abs_sub ((val (x * d64 wIPh) - val x * val (d64 wIPh)) + val x * (val (d64 wIPh) - 1 / Real.pi))
    (1 / Real.pi * (Real.arcsin (val x) - val x))
  have s2 := abs_add_le (val (x * d64 wIPh) - val x * val (d64 wIPh)) (val x * (val (d64 wIPh) - 1 / Real.pi))
  rw [u_eq] at ey
  linarith only [s1, s2, k1, k2, k3, ey, l1, hx0]

private theorem ulp_sum {F U e : ℝ} (h1 : 1 / 2 ^ 53 * F ≤ U) (h2 : e ≤ U) (h0 : 0 ≤ F) :
    F * (4 / 5 / 2 ^ 26) + e ≤ 134217728 * U := by linarith only [h1, h2, h0]

/-- `±0·RN(1/π)`. -/
private theorem mul_zero_word {x : Binary64} (hx : Fin64 x) (h0 : val x = 0) : x * d64 wIPh = x := by
  have h64 := toNatBits_lt64 x
  have h := sp64_zero hx h0
  have e := (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 63) with h | h
  · rw [h] at e; rw [e]; decide +kernel
  · rw [h] at e; rw [e]; decide +kernel

/-- **`asinpi`** with the arm for a tiny `x`: within `2^27` ulp. -/
theorem asinTiny_spec {g : Binary64 → Binary64} (hg : AsinpiSpec64 g 27) :
    AsinpiSpec64 (tinyF 0x3f30000000000000#64 asinTiny g) 27 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hg
  have l : (0x3f30000000000000#64).toNat = 0x3f30000000000000 := rfl
  have out : ∀ {x : Binary64}, ¬ (absW x).toNat < (0x3f30000000000000#64).toNat →
      tinyF 0x3f30000000000000#64 asinTiny g x = g x := fun h => ite_eq_right h
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_, fun x hx hv => ?_, ?_, ?_⟩
  · by_cases h : (absW x).toNat < (0x3f30000000000000#64).toNat
    · unfold tinyF asinTiny
      rw [ite_eq_left h]
      have hb := tiny_abs hx h
      by_cases h0 : val x = 0
      · obtain ⟨fK, -, bK, -, -⟩ := ap64_K
        obtain ⟨fy, -, -⟩ := rn_mul hx fK hb bK (by norm_num)
        refine ⟨fy, ?_⟩
        rw [mul_val fy, h0, zero_mul, roundAt_of_onGrid onGrid_zero]
        unfold asinpiR
        rw [Real.arcsin_zero, zero_div, sub_self, abs_zero]
        have := ulp_ge (0 : ℝ)
        rw [abs_zero, mul_zero] at this
        positivity
      · obtain ⟨fy, -, hy⟩ := mul_near hx h0 hb
        refine ⟨fy, hy.trans ?_⟩
        have k1 := ulp_ge (asinpiR (val x))
        have k2 : η ≤ ulp (asinpiR (val x)) := (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (-1075 : ℤ) ≤ -1074)).trans
          (ulp64_ge_min (asinpiR (val x)))
        rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at k1
        rw [show (2 : ℝ) ^ (27 : ℤ) = 134217728 by norm_num]
        exact ulp_sum k1 k2 (abs_nonneg _)
    · rw [out h]; exact h1 x hx hx1
  · rw [out fun h => hx ⟨tiny_fin h, (tiny_abs (tiny_fin h) h).trans (by norm_num)⟩]; exact h2 x hx
  · unfold tinyF asinTiny
    split_ifs
    · exact mul_zero_word hx hv
    · exact h3 x hx hv
  · rw [out (by decide)]; exact h4
  · rw [out (by decide)]; exact h5

/-- **`acospi`** with the arm for a tiny `x`: within `2^27` ulp. -/
theorem acosTiny_spec {g : Binary64 → Binary64} (hg : AcospiSpec64 g 27) :
    AcospiSpec64 (tinyF 0x3f30000000000000#64 acosTiny g) 27 := by
  obtain ⟨h1, h2⟩ := hg
  have out : ∀ {x : Binary64}, ¬ (absW x).toNat < (0x3f30000000000000#64).toNat →
      tinyF 0x3f30000000000000#64 acosTiny g x = g x := fun h => ite_eq_right h
  refine ⟨fun x hx hx1 => ?_, fun x hx => ?_⟩
  · by_cases h : (absW x).toNat < (0x3f30000000000000#64).toNat
    · unfold tinyF acosTiny
      rw [ite_eq_left h]
      have hb := tiny_abs hx h
      obtain ⟨fh, vh⟩ := half_val
      have eC : acospiR (val x) = 1 / 2 - asinpiR (val x) := by
        unfold acospiR asinpiR; rw [Real.arccos_eq_pi_div_two_sub_arcsin]; field_simp
      have hm : Fin64 (x * d64 wIPh) ∧ |asinpiR (val x)| ≤ 1 / 4096 ∧
          |val (x * d64 wIPh) - asinpiR (val x)| ≤ 1 / 2 ^ 36 := by
        by_cases h0 : val x = 0
        · obtain ⟨fK, -, bK, -, -⟩ := ap64_K
          obtain ⟨fy, -, -⟩ := rn_mul hx fK hb bK (by norm_num)
          have e0 : asinpiR (val x) = 0 := by unfold asinpiR; rw [h0, Real.arcsin_zero, zero_div]
          refine ⟨fy, by rw [e0]; norm_num, ?_⟩
          rw [mul_val fy, h0, zero_mul, roundAt_of_onGrid onGrid_zero, ← h0, e0, h0, sub_self, abs_zero]
          positivity
        · obtain ⟨fy, b, hy⟩ := mul_near hx h0 hb
          exact ⟨fy, b, hy.trans (by have := η_le; linarith only [this, b])⟩
      obtain ⟨fm, bF, hy⟩ := hm
      generalize x * d64 wIPh = y at *
      have by' : |val y| ≤ 1 := by have := abs_le_of_sub hy; linarith only [this, bF]
      obtain ⟨fz, ez, -⟩ := rn_sub fh fm (A := 1) (by rw [vh]; norm_num) by' (by norm_num)
      refine ⟨fz, ?_⟩
      replace ez := weaken_η ez
      rw [vh] at ez
      rw [eC]
      generalize asinpiR (val x) = F at *
      obtain ⟨F1, F2⟩ := abs_le.1 bF
      have bz := abs_sub (1 / 2 : ℝ) (val y)
      rw [abs_of_pos (a := (1 / 2 : ℝ)) (by norm_num)] at bz
      have t := abs_sub_le (val (d64 wHalf64 - y)) (1 / 2 - val y) (1 / 2 - F)
      rw [show 1 / 2 - val y - (1 / 2 - F) = -(val y - F) by ring, abs_neg] at t
      have k1 := ulp_ge (1 / 2 - F)
      rw [show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num, abs_of_pos (by linarith only [F2])] at k1
      rw [show (2 : ℝ) ^ (27 : ℤ) = 134217728 by norm_num]
      linarith only [t, k1, ez, bz, by', hy, F2]
    · rw [out h]; exact h1 x hx hx1
  · rw [out fun h => hx ⟨tiny_fin h, (tiny_abs (tiny_fin h) h).trans (by norm_num)⟩]; exact h2 x hx

end Mathri.Atanpi
