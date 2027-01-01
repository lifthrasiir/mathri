/-
`mathri_asinpif_cr` and `mathri_acospif_cr` below the rows of `Mathri.Atan.ArcRow.ir` (docs/asinpif.md,
"Rows"), with FMA and in the caller's rounding mode, whatever it is. For `|x| < 2^-6`, with `s = x²`,

    asinpi x:  rnd(fma(x, K, x·((c_1 + c_3·s) + s²·(c_5 + c_7·s))))     K + c_1 ≈ 1/π
    acospi x:  rnd(fma(-x, k + s·(p_0 + p_1·s), 1/2))

`c_3`, `c_5`, `c_7` are the coefficients of the series, `p_0 + p_1·s` an interpolant. The results are within the
margin of the axioms (`asinpiSmall_acc`, `acospiSmall_acc`), and the inputs that the axioms list are evaluated:
`c_1` is off by `2^-57` and `k` by `3·2^-46`, so that every one of them rounds right in every mode
(`tools/gen/atrig/gen_asinf_small.py`).
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Small
public import Mathri.Atanpi.Spec
public import Mathri.Atanpi.F32.CR.Fn
import Mathri.Atanpi.F64.MulReal
import Mathri.Real.ArcsinTaylor
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Atan FloatLib.Floats _root_.Real
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## The programs and their models -/

/-- `K`, `c_1`, `c_3`, `c_5`, `c_7`. -/
def wSK : Nat := 0x3fd45f306dc9c882
def wS1 : Nat := 0x3c82000000000000
def wS3 : Nat := 0x3fab2995e7b7b604
def wS5 : Nat := 0x3f98723a1d588a36
def wS7 : Nat := 0x3f8d1a452f204304

/-- `k`, `p_0`, `p_1`. -/
def wCK : Nat := 0x3fd45f306dc9c583
def wC0 : Nat := 0x3fab2995e3cfb9e5
def wC1 : Nat := 0x3f98739ae809e9a7

section
variable (m : Mode)

/-- `asinpi x` for `|x| < 2^-6`. -/
def asinpiSmall (x : Binary32) : Binary64 :=
  let z := extM m x
  let s := mul64M m z z
  let h := fma64M m s (f64w wS7) (f64w wS5)
  let l := fma64M m s (f64w wS3) (f64w wS1)
  fma64M m z (f64w wSK) (mul64M m z (fma64M m (mul64M m s s) h l))

/-- `acospi x` for `|x| < 2^-6`. -/
def acospiSmall (x : Binary32) : Binary64 :=
  let z := extM m x
  let s := mul64M m z z
  fma64M m (-z) (fma64M m s (fma64M m s (f64w wC1) (f64w wC0)) (f64w wCK)) (f64w wAtpHalf)

/-- The model of `smallRestIR`. -/
def smallRest (K : Binary32 → Binary64) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x3c800000#32).toNat then rndM m (K x) else slow x

end

/-- `asinpiSmall`, on `[aw, x]`. -/
def asinpiSmallIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "|x| < 2^-6: x*(1/pi + s*(...)), s = x^2, 1/pi in two parts.") <|
  .let_ "z" (.ext (v# 1)) (.let_ "s" (.mul64 (v# 0) (v# 0))
  (.let_ "h" (.fma64 (v# 0) (.f64 wS7) (.f64 wS5))
  (.let_ "l" (.fma64 (v# 1) (.f64 wS3) (.f64 wS1))
  (.fma64 (v# 3) (.f64 wSK) (.mul64 (v# 3) (.fma64 (.mul64 (v# 2) (v# 2)) (v# 1) (v# 0)))))))

/-- `acospiSmall`, on `[aw, x]`. -/
def acospiSmallIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "|x| < 2^-6: 1/2 - x*(1/pi + s*(p0 + p1*s)), s = x^2.") <|
  .let_ "z" (.ext (v# 1)) (.let_ "s" (.mul64 (v# 0) (v# 0))
  (.fma64 (.neg64 (v# 1)) (.fma64 (v# 0) (.fma64 (v# 0) (.f64 wC1) (.f64 wC0)) (.f64 wCK)) (.f64 wAtpHalf)))

/-- The inputs below the rows, on `[aw, x]`. -/
def smallRestIR (K : Exp [.u32, .f32] .f64) (slow : Exp [.u32, .f32] .f32) : Exp [.u32, .f32] .f32 :=
  .ite (.expect (.ult (v# 0) (.word 0x3c800000#32)) true) (.rnd K) slow

theorem smallRestIR_evalM (m : Mode) {K : Exp [.u32, .f32] .f64} {k : Binary32 → Binary64}
    (hK : ∀ x : Binary32, K.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) = k x)
    (slow : Exp [.u32, .f32] .f32) (x : Binary32) :
    (smallRestIR K slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) =
      smallRest m k (fun x => slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil))) x := by
  unfold smallRestIR smallRest
  rw [← hK x]
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  split_ifs <;> rfl

theorem asinpiSmallIR_evalM (m : Mode) (x : Binary32) :
    asinpiSmallIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) = asinpiSmall m x := rfl

theorem acospiSmallIR_evalM (m : Mode) (x : Binary32) :
    acospiSmallIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wordOf x &&& 0x7fffffff#32) (.cons x .nil)) = acospiSmall m x := rfl

/-! ## The errors -/

/-- A rounding error with numbers for the units, small beside the least binary32. -/
private theorem wk3 {y z : ℝ} (h : |y - z| ≤ 2 * u * |z| + 2 * η) :
    |y - z| ≤ 1 / 4503599627370496 * |z| + 1 / 2 ^ 299 := by
  have h1 : η ≤ 1 / 2 ^ 300 := by
    unfold η
    rw [one_div, ← zpow_natCast, ← zpow_neg]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  rw [u_eq] at h; linarith only [h, h1]

/-- **The error of `asinpiSmall`**, on real numbers. -/
private theorem asinpi_real {X S Q h l g T y κ K C1 C3 C5 C7 : ℝ} (hX : |X| ≤ 1 / 64)
    (k0 : 318 / 1000 ≤ κ) (k1 : κ ≤ 319 / 1000)
    (hK : |K| ≤ 319 / 1000) (h1 : |K + C1 - κ| ≤ 1 / 2 ^ 56) (hC1 : |C1| ≤ 1 / 2 ^ 54)
    (h3 : |C3 - κ / 6| ≤ 1 / 2 ^ 55) (h5 : |C5 - 3 * κ / 40| ≤ 1 / 2 ^ 55) (h7 : |C7 - 15 * κ / 336| ≤ 1 / 2 ^ 55)
    (eS : |S - X * X| ≤ 1 / 4503599627370496 * |X * X| + 1 / 2 ^ 299)
    (eh : |h - (S * C7 + C5)| ≤ 1 / 4503599627370496 * |S * C7 + C5| + 1 / 2 ^ 299)
    (el : |l - (S * C3 + C1)| ≤ 1 / 4503599627370496 * |S * C3 + C1| + 1 / 2 ^ 299)
    (eQ : |Q - S * S| ≤ 1 / 4503599627370496 * |S * S| + 1 / 2 ^ 299)
    (eg : |g - (Q * h + l)| ≤ 1 / 4503599627370496 * |Q * h + l| + 1 / 2 ^ 299)
    (eT : |T - X * g| ≤ 1 / 4503599627370496 * |X * g| + 1 / 2 ^ 299)
    (ey : |y - (X * K + T)| ≤ 1 / 4503599627370496 * |X * K + T| + 1 / 2 ^ 299) :
    |y - κ * arcsin X| ≤ |X| / 2 ^ 51 + 1 / 2 ^ 290 := by
  have ha0 := abs_nonneg X
  have hκ : |κ| ≤ 319 / 1000 := by rw [abs_of_nonneg (by linarith only [k0])]; exact k1
  have hXX : |X * X| ≤ 1 / 4096 := (pm hX hX).trans (by norm_num)
  have hSd : |S - X * X| ≤ 1 / 2 ^ 63 := by linarith only [eS, hXX]
  have hS : |S| ≤ 1 / 4000 := by have := abs_le_of_sub eS; linarith only [this, hXX]
  have hC3 : |C3| ≤ 1 / 10 := by
    obtain ⟨a, b⟩ := abs_le.1 h3; rw [abs_le]; constructor <;> linarith only [a, b, k0, k1]
  have hC5 : |C5| ≤ 1 / 20 := by
    obtain ⟨a, b⟩ := abs_le.1 h5; rw [abs_le]; constructor <;> linarith only [a, b, k0, k1]
  have hC7 : |C7| ≤ 1 / 20 := by
    obtain ⟨a, b⟩ := abs_le.1 h7; rw [abs_le]; constructor <;> linarith only [a, b, k0, k1]
  have hκ7 : |15 * κ / 336| ≤ 1 / 20 := by
    rw [abs_of_nonneg (by linarith only [k0])]; linarith only [k1]
  have hκ3 : |κ / 6| ≤ 1 / 10 := by rw [abs_of_nonneg (by linarith only [k0])]; linarith only [k1]
  have hκ5 : |3 * κ / 40| ≤ 1 / 20 := by
    rw [abs_of_nonneg (by linarith only [k0])]; linarith only [k1]
  -- `h`
  have hh : |h - (3 * κ / 40 + X * X * (15 * κ / 336))| ≤ 1 / 2 ^ 53 := by
    have e : h - (3 * κ / 40 + X * X * (15 * κ / 336)) = (h - (S * C7 + C5)) + (S - X * X) * C7 +
      X * X * (C7 - 15 * κ / 336) + (C5 - 3 * κ / 40) := by ring
    have t := abs_add4 (h - (S * C7 + C5)) ((S - X * X) * C7) (X * X * (C7 - 15 * κ / 336)) (C5 - 3 * κ / 40)
    have t1 := pm hSd hC7
    have t2 := pm hXX h7
    have t3 := abs_add_le (S * C7) C5
    have t4 := pm hS hC7
    rw [e]; linarith only [t, t1, t2, t3, t4, eh, h5, hC5]
  have hIh : |3 * κ / 40 + X * X * (15 * κ / 336)| ≤ 1 / 10 := by
    have t := abs_add_le (3 * κ / 40) (X * X * (15 * κ / 336))
    have t1 := pm hXX hκ7
    linarith only [t, t1, hκ5]
  have hha : |h| ≤ 1 / 5 := by have := abs_le_of_sub hh; linarith only [this, hIh]
  -- `l`
  have hSC := pm hS hC3
  have hll : |l - (C1 + X * X * (κ / 6))| ≤ 1 / 2 ^ 64 := by
    have e : l - (C1 + X * X * (κ / 6)) = (l - (S * C3 + C1)) + (S - X * X) * C3 + X * X * (C3 - κ / 6) := by
      ring
    have t := abs_add_le ((l - (S * C3 + C1)) + (S - X * X) * C3) (X * X * (C3 - κ / 6))
    have t0 := abs_add_le (l - (S * C3 + C1)) ((S - X * X) * C3)
    have t1 := pm hSd hC3
    have t2 := pm hXX h3
    have t3 := abs_add_le (S * C3) C1
    rw [e]; linarith only [t, t0, t1, t2, t3, hSC, el, hC1]
  have hla : |l| ≤ 1 / 30000 := by
    have t := abs_le_of_sub el
    have t3 := abs_add_le (S * C3) C1
    linarith only [t, t3, hSC, hC1]
  -- `s²`
  have hSS := pm hS hS
  have hQd : |Q - X * X * (X * X)| ≤ 1 / 2 ^ 72 := by
    have e : Q - X * X * (X * X) = (Q - S * S) + (S - X * X) * S + X * X * (S - X * X) := by ring
    have t := abs_add_le ((Q - S * S) + (S - X * X) * S) (X * X * (S - X * X))
    have t0 := abs_add_le (Q - S * S) ((S - X * X) * S)
    have t1 := pm hSd hS
    have t2 := pm hXX hSd
    rw [e]; linarith only [t, t0, t1, t2, eQ, hSS]
  have hX4 : |X * X * (X * X)| ≤ 1 / 2 ^ 24 := (pm hXX hXX).trans (by norm_num)
  have hQa : |Q| ≤ 1 / 2 ^ 23 := by have := abs_le_of_sub hQd; linarith only [this, hX4]
  -- `g`
  have hQh := pm hQa hha
  have hga : |Q * h + l| ≤ 1 / 20000 := by
    have := abs_add_le (Q * h) l; linarith only [this, hQh, hla]
  have hg : |g - (C1 + X * X * (κ / 6) + X * X * (X * X) * (3 * κ / 40 + X * X * (15 * κ / 336)))| ≤ 1 / 2 ^ 62 := by
    have e : g - (C1 + X * X * (κ / 6) + X * X * (X * X) * (3 * κ / 40 + X * X * (15 * κ / 336))) =
        (g - (Q * h + l)) + (l - (C1 + X * X * (κ / 6))) + (Q - X * X * (X * X)) * h +
          X * X * (X * X) * (h - (3 * κ / 40 + X * X * (15 * κ / 336))) := by ring
    have t := abs_add4 (g - (Q * h + l)) (l - (C1 + X * X * (κ / 6))) ((Q - X * X * (X * X)) * h)
      (X * X * (X * X) * (h - (3 * κ / 40 + X * X * (15 * κ / 336))))
    have t1 := pm hQd hha
    have t2 := pm hX4 hh
    rw [e]; linarith only [t, t1, t2, eg, hll, hga]
  have hgb : |g| ≤ 1 / 10000 := by have := abs_le_of_sub eg; linarith only [this, hga]
  have hXg := pm (le_refl |X|) hgb
  have hTa : |T| ≤ |X| / 5000 + 1 / 2 ^ 298 := by have := abs_le_of_sub eT; linarith only [this, hXg, ha0]
  have hXK := pm (le_refl |X|) hK
  have hyT : |X * K + T| ≤ |X| * (1 / 2) + 1 / 2 ^ 298 := by
    have := abs_add_le (X * K) T; linarith only [this, hXK, hTa, ha0]
  -- the series
  have hP := Mathri.Real.arcsin_taylor7 hX
  have h9 : |X| ^ 9 ≤ |X| / 2 ^ 48 := by
    have := pow_le_pow_left₀ ha0 hX 8
    have k := mul_le_mul_of_nonneg_left this ha0
    calc |X| ^ 9 = |X| * |X| ^ 8 := by ring
      _ ≤ |X| * (1 / 64) ^ 8 := k
      _ = |X| / 2 ^ 48 := by ring
  have e : y - κ * arcsin X = (y - (X * K + T)) + (T - X * g) +
      X * ((g - (C1 + X * X * (κ / 6) + X * X * (X * X) * (3 * κ / 40 + X * X * (15 * κ / 336)))) + (K + C1 - κ)) +
      -(κ * (arcsin X - Mathri.Real.arcsinP7 X)) := by unfold Mathri.Real.arcsinP7; ring
  have t := abs_add4 (y - (X * K + T)) (T - X * g)
    (X * ((g - (C1 + X * X * (κ / 6) + X * X * (X * X) * (3 * κ / 40 + X * X * (15 * κ / 336)))) + (K + C1 - κ)))
    (-(κ * (arcsin X - Mathri.Real.arcsinP7 X)))
  have t1 := pm (le_refl |X|) ((abs_add_le _ _).trans (add_le_add hg h1))
  have t2 := pm hκ hP
  rw [abs_neg] at t
  rw [e]; linarith only [t, t1, t2, ey, eT, hXg, hyT, h9, ha0]

/-- `p_0 + p_1·s` against the series of `arcsin(√s)/(π·√s)` after its first term, times `s`. -/
private theorem interp_real {s A B C : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1 / 4096)
    (hA : |A + 500 / 2 ^ 40| ≤ 1 / 2 ^ 40) (hB : |B - 1411 / 2 ^ 28| ≤ 1 / 2 ^ 28)
    (hC : |C - 931 / 2 ^ 16| ≤ 4 / 2 ^ 16) :
    |s * (A + B * s - C * (s * s))| ≤ 2 / 2 ^ 46 := by
  obtain ⟨a1, a2⟩ := abs_le.1 hA
  obtain ⟨b1, b2⟩ := abs_le.1 hB
  obtain ⟨c1, c2⟩ := abs_le.1 hC
  obtain ⟨t, ht⟩ : ∃ t, s = t / 4096 := ⟨s * 4096, by ring⟩
  have t0 : 0 ≤ t := by rw [ht] at h0; linarith only [h0]
  have t1 : t ≤ 1 := by rw [ht] at h1; linarith only [h1]
  have b3 : B * t ≤ 1412 / 2 ^ 28 * t := mul_le_mul_of_nonneg_right (by linarith only [b2]) t0
  have b4 : 1410 / 2 ^ 28 * t ≤ B * t := mul_le_mul_of_nonneg_right (by linarith only [b1]) t0
  have c3 : C * (t * t) ≤ 935 / 2 ^ 16 * (t * t) :=
    mul_le_mul_of_nonneg_right (by linarith only [c2]) (mul_nonneg t0 t0)
  have c4 : 927 / 2 ^ 16 * (t * t) ≤ C * (t * t) :=
    mul_le_mul_of_nonneg_right (by linarith only [c1]) (mul_nonneg t0 t0)
  obtain ⟨E, hE⟩ : ∃ E, E = A + B * s - C * (s * s) := ⟨_, rfl⟩
  have e1 : E ≤ -499 / 2 ^ 40 + 1412 / 2 ^ 40 * t - 927 / 2 ^ 40 * (t * t) := by
    rw [hE, ht]; norm_num at a2 b3 c4 ⊢; linarith only [a2, b3, c4]
  have e2 : -501 / 2 ^ 40 + 1410 / 2 ^ 40 * t - 935 / 2 ^ 40 * (t * t) ≤ E := by
    rw [hE, ht]; norm_num at a1 b4 c3 ⊢; linarith only [a1, b4, c3]
  rw [← hE, ht, div_mul_eq_mul_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4096),
    div_le_iff₀ (by norm_num), abs_le]
  have m1 := mul_le_mul_of_nonneg_left e1 t0
  have m2 := mul_le_mul_of_nonneg_left e2 t0
  constructor
  · refine le_trans ?_ m2
    nlinarith only [t0, t1, mul_nonneg t0 (sq_nonneg (t - 1 / 4)), mul_nonneg t0 (sub_nonneg.2 t1),
      mul_nonneg (mul_nonneg t0 t0) (sub_nonneg.2 t1)]
  · refine m1.trans ?_
    nlinarith only [t0, t1, mul_nonneg t0 (sq_nonneg (t - 1)), mul_nonneg t0 (sub_nonneg.2 t1),
      mul_nonneg t0 (sq_nonneg (t - 4 / 5))]

/-- **The factor of `x` in `acospiSmall`**, on real numbers. -/
private theorem acospi_real {X S P G κ k c0 c1 : ℝ} (hX : |X| ≤ 1 / 64)
    (k0 : 318 / 1000 ≤ κ) (k1 : κ ≤ 319 / 1000) (hk : |k - κ| ≤ 1 / 2 ^ 44)
    (h0 : |c0 - κ / 6 + 500 / 2 ^ 40| ≤ 1 / 2 ^ 40) (h1 : |c1 - 3 * κ / 40 - 1411 / 2 ^ 28| ≤ 1 / 2 ^ 28)
    (eS : |S - X * X| ≤ 1 / 4503599627370496 * |X * X| + 1 / 2 ^ 299)
    (eP : |P - (S * c1 + c0)| ≤ 1 / 4503599627370496 * |S * c1 + c0| + 1 / 2 ^ 299)
    (eG : |G - (S * P + k)| ≤ 1 / 4503599627370496 * |S * P + k| + 1 / 2 ^ 299) :
    |X * G - κ * arcsin X| ≤ 25 / 2 ^ 54 ∧ |G| ≤ 1 / 3 ∧ 1 / 4 ≤ G := by
  have ha0 := abs_nonneg X
  have hκ : |κ| ≤ 319 / 1000 := by rw [abs_of_nonneg (by linarith only [k0])]; exact k1
  have hXX : |X * X| ≤ 1 / 4096 := (pm hX hX).trans (by norm_num)
  have hSd : |S - X * X| ≤ 1 / 2 ^ 63 := by linarith only [eS, hXX]
  have hS : |S| ≤ 1 / 4000 := by have := abs_le_of_sub eS; linarith only [this, hXX]
  have hc1 : |c1| ≤ 1 / 10 := by
    obtain ⟨a, b⟩ := abs_le.1 h1; rw [abs_le]; constructor <;> linarith only [a, b, k0, k1]
  have hc0 : |c0| ≤ 1 / 10 := by
    obtain ⟨a, b⟩ := abs_le.1 h0; rw [abs_le]; constructor <;> linarith only [a, b, k0, k1]
  have hSc := pm hS hc1
  have hP1 : |P - (X * X * c1 + c0)| ≤ 1 / 2 ^ 54 := by
    have e : P - (X * X * c1 + c0) = (P - (S * c1 + c0)) + (S - X * X) * c1 := by ring
    have t1 := abs_add_le (P - (S * c1 + c0)) ((S - X * X) * c1)
    have t2 := pm hSd hc1
    have t3 := abs_add_le (S * c1) c0
    rw [e]; linarith only [t1, t2, t3, hSc, hc0, eP]
  have hPa : |P| ≤ 1 / 5 := by
    have := abs_le_of_sub eP
    have t3 := abs_add_le (S * c1) c0
    linarith only [this, t3, hSc, hc0]
  have hSP := pm hS hPa
  have hka : |k| ≤ 320 / 1000 := by have := abs_le_of_sub hk; linarith only [this, hκ]
  have hSPk : |S * P + k| ≤ 1 / 3 - 1 / 1000 := by
    have := abs_add_le (S * P) k; linarith only [this, hSP, hka]
  have hG : |G - (k + X * X * (X * X * c1 + c0))| ≤ 1 / 2 ^ 53 := by
    have e : G - (k + X * X * (X * X * c1 + c0)) = (G - (S * P + k)) + (S - X * X) * P +
      X * X * (P - (X * X * c1 + c0)) := by ring
    have t := abs_add_le ((G - (S * P + k)) + (S - X * X) * P) (X * X * (P - (X * X * c1 + c0)))
    have t0 := abs_add_le (G - (S * P + k)) ((S - X * X) * P)
    have t1 := pm hSd hPa
    have t2 := pm hXX hP1
    rw [e]; linarith only [t, t0, t1, t2, eG, hSPk]
  refine ⟨?_, by have := abs_le_of_sub eG; linarith only [this, hSPk], ?_⟩
  · have hs0 : 0 ≤ X * X := mul_self_nonneg X
    have hI := interp_real (s := X * X) (A := c0 - κ / 6) (B := c1 - 3 * κ / 40) (C := 15 * κ / 336) hs0
      (by rwa [abs_of_nonneg hs0] at hXX) h0 h1
      (by rw [abs_le]; constructor <;> linarith only [k0, k1])
    have hP := Mathri.Real.arcsin_taylor7 hX
    have h9 : |X| ^ 9 ≤ 1 / 2 ^ 54 := (pow_le_pow_left₀ ha0 hX 9).trans (by norm_num)
    have e : X * G - κ * arcsin X = X * (G - (k + X * X * (X * X * c1 + c0))) + X * (k - κ) +
        X * (X * X * (c0 - κ / 6 + (c1 - 3 * κ / 40) * (X * X) - 15 * κ / 336 * (X * X * (X * X)))) +
          -(κ * (arcsin X - Mathri.Real.arcsinP7 X)) := by unfold Mathri.Real.arcsinP7; ring
    have t := abs_add4 (X * (G - (k + X * X * (X * X * c1 + c0)))) (X * (k - κ))
      (X * (X * X * (c0 - κ / 6 + (c1 - 3 * κ / 40) * (X * X) - 15 * κ / 336 * (X * X * (X * X)))))
      (-(κ * (arcsin X - Mathri.Real.arcsinP7 X)))
    have t1 := pm hX hG
    have t2 := pm hX hk
    have t3 := pm hX hI
    have t4 := pm hκ hP
    rw [abs_neg] at t
    rw [e]; linarith only [t, t1, t2, t3, t4, h9]
  · obtain ⟨a, -⟩ := abs_le.1 eG
    obtain ⟨b, -⟩ := abs_le.1 hSP
    obtain ⟨c, -⟩ := abs_le.1 hk
    linarith only [a, b, c, k0, hSPk]

/-- The constants: `1/π` is known within `2^-66`. -/
private theorem ws_spec : (Fin64 (f64w wSK) ∧ |val (f64w wSK)| ≤ 319 / 1000) ∧
    (Fin64 (f64w wS1) ∧ |val (f64w wSK) + val (f64w wS1) - 1 / π| ≤ 1 / 2 ^ 56 ∧ |val (f64w wS1)| ≤ 1 / 2 ^ 54) ∧
    (Fin64 (f64w wS3) ∧ |val (f64w wS3) - 1 / π / 6| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (f64w wS5) ∧ |val (f64w wS5) - 3 * (1 / π) / 40| ≤ 1 / 2 ^ 55) ∧
    (Fin64 (f64w wS7) ∧ |val (f64w wS7) - 15 * (1 / π) / 336| ≤ 1 / 2 ^ 55) := by
  obtain ⟨h, -, -⟩ := ip_close
  obtain ⟨p1, p2⟩ := abs_le.1 h
  have k := of_decodes (w := wSK) (q := (2 ^ 52 + 0x45f306dc9c882) / 2 ^ 54) (by decide +kernel)
  have a := of_decodes (w := wS1) (q := 9 / 2 ^ 58) (by decide +kernel)
  have b := of_decodes (w := wS3) (q := (2 ^ 52 + 0xb2995e7b7b604) / 2 ^ 57) (by decide +kernel)
  have c := of_decodes (w := wS5) (q := (2 ^ 52 + 0x8723a1d588a36) / 2 ^ 58) (by decide +kernel)
  have d := of_decodes (w := wS7) (q := (2 ^ 52 + 0xd1a452f204304) / 2 ^ 59) (by decide +kernel)
  have k2 : val (f64w wSK) = _ := k.2
  have a2 : val (f64w wS1) = _ := a.2
  generalize 1 / π = κ at *
  refine ⟨⟨k.1, ?_⟩, ⟨a.1, ?_, ?_⟩, ⟨b.1, ?_⟩, ⟨c.1, ?_⟩, ⟨d.1, ?_⟩⟩
  · rw [k2, abs_le]; push_cast; constructor <;> norm_num
  · rw [k2, a2, abs_le]; push_cast; norm_num at p1 p2 ⊢; constructor <;> linarith only [p1, p2]
  · rw [a2, abs_le]; push_cast; constructor <;> norm_num
  · rw [show val (f64w wS3) = _ from b.2, abs_le]; push_cast
    norm_num at p1 p2 ⊢; constructor <;> linarith only [p1, p2]
  · rw [show val (f64w wS5) = _ from c.2, abs_le]; push_cast
    norm_num at p1 p2 ⊢; constructor <;> linarith only [p1, p2]
  · rw [show val (f64w wS7) = _ from d.2, abs_le]; push_cast
    norm_num at p1 p2 ⊢; constructor <;> linarith only [p1, p2]

private theorem wc_spec : (Fin64 (f64w wCK) ∧ |val (f64w wCK) - 1 / π| ≤ 1 / 2 ^ 44) ∧
    (Fin64 (f64w wC0) ∧ |val (f64w wC0) - 1 / π / 6 + 500 / 2 ^ 40| ≤ 1 / 2 ^ 40) ∧
    (Fin64 (f64w wC1) ∧ |val (f64w wC1) - 3 * (1 / π) / 40 - 1411 / 2 ^ 28| ≤ 1 / 2 ^ 28) ∧
    (Fin64 (f64w wAtpHalf) ∧ val (f64w wAtpHalf) = 1 / 2) := by
  obtain ⟨h, -, -⟩ := ip_close
  obtain ⟨p1, p2⟩ := abs_le.1 h
  have a := of_decodes (w := wCK) (q := (2 ^ 52 + 0x45f306dc9c583) / 2 ^ 54) (by decide +kernel)
  have b := of_decodes (w := wC0) (q := (2 ^ 52 + 0xb2995e3cfb9e5) / 2 ^ 57) (by decide +kernel)
  have c := of_decodes (w := wC1) (q := (2 ^ 52 + 0x8739ae809e9a7) / 2 ^ 58) (by decide +kernel)
  have d := of_decodes (w := wAtpHalf) (q := 1 / 2) (by decide +kernel)
  generalize 1 / π = κ at *
  refine ⟨⟨a.1, ?_⟩, ⟨b.1, ?_⟩, ⟨c.1, ?_⟩, d.1, ?_⟩
  · rw [show val (f64w wCK) = _ from a.2, abs_le]; push_cast
    norm_num at p1 p2 ⊢; constructor <;> linarith only [p1, p2]
  · rw [show val (f64w wC0) = _ from b.2, abs_le]; push_cast
    norm_num at p1 p2 ⊢; constructor <;> linarith only [p1, p2]
  · rw [show val (f64w wC1) = _ from c.2, abs_le]; push_cast
    norm_num at p1 p2 ⊢; constructor <;> linarith only [p1, p2]
  · rw [show val (f64w wAtpHalf) = _ from d.2]; norm_num

/-- **`asinpiSmall`**, for `|x| ≤ 2^-6`. -/
theorem asinpiSmall_acc (m : Mode) {x : Binary32} (fx : F32.Fin32 x) (hx : |F32.val x| ≤ 1 / 64) :
    Fin64 (asinpiSmall m x) ∧
      |val (asinpiSmall m x) - 1 / π * arcsin (F32.val x)| ≤ |F32.val x| / 2 ^ 51 + 1 / 2 ^ 290 := by
  obtain ⟨⟨fK, hK⟩, ⟨f1, h1, hC1⟩, ⟨f3, h3⟩, ⟨f5, h5⟩, ⟨f7, h7⟩⟩ := ws_spec
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fz, vz⟩ := extM_spec m fx
  have c1 : ∀ {c d : ℝ}, |c - d| ≤ 1 / 2 ^ 55 → 0 ≤ d → d ≤ 1 / 2 → |c| ≤ 1 := fun h h' h'' => by
    have := abs_le_of_sub h; rw [abs_of_nonneg h'] at this; linarith only [this, h'']
  have b3 := c1 h3 (by linarith only [i0]) (by linarith only [i1])
  have b5 := c1 h5 (by linarith only [i0]) (by linarith only [i1])
  have b7 := c1 h7 (by linarith only [i0]) (by linarith only [i1])
  rw [← vz] at hx ⊢
  obtain ⟨fS, eS, bS⟩ := rm_mul m fz fz hx hx (by norm_num)
  obtain ⟨fh, eh, bh⟩ := rm_fma m fS f7 f5 bS b7 b5 (by norm_num)
  obtain ⟨fl, el, bl⟩ := rm_fma m fS f3 f1 bS b3 hC1 (by norm_num)
  obtain ⟨fQ, eQ, bQ⟩ := rm_mul m fS fS bS bS (by norm_num)
  obtain ⟨fg, eg, bg⟩ := rm_fma m fQ fh fl bQ bh bl (by norm_num)
  obtain ⟨fT, eT, bT⟩ := rm_mul m fz fg hx bg (by norm_num)
  obtain ⟨fy, ey, -⟩ := rm_fma m fz fK fT hx hK bT (by norm_num)
  exact ⟨fy, asinpi_real hx i0 i1 hK h1 hC1 h3 h5 h7 (wk3 eS) (wk3 eh) (wk3 el) (wk3 eQ) (wk3 eg) (wk3 eT)
    (wk3 ey)⟩

/-- **`acospiSmall`**, for `|x| ≤ 2^-6`: the rounding of `1/2 - x·G`, where `x·G` is near `arcsin(x)/π`. -/
theorem acospiSmall_acc (m : Mode) {x : Binary32} (fx : F32.Fin32 x) (hx : |F32.val x| ≤ 1 / 64) :
    Fin64 (acospiSmall m x) ∧ ∃ G : ℝ,
      val (acospiSmall m x) =
        Formats.BinaryInterchange.Model.roundAt fmt (1 / 2 - F32.val x * G) m ∧
      |F32.val x * G - 1 / π * arcsin (F32.val x)| ≤ 25 / 2 ^ 54 ∧ |G| ≤ 1 / 3 ∧ 1 / 4 ≤ G := by
  obtain ⟨⟨fk, hk⟩, ⟨f0, h0⟩, ⟨f1, h1⟩, fH, vH⟩ := wc_spec
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fz, vz⟩ := extM_spec m fx
  have b0 : |val (f64w wC0)| ≤ 1 := by
    obtain ⟨a, b⟩ := abs_le.1 h0; rw [abs_le]; constructor <;> linarith only [a, b, i0, i1]
  have b1 : |val (f64w wC1)| ≤ 1 := by
    obtain ⟨a, b⟩ := abs_le.1 h1; rw [abs_le]; constructor <;> linarith only [a, b, i0, i1]
  have bk : |val (f64w wCK)| ≤ 1 := by
    obtain ⟨a, b⟩ := abs_le.1 hk; rw [abs_le]; constructor <;> linarith only [a, b, i0, i1]
  rw [← vz] at hx ⊢
  obtain ⟨fS, eS, bS⟩ := rm_mul m fz fz hx hx (by norm_num)
  obtain ⟨fP, eP, bP⟩ := rm_fma m fS f1 f0 bS b1 b0 (by norm_num)
  obtain ⟨fG, eG, -⟩ := rm_fma m fS fP fk bS bP bk (by norm_num)
  obtain ⟨r1, r2, r3⟩ := acospi_real hx i0 i1 hk h0 h1 (wk3 eS) (wk3 eP) (wk3 eG)
  have hp := pm hx r2
  have e : val (-(extM m x)) * val (ExecFloat.Binary.fma (ExecFloat.Binary.mul (extM m x) (extM m x) m)
      (ExecFloat.Binary.fma (ExecFloat.Binary.mul (extM m x) (extM m x) m) (f64w wC1) (f64w wC0) m)
      (f64w wCK) m) + val (f64w wAtpHalf) = 1 / 2 - val (extM m x) *
        val (ExecFloat.Binary.fma (ExecFloat.Binary.mul (extM m x) (extM m x) m)
      (ExecFloat.Binary.fma (ExecFloat.Binary.mul (extM m x) (extM m x) m) (f64w wC1) (f64w wC0) m)
      (f64w wCK) m) := by rw [val_neg fz, vH]; ring
  obtain ⟨fy, vy⟩ := fmaM_val m (neg_fin fz) fG fH (by
    rw [e]
    have t := abs_sub (1 / 2 : ℝ) (val (extM m x) *
        val (ExecFloat.Binary.fma (ExecFloat.Binary.mul (extM m x) (extM m x) m)
      (ExecFloat.Binary.fma (ExecFloat.Binary.mul (extM m x) (extM m x) m) (f64w wC1) (f64w wC0) m)
      (f64w wCK) m))
    have h1 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at t
    linarith only [t, hp, h1])
  rw [e] at vy
  exact ⟨fy, _, vy, r1, r2, r3⟩

end Mathri.Atanpi
