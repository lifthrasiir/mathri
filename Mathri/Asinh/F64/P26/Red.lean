/-
The single-word reductions of the binary64 `asinh_p26`, `acosh_p26` and `atanh_p26`
(`Mathri.Asinh.F64.P26.Fn`), each within `2^-49` of its target, relatively, unless said otherwise:

* `asinh26_red`: `RN(a + √RN(a·a + 1))` against `T = a + √(1 + a²)`, for `2^-13 ≤ a ≤ 2^25`;
* `acosh26_red`: `r = √RN(u·u + RN(u + u))`, `u = RN(x - 1)`, against `R = √(x² - 1)` (within
  `2^-48`), and `RN(x + r)` against `x + R` (within `2^-47`), for `1 < x ≤ 2^25`;
* `atanh26_red`: `RN(RN(1 + a)/RN(1 - a))` against `(1 + a)/(1 - a)`, for `2^-13 ≤ a < 1`.
-/
module

public import Mathri.Asinh.F64.P26.Fn
import Mathri.F64.Sqrt
import Mathri.Log2.F64.P1.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- One rounding of `z` with `|z| ≥ 2^-1000`: within `|z|/2^52`. -/
theorem rn_rel {r z : ℝ} (h : |r - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1075)
    (hz : 1 / 2 ^ 1000 ≤ |z|) : |r - z| ≤ |z| / 2 ^ 52 := by
  have : (1 : ℝ) / 2 ^ 1075 ≤ |z| / 2 ^ 75 := by
    have := div_le_div_of_nonneg_right hz (by norm_num : (0 : ℝ) ≤ 2 ^ 75)
    rw [show (1 : ℝ) / 2 ^ 1000 / 2 ^ 75 = 1 / 2 ^ 1075 by norm_num] at this; exact this
  have h0 := abs_nonneg z
  linarith only [h, this, h0]

/-- `rn_rel` for `z > 0`. -/
theorem rn_rel' {r z : ℝ} (h : |r - z| ≤ 1 / 2 ^ 53 * |z| + 1 / 2 ^ 1075)
    (hz : 1 / 2 ^ 1000 ≤ z) : |r - z| ≤ z / 2 ^ 52 := by
  have hz0 : 0 < z := lt_of_lt_of_le (by norm_num) hz
  have := rn_rel h (by rwa [abs_of_pos hz0])
  rwa [abs_of_pos hz0] at this

/-- A relative error `ε` on `S ≥ 0`, through the square root: within `ε·√S`. -/
theorem sqrt_rel {s S ε : ℝ} (hS : 0 ≤ S) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (h : |s - S| ≤ ε * S) :
    |√s - √S| ≤ ε * √S := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hq := Real.sqrt_nonneg S
  rw [abs_le]; constructor
  · have k : (1 - ε) ^ 2 * S ≤ s := by
      have := mul_nonneg (mul_nonneg hε0 (by linarith only [hε1] : (0 : ℝ) ≤ 1 - ε)) hS
      nlinarith only [h1, this]
    have := Real.sqrt_le_sqrt k
    rw [Real.sqrt_mul' _ hS, Real.sqrt_sq (by linarith only [hε1])] at this
    nlinarith only [this]
  · have k : s ≤ (1 + ε) ^ 2 * S := by
      have := mul_nonneg (mul_nonneg hε0 hε0) hS
      have h3 := mul_nonneg hε0 hS
      nlinarith only [h2, this, h3]
    have := Real.sqrt_le_sqrt k
    rw [Real.sqrt_mul' _ hS, Real.sqrt_sq (by linarith only [hε0])] at this
    nlinarith only [this]

theorem one26_spec : Fin64 (d64 wOne26) ∧ val (d64 wOne26) = 1 := by
  obtain ⟨f, v⟩ := F64.of_decodes (w := wOne26) (q := 1) (by decide +kernel)
  push_cast at v
  exact ⟨f, v⟩

set_option maxHeartbeats 1000000 in
/-- **The reduction of `asinh`**. -/
theorem asinh26_red {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 13 ≤ val a)
    (h1 : val a ≤ 2 ^ 25) :
    Fin64 (a + ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (d64 wOne26))) ∧
      1 ≤ val (a + ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (d64 wOne26))) ∧
      |val (a + ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (d64 wOne26))) -
        (val a + √(1 + val a ^ 2))| ≤ (val a + √(1 + val a ^ 2)) / 2 ^ 49 := by
  obtain ⟨f1, v1⟩ := one26_spec
  set A := val a with hAd
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) h0
  set S := 1 + A ^ 2 with hSd
  have hS1 : 1 ≤ S := by nlinarith only [sq_nonneg A]
  have hS2 : S ≤ 2 ^ 51 := by nlinarith only [h1, hA0]
  -- `s1 = RN(a·a + 1)`
  have hz : val a * val a + val (d64 wOne26) = S := by rw [v1, hSd]; ring
  have fs : Fin64 (ExecFloat.Binary.fma a a (d64 wOne26)) := fma_fin fa fa f1 (by
    rw [hz, abs_of_pos (by linarith only [hS1])]; exact hS2.trans (by norm_num))
  have es := rn64 (val a * val a + val (d64 wOne26))
  rw [← fma_val fs, hz] at es
  have es' := rn_rel' es (by linarith only [hS1])
  set s1 := val (ExecFloat.Binary.fma a a (d64 wOne26))
  have hs0 : 0 ≤ s1 := by
    have := (abs_le.1 es').1; linarith only [this, hS1]
  -- `q = RN(√s1)`
  have fq := sqrt_fin fs hs0
  have eq := sqrt_err fs hs0
  rw [show u = 1 / 2 ^ 53 by norm_num, show η = 1 / 2 ^ 1075 by norm_num] at eq
  have hsq := sqrt_rel (s := s1) (S := S) (ε := 1 / 2 ^ 52) (by linarith only [hS1]) (by norm_num) (by norm_num) (by
    rw [show 1 / 2 ^ 52 * S = S / 2 ^ 52 by ring]; exact es')
  set Q := √S with hQd
  have hQ1 : 1 ≤ Q := Real.one_le_sqrt.2 hS1
  have hQA : A ≤ Q := Real.le_sqrt_of_sq_le (by rw [hSd]; linarith only)
  have hQ2 : Q ≤ 2 ^ 26 := by
    rw [hQd, Real.sqrt_le_left (by norm_num)]; linarith only [hS2]
  set q := val (ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (d64 wOne26)))
  have hrs : √s1 ≤ 2 * Q := by have := (abs_le.1 hsq).2; linarith only [this, hQ1]
  have hrs1 : 1 / 2 ≤ √s1 := by have := (abs_le.1 hsq).1; linarith only [this, hQ1]
  have eq' : |q - √s1| ≤ √s1 / 2 ^ 52 := by
    have := rn_rel (r := q) (z := √s1) (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
      (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith only [hrs1])
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at this
  have hqQ : |q - Q| ≤ Q / 2 ^ 50 := by
    have e1 : q - Q = (q - √s1) + (√s1 - Q) := by ring
    rw [e1]
    have := abs_add_le (q - √s1) (√s1 - Q)
    linarith only [this, eq', hsq, hrs, hQ1]
  -- `th = RN(a + q)`
  have hq0 : 0 < q := by have := (abs_le.1 hqQ).1; linarith only [this, hQ1]
  have fth : Fin64 (a + ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (d64 wOne26))) :=
    add_fin fa fq (by
      rw [abs_of_pos (by linarith only [hA0, hq0])]
      have := (abs_le.1 hqQ).2
      have : A + q ≤ 2 ^ 28 := by linarith only [this, h1, hQ2]
      exact this.trans (by norm_num))
  have et := rn64 (A + q)
  rw [← add_val fth] at et
  have et' := rn_rel' et (by have := (abs_le.1 hqQ).1; linarith only [this, hQ1, hA0])
  have hT : |val (a + ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (d64 wOne26))) - (A + Q)| ≤
      (A + Q) / 2 ^ 49 := by
    have e1 : val (a + ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (d64 wOne26))) - (A + Q) =
        (val (a + ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (d64 wOne26))) - (A + q)) +
          (q - Q) := by ring
    rw [e1]
    have := abs_add_le (val (a + ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (d64 wOne26))) -
      (A + q)) (q - Q)
    have h2 := (abs_le.1 hqQ).2
    linarith only [this, et', hqQ, h2, hA0, hQ1]
  refine ⟨fth, ?_, hT⟩
  have := (abs_le.1 hT).1
  linarith only [this, h0, hQ1, hQ2, h1]

set_option maxHeartbeats 2000000 in
/-- **The reduction of `acosh`**. -/
theorem acosh26_red {x : Binary64} (fx : Fin64 x) (h0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (h1 : val x ≤ 2 ^ 25) :
    Fin64 (acoshR26 x) ∧ |val (acoshR26 x) - √(val x ^ 2 - 1)| ≤ √(val x ^ 2 - 1) / 2 ^ 48 ∧
      Fin64 (x + acoshR26 x) ∧ 1 ≤ val (x + acoshR26 x) ∧
      |val (x + acoshR26 x) - (val x + √(val x ^ 2 - 1))| ≤ (val x + √(val x ^ 2 - 1)) / 2 ^ 47 := by
  obtain ⟨f1, v1⟩ := one26_spec
  set X := val x with hXd
  set U := X - 1 with hUd
  have hU0 : 1 / 2 ^ 52 ≤ U := by rw [hUd]; linarith only [h0]
  have hU1 : U ≤ 2 ^ 25 := by rw [hUd]; linarith only [h1]
  -- `um = RN(x - 1)`
  have fu : Fin64 (x - d64 wOne26) := sub_fin fx f1 (by
    rw [v1, abs_of_pos (by linarith only [hU0, hUd] : (0 : ℝ) < X - 1)]
    exact (by linarith only [hU1, hUd] : X - 1 ≤ 2 ^ 25).trans (by norm_num))
  have eu := rn64 (val x - val (d64 wOne26))
  rw [← sub_val fu, v1, ← hUd] at eu
  have eu' := rn_rel' eu (by linarith only [hU0])
  set um := val (x - d64 wOne26) with humd
  obtain ⟨u1, u2⟩ := abs_le.1 eu'
  -- `dd = RN(um + um)`
  have fd : Fin64 ((x - d64 wOne26) + (x - d64 wOne26)) := add_fin fu fu (by
    rw [← humd, abs_of_pos (by linarith only [u1, hU0])]; linarith only [u2, hU1])
  have ed := rn64 (um + um)
  rw [← add_val fd] at ed
  have ed' := rn_rel' ed (by linarith only [u1, hU0])
  set dd := val ((x - d64 wOne26) + (x - d64 wOne26)) with hddd
  -- `v = RN(um·um + dd)`
  set V := U ^ 2 + 2 * U with hVd
  have hUU : |um * um - U * U| ≤ 3 * (U * U) / 2 ^ 52 := by
    have e1 : um * um - U * U = (um - U) * (um + U) := by ring
    rw [e1, abs_mul, abs_of_pos (by linarith only [u1, hU0] : (0 : ℝ) < um + U)]
    have := mul_le_mul_of_nonneg_right eu' (by linarith only [u1, hU0] : (0 : ℝ) ≤ um + U)
    have h2 : U / 2 ^ 52 * (um + U) ≤ U / 2 ^ 52 * (U * (2 + 1 / 2 ^ 52)) :=
      mul_le_mul_of_nonneg_left (by linarith only [u2]) (by linarith only [hU0])
    nlinarith only [this, h2, hU0]
  have hdd : |dd - 2 * U| ≤ 5 * U / 2 ^ 52 := by
    have e1 : dd - 2 * U = (dd - (um + um)) + 2 * (um - U) := by ring
    rw [e1]
    have := abs_add_le (dd - (um + um)) (2 * (um - U))
    rw [abs_mul, abs_two] at this
    linarith only [this, ed', eu', u2, hU0]
  have hz : |um * um + dd - V| ≤ 3 * V / 2 ^ 52 := by
    have e1 : um * um + dd - V = (um * um - U * U) + (dd - 2 * U) := by rw [hVd]; ring
    rw [e1]
    have := abs_add_le (um * um - U * U) (dd - 2 * U)
    have hUU0 : 0 ≤ U * U := by positivity
    rw [hVd]
    nlinarith only [this, hUU, hdd, hU0, hUU0]
  have hV0 : 2 / 2 ^ 52 ≤ V := by rw [hVd]; nlinarith only [hU0]
  have hV1 : V ≤ 2 ^ 51 := by rw [hVd]; nlinarith only [hU0, hU1]
  have fv : Fin64 (ExecFloat.Binary.fma (x - d64 wOne26) (x - d64 wOne26)
      ((x - d64 wOne26) + (x - d64 wOne26))) := fma_fin fu fu fd (by
    rw [← humd, ← hddd]
    have := abs_sub_abs_le_abs_sub (um * um + dd) V
    rw [abs_of_pos (by linarith only [hV0] : (0 : ℝ) < V)] at this
    have : |um * um + dd| ≤ 2 ^ 52 := by linarith only [this, hz, hV1]
    exact this.trans (by norm_num))
  have ev := rn64 (um * um + dd)
  rw [← fma_val fv] at ev
  have hzpos : V / 2 ≤ um * um + dd := by have := (abs_le.1 hz).1; linarith only [this, hV0]
  have ev' := rn_rel' ev (by linarith only [hzpos, hV0])
  set v := val (ExecFloat.Binary.fma (x - d64 wOne26) (x - d64 wOne26)
      ((x - d64 wOne26) + (x - d64 wOne26))) with hvd
  have hvV : |v - V| ≤ V / 2 ^ 49 := by
    have e1 : v - V = (v - (um * um + dd)) + (um * um + dd - V) := by ring
    rw [e1]
    have := abs_add_le (v - (um * um + dd)) (um * um + dd - V)
    have h2 := (abs_le.1 hz).2
    linarith only [this, ev', hz, h2, hV0]
  have hv0 : 0 ≤ v := by have := (abs_le.1 hvV).1; linarith only [this, hV0]
  -- `r = RN(√v)`
  have hVX : V = X ^ 2 - 1 := by rw [hVd, hUd]; ring
  have fr : Fin64 (acoshR26 x) := sqrt_fin fv hv0
  have er := sqrt_err fv hv0
  rw [show u = 1 / 2 ^ 53 by norm_num, show η = 1 / 2 ^ 1075 by norm_num, ← hvd] at er
  have hsq := sqrt_rel (s := v) (S := V) (ε := 1 / 2 ^ 49) (by linarith only [hV0]) (by norm_num)
    (by norm_num) (by rw [show 1 / 2 ^ 49 * V = V / 2 ^ 49 by ring]; exact hvV)
  set R := √V with hRd
  have hR0 : 1 / 2 ^ 26 ≤ R := by
    rw [hRd]; refine Real.le_sqrt_of_sq_le ?_; linarith only [hV0]
  have hR1 : R ≤ 2 ^ 26 := by
    rw [hRd, Real.sqrt_le_left (by norm_num)]; linarith only [hV1]
  have hrs1 : R / 2 ≤ √v := by have := (abs_le.1 hsq).1; linarith only [this, hR0]
  have er' : |val (acoshR26 x) - √v| ≤ √v / 2 ^ 52 := by
    have := rn_rel (r := val (acoshR26 x)) (z := √v) (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
      (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith only [hrs1, hR0])
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at this
  have hrR : |val (acoshR26 x) - R| ≤ R / 2 ^ 48 := by
    have e1 : val (acoshR26 x) - R = (val (acoshR26 x) - √v) + (√v - R) := by ring
    rw [e1]
    have := abs_add_le (val (acoshR26 x) - √v) (√v - R)
    have h2 := (abs_le.1 hsq).2
    linarith only [this, er', hsq, h2, hR0]
  rw [← hVX]
  refine ⟨fr, hrR, ?_⟩
  -- `th = RN(x + r)`
  obtain ⟨r1, r2⟩ := abs_le.1 hrR
  have hX1 : 1 ≤ X := by linarith only [h0]
  have fth : Fin64 (x + acoshR26 x) := add_fin fx fr (by
    rw [abs_of_pos (by linarith only [hX1, r1, hR0] : (0 : ℝ) < X + val (acoshR26 x))]
    have : X + val (acoshR26 x) ≤ 2 ^ 28 := by linarith only [h1, r2, hR1]
    exact this.trans (by norm_num))
  have et := rn64 (X + val (acoshR26 x))
  rw [← add_val fth] at et
  have et' := rn_rel' et (by linarith only [hX1, r1, hR0])
  have hT : |val (x + acoshR26 x) - (X + R)| ≤ (X + R) / 2 ^ 47 := by
    have e1 : val (x + acoshR26 x) - (X + R) =
        (val (x + acoshR26 x) - (X + val (acoshR26 x))) + (val (acoshR26 x) - R) := by ring
    rw [e1]
    have := abs_add_le (val (x + acoshR26 x) - (X + val (acoshR26 x))) (val (acoshR26 x) - R)
    linarith only [this, et', hrR, r2, hX1, hR0]
  refine ⟨fth, ?_, hT⟩
  have := (abs_le.1 hT).1
  linarith only [this, hX1, hR0, h1, hR1]

set_option maxHeartbeats 2000000 in
/-- **The reduction of `atanh`**. -/
theorem atanh26_red {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 13 ≤ val a)
    (h1 : val a ≤ 1 - 1 / 2 ^ 53) :
    Fin64 ((d64 wOne26 + a) / (d64 wOne26 - a)) ∧ 1 ≤ val ((d64 wOne26 + a) / (d64 wOne26 - a)) ∧
      |val ((d64 wOne26 + a) / (d64 wOne26 - a)) - (1 + val a) / (1 - val a)| ≤
        (1 + val a) / (1 - val a) / 2 ^ 49 := by
  obtain ⟨f1, v1⟩ := one26_spec
  set A := val a with hAd
  set N := 1 + A with hNd
  set D := 1 - A with hDd
  have hD0 : 1 / 2 ^ 53 ≤ D := by rw [hDd]; linarith only [h1]
  have hN1 : 1 ≤ N := by rw [hNd]; linarith only [h0]
  have hN2 : N ≤ 2 := by rw [hNd]; linarith only [h1]
  -- `n`, `d`
  have fn : Fin64 (d64 wOne26 + a) := add_fin f1 fa (by
    rw [v1, abs_of_pos (by linarith only [hN1, hNd] : (0 : ℝ) < 1 + A)]
    exact (by linarith only [hN2, hNd] : 1 + A ≤ 2).trans (by norm_num))
  have en := rn64 (val (d64 wOne26) + val a)
  rw [← add_val fn, v1, ← hNd] at en
  have en' := rn_rel' en (by linarith only [hN1])
  have fd : Fin64 (d64 wOne26 - a) := sub_fin f1 fa (by
    rw [v1, abs_of_pos (by linarith only [hD0, hDd] : (0 : ℝ) < 1 - A)]
    exact (by linarith only [h0] : 1 - A ≤ 1).trans (by norm_num))
  have ed := rn64 (val (d64 wOne26) - val a)
  rw [← sub_val fd, v1, ← hDd] at ed
  have ed' := rn_rel' ed (by linarith only [hD0])
  set n := val (d64 wOne26 + a)
  set d := val (d64 wOne26 - a)
  obtain ⟨n1, n2⟩ := abs_le.1 en'
  obtain ⟨d1, d2⟩ := abs_le.1 ed'
  have hd0 : 0 < d := by linarith only [d1, hD0]
  have hDp : 0 < D := by linarith only [hD0]
  -- `n/d` against `N/D`
  have hnd : |n / d - N / D| ≤ N / D * (3 / 2 ^ 52) := by
    rw [div_sub_div _ _ hd0.ne' hDp.ne', abs_div, abs_of_pos (mul_pos hd0 hDp),
      div_le_iff₀ (mul_pos hd0 hDp)]
    have e1 : N / D * (3 / 2 ^ 52) * (d * D) = 3 / 2 ^ 52 * (N * d) := by
      field_simp
    rw [e1]
    have e2 : n * D - d * N = (n - N) * D - N * (d - D) := by ring
    rw [e2]
    have h1 := abs_sub ((n - N) * D) (N * (d - D))
    rw [abs_mul, abs_mul, abs_of_pos hDp, abs_of_pos (by linarith only [hN1] : (0 : ℝ) < N)] at h1
    have h2 := mul_le_mul_of_nonneg_right en' hDp.le
    have h3 := mul_le_mul_of_nonneg_left ed' (by linarith only [hN1] : (0 : ℝ) ≤ N)
    have h4 : N * D * (1 - 1 / 2 ^ 52) ≤ N * d :=
      by have := mul_le_mul_of_nonneg_left d1 (by linarith only [hN1] : (0 : ℝ) ≤ N); nlinarith only [this]
    nlinarith only [h1, h2, h3, h4, hN1, hDp]
  set T := N / D with hTd
  have hT1 : 1 + 2 * A ≤ T := by
    rw [hTd, le_div_iff₀ hDp, hNd, hDd]; nlinarith only [h0, h1]
  have hT2 : T ≤ 2 ^ 55 := by
    rw [hTd, div_le_iff₀ hDp]; linarith only [hN2, hD0]
  -- `q = RN(n/d)`
  have hndp : 0 < n / d := div_pos (by linarith only [n1, hN1]) hd0
  have hndT : n / d ≤ 2 * T := by have := (abs_le.1 hnd).2; linarith only [this, hT1, h0]
  have fq : Fin64 ((d64 wOne26 + a) / (d64 wOne26 - a)) := div_fin fn fd hd0.ne' (by
    rw [abs_of_pos hndp]; exact (hndT.trans (by linarith only [hT2] : 2 * T ≤ 2 ^ 56)).trans (by norm_num))
  have eq := rn64 (n / d)
  rw [← div_val fd fq] at eq
  have hndT1 : T / 2 ≤ n / d := by have := (abs_le.1 hnd).1; linarith only [this, hT1, h0]
  have eq' := rn_rel eq (by rw [abs_of_pos hndp]; linarith only [hndT1, hT1, h0])
  rw [abs_of_pos hndp] at eq'
  have hq : |val ((d64 wOne26 + a) / (d64 wOne26 - a)) - T| ≤ T / 2 ^ 49 := by
    have e1 : val ((d64 wOne26 + a) / (d64 wOne26 - a)) - T =
        (val ((d64 wOne26 + a) / (d64 wOne26 - a)) - n / d) + (n / d - T) := by ring
    rw [e1]
    have := abs_add_le (val ((d64 wOne26 + a) / (d64 wOne26 - a)) - n / d) (n / d - T)
    linarith only [this, eq', hnd, hndT, hT1, h0]
  refine ⟨fq, ?_, hq⟩
  have := (abs_le.1 hq).1
  linarith only [this, hT1, h0, hT2]

end Mathri.Asinh
