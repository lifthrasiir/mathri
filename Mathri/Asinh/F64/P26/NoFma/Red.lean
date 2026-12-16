/-
The single-word reductions of the FMA-free binary64 `asinh_p26` and `acosh_p26`
(`Mathri.Asinh.F64.P26.NoFma.Fn`), with the bounds of `Mathri.Asinh.F64.P26.Red`:

* `asinh26n_red`: `RN(a + √RN(RN(a·a) + 1))` within `2^-49` of `T = a + √(1 + a²)`, relatively, for
  `2^-13 ≤ a ≤ 2^25`;
* `acosh26n_red`: `r = √RN(RN(u·u) + RN(u + u))`, `u = RN(x - 1)`, within `2^-48` of
  `R = √(x² - 1)`, and `RN(x + r)` within `2^-47` of `x + R`, for `1 < x ≤ 2^25`.

`atanh`'s reduction has no FMA (`Mathri.Asinh.atanh26_red`).
-/
module

public import Mathri.Asinh.F64.P26.NoFma.Fn
import Mathri.Asinh.F64.P26.Red
import Mathri.F64.Sqrt
import Mathri.Log2.F64.P1.Kernel

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **The reduction of `asinh`** without FMA. -/
theorem asinh26n_red {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 13 ≤ val a)
    (h1 : val a ≤ 2 ^ 25) :
    Fin64 (a + ExecFloat.Binary.sqrt (a * a + d64 wOne26)) ∧
      1 ≤ val (a + ExecFloat.Binary.sqrt (a * a + d64 wOne26)) ∧
      |val (a + ExecFloat.Binary.sqrt (a * a + d64 wOne26)) -
        (val a + √(1 + val a ^ 2))| ≤ (val a + √(1 + val a ^ 2)) / 2 ^ 49 := by
  obtain ⟨f1, v1⟩ := one26_spec
  set A := val a with hAd
  have hA0 : 0 < A := lt_of_lt_of_le (by norm_num) h0
  set S := 1 + A ^ 2 with hSd
  have hS1 : 1 ≤ S := by nlinarith only [sq_nonneg A]
  have hS2 : S ≤ 2 ^ 51 := by nlinarith only [h1, hA0]
  -- `aa = RN(a·a)`
  have hAA0 : 1 / 2 ^ 26 ≤ A * A := by nlinarith only [h0]
  have faa : Fin64 (a * a) := mul_fin fa fa (by
    rw [← hAd, abs_of_pos (by positivity)]; nlinarith only [h1, hA0])
  have eaa := rn64 (val a * val a)
  rw [← mul_val faa, ← hAd] at eaa
  have eaa' := rn_rel' eaa (by linarith only [hAA0])
  set aa := val (a * a) with haad
  obtain ⟨aa1, aa2⟩ := abs_le.1 eaa'
  -- `s1 = RN(aa + 1)`
  have hz0 : 1 ≤ aa + 1 := by nlinarith only [aa1, hAA0]
  have fs : Fin64 (a * a + d64 wOne26) := add_fin faa f1 (by
    rw [← haad, v1, abs_of_pos (by linarith only [hz0])]
    have : aa + 1 ≤ 2 ^ 52 := by nlinarith only [aa2, h1, hA0]
    exact this.trans (by norm_num))
  have es := rn64 (val (a * a) + val (d64 wOne26))
  rw [← add_val fs, v1, ← haad] at es
  have es' := rn_rel' es (by linarith only [hz0])
  set s1 := val (a * a + d64 wOne26)
  have es2 : |s1 - S| ≤ S / 2 ^ 51 := by
    have e1 : s1 - S = (s1 - (aa + 1)) + (aa - A * A) := by rw [hSd]; ring
    rw [e1]
    have := abs_add_le (s1 - (aa + 1)) (aa - A * A)
    have hAS : A * A ≤ S := by rw [hSd]; nlinarith only [sq_nonneg A]
    have hS2' : A * A ≤ 2 ^ 51 := hAS.trans hS2
    linarith only [this, es', eaa', aa2, hAS, hS1, hS2']
  have hs0 : 0 ≤ s1 := by
    have := (abs_le.1 es2).1; linarith only [this, hS1]
  -- `q = RN(√s1)`
  have fq := sqrt_fin fs hs0
  have eq := sqrt_err fs hs0
  rw [show u = 1 / 2 ^ 53 by norm_num, show η = 1 / 2 ^ 1075 by norm_num] at eq
  have hsq := sqrt_rel (s := s1) (S := S) (ε := 1 / 2 ^ 51) (by linarith only [hS1]) (by norm_num)
    (by norm_num) (by rw [show 1 / 2 ^ 51 * S = S / 2 ^ 51 by ring]; exact es2)
  set Q := √S with hQd
  have hQ1 : 1 ≤ Q := Real.one_le_sqrt.2 hS1
  have hQ2 : Q ≤ 2 ^ 26 := by
    rw [hQd, Real.sqrt_le_left (by norm_num)]; linarith only [hS2]
  set q := val (ExecFloat.Binary.sqrt (a * a + d64 wOne26))
  have hrs : √s1 ≤ Q * (1 + 1 / 2 ^ 51) := by
    have := (abs_le.1 hsq).2; linarith only [this, hQ1]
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
  have fth : Fin64 (a + ExecFloat.Binary.sqrt (a * a + d64 wOne26)) :=
    add_fin fa fq (by
      rw [abs_of_pos (by linarith only [hA0, hq0])]
      have := (abs_le.1 hqQ).2
      have : A + q ≤ 2 ^ 28 := by linarith only [this, h1, hQ2]
      exact this.trans (by norm_num))
  have et := rn64 (A + q)
  rw [← add_val fth] at et
  have et' := rn_rel' et (by have := (abs_le.1 hqQ).1; linarith only [this, hQ1, hA0])
  have hT : |val (a + ExecFloat.Binary.sqrt (a * a + d64 wOne26)) - (A + Q)| ≤ (A + Q) / 2 ^ 49 := by
    have e1 : val (a + ExecFloat.Binary.sqrt (a * a + d64 wOne26)) - (A + Q) =
        (val (a + ExecFloat.Binary.sqrt (a * a + d64 wOne26)) - (A + q)) + (q - Q) := by ring
    rw [e1]
    have := abs_add_le (val (a + ExecFloat.Binary.sqrt (a * a + d64 wOne26)) - (A + q)) (q - Q)
    have h2 := (abs_le.1 hqQ).2
    linarith only [this, et', hqQ, h2, hA0, hQ1]
  refine ⟨fth, ?_, hT⟩
  have := (abs_le.1 hT).1
  linarith only [this, h0, hQ1, hQ2, h1]

set_option maxHeartbeats 2000000 in
/-- **The reduction of `acosh`** without FMA. -/
theorem acosh26n_red {x : Binary64} (fx : Fin64 x) (h0 : 1 + 1 / 2 ^ 52 ≤ val x)
    (h1 : val x ≤ 2 ^ 25) :
    Fin64 (acoshR26N x) ∧ |val (acoshR26N x) - √(val x ^ 2 - 1)| ≤ √(val x ^ 2 - 1) / 2 ^ 48 ∧
      Fin64 (x + acoshR26N x) ∧ 1 ≤ val (x + acoshR26N x) ∧
      |val (x + acoshR26N x) - (val x + √(val x ^ 2 - 1))| ≤
        (val x + √(val x ^ 2 - 1)) / 2 ^ 47 := by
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
  have hum0 : 0 < um := by linarith only [u1, hU0]
  -- `dd = RN(um + um)`
  have fd : Fin64 ((x - d64 wOne26) + (x - d64 wOne26)) := add_fin fu fu (by
    rw [← humd, abs_of_pos (by linarith only [u1, hU0])]; linarith only [u2, hU1])
  have ed := rn64 (um + um)
  rw [← add_val fd] at ed
  have ed' := rn_rel' ed (by linarith only [u1, hU0])
  set dd := val ((x - d64 wOne26) + (x - d64 wOne26)) with hddd
  -- `mm = RN(um·um)`
  have hmm0 : 1 / 2 ^ 106 ≤ um * um := by nlinarith only [u1, hU0]
  have fm : Fin64 ((x - d64 wOne26) * (x - d64 wOne26)) := mul_fin fu fu (by
    rw [← humd, abs_of_pos (by positivity)]; nlinarith only [u2, hU1, hum0])
  have em := rn64 (um * um)
  rw [← mul_val fm] at em
  have em' := rn_rel' em (by linarith only [hmm0])
  set mm := val ((x - d64 wOne26) * (x - d64 wOne26)) with hmmd
  -- `v = RN(mm + dd)`
  set V := U ^ 2 + 2 * U with hVd
  have hUU : |um * um - U * U| ≤ 3 * (U * U) / 2 ^ 52 := by
    have e1 : um * um - U * U = (um - U) * (um + U) := by ring
    rw [e1, abs_mul, abs_of_pos (by linarith only [u1, hU0] : (0 : ℝ) < um + U)]
    have := mul_le_mul_of_nonneg_right eu' (by linarith only [u1, hU0] : (0 : ℝ) ≤ um + U)
    have h2 : U / 2 ^ 52 * (um + U) ≤ U / 2 ^ 52 * (U * (2 + 1 / 2 ^ 52)) :=
      mul_le_mul_of_nonneg_left (by linarith only [u2]) (by linarith only [hU0])
    nlinarith only [this, h2, hU0]
  have hUU0 : 0 ≤ U * U := by positivity
  have hmm : |mm - U * U| ≤ 5 * (U * U) / 2 ^ 52 := by
    have e1 : mm - U * U = (mm - um * um) + (um * um - U * U) := by ring
    rw [e1]
    have := abs_add_le (mm - um * um) (um * um - U * U)
    have h2 : um * um ≤ U * U * (1 + 4 / 2 ^ 52) := by
      have := (abs_le.1 hUU).2; linarith only [this, hUU0]
    have h3 : um * um / 2 ^ 52 ≤ U * U * (1 + 4 / 2 ^ 52) / 2 ^ 52 := by
      linarith only [h2]
    nlinarith only [this, em', hUU, h3, hUU0]
  have hdd : |dd - 2 * U| ≤ 5 * U / 2 ^ 52 := by
    have e1 : dd - 2 * U = (dd - (um + um)) + 2 * (um - U) := by ring
    rw [e1]
    have := abs_add_le (dd - (um + um)) (2 * (um - U))
    rw [abs_mul, abs_two] at this
    linarith only [this, ed', eu', u2, hU0]
  have hz : |mm + dd - V| ≤ 5 * V / 2 ^ 52 := by
    have e1 : mm + dd - V = (mm - U * U) + (dd - 2 * U) := by rw [hVd]; ring
    rw [e1]
    have := abs_add_le (mm - U * U) (dd - 2 * U)
    rw [hVd]
    nlinarith only [this, hmm, hdd, hU0, hUU0]
  have hV0 : 2 / 2 ^ 52 ≤ V := by rw [hVd]; nlinarith only [hU0]
  have hV1 : V ≤ 2 ^ 51 := by rw [hVd]; nlinarith only [hU0, hU1]
  have fv : Fin64 ((x - d64 wOne26) * (x - d64 wOne26) +
      ((x - d64 wOne26) + (x - d64 wOne26))) := add_fin fm fd (by
    rw [← hmmd, ← hddd]
    have := abs_sub_abs_le_abs_sub (mm + dd) V
    rw [abs_of_pos (by linarith only [hV0] : (0 : ℝ) < V)] at this
    have : |mm + dd| ≤ 2 ^ 52 := by linarith only [this, hz, hV1]
    exact this.trans (by norm_num))
  have ev := rn64 (mm + dd)
  rw [← add_val fv] at ev
  have hzpos : V / 2 ≤ mm + dd := by have := (abs_le.1 hz).1; linarith only [this, hV0]
  have ev' := rn_rel' ev (by linarith only [hzpos, hV0])
  set v := val ((x - d64 wOne26) * (x - d64 wOne26) +
      ((x - d64 wOne26) + (x - d64 wOne26))) with hvd
  have hvV : |v - V| ≤ V / 2 ^ 49 := by
    have e1 : v - V = (v - (mm + dd)) + (mm + dd - V) := by ring
    rw [e1]
    have := abs_add_le (v - (mm + dd)) (mm + dd - V)
    have h2 := (abs_le.1 hz).2
    linarith only [this, ev', hz, h2, hV0]
  have hv0 : 0 ≤ v := by have := (abs_le.1 hvV).1; linarith only [this, hV0]
  -- `r = RN(√v)`
  have hVX : V = X ^ 2 - 1 := by rw [hVd, hUd]; ring
  have fr : Fin64 (acoshR26N x) := sqrt_fin fv hv0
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
  have er' : |val (acoshR26N x) - √v| ≤ √v / 2 ^ 52 := by
    have := rn_rel (r := val (acoshR26N x)) (z := √v) (by rwa [abs_of_nonneg (Real.sqrt_nonneg _)])
      (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith only [hrs1, hR0])
    rwa [abs_of_nonneg (Real.sqrt_nonneg _)] at this
  have hrR : |val (acoshR26N x) - R| ≤ R / 2 ^ 48 := by
    have e1 : val (acoshR26N x) - R = (val (acoshR26N x) - √v) + (√v - R) := by ring
    rw [e1]
    have := abs_add_le (val (acoshR26N x) - √v) (√v - R)
    have h2 := (abs_le.1 hsq).2
    linarith only [this, er', hsq, h2, hR0]
  rw [← hVX]
  refine ⟨fr, hrR, ?_⟩
  -- `th = RN(x + r)`
  obtain ⟨r1, r2⟩ := abs_le.1 hrR
  have hX1 : 1 ≤ X := by linarith only [h0]
  have fth : Fin64 (x + acoshR26N x) := add_fin fx fr (by
    rw [abs_of_pos (by linarith only [hX1, r1, hR0] : (0 : ℝ) < X + val (acoshR26N x))]
    have : X + val (acoshR26N x) ≤ 2 ^ 28 := by linarith only [h1, r2, hR1]
    exact this.trans (by norm_num))
  have et := rn64 (X + val (acoshR26N x))
  rw [← add_val fth] at et
  have et' := rn_rel' et (by linarith only [hX1, r1, hR0])
  have hT : |val (x + acoshR26N x) - (X + R)| ≤ (X + R) / 2 ^ 47 := by
    have e1 : val (x + acoshR26N x) - (X + R) =
        (val (x + acoshR26N x) - (X + val (acoshR26N x))) + (val (acoshR26N x) - R) := by ring
    rw [e1]
    have := abs_add_le (val (x + acoshR26N x) - (X + val (acoshR26N x))) (val (acoshR26N x) - R)
    linarith only [this, et', hrR, r2, hX1, hR0]
  refine ⟨fth, ?_, hT⟩
  have := (abs_le.1 hT).1
  linarith only [this, hX1, hR0, h1, hR1]

end Mathri.Asinh
