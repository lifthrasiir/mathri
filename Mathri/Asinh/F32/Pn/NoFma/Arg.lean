/-
The FMA-free arguments of the log arms of the binary32 `asinhf_pN` and `acoshf_pN`
(`Mathri.Asinh.ahAsVN`, `ahAcVN`), with absolute errors in the logarithm
(`v = 2^-24 + 2^-50`, `Mathri.Asinh.vr`):

* `asn_arg`: `RN(a + RN(√RN(RN(a·a) + 1)))` within `3.03v` of `a + √(a² + 1)`, relatively, so
  `log v` is within `3.1·2^-24` of `arsinh a`;
* `acn_arg`: `RN(x + RN(√RN(RN(x - 1)·RN(x + 1))))` within `3.53v` of `x + √(x² - 1)`, so `log v`
  is within `3.6·2^-24` of `arcosh x`.

The argument of `atanhf` uses no FMA (`Mathri.Asinh.at_arg`).
-/
module

public import Mathri.Asinh.F32.Pn.NoFma.Fn
public import Mathri.Asinh.F32.P2.Ops
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A relative error `δ ≤ 1/2` moves `log` by at most `δ·(1 + 2δ)`. -/
private theorem logn_rel {x X δ : ℝ} (hX : 0 < X) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (h : |x - X| ≤ δ * X) : |Real.log x - Real.log X| ≤ δ * (1 + 2 * δ) := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  have hx : (1 - δ) * X ≤ x := by linarith only [h1]
  have hx0 : 0 < x := lt_of_lt_of_le (mul_pos (by linarith only [hδ]) hX) hx
  rw [abs_le]; constructor
  · have e1 := Real.log_le_sub_one_of_pos (div_pos hX hx0)
    rw [Real.log_div hX.ne' hx0.ne'] at e1
    have e2 : X / x - 1 ≤ δ * (1 + 2 * δ) := by
      rw [div_sub_one hx0.ne', div_le_iff₀ hx0]
      have : δ * X ≤ δ * (1 + 2 * δ) * ((1 - δ) * X) := by
        have e : δ * (1 + 2 * δ) * ((1 - δ) * X) = δ * X * (1 + δ - 2 * δ * δ) := by ring
        rw [e]
        have : 1 ≤ 1 + δ - 2 * δ * δ := by nlinarith only [hδ0, hδ]
        nlinarith only [this, mul_nonneg hδ0 hX.le]
      have h3 := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ δ * (1 + 2 * δ))
      linarith only [this, h3, h1]
    linarith only [e1, e2]
  · have e1 := Real.log_le_sub_one_of_pos (div_pos hx0 hX)
    rw [Real.log_div hx0.ne' hX.ne'] at e1
    have e2 : x / X - 1 ≤ δ := by
      rw [div_sub_one hX.ne', div_le_iff₀ hX]; linarith only [h2]
    have : δ ≤ δ * (1 + 2 * δ) := by nlinarith only [hδ0]
    linarith only [e1, e2, this]

private theorem ahn_one : Fin32 (d32 Log2.wOne32) ∧ val (d32 Log2.wOne32) = 1 := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := Log2.wOne32) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- The sum `RN(x + S)` with `S` within `k·v·s` of `s ≥ 0`, `x ≥ 0`: within `(k + 1.01)v·(x + s)`. -/
private theorem sumn_step {x S : Binary32} {s k : ℝ} (fx : Fin32 x) (fS : Fin32 S) (hx0 : 0 ≤ val x)
    (hx : val x ≤ 2 ^ 13) (hs0 : 0 ≤ s) (hs : s ≤ 2 ^ 13) (hxs : 1 ≤ val x + s) (hk0 : 0 ≤ k)
    (hk : k ≤ 4) (eS : |val S - s| ≤ k * vr * s) :
    Fin32 (x + S) ∧ |val (x + S) - (val x + s)| ≤ (k + 101 / 100) * vr * (val x + s) := by
  have hvr := vr_le
  have hvr0 := vr_nonneg
  obtain ⟨hSa, hSb⟩ := rel_bounds32 hs0 hvr0 hvr (by linarith only [hk]) eS
  have T : (2 : ℝ) ^ 15 ≤ 2 ^ (127 : ℤ) := by norm_num
  have f := add_fin fx fS (by
    rw [abs_of_nonneg (by linarith only [hSa, hs0, hx0])]; linarith only [hSb, hs, hx, T])
  refine ⟨f, ?_⟩
  rw [add_val f]
  refine rn_step32 (k := k) (by linarith only [hx0, hs0]) hvr0 hvr (by linarith only [hk])
    (by linarith only) ?_ (rel32 ?_)
  · rw [show val x + val S - (val x + s) = val S - s by ring]
    have := mul_le_mul_of_nonneg_left (by linarith only [hx0] : s ≤ val x + s)
      (mul_nonneg hk0 hvr0 : (0 : ℝ) ≤ k * vr)
    linarith only [eS, this]
  · rw [abs_of_nonneg (by linarith only [hSa, hs0, hx0])]
    have : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 := by norm_num
    nlinarith only [hSa, hs0, hx0, hxs, this]

/-- `RN(√t2)` with `t2` within `k·v·T`, `T ≥ 2^-30`: within `(k/2 + 1.01)v·√T`. -/
private theorem sqrtn_step {t2 : Binary32} {T k : ℝ} (ft : Fin32 t2) (hT : 1 / 2 ^ 30 ≤ T)
    (hk0 : 0 ≤ k) (hk : k ≤ 4) (et : |val t2 - T| ≤ k * vr * T) :
    Fin32 (ExecFloat.Binary.sqrt t2) ∧
      |val (ExecFloat.Binary.sqrt t2) - √T| ≤ (k / 2 + 101 / 100) * vr * √T := by
  have hvr := vr_le
  have hvr0 := vr_nonneg
  obtain ⟨ht2a, -⟩ := rel_bounds32 (by linarith only [hT]) hvr0 hvr (by linarith only [hk]) et
  have ht20 : 0 ≤ val t2 := by linarith only [ht2a, hT]
  have es1 := sqrt_step32 (k' := k / 2 + 1 / 2 ^ 16) (by linarith only [hT]) hvr0 hvr
    hk0 (by linarith only [hk]) le_rfl et
  have hsT : 1 / 2 ^ 15 ≤ √T := by
    rw [show (1 : ℝ) / 2 ^ 15 = √(1 / 2 ^ 30) by
      rw [show (1 : ℝ) / 2 ^ 30 = (1 / 2 ^ 15) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  obtain ⟨hs1a, -⟩ := rel_bounds32 (by linarith only [hsT]) hvr0 hvr (by linarith only [hk]) es1
  refine ⟨sqrt_fin ft ht20, ?_⟩
  rw [sqrt_val ft ht20]
  refine rn_step32 (by linarith only [hsT]) hvr0 hvr (by linarith only [hk]) (by linarith only)
    es1 ?_
  exact rel32 (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith only [hs1a, hsT])

/-- A rounded value of `Z ≥ 2^-100`: within `v·Z`. -/
private theorem rn_rel {Z : ℝ} (hZ : 1 / 2 ^ 100 ≤ Z) :
    |Model.roundAt fmt Z - Z| ≤ 1 * vr * Z := by
  have := rel32' hZ
  rwa [abs_of_pos (by linarith only [hZ] : (0 : ℝ) < Z), ← one_mul vr] at this

/-- **The argument of `asinh`**, `2^-12 ≤ a ≤ 2^12`. -/
theorem asn_arg {a : Binary32} (fa : Fin32 a) (ha1 : 1 / 2 ^ 12 ≤ val a) (ha2 : val a ≤ 2 ^ 12) :
    Fin32 (ahAsVN a) ∧ 1 / 2 ≤ val (ahAsVN a) ∧ val (ahAsVN a) ≤ 2 ^ 14 ∧
      |Real.log (val (ahAsVN a)) - Real.arsinh (val a)| ≤ 31 / 10 * (1 / 2 ^ 24) := by
  unfold ahAsVN
  obtain ⟨fo, vo⟩ := ahn_one
  set A := val a with hAd
  have hA0 : 0 < A := by linarith only [ha1]
  have hvr := vr_le
  have hvr0 := vr_nonneg
  have T : (2 : ℝ) ^ 26 ≤ 2 ^ (127 : ℤ) := by norm_num
  have hAA : A * A ≤ 2 ^ 24 := by nlinarith only [ha2, hA0]
  have hAA1 : 1 / 2 ^ 24 ≤ A * A := by nlinarith only [ha1]
  have hAA0 : 0 ≤ A * A := mul_self_nonneg A
  -- `p = RN(a·a)`
  have fp : Fin32 (a * a) := mul_fin fa fa (by
    rw [abs_of_nonneg hAA0]; linarith only [hAA, T])
  have ep : |val (a * a) - A * A| ≤ 1 * vr * (A * A) := by
    rw [mul_val fp]; exact rn_rel (by linarith only [hAA1, show (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 24 by norm_num])
  obtain ⟨hpa, hpb⟩ := rel_bounds32 hAA0 hvr0 hvr (by norm_num) ep
  -- `q = RN(p + 1)`
  have fq : Fin32 (a * a + d32 Log2.wOne32) := add_fin fp fo (by
    rw [vo, abs_of_nonneg (by linarith only [hpa, hAA0])]
    linarith only [hpb, hAA, T])
  have eq0 : |val (a * a) + 1 - (A * A + 1)| ≤ 1 * vr * (A * A + 1) := by
    rw [show val (a * a) + 1 - (A * A + 1) = val (a * a) - A * A by ring]
    have := mul_le_mul_of_nonneg_left (by linarith only : A * A ≤ A * A + 1)
      (by positivity : (0 : ℝ) ≤ 1 * vr)
    linarith only [ep, this]
  have eq : |val (a * a + d32 Log2.wOne32) - (A * A + 1)| ≤ 2001 / 1000 * vr * (A * A + 1) := by
    rw [add_val fq, vo]
    refine rn_step32 (by linarith only [hAA0]) hvr0 hvr (by norm_num) (by norm_num) eq0
      (rel32 ?_)
    rw [abs_of_nonneg (by linarith only [hpa, hAA0])]
    linarith only [hpa, hAA0, show (1 : ℝ) / 2 ^ 100 ≤ 1 by norm_num]
  obtain ⟨fS, eS⟩ := sqrtn_step fq (by linarith only [hAA0]) (by norm_num) (by norm_num) eq
  have hS1 : 1 ≤ √(A * A + 1) := Real.one_le_sqrt.2 (by linarith only [hAA0])
  have hSs2 : √(A * A + 1) ≤ 2 ^ 13 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith only [hAA]
  obtain ⟨fv, ev⟩ := sumn_step fa fS hA0.le (by linarith only [ha2]) (by linarith only [hS1]) hSs2
    (by linarith only [hS1, hA0]) (by norm_num) (by norm_num) eS
  have hV : 0 < A + √(A * A + 1) := by linarith only [hA0, hS1]
  have hk : (2001 / 1000 / 2 + 101 / 100 + 101 / 100 : ℝ) ≤ 303 / 100 := by norm_num
  have ev' : |val (a + ExecFloat.Binary.sqrt (a * a + d32 Log2.wOne32)) - (A + √(A * A + 1))| ≤
      303 / 100 * vr * (A + √(A * A + 1)) := by
    have := mul_le_mul_of_nonneg_right hk (mul_nonneg hvr0 hV.le)
    linarith only [ev, this]
  obtain ⟨hva, hvb⟩ := rel_bounds32 hV.le hvr0 hvr (by norm_num) ev'
  refine ⟨fv, by linarith only [hva, hS1, hA0], by linarith only [hvb, ha2, hSs2], ?_⟩
  have hl := logn_rel hV (mul_nonneg (by norm_num) hvr0) (by rw [vr_eq]; norm_num) ev'
  have har : Real.arsinh A = Real.log (A + √(A * A + 1)) := by
    rw [Real.arsinh, show 1 + A ^ 2 = A * A + 1 by ring]
  rw [har]
  have : 303 / 100 * vr * (1 + 2 * (303 / 100 * vr)) ≤ 31 / 10 * (1 / 2 ^ 24) := by
    rw [vr_eq]; norm_num
  linarith only [hl, this]

/-- A product of two values within `v` relatively: within `2.0001v`. -/
private theorem muln_rel {d e D E : ℝ} (hD : 0 ≤ D) (hE : 0 ≤ E) (hd : |d - D| ≤ 1 * vr * D)
    (he : |e - E| ≤ 1 * vr * E) : |d * e - D * E| ≤ 20001 / 10000 * vr * (D * E) := by
  have hvr := vr_le
  have hvr0 := vr_nonneg
  obtain ⟨hda, hdb⟩ := rel_bounds32 hD hvr0 hvr (by norm_num) hd
  have e1 : d * e - D * E = d * (e - E) + (d - D) * E := by ring
  rw [e1]
  have h1 := abs_add_le (d * (e - E)) ((d - D) * E)
  rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ d by linarith only [hda, hD]), abs_of_nonneg hE] at h1
  have h2 : d * |e - E| ≤ (1 + 1 / 2 ^ 19) * D * (1 * vr * E) :=
    mul_le_mul (by linarith only [hdb]) he (abs_nonneg _) (by positivity)
  have h3 : |d - D| * E ≤ 1 * vr * D * E := mul_le_mul_of_nonneg_right hd hE
  have h4 : 0 ≤ vr * (D * E) := mul_nonneg hvr0 (mul_nonneg hD hE)
  linarith only [h1, h2, h3, h4]

/-- **The argument of `acosh`**, `1 + 2^-23 ≤ x ≤ 2^12`. -/
theorem acn_arg {x : Binary32} (fx : Fin32 x) (hx1 : 1 + 1 / 2 ^ 23 ≤ val x)
    (hx2 : val x ≤ 2 ^ 12) :
    Fin32 (ahAcVN x) ∧ 1 / 2 ≤ val (ahAcVN x) ∧ val (ahAcVN x) ≤ 2 ^ 14 ∧
      |Real.log (val (ahAcVN x)) - Real.arcosh (val x)| ≤ 36 / 10 * (1 / 2 ^ 24) := by
  unfold ahAcVN
  obtain ⟨fo, vo⟩ := ahn_one
  set X := val x with hXd
  have hX0 : 0 < X := by linarith only [hx1]
  have hvr := vr_le
  have hvr0 := vr_nonneg
  have T : (2 : ℝ) ^ 26 ≤ 2 ^ (127 : ℤ) := by norm_num
  have s100 : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 23 := by norm_num
  -- `d = RN(x - 1)`, `e = RN(x + 1)`
  have fd : Fin32 (x - d32 Log2.wOne32) := sub_fin fx fo (by
    rw [vo, abs_of_pos (by linarith only [hx1])]; linarith only [hx2, T])
  have ed : |val (x - d32 Log2.wOne32) - (X - 1)| ≤ 1 * vr * (X - 1) := by
    rw [sub_val fd, vo]; exact rn_rel (by linarith only [hx1, s100])
  have fe : Fin32 (x + d32 Log2.wOne32) := add_fin fx fo (by
    rw [vo, abs_of_pos (by linarith only [hx1])]; linarith only [hx2, T])
  have ee : |val (x + d32 Log2.wOne32) - (X + 1)| ≤ 1 * vr * (X + 1) := by
    rw [add_val fe, vo]; exact rn_rel (by linarith only [hx1, s100])
  have hD1 : 1 / 2 ^ 23 ≤ X - 1 := by linarith only [hx1]
  have hXX : (X - 1) * (X + 1) ≤ 2 ^ 24 := by nlinarith only [hx2, hX0]
  have hXX1 : 1 / 2 ^ 22 ≤ (X - 1) * (X + 1) := by nlinarith only [hx1]
  have em0 := muln_rel (by linarith only [hD1]) (by linarith only [hX0]) ed ee
  obtain ⟨hma, hmb⟩ := rel_bounds32 (by linarith only [hXX1]) hvr0 hvr (by norm_num) em0
  -- `m = RN(d·e)`
  have fm : Fin32 ((x - d32 Log2.wOne32) * (x + d32 Log2.wOne32)) := mul_fin fd fe (by
    rw [abs_of_nonneg (by linarith only [hma, hXX1])]; linarith only [hmb, hXX, T])
  have em : |val ((x - d32 Log2.wOne32) * (x + d32 Log2.wOne32)) - (X - 1) * (X + 1)| ≤
      3001 / 1000 * vr * ((X - 1) * (X + 1)) := by
    rw [mul_val fm]
    refine rn_step32 (by linarith only [hXX1]) hvr0 hvr (by norm_num) (by norm_num) em0 (rel32 ?_)
    rw [abs_of_nonneg (by linarith only [hma, hXX1])]
    linarith only [hma, hXX1, show (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 22 / 2 by norm_num]
  obtain ⟨fS, eS⟩ := sqrtn_step fm (by
    have : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 22 := by norm_num
    linarith only [hXX1, this]) (by norm_num) (by norm_num) em
  have hS0 : 0 ≤ √((X - 1) * (X + 1)) := Real.sqrt_nonneg _
  have hSs2 : √((X - 1) * (X + 1)) ≤ 2 ^ 13 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith only [hXX]
  obtain ⟨fv, ev⟩ := sumn_step fx fS hX0.le (by linarith only [hx2]) hS0 hSs2
    (by linarith only [hx1, hS0]) (by norm_num) (by norm_num) eS
  set V := X + √((X - 1) * (X + 1))
  have hV : 0 < V := by linarith only [hX0, hS0]
  have hk : (3001 / 1000 / 2 + 101 / 100 + 101 / 100 : ℝ) ≤ 353 / 100 := by norm_num
  have ev' : |val (x + ExecFloat.Binary.sqrt ((x - d32 Log2.wOne32) * (x + d32 Log2.wOne32))) - V| ≤
      353 / 100 * vr * V := by
    have := mul_le_mul_of_nonneg_right hk (mul_nonneg hvr0 hV.le)
    linarith only [ev, this]
  obtain ⟨hva, hvb⟩ := rel_bounds32 hV.le hvr0 hvr (by norm_num) ev'
  have hV1 : 1 + 1 / 2 ^ 23 ≤ V := by linarith only [hx1, hS0]
  refine ⟨fv, by linarith only [hva, hV1, hX0], by linarith only [hvb, hx2, hSs2], ?_⟩
  have hl := logn_rel hV (mul_nonneg (by norm_num) hvr0) (by rw [vr_eq]; norm_num) ev'
  have har : Real.arcosh X = Real.log V := by
    rw [Real.arcosh, show X ^ 2 - 1 = (X - 1) * (X + 1) by ring]
  rw [har]
  have : 353 / 100 * vr * (1 + 2 * (353 / 100 * vr)) ≤ 36 / 10 * (1 / 2 ^ 24) := by
    rw [vr_eq]; norm_num
  linarith only [hl, this]

end Mathri.Asinh
