/-
The arguments of the log arms of the binary32 `asinhf_pN`, `acoshf_pN` and `atanhf_pN`
(`Mathri.Asinh.ahAsV`, `ahAcV`, `ahAtV`), with absolute errors in the logarithm
(`v = 2^-24 + 2^-50`, `Mathri.Asinh.vr`):

* `as_arg`: `v = RN(a + RN(√RN(a² + 1)))` is within `2.62v` of `a + √(a² + 1)`, relatively, so
  `log v` is within `2.7·2^-24` of `arsinh a`;
* `ac_arg`: the same for `x + √(x² - 1)` and `arcosh x`;
* `at_arg`: `RN(RN(1 + a)/RN(1 - a))` within `3.01v` of `(1 + a)/(1 - a)`, so `log v` within
  `3.1·2^-24` of `2·artanh a`;
* `log_rel`: a relative error `δ ≤ 1/2` moves `log` by at most `δ·(1 + 2δ)`.

And the combination of the kernel and an argument into a bound in ulps (`ah_comb`, `ah_ulp`,
`ah_odd`).
-/
module

public import Mathri.Asinh.F32.Pn.Fn
public import Mathri.Asinh.F32.P2.Ops
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Arcosh
public import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathri.F32.EFT
import Mathri.F32.Sign
import Mathri.Asinh.F32.P2.Arg

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A relative error `δ ≤ 1/2` moves `log` by at most `δ·(1 + 2δ)`. -/
private theorem log_rel {x X δ : ℝ} (hX : 0 < X) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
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

private theorem ah_one : Fin32 (d32 Log2.wOne32) ∧ val (d32 Log2.wOne32) = 1 := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := Log2.wOne32) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem ah_mone : Fin32 (d32 ahMOne) ∧ val (d32 ahMOne) = -1 := by
  obtain ⟨f, v⟩ := F32.of_decodes (w := ahMOne) (q := -1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- The sum `RN(x + S)` with `S` within `1.6v·s` of `s ≥ 0`, `x ≥ 0`: within `2.62v·(x + s)`. -/
private theorem sum_step {x S : Binary32} {s : ℝ} (fx : Fin32 x) (fS : Fin32 S) (hx0 : 0 ≤ val x)
    (hx : val x ≤ 2 ^ 13) (hs0 : 0 ≤ s) (hs : s ≤ 2 ^ 13) (hxs : 1 ≤ val x + s)
    (eS : |val S - s| ≤ 16 / 10 * vr * s) :
    Fin32 (x + S) ∧ |val (x + S) - (val x + s)| ≤ 262 / 100 * vr * (val x + s) := by
  have hvr := vr_le
  have hvr0 := vr_nonneg
  obtain ⟨hSa, hSb⟩ := rel_bounds32 hs0 hvr0 hvr (by norm_num) eS
  have T : (2 : ℝ) ^ 15 ≤ 2 ^ (127 : ℤ) := by norm_num
  have f := add_fin fx fS (by
    rw [abs_of_nonneg (by linarith only [hSa, hs0, hx0])]; linarith only [hSb, hs, hx, T])
  refine ⟨f, ?_⟩
  rw [add_val f]
  refine rn_step32 (k := 16 / 10) (by linarith only [hx0, hs0]) hvr0 hvr (by norm_num)
    (by norm_num) ?_ (rel32 ?_)
  · rw [show val x + val S - (val x + s) = val S - s by ring]
    have := mul_le_mul_of_nonneg_left (by linarith only [hx0] : s ≤ val x + s)
      (mul_nonneg (by norm_num) hvr0 : (0 : ℝ) ≤ 16 / 10 * vr)
    linarith only [eS, this]
  · rw [abs_of_nonneg (by linarith only [hSa, hs0, hx0])]
    have : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 := by norm_num
    nlinarith only [hSa, hs0, hx0, hxs, this]

/-- `RN(√t2)` with `t2` within `v·T`, `T ≥ 2^-30`: within `1.6v·√T`. -/
private theorem sqrt_step {t2 : Binary32} {T : ℝ} (ft : Fin32 t2) (hT : 1 / 2 ^ 30 ≤ T)
    (et : |val t2 - T| ≤ 1 * vr * T) :
    Fin32 (ExecFloat.Binary.sqrt t2) ∧ |val (ExecFloat.Binary.sqrt t2) - √T| ≤ 16 / 10 * vr * √T := by
  have hvr := vr_le
  have hvr0 := vr_nonneg
  obtain ⟨ht2a, -⟩ := rel_bounds32 (by linarith only [hT]) hvr0 hvr (by norm_num) et
  have ht20 : 0 ≤ val t2 := by linarith only [ht2a, hT]
  have es1 := sqrt_step32 (k' := 1 / 2 + 1 / 2 ^ 16) (by linarith only [hT]) hvr0 hvr
    (by norm_num) (by norm_num) (by norm_num) et
  have hsT : 1 / 2 ^ 15 ≤ √T := by
    rw [show (1 : ℝ) / 2 ^ 15 = √(1 / 2 ^ 30) by
      rw [show (1 : ℝ) / 2 ^ 30 = (1 / 2 ^ 15) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt hT
  obtain ⟨hs1a, -⟩ := rel_bounds32 (by linarith only [hsT]) hvr0 hvr (by norm_num) es1
  refine ⟨sqrt_fin ft ht20, ?_⟩
  rw [sqrt_val ft ht20]
  refine rn_step32 (by linarith only [hsT]) hvr0 hvr (by norm_num) (by norm_num) es1 ?_
  exact rel32 (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; linarith only [hs1a, hsT])

/-- **The argument of `asinh`**, `2^-12 ≤ a ≤ 2^12`. -/
theorem as_arg {a : Binary32} (fa : Fin32 a) (ha1 : 1 / 2 ^ 12 ≤ val a) (ha2 : val a ≤ 2 ^ 12) :
    Fin32 (ahAsV a) ∧ 1 / 2 ≤ val (ahAsV a) ∧ val (ahAsV a) ≤ 2 ^ 14 ∧
      |Real.log (val (ahAsV a)) - Real.arsinh (val a)| ≤ 27 / 10 * (1 / 2 ^ 24) := by
  unfold ahAsV
  obtain ⟨fo, vo⟩ := ah_one
  set A := val a with hAd
  have hA0 : 0 < A := by linarith only [ha1]
  have hvr := vr_le
  have hvr0 := vr_nonneg
  have T : (2 : ℝ) ^ 26 ≤ 2 ^ (127 : ℤ) := by norm_num
  have hAA : A * A ≤ 2 ^ 24 := by nlinarith only [ha2, hA0]
  have hAA0 : 0 ≤ A * A := mul_self_nonneg A
  have ft2 : Fin32 (ExecFloat.Binary.fma a a (d32 Log2.wOne32)) := fma_fin fa fa fo (by
    rw [vo, abs_of_nonneg (by linarith only [hAA0])]; linarith only [hAA, T])
  have et2 : |val (ExecFloat.Binary.fma a a (d32 Log2.wOne32)) - (A * A + 1)| ≤
      1 * vr * (A * A + 1) := by
    have h := rel32' (z := A * A + 1) (by linarith only [hAA0])
    rw [abs_of_pos (a := A * A + 1) (by linarith only [hAA0])] at h
    rw [fma_val ft2, vo, one_mul]; exact h
  obtain ⟨fS, eS⟩ := sqrt_step ft2 (by linarith only [hAA0]) et2
  have hS1 : 1 ≤ √(A * A + 1) := Real.one_le_sqrt.2 (by linarith only [hAA0])
  have hSs2 : √(A * A + 1) ≤ 2 ^ 13 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith only [hAA]
  obtain ⟨fv, ev⟩ := sum_step fa fS hA0.le (by linarith only [ha2]) (by linarith only [hS1]) hSs2
    (by linarith only [hS1, hA0]) eS
  have hV : 0 < A + √(A * A + 1) := by linarith only [hA0, hS1]
  obtain ⟨hva, hvb⟩ := rel_bounds32 hV.le hvr0 hvr (by norm_num) ev
  refine ⟨fv, by linarith only [hva, hS1, hA0], by linarith only [hvb, ha2, hSs2], ?_⟩
  have hl := log_rel hV (mul_nonneg (by norm_num) hvr0) (by rw [vr_eq]; norm_num) ev
  have har : Real.arsinh A = Real.log (A + √(A * A + 1)) := by
    rw [Real.arsinh, show 1 + A ^ 2 = A * A + 1 by ring]
  rw [har]
  have : 262 / 100 * vr * (1 + 2 * (262 / 100 * vr)) ≤ 27 / 10 * (1 / 2 ^ 24) := by
    rw [vr_eq]; norm_num
  linarith only [hl, this]

/-- **The argument of `acosh`**, `1 + 2^-23 ≤ x ≤ 2^12`. -/
theorem ac_arg {x : Binary32} (fx : Fin32 x) (hx1 : 1 + 1 / 2 ^ 23 ≤ val x)
    (hx2 : val x ≤ 2 ^ 12) :
    Fin32 (ahAcV x) ∧ 1 / 2 ≤ val (ahAcV x) ∧ val (ahAcV x) ≤ 2 ^ 14 ∧
      |Real.log (val (ahAcV x)) - Real.arcosh (val x)| ≤ 27 / 10 * (1 / 2 ^ 24) := by
  unfold ahAcV
  obtain ⟨fm, vm⟩ := ah_mone
  set X := val x with hXd
  have hX0 : 0 < X := by linarith only [hx1]
  have hvr := vr_le
  have hvr0 := vr_nonneg
  have T : (2 : ℝ) ^ 26 ≤ 2 ^ (127 : ℤ) := by norm_num
  have hXX : X * X ≤ 2 ^ 24 := by nlinarith only [hx2, hX0]
  have hXX1 : 1 / 2 ^ 22 ≤ X * X - 1 := by nlinarith only [hx1]
  have ft2 : Fin32 (ExecFloat.Binary.fma x x (d32 ahMOne)) := fma_fin fx fx fm (by
    rw [vm, abs_of_nonneg (by linarith only [hXX1])]; linarith only [hXX, T])
  have et2 : |val (ExecFloat.Binary.fma x x (d32 ahMOne)) - (X * X - 1)| ≤
      1 * vr * (X * X - 1) := by
    have h := rel32' (z := X * X - 1) (by
      have : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 22 := by norm_num
      linarith only [hXX1, this])
    rw [abs_of_pos (a := X * X - 1) (by linarith only [hXX1])] at h
    rw [fma_val ft2, vm, one_mul, show X * X + -1 = X * X - 1 by ring]; exact h
  obtain ⟨fS, eS⟩ := sqrt_step ft2 (by
    have : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 22 := by norm_num
    linarith only [hXX1, this]) et2
  have hS0 : 0 ≤ √(X * X - 1) := Real.sqrt_nonneg _
  have hSs2 : √(X * X - 1) ≤ 2 ^ 13 := by
    rw [Real.sqrt_le_left (by norm_num)]; linarith only [hXX]
  obtain ⟨fv, ev⟩ := sum_step fx fS hX0.le (by linarith only [hx2]) hS0 hSs2
    (by linarith only [hx1, hS0]) eS
  have hV : 0 < X + √(X * X - 1) := by linarith only [hX0, hS0]
  obtain ⟨hva, hvb⟩ := rel_bounds32 hV.le hvr0 hvr (by norm_num) ev
  have hV1 : 1 + 1 / 2 ^ 23 ≤ X + √(X * X - 1) := by linarith only [hx1, hS0]
  refine ⟨fv, by linarith only [hva, hV1, hX0], by linarith only [hvb, hx2, hSs2], ?_⟩
  have hl := log_rel hV (mul_nonneg (by norm_num) hvr0) (by rw [vr_eq]; norm_num) ev
  have har : Real.arcosh X = Real.log (X + √(X * X - 1)) := by
    rw [Real.arcosh, show X ^ 2 - 1 = X * X - 1 by ring]
  rw [har]
  have : 262 / 100 * vr * (1 + 2 * (262 / 100 * vr)) ≤ 27 / 10 * (1 / 2 ^ 24) := by
    rw [vr_eq]; norm_num
  linarith only [hl, this]

/-- **The argument of `atanh`**, `2^-12 ≤ a ≤ 1 - 2^-24`. -/
theorem at_arg {a : Binary32} (fa : Fin32 a) (ha1 : 1 / 2 ^ 12 ≤ val a)
    (ha2 : val a ≤ 1 - 1 / 2 ^ 24) :
    Fin32 (ahAtV a) ∧ 1 ≤ val (ahAtV a) ∧ val (ahAtV a) ≤ 2 ^ 26 ∧
      |Real.log (val (ahAtV a)) - 2 * Real.artanh (val a)| ≤ 31 / 10 * (1 / 2 ^ 24) := by
  unfold ahAtV
  obtain ⟨fo, vo⟩ := ah_one
  set A := val a with hAd
  have hA0 : 0 < A := by linarith only [ha1]
  have hvr := vr_le
  have hvr0 := vr_nonneg
  have T : (2 : ℝ) ^ 2 ≤ 2 ^ (127 : ℤ) := by norm_num
  have hs : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 24 := by norm_num
  -- `1 + a`, `1 - a`
  have fn : Fin32 (d32 Log2.wOne32 + a) := add_fin fo fa (by
    rw [vo, abs_of_pos (by linarith only [hA0])]; linarith only [ha2, T])
  have en : |val (d32 Log2.wOne32 + a) - (1 + A)| ≤ 1 * vr * (1 + A) := by
    rw [add_val fn, vo, one_mul]
    have := rel32' (z := 1 + A) (by linarith only [hA0, hs])
    rwa [abs_of_pos (by linarith only [hA0] : (0 : ℝ) < 1 + A)] at this
  have fd : Fin32 (d32 Log2.wOne32 - a) := sub_fin fo fa (by
    rw [vo, abs_of_pos (by linarith only [ha2])]; linarith only [hA0, T])
  have ed : |val (d32 Log2.wOne32 - a) - (1 - A)| ≤ 1 * vr * (1 - A) := by
    rw [sub_val fd, vo, one_mul]
    have := rel32' (z := 1 - A) (by linarith only [ha2, hs])
    rwa [abs_of_pos (by linarith only [ha2] : (0 : ℝ) < 1 - A)] at this
  obtain ⟨hda, -⟩ := rel_bounds32 (by linarith only [ha2]) hvr0 hvr (by norm_num) ed
  obtain ⟨-, hnb⟩ := rel_bounds32 (by linarith only [hA0]) hvr0 hvr (by norm_num) en
  have hD : 0 < 1 - A := by linarith only [ha2]
  have hd0 : 0 < val (d32 Log2.wOne32 - a) := by linarith only [hda, hD]
  have hQ := div_step32 (k1 := 1) (k2 := 1) (k' := 2 + 1 / 2 ^ 14) (by linarith only [hA0]) hD
    hvr0 hvr (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) en ed
  have hQ0 : 0 < (1 + A) / (1 - A) := div_pos (by linarith only [hA0]) hD
  have hQ1 : 1 ≤ (1 + A) / (1 - A) := by rw [le_div_iff₀ hD]; linarith only [hA0]
  have hQ2 : (1 + A) / (1 - A) ≤ 2 ^ 25 := by
    rw [div_le_iff₀ hD]; linarith only [ha2]
  obtain ⟨hqa, hqb⟩ := rel_bounds32 hQ0.le hvr0 hvr (by norm_num) hQ
  have fv : Fin32 ((d32 Log2.wOne32 + a) / (d32 Log2.wOne32 - a)) := div_fin32 fn fd hd0.ne' (by
    rw [abs_of_nonneg (by linarith only [hqa, hQ0])]
    have : (2 : ℝ) ^ 26 ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [hqb, hQ2, this])
  have ev : |val ((d32 Log2.wOne32 + a) / (d32 Log2.wOne32 - a)) - (1 + A) / (1 - A)| ≤
      301 / 100 * vr * ((1 + A) / (1 - A)) := by
    rw [div_val32 fd fv]
    refine rn_step32 hQ0.le hvr0 hvr (by norm_num) (by norm_num) hQ (rel32 ?_)
    rw [abs_of_nonneg (by linarith only [hqa, hQ0])]
    linarith only [hqa, hQ1, hs]
  obtain ⟨hva, hvb⟩ := rel_bounds32 hQ0.le hvr0 hvr (by norm_num) ev
  have hlow : 1 ≤ val ((d32 Log2.wOne32 + a) / (d32 Log2.wOne32 - a)) := by
    -- the rounding is monotone: `RN(1 + a) ≥ 1 ≥ RN(1 - a)`
    have hn1 : 1 ≤ val (d32 Log2.wOne32 + a) := by
      rw [add_val fn, vo]
      have := Mathri.Asinh.one_le_rn (X := 1 + A) (by linarith only [hA0])
      exact this
    have hd1 : val (d32 Log2.wOne32 - a) ≤ 1 := by
      rw [sub_val fd, vo]
      calc Model.roundAt fmt (1 - A) ≤ Model.roundAt fmt 1 :=
            Model.roundAt_mono fmt (by linarith only [hA0])
        _ = 1 := by simp
    rw [div_val32 fd fv]
    have h1 : 1 ≤ val (d32 Log2.wOne32 + a) / val (d32 Log2.wOne32 - a) := by
      rw [le_div_iff₀ hd0]; linarith only [hn1, hd1]
    exact one_le_rn h1
  refine ⟨fv, hlow, by linarith only [hvb, hQ2], ?_⟩
  have hl := log_rel hQ0 (mul_nonneg (by norm_num) hvr0) (by rw [vr_eq]; norm_num) ev
  have hat : 2 * Real.artanh A = Real.log ((1 + A) / (1 - A)) := by
    rw [Real.artanh_eq_half_log ⟨by linarith only [hA0], by linarith only [ha2]⟩]; ring
  rw [hat]
  have : 301 / 100 * vr * (1 + 2 * (301 / 100 * vr)) ≤ 31 / 10 * (1 / 2 ^ 24) := by
    rw [vr_eq]; norm_num
  linarith only [hl, this]

/-! ## Into ulps -/

/-- A relative bound `2^N·2^-24` is `2^N` ulp. -/
theorem ah_ulp {r F : ℝ} {N : ℕ} (h : |r - F| ≤ 2 ^ N * (1 / 2 ^ 24) * |F|) :
    |r - F| ≤ 2 ^ (N : ℤ) * ulp F := by
  have := ulp_ge F
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at this
  rw [zpow_natCast]
  have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ N)
  linarith only [h, h2]

/-- **The sign**: an odd `g`, `r` within `2^N·2^-24·g(|x|)` of `g(|x|) ≥ 0`. -/
theorem ah_odd {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x r : Binary32} {N : ℕ} (hx : Fin32 x)
    (hr : Fin32 r) (hg0 : 0 ≤ g (|val x|))
    (h : |val r - g (|val x|)| ≤ 2 ^ N * (1 / 2 ^ 24) * g (|val x|)) :
    Fin32 (sgnOr r (wordOf x)) ∧
      |val (sgnOr r (wordOf x)) - g (val x)| ≤ 2 ^ (N : ℤ) * ulp (g (val x)) := by
  obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
  rw [sgnOr_eq]
  split_ifs with hs
  · rw [abs_of_nonneg (hs0 hs)] at h hg0
    exact ⟨hr, ah_ulp (by rwa [abs_of_nonneg hg0])⟩
  · rw [abs_of_nonpos (hs1 (by omega)), hodd] at h hg0
    refine ⟨F32.neg_fin hr, ah_ulp ?_⟩
    rw [F32.val_neg hr, abs_of_nonpos (by linarith only [hg0] : g (val x) ≤ 0)]
    rw [show -val r - g (val x) = -(val r - -g (val x)) by ring, abs_neg]
    linarith only [h]

/-- **The log arm**: a kernel within `κ` of `L`, `L` within `c` of `F ≥ m > 0`: within
`(κ·(1 + c/m) + c/m)·F` of `F`. -/
theorem ah_comb {r L F κ c m : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m) (hF : m ≤ F)
    (hk : |r - L| ≤ κ * |L|) (hL : |L - F| ≤ c) :
    |r - F| ≤ (κ * (1 + c / m) + c / m) * F := by
  have hF0 : 0 < F := lt_of_lt_of_le hm hF
  have hc0 : 0 ≤ c := (abs_nonneg _).trans hL
  have hcm : c ≤ c / m * F := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hm]; exact mul_le_mul_of_nonneg_left hF hc0
  have hLF : |L| ≤ F + c := by
    have := abs_sub_abs_le_abs_sub L F; rw [abs_of_pos hF0] at this; linarith only [this, hL]
  have := abs_sub_le r L F
  have h2 : κ * |L| ≤ κ * (F + c / m * F) :=
    mul_le_mul_of_nonneg_left (by linarith only [hLF, hcm]) hκ
  nlinarith only [this, hk, hL, h2, hcm]

end Mathri.Asinh
