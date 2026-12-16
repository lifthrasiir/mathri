/-
The fast path of the binary64 `exp2_p1` (`Mathri.Exp2.p1Fast`) against `2^x`: within `2` ulp on
finite `|x| < 1012` (`p1Fast_spec`), under the obligations of an instance (`P1Inst`): `p0`'s
coefficient words, the table (`p1TabOK`) and the polynomial (`p1PolyOK`).

* `p1Q_round`: `p = RN(r·q)` with `q` the FMA Horner scheme is within `2^-60` of the exact
  polynomial, so within `3·2^-56` of `2^r - 1` with `p1Approx`.
* `p1T_spec`: `t = 2^k·T[j]` read off the word of `s` (shared with `exp_p1`).
* `p1Fin`, the last step (shared with `exp_p1`): `fma(t, p, t)` for `t = 2^k·h` with `h` within `h·2^-53` of `2^(j/256)`
  and `p` within `3·2^-56` of `2^R - 1` (`|R| ≤ 1/400`), against `2^(k + j/256 + R)`. The final
  rounding is at most `2^(k-53)` (`t·(1 + p) ≤ 2^(k+1)`), the table `2^(k-52)`, the polynomial
  `3·2^(k-55)`; for `j ≥ 1`, `2^x ≥ 2^k` and its ulp is at least `2^(k-52)`: `15/8` ulp. For
  `j = 0` the table is exact and `2^x ≥ 2^(k-1)`: `7/4` ulp. `p1Fin_of` takes any `y` within
  `2^(k-53) + 2^(k-60)` of `t·p + t`, for the last step without FMA
  (`Mathri.Exp2.F64.P1.NoFma.Kernel`).
-/
module

public import Mathri.Exp2.F64.P1.Red
public import Mathri.Exp2.F64.P1.Table
import Mathri.Exp2.F64.Err
public import Mathri.Exp2.F64.Spec
import Mathri.Sin.F64.Kernel
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations of an instance, with the values `c1 … c4` of the coefficient words. -/
structure P1Inst (W : E64Words) (T : List (BitVec 64)) (c1 c2 c3 c4 : ℚ) : Prop where
  dec : (decodes W.wC1 c1 && decodes W.wC2 c2 && decodes W.wC3 c3 && decodes W.wC4 c4) = true
  bnd : |c1| ≤ 6931472 / 10000000 ∧ |c2| ≤ 1 / 4 ∧ |c3| ≤ 1 / 16 ∧ |c4| ≤ 1 / 64
  tab : p1TabOK T = true
  poly : p1PolyOK c1 c2 c3 c4 = true

/-! ## The polynomial -/

/-- The rounding error of `p = r·q`, `q = fma(r, fma(r, fma(r, C4, C3), C2), C1)`, on real
numbers: each hypothesis is one operation. -/
private theorem p1Q_real {r c1 c2 c3 c4 a b q p : ℝ} (hr : |r| ≤ 1 / 512)
    (h1 : |c1| ≤ 6931472 / 10000000) (h2 : |c2| ≤ 1 / 4) (h3 : |c3| ≤ 1 / 16) (h4 : |c4| ≤ 1 / 64)
    (ea : |a - (r * c4 + c3)| ≤ 1 / 9007199254740992 * |r * c4 + c3| + 1 / 2 ^ 200)
    (eb : |b - (r * a + c2)| ≤ 1 / 9007199254740992 * |r * a + c2| + 1 / 2 ^ 200)
    (eq : |q - (r * b + c1)| ≤ 1 / 9007199254740992 * |r * b + c1| + 1 / 2 ^ 200)
    (ep : |p - r * q| ≤ 1 / 9007199254740992 * |r * q| + 1 / 2 ^ 200) :
    |p - r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3)| ≤ 1 / 2 ^ 60 := by
  -- a
  have hA : |r * c4 + c3| ≤ 1 / 512 * (1 / 64) + 1 / 16 :=
    (abs_add_le _ _).trans (add_le_add (pm hr h4) h3)
  have ea' : |a - (r * c4 + c3)| ≤ 1 / 2 ^ 56 := by
    have := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ea, this]
  have ha : |a| ≤ 1 / 15 := by have := abs_le_of_sub ea'; linarith only [this, hA]
  -- b
  have hB : |r * a + c2| ≤ 1 / 512 * (1 / 15) + 1 / 4 :=
    (abs_add_le _ _).trans (add_le_add (pm hr ha) h2)
  have eb' : |b - (r * a + c2)| ≤ 1 / 2 ^ 54 := by
    have := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [eb, this]
  have hb : |b| ≤ 1 / 3 := by have := abs_le_of_sub eb'; linarith only [this, hB]
  -- q
  have hQ : |r * b + c1| ≤ 1 / 512 * (1 / 3) + 6931472 / 10000000 :=
    (abs_add_le _ _).trans (add_le_add (pm hr hb) h1)
  have eq' : |q - (r * b + c1)| ≤ 7 / 10 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [eq, this]
  have hq : |q| ≤ 7 / 10 := by have := abs_le_of_sub eq'; linarith only [this, hQ]
  -- p
  have hP : |r * q| ≤ 1 / 512 * (7 / 10) := pm hr hq
  have ep' : |p - r * q| ≤ 71 / 100 / 2 ^ 62 := by
    have := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ep, this]
  -- the chain
  have m1 := pm hr ea'
  have eB : |b - (r * (r * c4 + c3) + c2)| ≤ 1 / 2 ^ 54 + 1 / 512 * (1 / 2 ^ 56) := by
    have e : b - (r * (r * c4 + c3) + c2) = (b - (r * a + c2)) + r * (a - (r * c4 + c3)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add eb' m1)
  have m2 := pm hr eB
  have eQ : |q - (r * (r * (r * c4 + c3) + c2) + c1)| ≤
      7 / 10 / 2 ^ 53 + 1 / 512 * (1 / 2 ^ 54 + 1 / 512 * (1 / 2 ^ 56)) := by
    have e : q - (r * (r * (r * c4 + c3) + c2) + c1) =
        (q - (r * b + c1)) + r * (b - (r * (r * c4 + c3) + c2)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add eq' m2)
  have m3 := pm hr eQ
  have e : p - r * (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) =
      (p - r * q) + r * (q - (r * (r * (r * c4 + c3) + c2) + c1)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [ep', m3]

set_option maxHeartbeats 1000000 in
/-- **The polynomial**: `p = r·q` against `2^r - 1`. -/
private theorem p1Q_round {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P1Inst W T c1 c2 c3 c4) {r : Binary64} (hrf : Fin64 r) (hr : |val r| ≤ 1 / 512) :
    Fin64 (r * p1Q W r) ∧ |val (r * p1Q W r) - ((2 : ℝ) ^ val r - 1)| ≤ 3 / 2 ^ 56 := by
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  have r1 : |(c1 : ℝ)| ≤ 6931472 / 10000000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r3 : |(c3 : ℝ)| ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ)| ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have b1 : |val (d64 W.wC1)| ≤ 6931472 / 10000000 := by rw [v1]; exact r1
  have b2 : |val (d64 W.wC2)| ≤ 1 / 4 := by rw [v2]; exact r2
  have b3 : |val (d64 W.wC3)| ≤ 1 / 16 := by rw [v3]; exact r3
  have b4 : |val (d64 W.wC4)| ≤ 1 / 64 := by rw [v4]; exact r4
  obtain ⟨ga, ea, aa⟩ := rn_fma hrf f4 f3 hr b4 b3 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rn_fma hrf ga f2 hr aa b2 (by norm_num)
  obtain ⟨gq, eq, aq⟩ := rn_fma hrf gb f1 hr ab b1 (by norm_num)
  obtain ⟨gp, ep, -⟩ := rn_mul hrf gq hr aq (by norm_num)
  rw [v4, v3] at ea; rw [v2] at eb; rw [v1] at eq
  have hR := p1Q_real hr r1 r2 r3 r4 (weaken_η ea) (weaken_η eb) (weaken_η eq) (weaken_η ep)
  have hA := p1Approx hI.poly hr
  refine ⟨gp, ?_⟩
  have e : val (r * p1Q W r) - ((2 : ℝ) ^ val r - 1) =
      (val (r * p1Q W r) - val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3)) +
        (val r * ((c1 : ℝ) + c2 * val r + c3 * val r ^ 2 + c4 * val r ^ 3) - ((2 : ℝ) ^ val r - 1)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  exact (add_le_add hR hA).trans (by norm_num)

/-! ## The last step -/

/-- `2^R - 1` for `|R| ≤ 1/400`. -/
private theorem two_rpow_sub_one_small {R : ℝ} (hR : |R| ≤ 1 / 400) : |(2 : ℝ) ^ R - 1| ≤ 1 / 500 := by
  rw [Mathri.Real.two_rpow_eq]
  have hl0 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hl1 : Real.log 2 < 7 / 10 := by
    have := Mathri.Real.ln2_mem.2
    have h' : (Mathri.Real.ln2Hi : ℝ) < 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith only [this, h']
  have ha : |R * Real.log 2| ≤ 7 / 4000 := by
    rw [abs_mul, abs_of_pos hl0]
    calc |R| * Real.log 2 ≤ 1 / 400 * (7 / 10) := mul_le_mul hR hl1.le hl0.le (by norm_num)
      _ = 7 / 4000 := by norm_num
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := R * Real.log 2) (ha.trans (by norm_num))
  have h2 : (R * Real.log 2) ^ 2 ≤ (7 / 4000) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have e : Real.exp (R * Real.log 2) - 1 = (Real.exp (R * Real.log 2) - 1 - R * Real.log 2) +
      R * Real.log 2 := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [h1, h2, ha]

/-- The last step on real numbers: `y = RN(V)`, `V = s·h·(1 + p)`, against `X = s·A·(1 + E)`, in
units of `s = 2^k`. -/
private theorem p1Fin_real {s h A p E V y g : ℝ} (hs : 0 < s) (h2 : h ≤ 1995 / 1000)
    (hA0 : 0 ≤ A) (hT : |h - A| ≤ h / 2 ^ 53)
    (hE : |E| ≤ 1 / 500) (hpE : |p - E| ≤ 3 / 2 ^ 56) (hV : V = s * h * (1 + p))
    (hy : |y - V| ≤ s / 2 ^ 53 + g) :
    |y - s * A * (1 + E)| ≤ s / 2 ^ 53 + g + s * |h - A| * (1 + 1 / 499) + s * (A * (3 / 2 ^ 56)) ∧
      |h - A| * (1 + 1 / 499) ≤ 2 / 2 ^ 53 := by
  have hp : |p| ≤ 1 / 499 := by have := abs_le_of_sub hpE; linarith only [this, hE]
  have hp1 : |1 + p| ≤ 1 + 1 / 499 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hp])
  have m1 : |(h - A) * (1 + p)| ≤ |h - A| * (1 + 1 / 499) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
  have m2 : |A * (p - E)| ≤ A * (3 / 2 ^ 56) := by
    rw [abs_mul, abs_of_nonneg hA0]; exact mul_le_mul_of_nonneg_left hpE hA0
  have e : y - s * A * (1 + E) = (y - V) + s * ((h - A) * (1 + p) + A * (p - E)) := by
    rw [hV]; ring
  have hT' : |h - A| * (1 + 1 / 499) ≤ 2 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_right hT (by norm_num : (0 : ℝ) ≤ 1 + 1 / 499)
    have h3 : h / 2 ^ 53 * (1 + 1 / 499) ≤ 2 / 2 ^ 53 := by
      rw [div_mul_eq_mul_div]; apply div_le_div_of_nonneg_right _ (by norm_num)
      linarith only [h2]
    linarith only [this, h3]
  refine ⟨?_, hT'⟩
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hs]
  have m3 := (abs_add_le ((h - A) * (1 + p)) (A * (p - E))).trans (add_le_add m1 m2)
  have m4 := mul_le_mul_of_nonneg_left m3 hs.le
  have e2 : s * (|h - A| * (1 + 1 / 499) + A * (3 / 2 ^ 56)) =
      s * |h - A| * (1 + 1 / 499) + s * (A * (3 / 2 ^ 56)) := by ring
  linarith only [hy, m4, e2]

/-- `t·(1 + p)` for `t = 2^k·h` and `p ≈ 2^R - 1`: at most `1.999·2^k`, with `|p| ≤ 1/499`. -/
theorem p1Fin_V {t p : Binary64} {k : ℤ} {h R : ℝ} (hvt : val t = h * 2 ^ k) (h1 : 1 ≤ h)
    (h2 : h ≤ 1995 / 1000) (hR : |R| ≤ 1 / 400)
    (hp : |val p - ((2 : ℝ) ^ R - 1)| ≤ 3 / 2 ^ 56) :
    |val p| ≤ 1 / 499 ∧ |val t * val p + val t| ≤ 1999 / 1000 * 2 ^ k := by
  have hs : 0 < (2 : ℝ) ^ k := two_zpow_pos k
  have hE := two_rpow_sub_one_small hR
  have hpa : |val p| ≤ 1 / 499 := by have := abs_le_of_sub hp; linarith only [this, hE]
  have hV : val t * val p + val t = 2 ^ k * (h * (1 + val p)) := by rw [hvt]; ring
  have hhp : h * (1 + val p) ≤ 1999 / 1000 := by
    have := mul_le_mul h2 (show 1 + val p ≤ 1 + 1 / 499 by linarith only [(abs_le.1 hpa).2])
      (by linarith only [(abs_le.1 hpa).1]) (by norm_num)
    linarith only [this]
  have hhp0 : 0 ≤ h * (1 + val p) :=
    mul_nonneg (by linarith only [h1]) (by linarith only [(abs_le.1 hpa).1])
  refine ⟨hpa, ?_⟩
  rw [hV, abs_mul, abs_of_pos hs, abs_of_nonneg hhp0, mul_comm]
  exact mul_le_mul_of_nonneg_right hhp hs.le

set_option maxHeartbeats 1000000 in
/-- **The last step**, for any `y` within `2^(k-53) + 2^(k-60)` of `V = t·p + t`, `t = 2^k·h`,
`h ≈ 2^(j/256)` and `p ≈ 2^R - 1`: within 2 ulp of `2^(k + j/256 + R)`. -/
theorem p1Fin_of {t p : Binary64} {y : ℝ} {k : ℤ} {j : ℕ} {h R : ℝ}
    (hj : j < 256) (hvt : val t = h * 2 ^ k) (h2 : h ≤ 1995 / 1000)
    (h0 : j = 0 → h = 1) (hT : |h - (2 : ℝ) ^ ((j : ℝ) / 256)| ≤ h / 2 ^ 53)
    (hR : |R| ≤ 1 / 400) (hp : |val p - ((2 : ℝ) ^ R - 1)| ≤ 3 / 2 ^ 56)
    (hy : |y - (val t * val p + val t)| ≤ 2 ^ k / 2 ^ 53 + 2 ^ k / 2 ^ 60) :
    |y - (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + R)| ≤
      2 * ulp ((2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + R)) := by
  set s : ℝ := 2 ^ k with hsd
  have hs : 0 < s := two_zpow_pos k
  set A := (2 : ℝ) ^ ((j : ℝ) / 256) with hAd
  have hjr : (j : ℝ) ≤ 255 := by exact_mod_cast (show j ≤ 255 by omega)
  have hA0 : 0 ≤ A := (Mathri.Real.two_rpow_pos _).le
  have hA2 : A ≤ 2 := by
    have := Mathri.Real.two_rpow_le (show (j : ℝ) / 256 ≤ 1 by
      rw [div_le_one (by norm_num)]; linarith only [hjr])
    rwa [Real.rpow_one] at this
  set E := (2 : ℝ) ^ R - 1 with hEd
  have hE := two_rpow_sub_one_small hR
  -- V = t·p + t
  set V := val t * val p + val t with hVd
  have hV : V = s * h * (1 + val p) := by rw [hVd, hvt]; ring
  -- 2^x = s·A·(1 + E)
  have hX : (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + R) = s * A * (1 + E) := by
    rw [Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int, hEd]; ring
  obtain ⟨hmain, hT'⟩ := p1Fin_real hs h2 hA0 hT hE hp hV hy
  rw [← hX] at hmain
  obtain ⟨hR1, -⟩ := abs_le.1 hR
  rcases Nat.eq_zero_or_pos j with hj0' | hjp
  · -- j = 0: the table is exact, `2^x ≥ 2^(k-1)`
    have hh := h0 hj0'
    have hA1 : A = 1 := by rw [hAd, hj0']; simp
    have hlow : (2 : ℝ) ^ (k - 1) ≤ |(2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + R)| := by
      rw [abs_of_pos (Mathri.Real.two_rpow_pos _)]
      exact zpow_two_rpow (by push_cast; rw [hj0']; push_cast; linarith only [hR1])
    have hu := ulp_ge_pow hlow
    have e : (2 : ℝ) ^ (k - 1 - 52) = s / 2 ^ 53 := by
      rw [hsd, zpow_sub₀ (by norm_num), zpow_sub₀ (by norm_num)]; norm_num; ring
    rw [e] at hu
    rw [hh, hA1, sub_self, abs_zero] at hmain
    linarith only [hmain, hu, hs]
  · -- j ≥ 1: `2^x ≥ 2^k`
    have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast hjp
    have hlow : (2 : ℝ) ^ k ≤ |(2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + R)| := by
      rw [abs_of_pos (Mathri.Real.two_rpow_pos _)]
      exact zpow_two_rpow (by linarith only [hR1, hj1])
    have hu := ulp_ge_pow hlow
    have e : (2 : ℝ) ^ (k - 52) = s / 2 ^ 52 := by
      rw [hsd, zpow_sub₀ (by norm_num)]; norm_num
    rw [e] at hu
    have m1 : s * |h - A| * (1 + 1 / 499) ≤ s * (2 / 2 ^ 53) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hT' hs.le
    have m2 : s * (A * (3 / 2 ^ 56)) ≤ s * (2 * (3 / 2 ^ 56)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA2 (by norm_num)) hs.le
    linarith only [hmain, hu, m1, m2, hs]

set_option maxHeartbeats 1000000 in
/-- **The last step**: `fma(t, p, t)` for `t = 2^k·h`, `h ≈ 2^(j/256)` and `p ≈ 2^R - 1`, within
2 ulp of `2^(k + j/256 + R)`. -/
theorem p1Fin {t p : Binary64} {k : ℤ} {j : ℕ} {h R : ℝ} (hk1 : -1012 ≤ k) (hk2 : k ≤ 1020)
    (hj : j < 256) (ft : Fin64 t) (hvt : val t = h * 2 ^ k) (h1 : 1 ≤ h) (h2 : h ≤ 1995 / 1000)
    (h0 : j = 0 → h = 1) (hT : |h - (2 : ℝ) ^ ((j : ℝ) / 256)| ≤ h / 2 ^ 53)
    (fp : Fin64 p) (hR : |R| ≤ 1 / 400) (hp : |val p - ((2 : ℝ) ^ R - 1)| ≤ 3 / 2 ^ 56) :
    Fin64 (ExecFloat.Binary.fma t p t) ∧
      |val (ExecFloat.Binary.fma t p t) - (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + R)| ≤
        2 * ulp ((2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + R)) := by
  obtain ⟨-, hVa'⟩ := p1Fin_V hvt h1 h2 hR hp
  have hVa : |val t * val p + val t| ≤ 2 ^ (k + 1) := by
    rw [zpow_add₀ (by norm_num), zpow_one]
    linarith only [hVa', two_zpow_pos k]
  have hk1023 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have fy : Fin64 (ExecFloat.Binary.fma t p t) := fma_fin ft fp ft (hVa.trans hk1023)
  have hy0 : |val (ExecFloat.Binary.fma t p t) - (val t * val p + val t)| ≤ 2 ^ (k - 53) + η := by
    rw [fma_val fy]; exact rnd_binade _ k (by omega) hVa
  refine ⟨fy, p1Fin_of hj hvt h2 h0 hT hR hp (hy0.trans ?_)⟩
  have e53 : (2 : ℝ) ^ (k - 53) = 2 ^ k / 2 ^ 53 := by rw [zpow_sub₀ (by norm_num)]; norm_num
  have hη : η ≤ 2 ^ k / 2 ^ 60 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (k - 60) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_sub₀ (by norm_num)] at this; norm_num at this ⊢; exact this
  rw [e53]; linarith only [hη]

/-! ## The fast path -/

set_option maxRecDepth 100000 in
/-- **The table entry scaled by the word**: for `n = 256·k + j` in the low bits of the word `w` of
`s`, `p1TF T w` is `2^k·T[j]`, with `T[j]` near `2^(j/256)`. -/
theorem p1T_spec {T : List (BitVec 64)} (htab : p1TabOK T = true) (w : ℕ) (hw : w < 2 ^ 64)
    (n : ℤ) (hn1 : -259072 ≤ n) (hn2 : n ≤ 259072)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) :
    ∃ k : ℤ, ∃ j : ℕ, j < 256 ∧ n = 256 * k + j ∧ -1012 ≤ k ∧ k ≤ 1012 ∧
      Fin64 (p1TF T (BitVec.ofNat 64 w)) ∧
      val (p1TF T (BitVec.ofNat 64 w)) = val (tabW T j) * 2 ^ k ∧
      1 ≤ val (tabW T j) ∧ val (tabW T j) ≤ 1995 / 1000 ∧ (j = 0 → val (tabW T j) = 1) ∧
      |val (tabW T j) - (2 : ℝ) ^ ((j : ℝ) / 256)| ≤ val (tabW T j) / 2 ^ 53 := by
  obtain ⟨k, j, hj, hn, hidx, hsc⟩ := p1_bits w hw n hmod
  obtain ⟨hlen, hT⟩ := p1Tab_spec htab
  obtain ⟨fh, h1, h2, h0, hTj⟩ := hT j hj
  have hk1 : -1012 ≤ k := by omega
  have hk2 : k ≤ 1012 := by omega
  have htw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (tabW T j)) = T.getD j 0 := by
    unfold tabW
    rw [toNatBits_ofNatBits_lt _ (BitVec.isLt _)]
    apply BitVec.eq_of_toNat_eq
    simp
  have ht : p1TF T (BitVec.ofNat 64 w) = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits (tabW T j)) + BitVec.ofInt 64 (k * 2 ^ 52)).toNat := by
    unfold p1TF; rw [hlen, hidx, hsc, htw]
  have hk0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hkp := two_zpow_pos k
  have hk3 : (2 : ℝ) * 2 ^ k < 2 ^ (1024 : ℤ) := by
    have : (2 : ℝ) ^ (k + 1) < 2 ^ (1024 : ℤ) := zpow_lt_zpow_right₀ (by norm_num) (by omega)
    rwa [zpow_add₀ (by norm_num), zpow_one, mul_comm] at this
  obtain ⟨ft, vt⟩ := scale_word fh k (le_trans m1022_le (by linarith only [h1]))
    (le_trans hk0 (le_mul_of_one_le_left hkp.le h1))
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by linarith only [h2]) hkp.le) hk3)
  rw [← ht] at ft vt
  exact ⟨k, j, hj, hn, hk1, hk2, ft, vt, h1, h2, h0, hTj⟩

set_option maxHeartbeats 1000000 in
/-- **The fast path** is within 2 ulp of `2^x` on finite `|x| < 1012`. -/
theorem p1Fast_spec {W : E64Words} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ}
    (hI : P1Inst W T c1 c2 c3 c4) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 1012) :
    Fin64 (p1Fast W T x) ∧
      |val (p1Fast W T x) - (2 : ℝ) ^ val x| ≤ 2 * ulp ((2 : ℝ) ^ val x) := by
  obtain ⟨n, hn1, hn2, hrf, hrv, hnX, hmod⟩ := p1_red hx hxa
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, vt, h1, h2, h0, hTj⟩ :=
    p1T_spec hI.tab _ (toNatBits_lt64 (x + d64 wSH44)) n hn1 hn2 hmod
  set r := x - (x + d64 wSH44 - d64 wSH44) with hrd
  -- p ≈ 2^r - 1
  have hr : |val r| ≤ 1 / 512 := by rw [hrv]; exact hnX
  obtain ⟨fp, hp⟩ := p1Q_round hI hrf hr
  obtain ⟨fy, hy⟩ := p1Fin (by omega) (by omega) hj ft vt h1 h2 h0 hTj fp
    (hr.trans (by norm_num)) hp
  have hxe : (k : ℝ) + (j : ℝ) / 256 + val r = val x := by
    have : (n : ℝ) = 256 * k + j := by rw [hn]; push_cast; ring
    rw [hrv, this]; ring
  rw [hxe] at hy
  exact ⟨fy, hy⟩

end Mathri.Exp2
