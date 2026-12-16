/-
The fast path of the binary64 `exp_p9` (`Mathri.Exp.efP9Fast`) against `e^x`: within `2^9` ulp on
finite `|x| < 700` (`efP9Fast_spec`), under the obligations of an instance (`Ef64P9Inst`): `p0`'s
(for `C3`), the reduction's constants, `exp2_p1`'s table and `C2`.

* `efP9Q_real`: `p = RN(z·q)`, `q = fma(z, fma(z, C3, C2), 1)`, is within `2^-61` of
  `z·(1 + c2·z + c3·z²)`.
* `efP9Approx`: that is within `2.42·10^-14` of `e^z - 1` for `|z| ≤ h = 0.0013541`. With
  `c2 = 1/2 + B/24`, `B = b·h²`, `b = 0.828`, the error is `(z⁴ - B·z²)/24` plus the Taylor terms
  of degree 5 and above, and `|z⁴ - B·z²| ≤ (1 - b)·h⁴` on `|z| ≤ h` (`efP9_quart`): a fifth of
  the `z⁴/24` that the cubic leaves out.
* `efP9_exp_near`: `e^z` is within `2.47·10^-14` of `e^zt` for the exact reduced argument
  `zt = x - n·log 2/256` (`|z - zt| ≤ 259072·7·2^-66`, `efP9_red`): `p` is within `480·2^-53` of
  `e^zt - 1`.
* With `R = zt/log 2`, `e^x = 2^(k + j/256 + R)` and `e^zt = 2^R`, the last step (`p9Fin`) gives
  `2^9` ulp.

`p9Fin` is `exp2_p1`'s last step (`Mathri.Exp2.p1Fin`, with `two_rpow_sub_one_small` and
`p9Fin_real`, private there) for a polynomial within `480·2^-53` of `2^R - 1` instead of `3·2^-56`:
for `t = 2^k·h`, `h` within `h·2^-53` of `2^(j/256)`, the final rounding is at most `2^(k-53)`
(plus `η ≤ 2^(k-55)`), the table `2^(k-52)`, the polynomial `960·2^(k-53)` (`A = 2^(j/256) ≤ 2`).
For `j ≥ 1`, `2^x ≥ 2^k` and its ulp is at least `2^(k-52)`; for `j = 0` the table is exact,
`2^x ≥ 2^(k-1)` and its ulp is at least `2^(k-53)`. Either way, under 482 ulp.
-/
module

public import Mathri.Exp.F64.P9.Red
public import Mathri.Exp.F64.Kernel
public import Mathri.Exp2.F64.P1.Kernel
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The value `C2` approximates: `1/2 + b·h²/24` for `b = 0.828`, `h = 0.0013541`. -/
def efP9C2 : ℚ := 1 / 2 + 828 / 1000 * (13541 / 10 ^ 7) ^ 2 / 24

/-- The obligations of an instance: `p0`'s (only `C3` is read here), the reduction's, the table's
and `C2`'s. -/
structure Ef64P9Inst (V : Ef64P9Words) (inv : ℚ) (M : ℕ) (c2 c3 : ℚ) : Prop where
  p0 : ∃ inv0 : ℚ, ∃ M0 : ℕ, ∃ l2l0 c4 : ℚ, Ef64Inst V.E inv0 M0 l2l0 c3 c4
  red : Ef64P9RedInst V inv M
  tab : p1TabOK V.T = true
  dec : decodes V.wC2 c2 = true
  c2 : |c2 - efP9C2| ≤ 1 / 2 ^ 53

/-! ## The last step -/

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
private theorem p9Fin_real {s h A p E V y g : ℝ} (hs : 0 < s) (h2 : h ≤ 1995 / 1000)
    (hA0 : 0 ≤ A) (hT : |h - A| ≤ h / 2 ^ 53)
    (hE : |E| ≤ 1 / 500) (hpE : |p - E| ≤ 480 / 2 ^ 53) (hV : V = s * h * (1 + p))
    (hy : |y - V| ≤ s / 2 ^ 53 + g) :
    |y - s * A * (1 + E)| ≤ s / 2 ^ 53 + g + s * |h - A| * (1 + 1 / 499) + s * (A * (480 / 2 ^ 53)) ∧
      |h - A| * (1 + 1 / 499) ≤ 2 / 2 ^ 53 := by
  have hp : |p| ≤ 1 / 499 := by have := abs_le_of_sub hpE; linarith only [this, hE]
  have hp1 : |1 + p| ≤ 1 + 1 / 499 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hp])
  have m1 : |(h - A) * (1 + p)| ≤ |h - A| * (1 + 1 / 499) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
  have m2 : |A * (p - E)| ≤ A * (480 / 2 ^ 53) := by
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
  have e2 : s * (|h - A| * (1 + 1 / 499) + A * (480 / 2 ^ 53)) =
      s * |h - A| * (1 + 1 / 499) + s * (A * (480 / 2 ^ 53)) := by ring
  linarith only [hy, m4, e2]

set_option maxHeartbeats 1000000 in
/-- **The last step**: `fma(t, p, t)` for `t = 2^k·h`, `h ≈ 2^(j/256)` and `p` within `480·2^-53`
of `2^R - 1`, within `2^9` ulp of `2^(k + j/256 + R)`. -/
theorem p9Fin {t p : Binary64} {k : ℤ} {j : ℕ} {h R : ℝ} (hk1 : -1020 ≤ k) (hk2 : k ≤ 1020)
    (hj : j < 256) (ft : Fin64 t) (hvt : val t = h * 2 ^ k) (h1 : 1 ≤ h) (h2 : h ≤ 1995 / 1000)
    (h0 : j = 0 → h = 1) (hT : |h - (2 : ℝ) ^ ((j : ℝ) / 256)| ≤ h / 2 ^ 53)
    (fp : Fin64 p) (hR : |R| ≤ 1 / 400) (hp : |val p - ((2 : ℝ) ^ R - 1)| ≤ 480 / 2 ^ 53) :
    Fin64 (ExecFloat.Binary.fma t p t) ∧
      |val (ExecFloat.Binary.fma t p t) - (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + R)| ≤
        2 ^ 9 * ulp ((2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + R)) := by
  set s : ℝ := 2 ^ k with hsd
  have hs : 0 < s := two_zpow_pos k
  set A := (2 : ℝ) ^ ((j : ℝ) / 256) with hAd
  have hjr : (j : ℝ) ≤ 255 := by exact_mod_cast (show j ≤ 255 by omega)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hA0 : 0 ≤ A := (Mathri.Real.two_rpow_pos _).le
  have hA2 : A ≤ 2 := by
    have := Mathri.Real.two_rpow_le (show (j : ℝ) / 256 ≤ 1 by
      rw [div_le_one (by norm_num)]; linarith only [hjr])
    rwa [Real.rpow_one] at this
  set E := (2 : ℝ) ^ R - 1 with hEd
  have hE := two_rpow_sub_one_small hR
  have hpa : |val p| ≤ 1 / 499 := by have := abs_le_of_sub hp; linarith only [this, hE]
  -- V = t·p + t
  set V := val t * val p + val t with hVd
  have hV : V = s * h * (1 + val p) := by rw [hVd, hvt]; ring
  have hhp : h * (1 + val p) ≤ 2 := by
    have := mul_le_mul h2 (show 1 + val p ≤ 1 + 1 / 499 by linarith only [(abs_le.1 hpa).2])
      (by linarith only [(abs_le.1 hpa).1]) (by norm_num)
    linarith only [this]
  have hhp0 : 0 ≤ h * (1 + val p) :=
    mul_nonneg (by linarith only [h1]) (by linarith only [(abs_le.1 hpa).1])
  have hVa : |V| ≤ 2 ^ (k + 1) := by
    rw [hV, zpow_add₀ (by norm_num), zpow_one, mul_assoc, abs_mul, abs_of_pos hs,
      abs_of_nonneg hhp0, ← hsd]
    exact mul_le_mul_of_nonneg_left hhp hs.le
  have hk1023 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
  have fy : Fin64 (ExecFloat.Binary.fma t p t) := fma_fin ft fp ft (hVa.trans hk1023)
  have hy0 : |val (ExecFloat.Binary.fma t p t) - V| ≤ 2 ^ (k - 53) + η := by
    rw [fma_val fy]; exact rnd_binade V k (by omega) hVa
  have e53 : (2 : ℝ) ^ (k - 53) = s / 2 ^ 53 := by
    rw [hsd, zpow_sub₀ (by norm_num)]; norm_num
  rw [e53] at hy0
  -- 2^x = s·A·(1 + E)
  have hX : (2 : ℝ) ^ ((k : ℝ) + (j : ℝ) / 256 + R) = s * A * (1 + E) := by
    rw [Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int, hEd]; ring
  have hη : η ≤ s / 2 ^ 55 := by
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (k - 55) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_sub₀ (by norm_num)] at this; norm_num at this ⊢; exact this
  obtain ⟨hmain, hT'⟩ := p9Fin_real hs h2 hA0 hT hE hp hV hy0
  refine ⟨fy, ?_⟩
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
    linarith only [hmain, hu, hη, hs]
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
    have m2 : s * (A * (480 / 2 ^ 53)) ≤ s * (2 * (480 / 2 ^ 53)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hA2 (by norm_num)) hs.le
    linarith only [hmain, hu, hη, m1, m2, hs]

/-! ## The polynomial -/

/-- The rounding error of `p = z·q`, `q = fma(z, fma(z, C3, C2), 1)`, on real numbers: each
hypothesis is one operation. -/
private theorem efP9Q_real {z c2 c3 a q p : ℝ} (hz : |z| ≤ 13541 / 10 ^ 7)
    (h2 : |c2| ≤ 501 / 1000) (h3 : |c3| ≤ 1 / 5)
    (ea : |a - (z * c3 + c2)| ≤ 1 / 9007199254740992 * |z * c3 + c2| + 1 / 2 ^ 200)
    (eq : |q - (z * a + 1)| ≤ 1 / 9007199254740992 * |z * a + 1| + 1 / 2 ^ 200)
    (ep : |p - z * q| ≤ 1 / 9007199254740992 * |z * q| + 1 / 2 ^ 200) :
    |p - z * (1 + c2 * z + c3 * z ^ 2)| ≤ 1 / 2 ^ 61 := by
  -- a
  have hA : |z * c3 + c2| ≤ 13541 / 10 ^ 7 * (1 / 5) + 501 / 1000 :=
    (abs_add_le _ _).trans (add_le_add (pm hz h3) h2)
  have ea' : |a - (z * c3 + c2)| ≤ 1 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hA (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ea, this]
  have ha : |a| ≤ 51 / 100 := by have := abs_le_of_sub ea'; linarith only [this, hA]
  -- q
  have hQ : |z * a + 1| ≤ 13541 / 10 ^ 7 * (51 / 100) + 1 :=
    (abs_add_le _ _).trans (add_le_add (pm hz ha) (by norm_num))
  have eq' : |q - (z * a + 1)| ≤ 1001 / 1000 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hQ (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [eq, this]
  have hq : |q| ≤ 1001 / 1000 := by have := abs_le_of_sub eq'; linarith only [this, hQ]
  -- p
  have hP : |z * q| ≤ 13541 / 10 ^ 7 * (1001 / 1000) := pm hz hq
  have ep' : |p - z * q| ≤ 136 / 100000 / 2 ^ 53 := by
    have := mul_le_mul_of_nonneg_left hP (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [ep, this]
  -- the chain
  have m1 := pm hz ea'
  have eQ : |q - (z * (z * c3 + c2) + 1)| ≤ 1001 / 1000 / 2 ^ 53 + 13541 / 10 ^ 7 * (1 / 2 ^ 53) := by
    have e : q - (z * (z * c3 + c2) + 1) = (q - (z * a + 1)) + z * (a - (z * c3 + c2)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (add_le_add eq' m1)
  have m2 := pm hz eQ
  have e : p - z * (1 + c2 * z + c3 * z ^ 2) =
      (p - z * q) + z * (q - (z * (z * c3 + c2) + 1)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [ep', m2]

/-- The quartic the economized `C2` leaves: `|z⁴ - B·z²| ≤ 0.172·h⁴` on `|z| ≤ h`, for
`B = 0.828·h²`. -/
private theorem efP9_quart {z : ℝ} (hz : |z| ≤ 13541 / 10 ^ 7) :
    |z ^ 4 - 828 / 1000 * (13541 / 10 ^ 7) ^ 2 * z ^ 2| ≤ 172 / 1000 * (13541 / 10 ^ 7) ^ 4 := by
  set H : ℝ := (13541 / 10 ^ 7) ^ 2 with hH
  have hv0 : 0 ≤ z ^ 2 := sq_nonneg z
  have hv1 : z ^ 2 ≤ H := by rw [hH, ← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have hH0 : 0 < H := by rw [hH]; norm_num
  have e4 : z ^ 4 = z ^ 2 * z ^ 2 := by ring
  have e4' : (13541 / 10 ^ 7 : ℝ) ^ 4 = H * H := by rw [hH]; ring
  rw [e4, e4', abs_le]
  constructor
  · -- (v - B/2)² ≥ 0
    nlinarith [sq_nonneg (z ^ 2 - 414 / 1000 * H)]
  · -- (v - H)(v + H - B) ≤ 0
    nlinarith [mul_nonneg (sub_nonneg.2 hv1) (by linarith : (0 : ℝ) ≤ z ^ 2 + H - 828 / 1000 * H)]

/-- **The approximation**: `z·(1 + c2·z + c3·z²)` against `e^z - 1`. -/
private theorem efP9Approx {z c2 c3 : ℝ} (hz : |z| ≤ 13541 / 10 ^ 7)
    (h2 : |c2 - (1 / 2 + 828 / 1000 * (13541 / 10 ^ 7) ^ 2 / 24)| ≤ 1 / 2 ^ 53)
    (h3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 50) :
    |z * (1 + c2 * z + c3 * z ^ 2) - (Real.exp z - 1)| ≤ 2414 / 10 ^ 17 := by
  have hT := Mathri.Real.exp_taylor5 (t := z) (hz.trans (by norm_num))
  have hQ := efP9_quart hz
  have p2 : |z| ^ 2 ≤ (13541 / 10 ^ 7) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hz 2
  have p3 : |z| ^ 3 ≤ (13541 / 10 ^ 7) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz 3
  have p5 : |z| ^ 5 ≤ (13541 / 10 ^ 7) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hz 5
  have p6 : |z| ^ 6 ≤ (13541 / 10 ^ 7) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hz 6
  set c2e : ℝ := 1 / 2 + 828 / 1000 * (13541 / 10 ^ 7) ^ 2 / 24 with hc2e
  have t2 : |z ^ 2 * (c2 - c2e)| ≤ (13541 / 10 ^ 7) ^ 2 * (1 / 2 ^ 53) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul p2 h2 (abs_nonneg _) (by positivity)
  have t3 : |z ^ 3 * (c3 - 1 / 6)| ≤ (13541 / 10 ^ 7) ^ 3 * (1 / 2 ^ 50) := by
    rw [abs_mul, abs_pow]; exact mul_le_mul p3 h3 (abs_nonneg _) (by positivity)
  have t4 : |(z ^ 4 - 828 / 1000 * (13541 / 10 ^ 7) ^ 2 * z ^ 2) / 24| ≤
      172 / 1000 * (13541 / 10 ^ 7) ^ 4 / 24 := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 24)]; linarith only [hQ]
  have t5 : |z ^ 5 / 120| ≤ (13541 / 10 ^ 7) ^ 5 / 120 := by
    rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 120)]; linarith only [p5]
  have t6 : |z| ^ 6 * (7 / 4320) ≤ (13541 / 10 ^ 7) ^ 6 * (7 / 4320) := by linarith only [p6]
  have e : z * (1 + c2 * z + c3 * z ^ 2) - (Real.exp z - 1) =
      z ^ 2 * (c2 - c2e) + z ^ 3 * (c3 - 1 / 6) -
        (z ^ 4 - 828 / 1000 * (13541 / 10 ^ 7) ^ 2 * z ^ 2) / 24 - z ^ 5 / 120 -
        (Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)) := by
    rw [hc2e]; ring
  rw [e]
  have a1 := abs_sub (z ^ 2 * (c2 - c2e) + z ^ 3 * (c3 - 1 / 6) -
    (z ^ 4 - 828 / 1000 * (13541 / 10 ^ 7) ^ 2 * z ^ 2) / 24 - z ^ 5 / 120)
    (Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120))
  have a2 := abs_sub (z ^ 2 * (c2 - c2e) + z ^ 3 * (c3 - 1 / 6) -
    (z ^ 4 - 828 / 1000 * (13541 / 10 ^ 7) ^ 2 * z ^ 2) / 24) (z ^ 5 / 120)
  have a3 := abs_sub (z ^ 2 * (c2 - c2e) + z ^ 3 * (c3 - 1 / 6))
    ((z ^ 4 - 828 / 1000 * (13541 / 10 ^ 7) ^ 2 * z ^ 2) / 24)
  have a4 := abs_add_le (z ^ 2 * (c2 - c2e)) (z ^ 3 * (c3 - 1 / 6))
  have hn : (13541 / 10 ^ 7 : ℝ) ^ 2 * (1 / 2 ^ 53) + (13541 / 10 ^ 7) ^ 3 * (1 / 2 ^ 50) +
      172 / 1000 * (13541 / 10 ^ 7) ^ 4 / 24 + (13541 / 10 ^ 7) ^ 5 / 120 +
      (13541 / 10 ^ 7) ^ 6 * (7 / 4320) ≤ 2414 / 10 ^ 17 := by norm_num
  linarith only [a1, a2, a3, a4, t2, t3, t4, t5, t6, hT, hn]

/-- `e^z` against `e^zt` for `z` within `259072·7·2^-66` of a small `zt`. -/
private theorem efP9_exp_near {z zt : ℝ} (hzt : |zt| ≤ 13540 / 10 ^ 7)
    (hd : |z - zt| ≤ 259072 * (7 / 2 ^ 66)) : |Real.exp z - Real.exp zt| ≤ 2465 / 10 ^ 17 := by
  have h1 := Real.abs_exp_sub_one_le (x := zt) (hzt.trans (by norm_num))
  have hE : Real.exp zt ≤ 10028 / 10000 := by linarith only [(abs_le.1 h1).2, hzt]
  have hd1 : |z - zt| ≤ 1 := hd.trans (by norm_num)
  have h3 := Real.abs_exp_sub_one_sub_id_le (x := z - zt) hd1
  have hsq : (z - zt) ^ 2 ≤ (259072 * (7 / 2 ^ 66)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd 2
  have h4 : |Real.exp (z - zt) - 1| ≤ 259072 * (7 / 2 ^ 66) + (259072 * (7 / 2 ^ 66)) ^ 2 := by
    have e : Real.exp (z - zt) - 1 = (Real.exp (z - zt) - 1 - (z - zt)) + (z - zt) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [h3, hsq, hd]
  have e : Real.exp z - Real.exp zt = Real.exp zt * (Real.exp (z - zt) - 1) := by
    rw [mul_sub, ← Real.exp_add]; ring_nf
  rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
  have := mul_le_mul hE h4 (abs_nonneg _) (by norm_num)
  have hn : (10028 / 10000 : ℝ) * (259072 * (7 / 2 ^ 66) + (259072 * (7 / 2 ^ 66)) ^ 2) ≤
      2465 / 10 ^ 17 := by norm_num
  linarith only [this, hn]

set_option maxHeartbeats 1000000 in
/-- **The polynomial**: `p = z·q` against `e^zt - 1`. -/
private theorem efP9Q_round {V : Ef64P9Words} {c2 c3 : ℚ}
    (hd2 : decodes V.wC2 c2 = true) (hd3 : decodes V.E.wC3 c3 = true)
    (hc2 : |c2 - efP9C2| ≤ 1 / 2 ^ 53) (hc3 : |c3 - 1 / 6| ≤ 1 / 2 ^ 50)
    {z : Binary64} (hzf : Fin64 z) (hz : |val z| ≤ 13541 / 10 ^ 7) {zt : ℝ}
    (hzt : |zt| ≤ 13540 / 10 ^ 7) (hd : |val z - zt| ≤ 259072 * (7 / 2 ^ 66)) :
    Fin64 (z * efP9Q V z) ∧ |val (z * efP9Q V z) - (Real.exp zt - 1)| ≤ 480 / 2 ^ 53 := by
  obtain ⟨f2, v2⟩ := of_decodes hd2
  obtain ⟨f3, v3⟩ := of_decodes hd3
  obtain ⟨f1, v1⟩ := wOne64_spec
  have r2 : |(c2 : ℝ) - (1 / 2 + 828 / 1000 * (13541 / 10 ^ 7) ^ 2 / 24)| ≤ 1 / 2 ^ 53 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; unfold efP9C2 at this; push_cast at this; exact this
  have r3 : |(c3 : ℝ) - 1 / 6| ≤ 1 / 2 ^ 50 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have a2 : |(c2 : ℝ)| ≤ 501 / 1000 := by
    have := abs_le_of_sub r2; norm_num at this ⊢; linarith only [this]
  have a3 : |(c3 : ℝ)| ≤ 1 / 5 := by have := abs_le_of_sub r3; norm_num at this ⊢; linarith only [this]
  have b1 : |val (d64 wOne64)| ≤ 1 := by rw [v1]; norm_num
  have b2 : |val (d64 V.wC2)| ≤ 501 / 1000 := by rw [v2]; exact a2
  have b3 : |val (d64 V.E.wC3)| ≤ 1 / 5 := by rw [v3]; exact a3
  have hz1 : |val z| ≤ 1 := hz.trans (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rn_fma hzf f3 f2 hz1 b3 b2 (by norm_num)
  obtain ⟨gq, eq, aq⟩ := rn_fma hzf ga f1 hz1 aa b1 (by norm_num)
  obtain ⟨gp, ep, -⟩ := rn_mul hzf gq hz1 aq (by norm_num)
  rw [v3, v2] at ea; rw [v1] at eq
  have hR : |val (z * efP9Q V z) - val z * (1 + c2 * val z + c3 * val z ^ 2)| ≤ 1 / 2 ^ 61 :=
    efP9Q_real hz a2 a3 (weaken_η ea) (weaken_η eq) (weaken_η ep)
  have hA := efP9Approx hz r2 r3
  have hN := efP9_exp_near hzt hd
  refine ⟨gp, ?_⟩
  have e : val (z * efP9Q V z) - (Real.exp zt - 1) =
      (val (z * efP9Q V z) - val z * (1 + c2 * val z + c3 * val z ^ 2)) +
        (val z * (1 + c2 * val z + c3 * val z ^ 2) - (Real.exp (val z) - 1)) +
        (Real.exp (val z) - Real.exp zt) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have hn : (1 : ℝ) / 2 ^ 61 + 2414 / 10 ^ 17 + 2465 / 10 ^ 17 ≤ 480 / 2 ^ 53 := by norm_num
  linarith only [hR, hA, hN, hn]

/-! ## The fast path -/

set_option maxHeartbeats 1000000 in
/-- **The fast path** is within `2^9` ulp of `e^x` on finite `|x| < 700`. -/
theorem efP9Fast_spec {V : Ef64P9Words} {inv : ℚ} {M : ℕ} {c2 c3 : ℚ}
    (hI : Ef64P9Inst V inv M c2 c3) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700) :
    Fin64 (efP9Fast V x) ∧
      |val (efP9Fast V x) - Real.exp (val x)| ≤ 2 ^ 9 * ulp (Real.exp (val x)) := by
  obtain ⟨inv0, M0, l2l0, c4, hI0⟩ := hI.p0
  have hdec := hI0.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨-, d3⟩, -⟩ := hdec
  obtain ⟨n, hn1, hn2, hzf, hzd, hzt, hmod⟩ := efP9_red hI.red hx hxa
  set s := ExecFloat.Binary.fma x (d64 V.wInv) (d64 wSH52) with hsd
  obtain ⟨k, j, hj, hn, hk1, hk2, ft, vt, h1, h2, h0, hTj⟩ :=
    p1T_spec hI.tab _ (toNatBits_lt64 s) n hn1 hn2 hmod
  set z := efP9Z V x s with hzd'
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Mathri.Real.log2_pos
  have hL1 : 6931 / 10000 < L := by have := Real.log_two_gt_d9; linarith only [this]
  set zt := val x - n * L / 256 with hztd
  have hz : |val z| ≤ 13541 / 10 ^ 7 := by
    have := abs_le_of_sub hzd; linarith only [this, hzt]
  obtain ⟨fp, hp⟩ := efP9Q_round hI.dec d3 hI.c2 hI0.c3 hzf hz hzt hzd
  -- R = zt/log 2
  set R := zt / L with hRd
  have hRL : R * L = zt := by rw [hRd]; field_simp
  have h2R : (2 : ℝ) ^ R = Real.exp zt := by rw [Mathri.Real.two_rpow_eq, hRL]
  have hR : |R| ≤ 1 / 400 := by
    rw [hRd, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    linarith only [hzt, hL1]
  rw [← h2R] at hp
  obtain ⟨fy, hy⟩ := p9Fin (by omega) (by omega) hj ft vt h1 h2 h0 hTj fp hR hp
  have hxe : (k : ℝ) + (j : ℝ) / 256 + R = val x / L := by
    have : (n : ℝ) = 256 * k + j := by rw [hn]; push_cast; ring
    rw [hRd, hztd, this]; field_simp; ring
  rw [hxe, ← Mathri.Real.exp_eq_two_rpow] at hy
  exact ⟨fy, hy⟩

end Mathri.Exp
