/-
The kernel of `mathri_log2f_cr` and `mathri_logf_cr` (one polynomial, `Mathri.Log2.lcpKerM`) in
any rounding mode `m`.

* The polynomial `q = w·(c1 + w·(c2 + … + w·c6))`, each operation within `U·|z| + H` of its exact
  value (`U = 2u = 2^-52`, `H = 2η`), is within `3U·|w| + 2H` of the real `P(w)`
  (`cpPoly_real`). With `P` within `2^-50·|w|` of `log2 (1 + w)` on `|w| ≤ 1/256` (`CPAcc`,
  checked in `Mathri.Log2.F32.CR.CellPoly.Poly`), the tail keeps the promise of
  `Mathri.Log2.L2TailOKM` with `A = 7·2^-52` (`cpTail_ok`), and the kernel is within
  `10.7·2^-52·|log2 x|` of `log2 x` near `1` and `2.4·2^-52·|log2 x|` elsewhere
  (`lcpKerM_err`, from `Mathri.Log2.l2KerGM_spec`).
* At a power of two `2^k` the kernel is exactly `k` (`lcpKerM_pow2`): `z = 1`, the interval around
  `1` (`R = 1`, `Lh = Ll = 0`), `w = 0`.
-/
module

public import Mathri.Log2.F32.CR.CellPoly.Fn
public import Mathri.Log2.F32.AnyMode.Kernel
import Mathri.Log2.F32.Kernel
import Mathri.Log2.F32.Red
import Mathri.Log2.F32.Table
import Mathri.F64.Err
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The coefficients of the polynomial, as rationals. -/
structure CPC where
  c1 : ℚ
  c2 : ℚ
  c3 : ℚ
  c4 : ℚ
  c5 : ℚ
  c6 : ℚ

/-- The real polynomial `w·(c1 + w·(c2 + … + w·c6))`. -/
def lcpPolyR (c : CPC) (w : ℝ) : ℝ :=
  w * (c.c1 + w * (c.c2 + w * (c.c3 + w * (c.c4 + w * (c.c5 + w * c.c6)))))

/-- The words decode to the coefficients, which are bounded. -/
structure CPInst (C : CPWords) (c : CPC) : Prop where
  dec : (decodes C.c1 c.c1 && decodes C.c2 c.c2 && decodes C.c3 c.c3 && decodes C.c4 c.c4 &&
    decodes C.c5 c.c5 && decodes C.c6 c.c6) = true
  bnd : |c.c1| ≤ 14427 / 10000 ∧ |c.c2| ≤ 73 / 100 ∧ |c.c3| ≤ 49 / 100 ∧ |c.c4| ≤ 37 / 100 ∧
    |c.c5| ≤ 3 / 10 ∧ |c.c6| ≤ 3 / 10

/-- The accuracy of the polynomial: within `2^-50·|w|` of `log2 (1 + w)` on `|w| ≤ 1/256`. -/
def CPAcc (c : CPC) : Prop :=
  ∀ w : ℝ, |w| ≤ 1 / 256 → |lcpPolyR c w - Real.logb 2 (1 + w)| ≤ 1 / 2 ^ 50 * |w|

/-- A table's entry `j`, as a real. -/
noncomputable def tabV (T : List (BitVec 64)) (j : ℕ) : ℝ :=
  val (ExecFloat.Binary.ofNatBits (T.getD j 0).toNat : Binary64)

/-- `w = z·R[j] - 1`. -/
noncomputable def lcpW (W : L2Words) (j : ℕ) (z : ℝ) : ℝ := z * tabV W.R j - 1

/-- The kernel's real result at the reduction `x = 2^k·z`, `z` in the interval `j`:
`Q = k + Lh[j] + Ll[j] + P(w)`. -/
noncomputable def lcpQ (W : L2Words) (c : CPC) (k : ℤ) (j : ℕ) (z : ℝ) : ℝ :=
  k + tabV W.Lh j + tabV W.Ll j + lcpPolyR c (lcpW W j z)

/-! ## On real numbers -/

private theorem h_mul {U H r a A m R e B : ℝ} (hU : 0 ≤ U) (hr : |r| ≤ R) (ha : |a - A| ≤ e)
    (hA : |A| ≤ B) (hm : |m - r * a| ≤ U * |r * a| + H) :
    |m - r * A| ≤ R * e + U * (R * (B + e)) + H := by
  have hR : 0 ≤ R := (abs_nonneg r).trans hr
  have h1 : |r * a - r * A| ≤ R * e := by
    rw [← mul_sub, abs_mul]; exact mul_le_mul hr ha (abs_nonneg _) hR
  have h2 : |r * a| ≤ R * (B + e) := by
    rw [abs_mul]
    have : |a| ≤ B + e := by
      have := abs_sub_abs_le_abs_sub a A; linarith only [this, ha, hA]
    exact mul_le_mul hr this (abs_nonneg _) hR
  have h3 : U * |r * a| ≤ U * (R * (B + e)) := mul_le_mul_of_nonneg_left h2 hU
  have e' : m - r * A = (m - r * a) + (r * a - r * A) := by ring
  rw [e']; refine (abs_add_le _ _).trans ?_; linarith only [hm, h1, h3]

private theorem h_add {U H c m M a e B : ℝ} (hU : 0 ≤ U) (hm : |m - M| ≤ e) (hcM : |c + M| ≤ B)
    (ha : |a - (c + m)| ≤ U * |c + m| + H) :
    |a - (c + M)| ≤ e + U * (B + e) + H := by
  have h2 : |c + m| ≤ B + e := by
    have e' : c + m = (c + M) + (m - M) := by ring
    rw [e']; exact (abs_add_le _ _).trans (by linarith only [hm, hcM])
  have h3 : U * |c + m| ≤ U * (B + e) := mul_le_mul_of_nonneg_left h2 hU
  have e' : a - (c + M) = (a - (c + m)) + (m - M) := by ring
  rw [e']; refine (abs_add_le _ _).trans ?_; linarith only [ha, hm, h3]

/-- The inner sum `c1 + w·(…)`, rounded at each step, within `1.452·U + 2H` of its real value,
which is at most `1.4456`. -/
private theorem cpInner_real {w c1 c2 c3 c4 c5 c6 m6 a5 m5 a4 m4 a3 m3 a2 m2 a1 H : ℝ}
    (hH : H ≤ 1 / 2 ^ 1000)
    (hw : |w| ≤ 1 / 256) (hc1 : |c1| ≤ 14427 / 10000) (hc2 : |c2| ≤ 73 / 100)
    (hc3 : |c3| ≤ 49 / 100) (hc4 : |c4| ≤ 37 / 100) (hc5 : |c5| ≤ 3 / 10) (hc6 : |c6| ≤ 3 / 10)
    (em6 : |m6 - w * c6| ≤ 1 / 2 ^ 52 * |w * c6| + H)
    (ea5 : |a5 - (c5 + m6)| ≤ 1 / 2 ^ 52 * |c5 + m6| + H)
    (em5 : |m5 - w * a5| ≤ 1 / 2 ^ 52 * |w * a5| + H)
    (ea4 : |a4 - (c4 + m5)| ≤ 1 / 2 ^ 52 * |c4 + m5| + H)
    (em4 : |m4 - w * a4| ≤ 1 / 2 ^ 52 * |w * a4| + H)
    (ea3 : |a3 - (c3 + m4)| ≤ 1 / 2 ^ 52 * |c3 + m4| + H)
    (em3 : |m3 - w * a3| ≤ 1 / 2 ^ 52 * |w * a3| + H)
    (ea2 : |a2 - (c2 + m3)| ≤ 1 / 2 ^ 52 * |c2 + m3| + H)
    (em2 : |m2 - w * a2| ≤ 1 / 2 ^ 52 * |w * a2| + H)
    (ea1 : |a1 - (c1 + m2)| ≤ 1 / 2 ^ 52 * |c1 + m2| + H) :
    |a1 - (c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * c6)))))| ≤ 1452 / 1000 / 2 ^ 52 + 2 * H ∧
      |c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * c6))))| ≤ 14456 / 10000 := by
  have hU : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  set P5 := c5 + w * c6 with hP5
  set P4 := c4 + w * P5 with hP4
  set P3 := c3 + w * P4 with hP3
  set P2 := c2 + w * P3 with hP2
  set P1 := c1 + w * P2 with hP1
  have b6 : |w * c6| ≤ 1 / 256 * (3 / 10) := pm hw hc6
  have b5 : |P5| ≤ 3 / 10 + 1 / 256 * (3 / 10) := (abs_add_le _ _).trans (by linarith only [hc5, b6])
  have b5' : |w * P5| ≤ 1 / 256 * (3 / 10 + 1 / 256 * (3 / 10)) := pm hw b5
  have b4 : |P4| ≤ 37 / 100 + 1 / 256 * (3 / 10 + 1 / 256 * (3 / 10)) :=
    (abs_add_le _ _).trans (by linarith only [hc4, b5'])
  have b4' := pm hw b4
  have b3 : |P3| ≤ 49 / 100 + 1 / 256 * (37 / 100 + 1 / 256 * (3 / 10 + 1 / 256 * (3 / 10))) :=
    (abs_add_le _ _).trans (by linarith only [hc3, b4'])
  have b3' := pm hw b3
  have b2 : |P2| ≤ 73 / 100 + 1 / 256 * (49 / 100 + 1 / 256 * (37 / 100 + 1 / 256 *
      (3 / 10 + 1 / 256 * (3 / 10)))) := (abs_add_le _ _).trans (by linarith only [hc2, b3'])
  have b2' := pm hw b2
  have b1 : |P1| ≤ 14427 / 10000 + 1 / 256 * (73 / 100 + 1 / 256 * (49 / 100 + 1 / 256 *
      (37 / 100 + 1 / 256 * (3 / 10 + 1 / 256 * (3 / 10))))) :=
    (abs_add_le _ _).trans (by linarith only [hc1, b2'])
  have s6 : |m6 - w * c6| ≤ 1 / 2 ^ 52 * (1 / 256 * (3 / 10)) + H := by
    have := mul_le_mul_of_nonneg_left b6 hU; linarith only [em6, this]
  have s5 := h_add hU s6 b5 ea5
  have s5' := h_mul hU hw s5 b5 em5
  have s4 := h_add hU s5' b4 ea4
  have s4' := h_mul hU hw s4 b4 em4
  have s3 := h_add hU s4' b3 ea3
  have s3' := h_mul hU hw s3 b3 em3
  have s2 := h_add hU s3' b2 ea2
  have s2' := h_mul hU hw s2 b2 em2
  have s1 := h_add hU s2' b1 ea1
  refine ⟨s1.trans ?_, b1.trans (by norm_num)⟩
  norm_num
  linarith only [hH]

/-- **The polynomial in any mode**: within `3U·|w| + 2H` of `P(w)`, and `|P(w)| ≤ 1.4456·|w|`. -/
theorem cpPoly_real {w c1 c2 c3 c4 c5 c6 m6 a5 m5 a4 m4 a3 m3 a2 m2 a1 q H : ℝ}
    (hH0 : 0 ≤ H) (hH : H ≤ 1 / 2 ^ 1000)
    (hw : |w| ≤ 1 / 256) (hc1 : |c1| ≤ 14427 / 10000) (hc2 : |c2| ≤ 73 / 100)
    (hc3 : |c3| ≤ 49 / 100) (hc4 : |c4| ≤ 37 / 100) (hc5 : |c5| ≤ 3 / 10) (hc6 : |c6| ≤ 3 / 10)
    (em6 : |m6 - w * c6| ≤ 1 / 2 ^ 52 * |w * c6| + H)
    (ea5 : |a5 - (c5 + m6)| ≤ 1 / 2 ^ 52 * |c5 + m6| + H)
    (em5 : |m5 - w * a5| ≤ 1 / 2 ^ 52 * |w * a5| + H)
    (ea4 : |a4 - (c4 + m5)| ≤ 1 / 2 ^ 52 * |c4 + m5| + H)
    (em4 : |m4 - w * a4| ≤ 1 / 2 ^ 52 * |w * a4| + H)
    (ea3 : |a3 - (c3 + m4)| ≤ 1 / 2 ^ 52 * |c3 + m4| + H)
    (em3 : |m3 - w * a3| ≤ 1 / 2 ^ 52 * |w * a3| + H)
    (ea2 : |a2 - (c2 + m3)| ≤ 1 / 2 ^ 52 * |c2 + m3| + H)
    (em2 : |m2 - w * a2| ≤ 1 / 2 ^ 52 * |w * a2| + H)
    (ea1 : |a1 - (c1 + m2)| ≤ 1 / 2 ^ 52 * |c1 + m2| + H)
    (eq : |q - w * a1| ≤ 1 / 2 ^ 52 * |w * a1| + H) :
    |q - w * (c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * c6)))))| ≤
        3 / 2 ^ 52 * |w| + 2 * H ∧
      |w * (c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * c6)))))| ≤ 14456 / 10000 * |w| := by
  obtain ⟨hi, hb⟩ := cpInner_real hH hw hc1 hc2 hc3 hc4 hc5 hc6 em6 ea5 em5 ea4 em4 ea3 em3
    ea2 em2 ea1
  set P1 := c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * c6))))
  have hU : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  have hW := abs_nonneg w
  have s := h_mul hU (le_refl |w|) hi hb eq
  refine ⟨s.trans ?_, by rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hb hW⟩
  have h1 : |w| * (2 * H) ≤ 1 / 256 * (2 * H) := mul_le_mul_of_nonneg_right hw (by positivity)
  have e1 : |w| * (1452 / 1000 / 2 ^ 52 + 2 * H) +
      1 / 2 ^ 52 * (|w| * (14456 / 10000 + (1452 / 1000 / 2 ^ 52 + 2 * H))) =
      |w| * (1452 / 1000 / 2 ^ 52 + 1 / 2 ^ 52 * (14456 / 10000 + 1452 / 1000 / 2 ^ 52)) +
        (1 + 1 / 2 ^ 52) * (|w| * (2 * H)) := by ring
  have h2 : |w| * (1452 / 1000 / 2 ^ 52 + 1 / 2 ^ 52 * (14456 / 10000 + 1452 / 1000 / 2 ^ 52)) ≤
      |w| * (3 / 2 ^ 52) := mul_le_mul_of_nonneg_left (by norm_num) hW
  have h3 : (1 + 1 / 2 ^ 52 : ℝ) * (|w| * (2 * H)) ≤ (1 + 1 / 2 ^ 52) * (1 / 256 * (2 * H)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  nlinarith only [e1, h2, h3, hH0]

/-- **The last two sums**, `t = q + Ll` and `y = s0 + t`, against `Q = s0 + Ll + P`. -/
theorem lcp_total {y s0 t q ll P W H : ℝ} (hH : H ≤ 1 / 2 ^ 1000)
    (hW : 0 ≤ W) (hP : |P| ≤ 14456 / 10000 * W)
    (hq : |q - P| ≤ 3 / 2 ^ 52 * W + 2 * H) (hll : |ll| ≤ 1 / 2 ^ 44)
    (et : |t - (q + ll)| ≤ 1 / 2 ^ 52 * |q + ll| + H)
    (ey : |y - (s0 + t)| ≤ 1 / 2 ^ 52 * |s0 + t| + H) :
    |y - (s0 + ll + P)| ≤ 1 / 2 ^ 52 * |s0 + ll + P| + 1 / 2 ^ 52 * (9 / 2 * W + 1 / 2 ^ 43) := by
  set Q := s0 + ll + P
  have hqll : |q + ll| ≤ 14456 / 10000 * W + (3 / 2 ^ 52 * W + 2 * H) + 1 / 2 ^ 44 := by
    have e : q + ll = P + (q - P) + ll := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [abs_add_le P (q - P), hP, hq, hll]
  have hU : (0 : ℝ) ≤ 1 / 2 ^ 52 := by positivity
  have hD1 : |t - (q + ll)| ≤
      1 / 2 ^ 52 * (14456 / 10000 * W + (3 / 2 ^ 52 * W + 2 * H) + 1 / 2 ^ 44) + H := by
    have := mul_le_mul_of_nonneg_left hqll hU
    linarith only [et, this]
  have hs : |s0 + t| ≤ |Q| + |t - (q + ll)| + |q - P| := by
    have e : s0 + t = Q + (t - (q + ll)) + (q - P) := by ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [abs_add_le Q (t - (q + ll))])
  have hy : |y - Q| ≤ |y - (s0 + t)| + |t - (q + ll)| + |q - P| := by
    have e : y - Q = (y - (s0 + t)) + (t - (q + ll)) + (q - P) := by ring
    rw [e]
    exact (abs_add_le _ _).trans (by linarith only [abs_add_le (y - (s0 + t)) (t - (q + ll))])
  have hs' := mul_le_mul_of_nonneg_left hs hU
  have hD1' := mul_le_mul_of_nonneg_left hD1 hU
  have hq' := mul_le_mul_of_nonneg_left hq hU
  linarith only [hy, ey, hs', hD1, hD1', hq, hq', hH, hW]

/-! ## The exact steps -/

/-- `w = z·R - 1`, exact in any mode. -/
private theorem lcp_wM (m : Mode) {Z RR : Binary64} {X z : ℝ} {k : ℤ} {r : ℚ} {nr : ℤ}
    (hx : F32.OnGrid X) (fZ : Fin64 Z) (vZ : val Z = z) (hzx : z * 2 ^ k = X) (hz7 : 7 / 10 ≤ z)
    (fR : Fin64 RR) (vR : val RR = r) (hr0 : (0 : ℝ) < r) (hnr : (r : ℝ) = nr / 2 ^ 28)
    (hwb' : |z * r - 1| ≤ 1 / 256) :
    Fin64 (sub64M m (mul64M m Z RR) (f64w wOne)) ∧
      val (sub64M m (mul64M m Z RR) (f64w wOne)) = z * r - 1 := by
  obtain ⟨N, hN⟩ := z_int hx hzx hz7
  have hzr0 : 0 < z * r := mul_pos (by linarith) hr0
  have hzr : z * r ≤ 257 / 256 := by linarith [(abs_le.1 hwb').2]
  have hNn : ((N * nr : ℤ) : ℝ) = z * r * 2 ^ 52 := by
    rw [hN, hnr]; push_cast; field_simp
  have h52 : (2 : ℝ) ^ (-52 : ℤ) * 2 ^ 52 = 1 := by norm_num
  have hgZR : OnGrid (val Z * val RR) := by
    rw [vZ, vR]
    have e : z * (r : ℝ) = ((N * nr : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
      rw [hNn, mul_assoc, mul_comm ((2 : ℝ) ^ 52), h52, mul_one]
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have : |((N * nr : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [hNn, abs_of_pos (by positivity)]
      have := mul_le_mul_of_nonneg_right hzr (by norm_num : (0 : ℝ) ≤ 2 ^ 52)
      linarith [show (257 : ℝ) / 256 * 2 ^ 52 < 2 ^ 53 by norm_num]
    exact_mod_cast this
  obtain ⟨hZRf, hZRv'⟩ := mulM_exact m fZ fR (by
    rw [vZ, vR, abs_of_pos hzr0]; exact hzr.trans (by norm_num)) hgZR
  have hZRv : val (mul64M m Z RR) = z * r := by rw [hZRv', vZ, vR]
  obtain ⟨fOne, vOne⟩ := of_decodes (w := wOne) (q := 1) (by decide +kernel)
  have hg : OnGrid (val (mul64M m Z RR) - val (f64w wOne)) := by
    rw [hZRv, vOne]; push_cast
    have e : z * (r : ℝ) - 1 = ((N * nr - 2 ^ 52 : ℤ) : ℝ) * 2 ^ (-52 : ℤ) := by
      have : ((N * nr - 2 ^ 52 : ℤ) : ℝ) = ((N * nr : ℤ) : ℝ) - 2 ^ 52 := by push_cast; ring
      rw [this, hNn, sub_mul, mul_assoc, mul_comm ((2 : ℝ) ^ 52), h52, mul_one]
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have : |((N * nr - 2 ^ 52 : ℤ) : ℝ)| < 2 ^ 53 := by
      have : ((N * nr - 2 ^ 52 : ℤ) : ℝ) = (z * r - 1) * 2 ^ 52 := by
        have h' : ((N * nr - 2 ^ 52 : ℤ) : ℝ) = ((N * nr : ℤ) : ℝ) - 2 ^ 52 := by push_cast; ring
        rw [h', hNn]; ring
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 52)]
      have : |z * r - 1| * 2 ^ 52 ≤ 1 / 256 * 2 ^ 52 :=
        mul_le_mul_of_nonneg_right hwb' (by norm_num)
      linarith [show (1 : ℝ) / 256 * 2 ^ 52 < 2 ^ 53 by norm_num]
    exact_mod_cast this
  obtain ⟨hWf, hWv⟩ := subM_exact m hZRf fOne (by
    rw [hZRv, vOne]; push_cast; exact hwb'.trans (by norm_num)) hg
  refine ⟨hWf, ?_⟩
  rw [hWv, hZRv, vOne]; push_cast; ring

private theorem cast_abs_le {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ c := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

set_option maxHeartbeats 1000000 in
/-- The tail of Horner's scheme in any mode, from `|w| ≤ 1/256`: the polynomial within
`3U·|w| + 4η` of `P(w)`, the sum `q + Ll`, and at `w = 0`, `q = 0`. -/
private theorem cpHorner_core (m : Mode) {C : CPWords} {c : CPC} (hI : CPInst C c)
    {w ll : Binary64} (hwf : Fin64 w) (hw : |val w| ≤ 1 / 256) (fll : Fin64 ll)
    (hll : |val ll| ≤ 1 / 2 ^ 44) :
    Fin64 (cpPolyM m C w) ∧ Fin64 (add64M m (cpPolyM m C w) ll) ∧
      |val (add64M m (cpPolyM m C w) ll)| ≤ 1 ∧
      |val (cpPolyM m C w) - lcpPolyR c (val w)| ≤ 3 / 2 ^ 52 * |val w| + 4 * η ∧
      |val (add64M m (cpPolyM m C w) ll) - (val (cpPolyM m C w) + val ll)| ≤
        2 * u * |val (cpPolyM m C w) + val ll| + 2 * η ∧
      (val w = 0 → val (cpPolyM m C w) = 0) ∧ |lcpPolyR c (val w)| ≤ 14456 / 10000 * |val w| := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  obtain ⟨f6, v6⟩ := of_decodes d6
  have r1 := cast_abs_le hc1
  have r2 := cast_abs_le hc2
  have r3 := cast_abs_le hc3
  have r4 := cast_abs_le hc4
  have r5 := cast_abs_le hc5
  have r6 := cast_abs_le hc6
  push_cast at r1 r2 r3 r4 r5 r6
  rw [← v1] at r1
  rw [← v2] at r2
  rw [← v3] at r3
  rw [← v4] at r4
  rw [← v5] at r5
  rw [← v6] at r6
  obtain ⟨g1, e1, a1⟩ := rm_mul m hwf f6 hw r6 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rm_add m f5 g1 r5 a1 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rm_mul m hwf g2 hw a2 (by norm_num)
  obtain ⟨g4, e4, a4⟩ := rm_add m f4 g3 r4 a3 (by norm_num)
  obtain ⟨g5, e5, a5⟩ := rm_mul m hwf g4 hw a4 (by norm_num)
  obtain ⟨g6, e6, a6⟩ := rm_add m f3 g5 r3 a5 (by norm_num)
  obtain ⟨g7, e7, a7⟩ := rm_mul m hwf g6 hw a6 (by norm_num)
  obtain ⟨g8, e8, a8⟩ := rm_add m f2 g7 r2 a7 (by norm_num)
  obtain ⟨g9, e9, a9⟩ := rm_mul m hwf g8 hw a8 (by norm_num)
  obtain ⟨g10, e10, a10⟩ := rm_add m f1 g9 r1 a9 (by norm_num)
  obtain ⟨g11, e11, -⟩ := rm_mul m hwf g10 hw a10 (by norm_num)
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have hH0 : (0 : ℝ) ≤ 2 * η := by positivity
  have hH : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  obtain ⟨hq, hP⟩ := cpPoly_real hH0 hH hw r1 r2 r3 r4 r5 r6 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11
  have hPd : lcpPolyR c (val w) = val w * (val (f64w C.c1) + val w * (val (f64w C.c2) +
      val w * (val (f64w C.c3) + val w * (val (f64w C.c4) + val w * (val (f64w C.c5) +
        val w * val (f64w C.c6)))))) := by
    rw [lcpPolyR, v1, v2, v3, v4, v5, v6]
  have hq' : |val (cpPolyM m C w) - lcpPolyR c (val w)| ≤ 3 / 2 ^ 52 * |val w| + 4 * η := by
    rw [hPd, show (4 : ℝ) * η = 2 * (2 * η) by ring]; exact hq
  have hP' : |lcpPolyR c (val w)| ≤ 14456 / 10000 * |val w| := by rw [hPd]; exact hP
  have hqa : |val (cpPolyM m C w)| ≤ 1 / 64 := by
    have h1 := abs_le_of_sub hq'
    have h2 : 14456 / 10000 * |val w| ≤ 14456 / 10000 * (1 / 256) :=
      mul_le_mul_of_nonneg_left hw (by norm_num)
    have h3 : 3 / 2 ^ 52 * |val w| ≤ 3 / 2 ^ 52 * (1 / 256) :=
      mul_le_mul_of_nonneg_left hw (by norm_num)
    have h4 : η ≤ 1 / 2 ^ 200 := η_le
    linarith only [h1, h2, h3, h4, hP']
  obtain ⟨gt, et, -⟩ := rm_add m g11 fll hqa hll (by norm_num)
  refine ⟨g11, gt, ?_, hq', et, fun hw0 => ?_, hP'⟩
  · have h1 := abs_le_of_sub et
    have h2 : |val (cpPolyM m C w) + val ll| ≤ 1 / 64 + 1 / 2 ^ 44 :=
      (abs_add_le _ _).trans (add_le_add hqa hll)
    have h3 : 2 * u * |val (cpPolyM m C w) + val ll| ≤ 1 / 2 ^ 40 :=
      (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by rw [hu]; norm_num)
    have h4 : η ≤ 1 / 2 ^ 200 := η_le
    exact h1.trans ((add_le_add h2 (add_le_add h3
      (mul_le_mul_of_nonneg_left h4 (by norm_num)))).trans (by norm_num))
  · obtain ⟨-, hv⟩ := mulM_exact m hwf g10 (by rw [hw0, zero_mul, abs_zero]; positivity)
      (by rw [hw0, zero_mul]; exact onGrid_zero)
    exact hv.trans (by rw [hw0, zero_mul])

/-- An FMA whose exact result is zero gives zero, in any mode. -/
private theorem fma_zero (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (h0 : val a * val b + val c = 0) : val (fma64M m a b c) = 0 := by
  have hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ) := by rw [h0, abs_zero]; positivity
  have hv : val (fma64M m a b c) = Model.roundAt fmt (val a * val b + val c) m := by
    unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal at *
    rw [ExecFloat.Binary.toModel_fma]
    exact (Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)).2
  rw [hv, h0]
  exact roundAtM_of_onGrid m onGrid_zero

/-- `x·y` against `X·Y`, from `x` within `ex` of `X` and `y` within `ey` of `Y`. -/
private theorem pert {x X y Y ex ey Xb yb : ℝ} (hx : |x - X| ≤ ex) (hy : |y - Y| ≤ ey)
    (hX : |X| ≤ Xb) (hyb : |y| ≤ yb) : |x * y - X * Y| ≤ ex * yb + Xb * ey := by
  rw [show x * y - X * Y = (x - X) * y + X * (y - Y) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul hx hyb (abs_nonneg _) ((abs_nonneg _).trans hx)
  · exact mul_le_mul hX hy (abs_nonneg _) ((abs_nonneg _).trans hX)

/-- One rounded step `r ≈ z` against the target `Z` of `z`. -/
private theorem rstep {r z Z e B H : ℝ} (hr : |r - z| ≤ 1 / 2 ^ 52 * |z| + H) (hz : |z - Z| ≤ e)
    (hZ : |Z| ≤ B) : |r - Z| ≤ 1 / 2 ^ 52 * (B + e) + H + e := by
  have h1 : |z| ≤ B + e := by have := abs_le_of_sub hz; linarith only [this, hZ]
  have h2 : 1 / 2 ^ 52 * |z| ≤ 1 / 2 ^ 52 * (B + e) := mul_le_mul_of_nonneg_left h1 (by norm_num)
  rw [show r - Z = (r - z) + (z - Z) by ring]
  exact (abs_add_le _ _).trans (by linarith only [hr, hz, h2])

/-- **Estrin's scheme with FMA** on real numbers: `h` within `2.9U + 6H` of
`P1 = c1 + w·(c2 + … + w·c6)`, which is at most `1.4456`. -/
theorem cpEstrin_real {w c1 c2 c3 c4 c5 c6 s a b c d h H : ℝ} (hH0 : 0 ≤ H)
    (hH : H ≤ 1 / 2 ^ 1000)
    (hw : |w| ≤ 1 / 256) (hc1 : |c1| ≤ 14427 / 10000) (hc2 : |c2| ≤ 73 / 100)
    (hc3 : |c3| ≤ 49 / 100) (hc4 : |c4| ≤ 37 / 100) (hc5 : |c5| ≤ 3 / 10) (hc6 : |c6| ≤ 3 / 10)
    (es : |s - w * w| ≤ 1 / 2 ^ 52 * |w * w| + H)
    (ea : |a - (w * c6 + c5)| ≤ 1 / 2 ^ 52 * |w * c6 + c5| + H)
    (eb : |b - (w * c4 + c3)| ≤ 1 / 2 ^ 52 * |w * c4 + c3| + H)
    (ec : |c - (s * a + b)| ≤ 1 / 2 ^ 52 * |s * a + b| + H)
    (ed : |d - (w * c2 + c1)| ≤ 1 / 2 ^ 52 * |w * c2 + c1| + H)
    (eh : |h - (s * c + d)| ≤ 1 / 2 ^ 52 * |s * c + d| + H) :
    |h - (c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * c6)))))| ≤ 29 / 10 / 2 ^ 52 + 6 * H ∧
      |c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * c6))))| ≤ 14456 / 10000 := by
  have hz : ∀ {x : ℝ}, |x - x| ≤ 0 := by intro x; rw [sub_self, abs_zero]
  -- the targets
  have hS : |w * w| ≤ 1 / 2 ^ 16 := (pm hw hw).trans (by norm_num)
  have hA : |w * c6 + c5| ≤ 302 / 1000 :=
    (abs_add_le _ _).trans (by linarith only [pm hw hc6, hc5])
  have hB : |w * c4 + c3| ≤ 4915 / 10000 :=
    (abs_add_le _ _).trans (by linarith only [pm hw hc4, hc3])
  have hD : |w * c2 + c1| ≤ 144556 / 100000 :=
    (abs_add_le _ _).trans (by linarith only [pm hw hc2, hc1])
  have hC : |w * w * (w * c6 + c5) + (w * c4 + c3)| ≤ 4916 / 10000 :=
    (abs_add_le _ _).trans (by linarith only [pm hS hA, hB])
  have hP : |w * w * (w * w * (w * c6 + c5) + (w * c4 + c3)) + (w * c2 + c1)| ≤ 14456 / 10000 :=
    (abs_add_le _ _).trans (by linarith only [pm hS hC, hD])
  have eP : c1 + w * (c2 + w * (c3 + w * (c4 + w * (c5 + w * c6)))) =
      w * w * (w * w * (w * c6 + c5) + (w * c4 + c3)) + (w * c2 + c1) := by ring
  rw [eP]
  refine ⟨?_, hP⟩
  -- the steps
  have es' := rstep es hz hS
  have ea' := rstep ea hz hA
  have eb' := rstep eb hz hB
  have ed' := rstep ed hz hD
  have has : |a| ≤ 31 / 100 := by
    have := abs_le_of_sub ea'; linarith only [this, hA, hH]
  have hss : |s| ≤ 1 / 2 ^ 15 := by
    have := abs_le_of_sub es'; linarith only [this, hS, hH]
  have hsa := pert es' ea' hS has
  have hzc : |s * a + b - (w * w * (w * c6 + c5) + (w * c4 + c3))| ≤
      (1 / 2 ^ 52 * (1 / 2 ^ 16 + 0) + H + 0) * (31 / 100) +
        1 / 2 ^ 16 * (1 / 2 ^ 52 * (302 / 1000 + 0) + H + 0) +
        (1 / 2 ^ 52 * (4915 / 10000 + 0) + H + 0) := by
    rw [show s * a + b - (w * w * (w * c6 + c5) + (w * c4 + c3)) =
      (s * a - w * w * (w * c6 + c5)) + (b - (w * c4 + c3)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hsa eb')
  have ec' := rstep ec hzc hC
  have hcs : |c| ≤ 1 / 2 := by
    have := abs_le_of_sub ec'; linarith only [this, hC, hH]
  have hsc := pert es' ec' hS hcs
  have hzh : |s * c + d - (w * w * (w * w * (w * c6 + c5) + (w * c4 + c3)) + (w * c2 + c1))| ≤
      (1 / 2 ^ 52 * (1 / 2 ^ 16 + 0) + H + 0) * (1 / 2) + 1 / 2 ^ 16 *
        (1 / 2 ^ 52 * (4916 / 10000 + ((1 / 2 ^ 52 * (1 / 2 ^ 16 + 0) + H + 0) * (31 / 100) +
          1 / 2 ^ 16 * (1 / 2 ^ 52 * (302 / 1000 + 0) + H + 0) +
          (1 / 2 ^ 52 * (4915 / 10000 + 0) + H + 0))) + H +
          ((1 / 2 ^ 52 * (1 / 2 ^ 16 + 0) + H + 0) * (31 / 100) +
            1 / 2 ^ 16 * (1 / 2 ^ 52 * (302 / 1000 + 0) + H + 0) +
            (1 / 2 ^ 52 * (4915 / 10000 + 0) + H + 0))) +
      (1 / 2 ^ 52 * (144556 / 100000 + 0) + H + 0) := by
    rw [show s * c + d - (w * w * (w * w * (w * c6 + c5) + (w * c4 + c3)) + (w * c2 + c1)) =
      (s * c - w * w * (w * w * (w * c6 + c5) + (w * c4 + c3))) + (d - (w * c2 + c1)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hsc ed')
  have eh' := rstep eh hzh hP
  linarith only [eh', hH, hH0]

/-- The tail of Estrin's scheme with FMA in any mode, from `|w| ≤ 1/256`: `q = w·h` within
`3U·|w| + 4η` of `P(w)`, and the tail one rounding of `q + Ll`. -/
private theorem cpEstrin_core (m : Mode) {C : CPWords} {c : CPC} (hI : CPInst C c)
    {w ll : Binary64} (hwf : Fin64 w) (hw : |val w| ≤ 1 / 256) (fll : Fin64 ll)
    (hll : |val ll| ≤ 1 / 2 ^ 44) :
    Fin64 (cpEstrinM m C w) ∧
      Fin64 (fma64M m w (cpEstrinM m C w) ll) ∧ |val (fma64M m w (cpEstrinM m C w) ll)| ≤ 1 ∧
      |val w * val (cpEstrinM m C w) - lcpPolyR c (val w)| ≤ 3 / 2 ^ 52 * |val w| + 4 * η ∧
      |val (fma64M m w (cpEstrinM m C w) ll) - (val w * val (cpEstrinM m C w) + val ll)| ≤
        2 * u * |val w * val (cpEstrinM m C w) + val ll| + 2 * η := by
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  obtain ⟨f6, v6⟩ := of_decodes d6
  have r1 := cast_abs_le hc1
  have r2 := cast_abs_le hc2
  have r3 := cast_abs_le hc3
  have r4 := cast_abs_le hc4
  have r5 := cast_abs_le hc5
  have r6 := cast_abs_le hc6
  push_cast at r1 r2 r3 r4 r5 r6
  rw [← v1] at r1
  rw [← v2] at r2
  rw [← v3] at r3
  rw [← v4] at r4
  rw [← v5] at r5
  rw [← v6] at r6
  obtain ⟨gs, es, as⟩ := rm_mul m hwf hwf hw hw (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rm_fma m hwf f6 f5 hw r6 r5 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rm_fma m hwf f4 f3 hw r4 r3 (by norm_num)
  obtain ⟨gc, ec, ac⟩ := rm_fma m gs ga gb as aa ab (by norm_num)
  obtain ⟨gd, ed, ad⟩ := rm_fma m hwf f2 f1 hw r2 r1 (by norm_num)
  obtain ⟨gh, eh, -⟩ := rm_fma m gs gc gd as ac ad (by norm_num)
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at es ea eb ec ed eh
  have hH0 : (0 : ℝ) ≤ 2 * η := by positivity
  have hH : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  obtain ⟨hh, -⟩ := cpEstrin_real hH0 hH hw r1 r2 r3 r4 r5 r6 es ea eb ec ed eh
  have hPd : lcpPolyR c (val w) = val w * (val (f64w C.c1) + val w * (val (f64w C.c2) +
      val w * (val (f64w C.c3) + val w * (val (f64w C.c4) + val w * (val (f64w C.c5) +
        val w * val (f64w C.c6)))))) := by
    rw [lcpPolyR, v1, v2, v3, v4, v5, v6]
  set h := cpEstrinM m C w with hhd
  have hq : |val w * val h - lcpPolyR c (val w)| ≤ 3 / 2 ^ 52 * |val w| + 4 * η := by
    rw [hPd, ← mul_sub, abs_mul]
    have h1 : |val w| * |val h - (val (f64w C.c1) + val w * (val (f64w C.c2) +
        val w * (val (f64w C.c3) + val w * (val (f64w C.c4) + val w * (val (f64w C.c5) +
          val w * val (f64w C.c6))))))| ≤ |val w| * (29 / 10 / 2 ^ 52 + 6 * (2 * η)) :=
      mul_le_mul_of_nonneg_left hh (abs_nonneg _)
    have h2 : |val w| * (6 * (2 * η)) ≤ 1 / 256 * (6 * (2 * η)) :=
      mul_le_mul_of_nonneg_right hw (by positivity)
    have h3 : (0 : ℝ) ≤ η := by positivity
    nlinarith only [h1, h2, h3, abs_nonneg (val w)]
  have hha : |val h| ≤ 2 := by
    have h1 : |val h| ≤ |val (f64w C.c1) + val w * (val (f64w C.c2) + val w * (val (f64w C.c3) +
        val w * (val (f64w C.c4) + val w * (val (f64w C.c5) + val w * val (f64w C.c6)))))| +
        (29 / 10 / 2 ^ 52 + 6 * (2 * η)) := abs_le_of_sub hh
    have h2 : |val (f64w C.c1) + val w * (val (f64w C.c2) + val w * (val (f64w C.c3) +
        val w * (val (f64w C.c4) + val w * (val (f64w C.c5) + val w * val (f64w C.c6)))))| ≤
        14456 / 10000 := (cpEstrin_real hH0 hH hw r1 r2 r3 r4 r5 r6 es ea eb ec ed eh).2
    linarith only [h1, h2, hH]
  obtain ⟨gt, et, -⟩ := rm_fma m hwf gh fll hw hha hll (by norm_num)
  refine ⟨gh, gt, ?_, hq, et⟩
  have hqa : |val w * val h| ≤ 1 / 128 := by
    rw [abs_mul]; exact (mul_le_mul hw hha (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h1 := abs_le_of_sub et
  have h2 : |val w * val h + val ll| ≤ 1 / 128 + 1 / 2 ^ 44 :=
    (abs_add_le _ _).trans (add_le_add hqa hll)
  have h3 : 2 * u * |val w * val h + val ll| ≤ 1 / 2 ^ 40 :=
    (mul_le_mul_of_nonneg_left h2 (by positivity)).trans (by rw [hu]; norm_num)
  have h4 : η ≤ 1 / 2 ^ 200 := η_le
  exact h1.trans ((add_le_add h2 (add_le_add h3
    (mul_le_mul_of_nonneg_left h4 (by norm_num)))).trans (by norm_num))

/-- **The tail in any mode**, either scheme, from `|w| ≤ 1/256`: a real `q` within `3U·|w| + 4η`
of `P(w)`, the tail one rounding of `q + Ll`, and `0` at `w = Ll = 0`. -/
theorem cpTail_core (m : Mode) {C : CPWords} {c : CPC} (hI : CPInst C c)
    {w ll : Binary64} (hwf : Fin64 w) (hw : |val w| ≤ 1 / 256) (fll : Fin64 ll)
    (hll : |val ll| ≤ 1 / 2 ^ 44) :
    Fin64 (cpTailM m C w ll) ∧ |val (cpTailM m C w ll)| ≤ 1 ∧
      (∃ q : ℝ, |q - lcpPolyR c (val w)| ≤ 3 / 2 ^ 52 * |val w| + 4 * η ∧
        |val (cpTailM m C w ll) - (q + val ll)| ≤ 2 * u * |q + val ll| + 2 * η) ∧
      (val w = 0 → val ll = 0 → val (cpTailM m C w ll) = 0) ∧
      |lcpPolyR c (val w)| ≤ 14456 / 10000 * |val w| := by
  obtain ⟨gq, gt, ht1, hq, et, hq0, hP⟩ := cpHorner_core m hI hwf hw fll hll
  unfold cpTailM
  cases hf : C.fma
  · simp only [Bool.false_eq_true, ite_false]
    refine ⟨gt, ht1, ⟨_, hq, et⟩, fun hw0 hl0 => ?_, hP⟩
    obtain ⟨-, hv⟩ := addM_exact m gq fll (by rw [hq0 hw0, hl0, add_zero, abs_zero]; positivity)
      (by rw [hq0 hw0, hl0, add_zero]; exact onGrid_zero)
    rw [hv, hq0 hw0, hl0, add_zero]
  · simp only [ite_true]
    obtain ⟨gh, gt', ht1', hq', et'⟩ := cpEstrin_core m hI hwf hw fll hll
    refine ⟨gt', ht1', ⟨_, hq', et'⟩, fun hw0 hl0 => fma_zero m hwf gh fll ?_, hP⟩
    rw [hw0, hl0, zero_mul, add_zero]

/-- **The tail keeps the promise of the kernel** with `A = 7·2^-52`. -/
theorem cpTail_ok (m : Mode) {C : CPWords} {c : CPC} (hI : CPInst C c) (hacc : CPAcc c) :
    L2TailOKM (cpTailM m C) (7 / 2 ^ 52) := by
  intro w ll hwf hw fll hll
  obtain ⟨gt, ht1, ⟨q, hq, et⟩, -, -⟩ := cpTail_core m hI hwf hw fll hll
  refine ⟨gt, ht1, q, ?_, et⟩
  have h1 := hacc (val w) hw
  have e : q - Real.logb 2 (1 + val w) =
      (q - lcpPolyR c (val w)) + (lcpPolyR c (val w) - Real.logb 2 (1 + val w)) := by
    ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [hq, h1]

/-- **The kernel in any mode**, against `log2 x`. -/
theorem lcpKerM_err (m : Mode) {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true)
    {C : CPWords} {c : CPC} (hI : CPInst C c) (hacc : CPAcc c) {x : Binary32}
    (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    Fin64 (lcpKerM m W C x) ∧
      |val (lcpKerM m W C x) - Real.logb 2 (F32.val x)| ≤
        (if |F32.val x - 1| < 1 / 32 then 107 / 10 / 2 ^ 52 else 19 / 8 / 2 ^ 52) *
          |Real.logb 2 (F32.val x)| + 16 * η := by
  obtain ⟨hf, he⟩ := l2KerGM_spec m htab (by positivity) (by norm_num) (cpTail_ok m hI hacc) hx hpos
  refine ⟨hf, he.trans ?_⟩
  have hu : u = 1 / 2 ^ 53 := by norm_num
  gcongr
  split_ifs <;> (rw [hu]; norm_num)

set_option maxHeartbeats 1000000 in
/-- **At a power of two** `x = 2^k`, the kernel is `k` in every mode. -/
theorem lcpKerM_pow2 (m : Mode) {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true)
    {C : CPWords} {c : CPC} (hI : CPInst C c) {x : Binary32} (hx : F32.Fin32 x) {n : ℤ}
    (hn : F32.val x = 2 ^ n) :
    Fin64 (lcpKerM m W C x) ∧ val (lcpKerM m W C x) = n := by
  have hpos : 0 < F32.val x := by rw [hn]; positivity
  set X := F32.val x with hXd
  obtain ⟨k, j, zw, hk1, hk2, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l2_red hx hpos
  rw [← hXd] at hzx
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2Tab_spec htab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, -, ⟨nr, hnr⟩, -, -, hll, hwb, -, hone, hother⟩ := l2Entry_spec hE
  set ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x)) with hixd
  set kk := (ix + wAdd) >>> 52 with hkkd
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l2Tab T ((ix + wAdd) >>> 45) = ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l2Tab; rw [hTl, hjj]
  set RR : Binary64 := ExecFloat.Binary.ofNatBits (W.R.getD j 0).toNat with hRRd
  set LH : Binary64 := ExecFloat.Binary.ofNatBits (W.Lh.getD j 0).toNat with hLHd
  set LL : Binary64 := ExecFloat.Binary.ofNatBits (W.Ll.getD j 0).toNat with hLLd
  set Z : Binary64 := ExecFloat.Binary.ofNatBits zw with hZd
  have hK : lcpKerM m W C x = add64M m (add64M m (sub64M m (cvt64M m kk) (f64w w1024)) LH)
      (cpTailM m C (sub64M m (mul64M m Z RR) (f64w wOne)) LL) := by
    unfold lcpKerM l2KerGM; rw [extM_eq m hx]; dsimp only
    rw [hTab _ hRl, hTab _ hLhl, hTab _ hLll, hzw]
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  set z := wordAbs zw with hzd
  have hzlo : (zLo j : ℝ) ≤ z := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [hzd, show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : z ≤ (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz14 : z ≤ 141 / 100 := hzhi.trans zh141
  -- `z = 2^(n-k)` lies in `[0.7, 1.41]`: `z = 1` and `k = n`
  have hzn : z = 2 ^ (n - k) := by
    rw [zpow_sub₀ (by norm_num), ← hn, ← hzx]; field_simp
  have hnk : n - k = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have : (2 : ℝ) ^ (n - k) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this; linarith
    · have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ (n - k) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at this; linarith
  have hz1' : z = 1 := by rw [hzn, hnk, zpow_zero]
  have hj1 : j = iOne := by
    by_contra hne
    have := (hother hne z hzlo hzhi).2
    rw [hz1', sub_self, abs_zero] at this; norm_num at this
  obtain ⟨hr1, hlh0, hll0⟩ := hone hj1
  -- the exact steps
  have hkn : kk.toNat < 2 ^ 53 := by omega
  obtain ⟨fkd, vkd⟩ := cvt64M_small m hkn
  have vkd' : val (cvt64M m kk) = (k : ℝ) + 1024 := by rw [vkd]; exact_mod_cast hkk
  obtain ⟨f1024, v1024⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  have hk150 : |(k : ℝ)| ≤ 150 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
  have hkd : val (cvt64M m kk) - val (f64w w1024) = k := by
    rw [vkd', v1024]; push_cast; ring
  have hkg : OnGrid (k : ℝ) := onGrid_int k (by rw [abs_lt]; constructor <;> omega)
  obtain ⟨hkf, hkv'⟩ := subM_exact m fkd f1024 (by rw [hkd]; exact hk150.trans (by norm_num))
    (by rw [hkd]; exact hkg)
  have hkv : val (sub64M m (cvt64M m kk) (f64w w1024)) = k := hkv'.trans hkd
  have vLh0 : val LH = 0 := by rw [vLh, hlh0]; simp
  have vLl0 : val LL = 0 := by rw [vLl, hll0]; simp
  obtain ⟨hs0f, hs0v'⟩ := addM_exact m hkf fLh (by
    rw [hkv, vLh0, add_zero]; exact hk150.trans (by norm_num)) (by rw [hkv, vLh0, add_zero]; exact hkg)
  have hs0v : val (add64M m (sub64M m (cvt64M m kk) (f64w w1024)) LH) = k := by
    rw [hs0v', hkv, vLh0, add_zero]
  have hwb' : |z * r - 1| ≤ 1 / 256 := hwb z hzlo hzhi
  obtain ⟨hWf, hWv⟩ := lcp_wM m (F32.onGrid_val hx) fZ vZ hzx hz7 fR vR hr0 hnr hwb'
  have hw0 : val (sub64M m (mul64M m Z RR) (f64w wOne)) = 0 := by rw [hWv, hz1', hr1]; norm_num
  have hw256 : |val (sub64M m (mul64M m Z RR) (f64w wOne))| ≤ 1 / 256 := by
    rw [hw0, abs_zero]; norm_num
  have hll' : |val LL| ≤ 1 / 2 ^ 44 := by rw [vLl0, abs_zero]; positivity
  obtain ⟨gt', -, -, hq0, -⟩ := cpTail_core m hI hWf hw256 fLl hll'
  have vt0 : val (cpTailM m C (sub64M m (mul64M m Z RR) (f64w wOne)) LL) = 0 := hq0 hw0 vLl0
  obtain ⟨fy, vy⟩ := addM_exact m hs0f gt' (by rw [hs0v, vt0, add_zero]; exact hk150.trans (by norm_num))
    (by rw [hs0v, vt0, add_zero]; exact hkg)
  rw [hK]
  refine ⟨fy, ?_⟩
  rw [vy, hs0v, vt0, add_zero]
  have : (n : ℤ) = k := by omega
  rw [this]

set_option maxHeartbeats 1000000 in
/-- **The kernel in any mode against its real result** `Q`: the reduction `x = 2^k·z` with `z`
in the interval `j`, and `|y - Q| ≤ 2^-52·|Q| + 2^-52·(9/2·|w| + 2^-43)`. -/
theorem lcpKerM_Q (m : Mode) {W : L2Words} (htab : l2TabOK W.R W.Lh W.Ll = true)
    {C : CPWords} {c : CPC} (hI : CPInst C c) {x : Binary32} (hx : F32.Fin32 x)
    (hpos : 0 < F32.val x) :
    ∃ (k : ℤ) (j : ℕ) (z : ℝ), j < 128 ∧ (zLo j : ℝ) ≤ z ∧ z < zHi j ∧
      z * 2 ^ k = F32.val x ∧ |lcpW W j z| ≤ 1 / 256 ∧
      |val (lcpKerM m W C x) - lcpQ W c k j z| ≤
        1 / 2 ^ 52 * |lcpQ W c k j z| + 1 / 2 ^ 52 * (9 / 2 * |lcpW W j z| + 1 / 2 ^ 43) := by
  set X := F32.val x with hXd
  obtain ⟨k, j, zw, hk1, hk2, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l2_red hx hpos
  rw [← hXd] at hzx
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2Tab_spec htab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, -, hr0, -, ⟨nr, hnr⟩, ⟨nl, hnl⟩, hlh, hll, hwb, -, -, -⟩ := l2Entry_spec hE
  set ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x)) with hixd
  set kk := (ix + wAdd) >>> 52 with hkkd
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l2Tab T ((ix + wAdd) >>> 45) = ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l2Tab; rw [hTl, hjj]
  set RR : Binary64 := ExecFloat.Binary.ofNatBits (W.R.getD j 0).toNat with hRRd
  set LH : Binary64 := ExecFloat.Binary.ofNatBits (W.Lh.getD j 0).toNat with hLHd
  set LL : Binary64 := ExecFloat.Binary.ofNatBits (W.Ll.getD j 0).toNat with hLLd
  set Z : Binary64 := ExecFloat.Binary.ofNatBits zw with hZd
  have hK : lcpKerM m W C x = add64M m (add64M m (sub64M m (cvt64M m kk) (f64w w1024)) LH)
      (cpTailM m C (sub64M m (mul64M m Z RR) (f64w wOne)) LL) := by
    unfold lcpKerM l2KerGM; rw [extM_eq m hx]; dsimp only
    rw [hTab _ hRl, hTab _ hLhl, hTab _ hLll, hzw]
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  set z := wordAbs zw with hzd
  have hzlo : (zLo j : ℝ) ≤ z := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [hzd, show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : z < (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact wordAbs_lt hzwlo hz2
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hkn : kk.toNat < 2 ^ 53 := by omega
  obtain ⟨fkd, vkd⟩ := cvt64M_small m hkn
  have vkd' : val (cvt64M m kk) = (k : ℝ) + 1024 := by rw [vkd]; exact_mod_cast hkk
  obtain ⟨f1024, v1024⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  have hk150 : |(k : ℝ)| ≤ 150 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega)
  have hkd : val (cvt64M m kk) - val (f64w w1024) = k := by
    rw [vkd', v1024]; push_cast; ring
  obtain ⟨hkf, hkv'⟩ := subM_exact m fkd f1024 (by rw [hkd]; exact hk150.trans (by norm_num))
    (by rw [hkd]; exact onGrid_int k (by rw [abs_lt]; constructor <;> omega))
  have hkv : val (sub64M m (cvt64M m kk) (f64w w1024)) = k := hkv'.trans hkd
  obtain ⟨hs0f', hs0v'⟩ := l2_s0 hkf hkv (K := 150) (G := 44) hk150 (by norm_num) fLh vLh hlh hnl
  have hs0g : OnGrid (val (sub64M m (cvt64M m kk) (f64w w1024)) + val LH) := by
    rw [hkv, vLh, ← hs0v']; exact onGrid_val hs0f'
  obtain ⟨hs0f, hs0v''⟩ := addM_exact m hkf fLh (by
    rw [hkv, vLh]
    have : |(lh : ℝ)| ≤ 52 / 100 := hlh
    exact (abs_add_le _ _).trans (by linarith [show (151 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num])) hs0g
  have hs0v : val (add64M m (sub64M m (cvt64M m kk) (f64w w1024)) LH) = k + lh := by
    rw [hs0v'', hkv, vLh]
  have hwb' : |z * r - 1| ≤ 1 / 256 := hwb z hzlo hzhi.le
  obtain ⟨hWf, hWv⟩ := lcp_wM m (F32.onGrid_val hx) fZ vZ hzx hz7 fR vR hr0 hnr hwb'
  have hw256 : |val (sub64M m (mul64M m Z RR) (f64w wOne))| ≤ 1 / 256 := by rw [hWv]; exact hwb'
  have hll' : |val LL| ≤ 1 / 2 ^ 44 := by rw [vLl]; exact hll
  obtain ⟨gt, at', ⟨q, hq, et⟩, -, hP⟩ := cpTail_core m hI hWf hw256 fLl hll'
  have hs0a : |val (add64M m (sub64M m (cvt64M m kk) (f64w w1024)) LH)| ≤ 151 := by
    rw [hs0v]
    have : |(lh : ℝ)| ≤ 52 / 100 := hlh
    exact (abs_add_le _ _).trans (by linarith)
  obtain ⟨-, ey, -⟩ := rm_add m hs0f gt hs0a at' (by norm_num)
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num
  rw [hu] at ey et
  have hwv : lcpW W j z = val (sub64M m (mul64M m Z RR) (f64w wOne)) := by
    rw [lcpW, tabV, ← hRRd, vR, hWv]
  have hQ : lcpQ W c k j z = (k + lh) + ll + lcpPolyR c (lcpW W j z) := by
    rw [lcpQ, tabV, tabV, ← hLHd, ← hLLd, vLh, vLl]
  refine ⟨k, j, z, hj, hzlo, hzhi, hzx, by rw [hwv]; exact hw256, ?_⟩
  rw [hK, hQ, hwv]
  rw [hs0v] at ey
  rw [vLl] at et
  have hH : 2 * η ≤ 1 / 2 ^ 1000 := by norm_num
  have hq2 : |q - lcpPolyR c (val (sub64M m (mul64M m Z RR) (f64w wOne)))| ≤
      3 / 2 ^ 52 * |val (sub64M m (mul64M m Z RR) (f64w wOne))| + 2 * (2 * η) := by
    linarith only [hq]
  exact lcp_total hH (abs_nonneg _) hP hq2 (by rw [vLl] at hll'; exact hll') et ey

end Mathri.Log2
