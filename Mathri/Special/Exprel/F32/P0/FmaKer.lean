/-
The kernel of `mathri_log1pmxf_p0` with FMA (`Mathri.Special.Exprel.F32.P0.FmaLp`), in binary64 in any rounding mode:
for a binary32 `y > -1`, with `s + v + lo + (log(1 + v) - v) ≈ log u`, `u = 1 + y`, from the front of the
logarithm's `cr` fast path (`Mathri.Log.lcrLn_front`),

    |y| < 2^-8      y²·p(y)                            no logarithm: log(1 + y) - y cancels
    elsewhere       v²·p(v) + (((s - y) + v) + lo)     |log(1 + y) - y| ≥ |y|/2^11 there

`p(v) = -1/2 + v/3 - v²/4 + v³/5`, for `|v| ≤ 23/4000`. Both are within `2^-27` of `log(1 + y) - y`, relatively.
-/
module

public import Mathri.Log.F64.AnyMode.CrSpec
public import Mathri.Special.Exprel.Real
import Mathri.Log1p.F64.AnyMode.Spec
import Mathri.Log1p.F64.CR.FastArg
import Mathri.F64.Bits
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Special.Exprel.F32.P0.FmaLp

open Mathri.IR Mathri.F64 Mathri.Log Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The coefficients of `p`. -/
def wP0 : Nat := 0xbfe0000000000000
def wP1 : Nat := 0x3fd5555555555555
def wP2 : Nat := 0xbfd0000000000000
def wP3 : Nat := 0x3fc999999999999a

/-- `p(v)`, `v2 ≈ v²`. -/
def polM (m : Mode) (v v2 : Binary64) : Binary64 :=
  ExecFloat.Binary.fma v2 (ExecFloat.Binary.fma v (d64 wP3) (d64 wP2) m)
    (ExecFloat.Binary.fma v (d64 wP1) (d64 wP0) m) m

/-- `v²·p(v) + w`. -/
def sumM (m : Mode) (v w : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul v v m) (polM m v (ExecFloat.Binary.mul v v m)) w m

/-- `u = 1 + y`. -/
def uM (m : Mode) (y : Binary64) : Binary64 := ExecFloat.Binary.add (d64 wOne64) y m

/-- `((s - y) + v) + lo`. -/
noncomputable def wM (m : Mode) (P : LFWords) (y : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.sub (lcrS m P (uM m y)) y m)
    (lcrV m P (uM m y)) m) (lcrLo m P (uM m y)) m

/-- `p`, on the reals. -/
noncomputable def polR (v : ℝ) : ℝ := v * v * (v * (1 / 5) - 1 / 4) + (v * (1 / 3) - 1 / 2)

/-! ## The polynomial -/

/-- The series, for a small `v`. -/
theorem log_pol {v : ℝ} (h : |v| ≤ 23 / 4000) :
    |Real.log (1 + v) - v - v * v * polR v| ≤ (v * v) ^ 3 / 5 := by
  have hb := Real.abs_log_sub_add_sum_range_le (x := -v) (by
    rw [abs_neg]; exact lt_of_le_of_lt h (by norm_num)) 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, sub_neg_eq_add, abs_neg] at hb
  norm_num at hb
  have h0 := abs_nonneg v
  have e7 : |v| ^ 7 = |v| * (v * v) ^ 3 := by
    rw [show v * v = |v| ^ 2 by rw [sq_abs]; ring]; ring
  have p3 : 0 ≤ (v * v) ^ 3 := pow_nonneg (mul_self_nonneg v) 3
  have r : |v| ^ 7 / (1 - |v|) ≤ (v * v) ^ 3 / 30 := by
    rw [div_le_iff₀ (by linarith only [h]), e7]
    have := mul_le_mul_of_nonneg_right h p3
    linarith only [this, p3]
  have hb' := hb.trans r
  unfold polR
  obtain ⟨b1, b2⟩ := abs_le.1 hb'
  rw [abs_le]
  constructor <;> ring_nf at b1 b2 p3 ⊢ <;> linarith only [b1, b2, p3]

private theorem coefs : (Fin64 (d64 wP0) ∧ val (d64 wP0) = -1 / 2) ∧
    (Fin64 (d64 wP1) ∧ |val (d64 wP1) - 1 / 3| ≤ 1 / 2 ^ 53) ∧ (Fin64 (d64 wP2) ∧ val (d64 wP2) = -1 / 4) ∧
    (Fin64 (d64 wP3) ∧ |val (d64 wP3) - 1 / 5| ≤ 1 / 2 ^ 53) := by
  have h0 := of_decodes (w := wP0) (q := -1 / 2) (by decide +kernel)
  have h1 := of_decodes (w := wP1) (q := 6004799503160661 / 2 ^ 54) (by decide +kernel)
  have h2 := of_decodes (w := wP2) (q := -1 / 4) (by decide +kernel)
  have h3 := of_decodes (w := wP3) (q := 3602879701896397 / 2 ^ 54) (by decide +kernel)
  refine ⟨⟨h0.1, h0.2.trans (by norm_num)⟩, ⟨h1.1, ?_⟩, ⟨h2.1, h2.2.trans (by norm_num)⟩, ⟨h3.1, ?_⟩⟩
  · change |val (ExecFloat.Binary.ofNatBits wP1) - _| ≤ _
    rw [h1.2, abs_le]; push_cast; constructor <;> norm_num
  · change |val (ExecFloat.Binary.ofNatBits wP3) - _| ≤ _
    rw [h3.2, abs_le]; push_cast; constructor <;> norm_num

/-- The polynomial within `2^-49`. -/
private theorem pol_spec (m : Mode) {v v2 : Binary64} (fv : Fin64 v) (f2 : Fin64 v2) (hv : |val v| ≤ 23 / 4000)
    (h2 : |val v2 - val v * val v| ≤ val v * val v / 2 ^ 52 + 1 / 2 ^ 199) :
    Fin64 (polM m v v2) ∧ |val (polM m v v2) - polR (val v)| ≤ 1 / 2 ^ 49 := by
  obtain ⟨⟨g0, c0⟩, ⟨g1, c1⟩, ⟨g2, c2⟩, ⟨g3, c3⟩⟩ := coefs
  have t53 : (1 : ℝ) / 2 ^ 53 ≤ 1 / 100 := by norm_num
  have b1 : |val (d64 wP1)| ≤ 1 := by
    obtain ⟨a, b⟩ := abs_le.1 c1; rw [abs_le]; constructor <;> linarith only [a, b, t53]
  have b3 : |val (d64 wP3)| ≤ 1 := by
    obtain ⟨a, b⟩ := abs_le.1 c3; rw [abs_le]; constructor <;> linarith only [a, b, t53]
  have b0 : |val (d64 wP0)| ≤ 1 := by rw [c0]; norm_num
  have b2 : |val (d64 wP2)| ≤ 1 := by rw [c2]; norm_num
  have v1 : |val v| ≤ 1 := hv.trans (by norm_num)
  obtain ⟨fa, ra⟩ := lcr_fma m fv g3 g2 v1 b3 b2 (by norm_num)
  obtain ⟨fb, rb⟩ := lcr_fma m fv g1 g0 v1 b1 b0 (by norm_num)
  unfold polM
  set a := ExecFloat.Binary.fma v (d64 wP3) (d64 wP2) m
  set b := ExecFloat.Binary.fma v (d64 wP1) (d64 wP0) m
  set x := val v with hx
  have t52 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 60 := by norm_num
  -- a linear step against the exact one
  have lin : ∀ {z : Binary64} {c d C : ℝ}, RndM (val z) (x * c + d) → |c - C| ≤ 1 / 2 ^ 53 → |C| ≤ 1 / 3 → |d| ≤ 1 / 2 →
      |val z - (x * C + d)| ≤ 1 / 2 ^ 52 ∧ |val z| ≤ 1 := by
    intro z c d C r hc hC hd
    have k1 : |x * (c - C)| ≤ 23 / 4000 * (1 / 2 ^ 53) := by
      rw [abs_mul]; exact mul_le_mul hv hc (abs_nonneg _) (by norm_num)
    have k2 : |x * C| ≤ 23 / 4000 * (1 / 3) := by
      rw [abs_mul]; exact mul_le_mul hv hC (abs_nonneg _) (by norm_num)
    obtain ⟨p1, p2⟩ := abs_le.1 k1
    obtain ⟨q1, q2⟩ := abs_le.1 k2
    obtain ⟨d1, d2⟩ := abs_le.1 hd
    norm_num at p1 p2 q1 q2
    have k3 : |x * c + d| ≤ 51 / 100 := by
      rw [show x * c + d = x * (c - C) + x * C + d by ring, abs_le]
      constructor <;> linarith only [p1, p2, q1, q2, d1, d2]
    have r' : |val z - (x * c + d)| ≤ 51 / 100 / 2 ^ 52 + 1 / 2 ^ 60 := by
      refine (show |val z - (x * c + d)| ≤ |x * c + d| / 2 ^ 52 + 1 / 2 ^ 199 from r).trans ?_
      have := div_le_div_of_nonneg_right k3 (by positivity : (0 : ℝ) ≤ 2 ^ 52)
      linarith only [this, t52]
    obtain ⟨r1, r2⟩ := abs_le.1 r'
    obtain ⟨s1, s2⟩ := abs_le.1 k3
    norm_num at r1 r2
    constructor
    · rw [show val z - (x * C + d) = val z - (x * c + d) + x * (c - C) by ring, abs_le]
      norm_num; constructor <;> linarith only [r1, r2, p1, p2]
    · rw [abs_le]; constructor <;> linarith only [r1, r2, s1, s2]
  obtain ⟨ea, ba⟩ := lin ra c3 (by norm_num) (by rw [c2]; norm_num)
  obtain ⟨eb, bb⟩ := lin rb c1 (by norm_num) (by rw [c0]; norm_num)
  rw [c2] at ea
  rw [c0] at eb
  have w0 : 0 ≤ x * x := mul_self_nonneg x
  have w1 : x * x ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hv hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h2' : |val v2 - x * x| ≤ 1 / 2 ^ 60 := by
    refine h2.trans ?_
    have := div_le_div_of_nonneg_right w1 (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    refine (add_le_add this le_rfl).trans (by norm_num)
  have bv2 : |val v2| ≤ 1 := by
    obtain ⟨a1, a2⟩ := abs_le.1 h2'
    norm_num at a1 a2 w1
    rw [abs_le]; constructor <;> linarith only [a1, a2, w0, w1]
  obtain ⟨fp, rp⟩ := lcr_fma m f2 fa fb bv2 ba bb (by norm_num)
  refine ⟨fp, ?_⟩
  have k1 : |(val v2 - x * x) * val a| ≤ 1 / 2 ^ 60 * 1 := by
    rw [abs_mul]; exact mul_le_mul h2' ba (abs_nonneg _) (by norm_num)
  have k2 : |x * x * (val a - (x * (1 / 5) + -1 / 4))| ≤ 1 / 2 ^ 14 * (1 / 2 ^ 52) := by
    rw [abs_mul, abs_of_nonneg w0]; exact mul_le_mul w1 ea (abs_nonneg _) (by norm_num)
  have k3 : |val v2 * val a + val b| ≤ 2 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul bv2 ba (abs_nonneg _) zero_le_one
    linarith only [this, bb]
  have k4 : |val (ExecFloat.Binary.fma v2 a b m) - (val v2 * val a + val b)| ≤ 2 / 2 ^ 52 + 1 / 2 ^ 60 := by
    refine (show _ ≤ |val v2 * val a + val b| / 2 ^ 52 + 1 / 2 ^ 199 from rp).trans ?_
    have := div_le_div_of_nonneg_right k3 (by positivity : (0 : ℝ) ≤ 2 ^ 52)
    linarith only [this, t52]
  obtain ⟨p1, p2⟩ := abs_le.1 k1
  obtain ⟨q1, q2⟩ := abs_le.1 k2
  obtain ⟨r1, r2⟩ := abs_le.1 k4
  obtain ⟨s1, s2⟩ := abs_le.1 eb
  norm_num at p1 p2 q1 q2 r1 r2 s1 s2
  rw [show val (ExecFloat.Binary.fma v2 a b m) - polR x =
    (val (ExecFloat.Binary.fma v2 a b m) - (val v2 * val a + val b)) + (val v2 - x * x) * val a +
      x * x * (val a - (x * (1 / 5) + -1 / 4)) + (val b - (x * (1 / 3) + -1 / 2)) by unfold polR; ring, abs_le]
  norm_num
  constructor <;> linarith only [p1, p2, q1, q2, r1, r2, s1, s2]

/-- `p` on the reals is between `-1` and `-1/4`. -/
private theorem polR_size {v : ℝ} (h : |v| ≤ 23 / 4000) : -1 ≤ polR v ∧ polR v ≤ -1 / 4 := by
  have w0 : 0 ≤ v * v := mul_self_nonneg v
  have w1 : v * v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul h h (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨a, b⟩ := abs_le.1 h
  have h1 : |v * (1 / 5) - 1 / 4| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [a, b]
  have h2 : |v * v * (v * (1 / 5) - 1 / 4)| ≤ 1 / 2 ^ 14 * 1 := by
    rw [abs_mul, abs_of_nonneg w0]; exact mul_le_mul w1 h1 (abs_nonneg _) (by norm_num)
  obtain ⟨c, d⟩ := abs_le.1 h2
  norm_num at c d
  unfold polR
  constructor <;> linarith only [a, b, c, d]

/-- `v²·p(v)` for a small `v` down to `2^-149`, within `2^-45·v²`. -/
private theorem sq_spec (m : Mode) {v : Binary64} (fv : Fin64 v) (hv : |val v| ≤ 23 / 4000) :
    Fin64 (ExecFloat.Binary.mul v v m) ∧ Fin64 (polM m v (ExecFloat.Binary.mul v v m)) ∧
      |val (polM m v (ExecFloat.Binary.mul v v m)) - polR (val v)| ≤ 1 / 2 ^ 49 ∧
      |val (ExecFloat.Binary.mul v v m) - val v * val v| ≤ val v * val v / 2 ^ 52 + 1 / 2 ^ 199 ∧
      (2 ^ (-1022 : ℤ) ≤ val v * val v →
        |val (ExecFloat.Binary.mul v v m) - val v * val v| ≤ val v * val v / 2 ^ 52) := by
  have w0 : 0 ≤ val v * val v := mul_self_nonneg _
  have w1 : val v * val v ≤ 1 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hv hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hb : |val v * val v| ≤ 2 ^ 13 := by rw [abs_of_nonneg w0]; exact w1.trans (by norm_num)
  obtain ⟨f2, r2⟩ := lcr_mul m fv fv hb
  have r2' : |val (ExecFloat.Binary.mul v v m) - val v * val v| ≤ val v * val v / 2 ^ 52 + 1 / 2 ^ 199 := by
    have : |_| ≤ |val v * val v| / 2 ^ 52 + 1 / 2 ^ 199 := r2
    rwa [abs_of_nonneg w0] at this
  obtain ⟨fp, ep⟩ := pol_spec m fv f2 hv r2'
  refine ⟨f2, fp, ep, r2', fun h => ?_⟩
  have hb2 : |val v * val v| ≤ 2 ^ (1023 : ℤ) := hb.trans (by
    rw [show (2 : ℝ) ^ 13 = 2 ^ (13 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  rw [(mulM_spec m fv fv hb2).2]
  have := roundAtM_relErr m (z := val v * val v) (by rwa [abs_of_nonneg w0])
  rw [show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num, abs_of_nonneg w0] at this
  linarith only [this]

/-! ## The two arms -/

/-- **A small `y`.** -/
theorem small_spec (m : Mode) {y : Binary64} (fy : Fin64 y) (h1 : 1 / 2 ^ 149 ≤ |val y|) (h2 : |val y| ≤ 1 / 2 ^ 8) :
    Fin64 (sumM m y (d64 0)) ∧
      |val (sumM m y (d64 0)) - log1pmx (val y)| ≤ 1 / 2 ^ 27 * |log1pmx (val y)| := by
  have hv : |val y| ≤ 23 / 4000 := h2.trans (by norm_num)
  obtain ⟨f2, fp, ep, -, e2⟩ := sq_spec m fy hv
  obtain ⟨f0, v0⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [Rat.cast_zero] at v0
  have hs := log_pol hv
  obtain ⟨z1, z2⟩ := polR_size hv
  have hge := log1pmx_ge (x := val y) (by
    have := (abs_le.1 h2).1; linarith only [this, show (1 : ℝ) / 2 ^ 8 < 1 by norm_num])
  have lo2 : 1 / 2 ^ 298 ≤ val y * val y := by
    rw [← abs_mul_abs_self]
    exact le_trans (by norm_num) (mul_le_mul h1 h1 (by positivity) (abs_nonneg _))
  have hi2 : val y * val y ≤ 1 / 2 ^ 16 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul h2 h2 (abs_nonneg _) (by positivity)).trans (by norm_num)
  have m1022 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 303 := by
    rw [show (1 : ℝ) / 2 ^ 303 = 2 ^ (-303 : ℤ) by rw [zpow_neg, one_div]; norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e2 := e2 (m1022.trans (le_trans (by norm_num) lo2))
  have ay := abs_nonneg (val y)
  have sq : val y ^ 2 = val y * val y := by ring
  have hF : val y * val y / 5 ≤ -log1pmx (val y) := by
    refine le_trans ?_ hge
    rw [sq]
    exact div_le_div_of_nonneg_left (mul_self_nonneg _) (by positivity) (by linarith only [h2])
  have six : (val y * val y) ^ 3 / 5 ≤ val y * val y * (1 / 2 ^ 32) := by
    have h3 := mul_le_mul hi2 hi2 (mul_self_nonneg _) (by positivity)
    have h4 := mul_le_mul_of_nonneg_left h3 (mul_self_nonneg (val y))
    have e : (val y * val y) ^ 3 = val y * val y * (val y * val y * (val y * val y)) := by ring
    rw [e]
    have := mul_nonneg (mul_self_nonneg (val y)) (mul_nonneg (mul_self_nonneg (val y)) (mul_self_nonneg (val y)))
    norm_num at h4 ⊢; linarith only [h4, this]
  unfold sumM
  set q := ExecFloat.Binary.mul y y m
  set p := polM m y q
  set t := val y * val y with ht
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) lo2
  -- the product
  have p1 : |val p| ≤ 2 ∧ val p ≤ -1 / 8 := by
    obtain ⟨a, b⟩ := abs_le.1 ep
    norm_num at a b
    exact ⟨by rw [abs_le]; constructor <;> linarith only [a, b, z1, z2], by linarith only [b, z2]⟩
  have k : |val q * val p - t * polR (val y)| ≤ t * (1 / 2 ^ 48) := by
    have a1 : |(val q - t) * val p| ≤ t / 2 ^ 52 * 2 := by
      rw [abs_mul]; exact mul_le_mul e2 p1.1 (abs_nonneg _) (by positivity)
    have a2 : |t * (val p - polR (val y))| ≤ t * (1 / 2 ^ 49) := by
      rw [abs_mul, abs_of_pos t0]; exact mul_le_mul_of_nonneg_left ep t0.le
    have := abs_add_le ((val q - t) * val p) (t * (val p - polR (val y)))
    rw [show (val q - t) * val p + t * (val p - polR (val y)) = val q * val p - t * polR (val y) by ring] at this
    linarith only [this, a1, a2, t0]
  have q0 : t / 2 ≤ val q := by
    have := (abs_le.1 e2).1; linarith only [this, t0]
  have q1 : val q ≤ 2 * t := by
    have := (abs_le.1 e2).2; linarith only [this, t0]
  have zlo : t / 16 ≤ |val q * val p + val (d64 0)| := by
    rw [show val (d64 0) = 0 from v0, add_zero, abs_mul, abs_of_nonneg (by linarith only [q0, t0] : 0 ≤ val q)]
    have h3 : 1 / 8 ≤ |val p| := by rw [abs_of_neg (by linarith only [p1.2])]; linarith only [p1.2]
    have := mul_le_mul q0 h3 (by norm_num) (by linarith only [q0, t0] : 0 ≤ val q)
    linarith only [this]
  have zhi : |val q * val p + val (d64 0)| ≤ 4 * t := by
    rw [show val (d64 0) = 0 from v0, add_zero, abs_mul, abs_of_nonneg (by linarith only [q0, t0] : 0 ≤ val q)]
    have := mul_le_mul q1 p1.1 (abs_nonneg _) (by linarith only [t0] : 0 ≤ 2 * t)
    linarith only [this]
  obtain ⟨fr, vr⟩ := fmaM_val m f2 fp f0 (zhi.trans (by
    have : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    norm_num at hi2; linarith only [this, hi2]))
  refine ⟨fr, ?_⟩
  have rr := roundAtM_relErr m (z := val q * val p + val (d64 0)) (by
    refine m1022.trans (le_trans ?_ zlo)
    have e : (1 : ℝ) / 2 ^ 298 = 32 * (1 / 2 ^ 303) := by norm_num
    rw [e] at lo2
    generalize (1 : ℝ) / 2 ^ 303 = g at lo2 ⊢
    linarith only [lo2, t0])
  change val (ExecFloat.Binary.fma q p (d64 0) m) = _ at vr
  rw [← vr, show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num] at rr
  rw [show val (d64 0) = 0 from v0, add_zero] at rr zhi
  have rr' : |val (ExecFloat.Binary.fma q p (d64 0) m) - val q * val p| ≤ t * (1 / 2 ^ 50) := by
    refine rr.trans ?_
    linarith only [zhi]
  rw [show |log1pmx (val y)| = -log1pmx (val y) from abs_of_neg (by linarith only [hF, t0])]
  have hs' : |log1pmx (val y) - t * polR (val y)| ≤ t * (1 / 2 ^ 32) := hs.trans six
  obtain ⟨a1, a2⟩ := abs_le.1 rr'
  obtain ⟨b1, b2⟩ := abs_le.1 k
  obtain ⟨c1, c2⟩ := abs_le.1 hs'
  norm_num at a1 a2 b1 b2 c1 c2
  rw [abs_le]; norm_num
  constructor <;> linarith only [a1, a2, b1, b2, c1, c2, hF, t0]

/-- **From `2^-8` on.** -/
theorem big_spec (m : Mode) {P : LFWords} (hP : LFAll P 1) {y : Binary64} (fy : Fin64 y) (h1 : -1 < val y)
    (h2 : 1 / 2 ^ 8 ≤ |val y|) (h3 : |val y| ≤ 2 ^ 127) :
    Fin64 (sumM m (lcrV m P (uM m y)) (wM m P y)) ∧
      |val (sumM m (lcrV m P (uM m y)) (wM m P y)) - log1pmx (val y)| ≤ 1 / 2 ^ 27 * |log1pmx (val y)| := by
  obtain ⟨g1, w1⟩ := of_decodes (w := wOne64) (q := 1) (by decide +kernel)
  rw [Rat.cast_one] at w1
  have big : ∀ {z : ℝ}, |z| ≤ 2 ^ 200 → |z| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans (by
    rw [show (2 : ℝ) ^ 200 = 2 ^ (200 : ℤ) by norm_cast]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have p127 : (2 : ℝ) ^ 127 * 2 ^ 20 ≤ 2 ^ 200 := by norm_num
  have one127 : (1 : ℝ) ≤ 2 ^ 127 := by norm_num
  have ay := abs_nonneg (val y)
  -- `F` against `y`
  have hge := log1pmx_ge h1
  have F0 : 0 ≤ -log1pmx (val y) := le_trans (by positivity) hge
  have hyF : |val y| ≤ 2 ^ 11 * -log1pmx (val y) := by
    have h4 := (div_le_iff₀ (by positivity : 0 < 4 * (1 + |val y|))).1 hge
    rw [← sq_abs] at h4
    rcases le_total |val y| 1 with h | h
    · have h5 : |val y| ^ 2 ≤ -log1pmx (val y) * 8 :=
        h4.trans (mul_le_mul_of_nonneg_left (by linarith only [h]) F0)
      have h6 := mul_le_mul_of_nonneg_left h2 ay
      rw [← sq] at h6
      linarith only [h5, h6, ay, F0]
    · have h5 : |val y| ^ 2 ≤ -log1pmx (val y) * (8 * |val y|) :=
        h4.trans (mul_le_mul_of_nonneg_left (by linarith only [h]) F0)
      have h6 : |val y| ≤ -log1pmx (val y) * 8 := by
        refine le_of_mul_le_mul_right ?_ (lt_of_lt_of_le one_pos h)
        rw [← sq]; linarith only [h5]
      linarith only [h6, F0]
  set φ := -log1pmx (val y) with hφ
  have hφ0 : 1 / 2 ^ 19 ≤ φ := by linarith only [hyF, h2]
  have eF : |log1pmx (val y)| = φ := by rw [hφ]; exact abs_of_nonpos (by linarith only [F0, hφ])
  have hℓ : |Real.log (1 + val y)| ≤ (2 ^ 11 + 1) * φ := by
    have := abs_add_le (log1pmx (val y)) (val y)
    rw [show log1pmx (val y) + val y = Real.log (1 + val y) by unfold log1pmx; ring, eF] at this
    linarith only [this, hyF]
  -- `u`
  have lo := Mathri.Log1p.lp_ge_m1 fy h1
  have hp : 1 / 2 ^ 53 ≤ 1 + val y := by linarith only [lo]
  have hp0 : 0 < 1 + val y := lt_of_lt_of_le (by positivity) hp
  have hub : |val (d64 wOne64) + val y| ≤ 2 ^ (1023 : ℤ) := big (by
    rw [show val (d64 wOne64) = 1 from w1, abs_of_pos hp0]
    have := le_abs_self (val y); linarith only [this, h3, p127, one127])
  obtain ⟨fu, vu⟩ := addM_spec m g1 fy hub
  have ru := roundAtM_relErr m (z := 1 + val y) (by
    rw [abs_of_pos hp0]
    refine le_trans ?_ hp
    rw [show (1 : ℝ) / 2 ^ 53 = 2 ^ (-53 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  rw [show val (ExecFloat.Binary.ofNatBits wOne64 : Binary64) = 1 from w1] at vu
  rw [← vu, show (2 : ℝ) * Mathri.F64.u = 1 / 2 ^ 52 by rw [Mathri.F64.u]; norm_num, abs_of_pos hp0] at ru
  change Fin64 (uM m y) at fu
  change |val (uM m y) - _| ≤ _ at ru
  unfold sumM wM
  set u := uM m y
  obtain ⟨u1, u2⟩ := abs_le.1 ru
  norm_num at u1 u2
  have upos : 0 < val u := by linarith only [u1, hp0]
  have un : (2 : ℝ) ^ (-1022 : ℤ) ≤ val u := by
    have h4 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 54 := by
      rw [show (1 : ℝ) / 2 ^ 54 = 2 ^ (-54 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    refine h4.trans ?_
    norm_num at hp ⊢; linarith only [u1, hp]
  have une : val u ≠ 1 := by
    intro h
    rw [h] at u1 u2
    norm_num at h2
    rcases abs_cases (val y) with ⟨h5, -⟩ | ⟨h5, -⟩ <;> rw [h5] at h2 <;> linarith only [h2, u1, u2]
  -- the front
  obtain ⟨Fr, hY, hlo⟩ := lcrLn_front m hP fu un une
  have fl := Fr.fa
  have fs := Fr.fs
  have fv := Fr.fv
  have hv := Fr.hv
  have hvM := Fr.hvM
  have hsb := Fr.hsb
  set v := lcrV m P u
  set s := lcrS m P u
  set l := lcrLo m P u
  set st := |val s + val v| with hst
  have st0 : 0 ≤ st := abs_nonneg _
  have sr := log_pol hv
  obtain ⟨z1, z2⟩ := polR_size hv
  obtain ⟨f2, fp, ep, r2, -⟩ := sq_spec m fv hv
  set q := ExecFloat.Binary.mul v v m
  set p := polM m v q
  have t0 : 0 ≤ val v * val v := mul_self_nonneg _
  have t1 : val v * val v ≤ 1 / 30000 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hv hv (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have six : (val v * val v) ^ 3 / 5 ≤ 9 / 2 ^ 50 := by
    have := pow_le_pow_left₀ t0 t1 3
    norm_num at this ⊢; linarith only [this]
  have eG : lfG 1 (val v) = Real.log (1 + val v) - val v := by rw [lfG, div_one]
  rw [eG] at hY
  set G := Real.log (1 + val v) - val v
  set t := val v * val v
  have tp : |t * polR (val v)| ≤ t := by
    rw [abs_mul, abs_of_nonneg t0]
    exact mul_le_of_le_one_right t0 (by rw [abs_le]; constructor <;> linarith only [z1, z2])
  have hG : |G| ≤ 2 * t := by
    have h4 : t ^ 3 ≤ t := by
      have := pow_le_pow_left₀ t0 (t1.trans (by norm_num : (1 : ℝ) / 30000 ≤ 1)) 2
      have := mul_le_mul_of_nonneg_left this t0
      linarith only [this, show t ^ 3 = t * t ^ 2 by ring, show t * 1 ^ 2 = t by ring]
    have := abs_add_le (G - t * polR (val v)) (t * polR (val v))
    rw [sub_add_cancel] at this
    linarith only [this, sr, tp, h4, t0]
  -- `log u` against `log(1 + y)`
  have hΛ : |Real.log (val u) - Real.log (1 + val y)| ≤ 1 / 2 ^ 50 := by
    rw [← Real.log_div upos.ne' hp0.ne']
    have e : val u / (1 + val y) = 1 + (val u - (1 + val y)) / (1 + val y) := by field_simp; ring
    have hδ : |(val u - (1 + val y)) / (1 + val y)| ≤ 1 / 2 ^ 52 := by
      rw [abs_div, abs_of_pos hp0, div_le_iff₀ hp0]; exact ru
    rw [e]
    have h4 := Mathri.Log1p.AnyMode.log_near (hδ.trans (by norm_num))
    set δ := (val u - (1 + val y)) / (1 + val y)
    have h5 : δ * δ ≤ 1 / 2 ^ 52 * (1 / 2 ^ 52) := by
      rw [← abs_mul_abs_self]; exact mul_le_mul hδ hδ (abs_nonneg _) (by norm_num)
    have := abs_add_le (Real.log (1 + δ) - δ) δ
    rw [sub_add_cancel] at this
    norm_num at h4 h5 hδ this ⊢
    linarith only [this, h4, h5, hδ]
  set Λ := Real.log (val u)
  -- the sizes, in units of `φ`
  have hst1 : st ≤ 2 ^ 12 * φ := by
    have a1 := abs_sub_abs_le_abs_sub (val s + val v) (-(val l + G))
    rw [abs_neg, show val s + val v - -(val l + G) = val s + val v + val l + G by ring] at a1
    have a2 := abs_add_le (val l) G
    have a3 := abs_sub_abs_le_abs_sub (val s + val v + val l + G) Λ
    have a4 := abs_sub_abs_le_abs_sub Λ (Real.log (1 + val y))
    rw [← hst] at a1
    linarith only [a1, a2, a3, a4, hY, hlo, hG, hvM, hΛ, hℓ, hφ0, st0, F0]
  have vφ : |val v| ≤ 2 ^ 12 * φ := by linarith only [hv, hφ0]
  have sφ : |val s| ≤ 2 ^ 13 * φ := by
    have := abs_sub (val s + val v) (val v)
    rw [add_sub_cancel_right] at this
    linarith only [this, hst1, vφ, hst]
  have lφ : |val l| ≤ φ := by linarith only [hlo, hst1, F0]
  have e199 : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 60 * φ := by
    have : (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 19) := by norm_num
    exact this.trans (mul_le_mul_of_nonneg_left hφ0 (by positivity))
  have rnd : ∀ {z Z : ℝ}, RndM z Z → |Z| ≤ 2 ^ 17 * φ → |z - Z| ≤ 1 / 2 ^ 34 * φ := by
    intro z Z r hZ
    refine (show |z - Z| ≤ |Z| / 2 ^ 52 + 1 / 2 ^ 199 from r).trans ?_
    linarith only [hZ, e199, F0]
  -- `w`
  have dsy := abs_sub (val s) (val y)
  obtain ⟨fa, va⟩ := subM_spec m fs fy (big (dsy.trans (by linarith only [hsb, h3, p127, one127])))
  have ra := rnd (va ▸ lcr_rnd m (val s - val y)) (dsy.trans (by linarith only [sφ, hyF, F0]))
  set a := ExecFloat.Binary.sub s y m
  have aφ : |val a| ≤ 2 ^ 14 * φ := by
    have := abs_sub_abs_le_abs_sub (val a) (val s - val y); linarith only [this, ra, dsy, sφ, hyF, F0]
  have e129 : (2 : ℝ) ^ 129 = 4 * 2 ^ 127 ∧ (2 : ℝ) ^ 20 ≤ 2 ^ 127 := by constructor <;> norm_num
  have φb : φ ≤ 2 ^ 129 := by
    have := abs_sub (Real.log (1 + val y)) (val y)
    rw [show Real.log (1 + val y) - val y = log1pmx (val y) from rfl, eF] at this
    have h4 := abs_sub_abs_le_abs_sub (Real.log (1 + val y)) Λ
    rw [abs_sub_comm] at h4
    have a2 := abs_add_le (val s + val v + val l) G
    have a3 := abs_sub_abs_le_abs_sub Λ (val s + val v + val l + G)
    rw [abs_sub_comm] at a3
    have a4 := abs_add_le (val s + val v) (val l)
    have a5 := abs_add_le (val s) (val v)
    linarith only [this, h3, h4, hΛ, a2, a3, a4, a5, hY, hlo, hG, hvM, hsb, hv, one127, hst,
      e129.1, e129.2]
  have bigφ : ∀ {z : ℝ}, |z| ≤ 2 ^ 17 * φ → |z| ≤ 2 ^ (1023 : ℤ) := fun h => big (h.trans (by
    have := mul_le_mul_of_nonneg_left φb (by norm_num : (0 : ℝ) ≤ 2 ^ 17)
    exact this.trans (by norm_num)))
  have dav := abs_add_le (val a) (val v)
  have davφ : |val a + val v| ≤ 2 ^ 17 * φ := by linarith only [dav, aφ, vφ, F0]
  obtain ⟨fb, vb⟩ := addM_spec m fa fv (bigφ davφ)
  have rb := rnd (vb ▸ lcr_rnd m (val a + val v)) davφ
  set b := ExecFloat.Binary.add a v m
  have bφ : |val b| ≤ 2 ^ 15 * φ := by
    have := abs_sub_abs_le_abs_sub (val b) (val a + val v); linarith only [this, rb, dav, aφ, vφ, F0]
  have dbl := abs_add_le (val b) (val l)
  have dblφ : |val b + val l| ≤ 2 ^ 17 * φ := by linarith only [dbl, bφ, lφ, F0]
  obtain ⟨fw, vw⟩ := addM_spec m fb fl (bigφ dblφ)
  have rw' : |val (ExecFloat.Binary.add b l m) - (val b + val l)| ≤ 1 / 2 ^ 34 * φ :=
    rnd (by rw [vw]; exact lcr_rnd m _) dblφ
  set w := ExecFloat.Binary.add b l m
  have wφ : |val w| ≤ 2 ^ 16 * φ := by
    have := abs_sub_abs_le_abs_sub (val w) (val b + val l); linarith only [this, rw', dbl, bφ, lφ, F0]
  -- the last sum
  have k : |val q * val p - t * polR (val v)| ≤ 1 / 2 ^ 40 * φ := by
    have pb : |val p| ≤ 2 := by
      obtain ⟨c, d⟩ := abs_le.1 ep
      norm_num at c d
      rw [abs_le]; constructor <;> linarith only [c, d, z1, z2]
    have q' : |val q - t| ≤ 1 / 2 ^ 62 := by
      refine r2.trans ?_
      linarith only [t1, show (1 : ℝ) / 2 ^ 199 ≤ 1 / 2 ^ 70 by norm_num]
    have a1 : |(val q - t) * val p| ≤ 1 / 2 ^ 62 * 2 := by
      rw [abs_mul]; exact mul_le_mul q' pb (abs_nonneg _) (by positivity)
    have a2 : |t * (val p - polR (val v))| ≤ 1 / 30000 * (1 / 2 ^ 49) := by
      rw [abs_mul, abs_of_nonneg t0]; exact mul_le_mul t1 ep (abs_nonneg _) (by norm_num)
    have := abs_add_le ((val q - t) * val p) (t * (val p - polR (val v)))
    rw [show (val q - t) * val p + t * (val p - polR (val v)) = val q * val p - t * polR (val v) by ring] at this
    linarith only [this, a1, a2, hφ0]
  have qp : |val q * val p| ≤ 2 ^ 8 * φ := by
    have h4 := abs_sub_abs_le_abs_sub (val q * val p) (t * polR (val v))
    linarith only [h4, k, tp, hvM, hst1, t1, hφ0]
  have dqw := abs_add_le (val q * val p) (val w)
  have dqwφ : |val q * val p + val w| ≤ 2 ^ 17 * φ := by linarith only [dqw, qp, wφ, F0]
  obtain ⟨fr, vr⟩ := fmaM_val m f2 fp fw (bigφ dqwφ)
  have rr : |val (ExecFloat.Binary.fma q p w m) - (val q * val p + val w)| ≤ 1 / 2 ^ 34 * φ :=
    rnd (by rw [vr]; exact lcr_rnd m _) dqwφ
  refine ⟨fr, ?_⟩
  rw [eF]
  have E : log1pmx (val y) = Real.log (1 + val y) - val y := rfl
  have sr' := sr.trans six
  have hY' : |val s + val v + val l + G - Λ| ≤ 1 / 2 ^ 50 * φ := by linarith only [hY, hst1, F0]
  obtain ⟨a1, a2⟩ := abs_le.1 rr
  obtain ⟨b1, b2⟩ := abs_le.1 k
  obtain ⟨c1, c2⟩ := abs_le.1 sr'
  obtain ⟨d1, d2⟩ := abs_le.1 hY'
  obtain ⟨e1, e2⟩ := abs_le.1 hΛ
  obtain ⟨x1, x2⟩ := abs_le.1 ra
  obtain ⟨y1, y2⟩ := abs_le.1 rb
  obtain ⟨w1, w2⟩ := abs_le.1 rw'
  rw [E, abs_le]
  constructor <;> linarith only [a1, a2, b1, b2, c1, c2, d1, d2, e1, e2, x1, x2, y1, y2, w1, w2, hφ0]

end Mathri.Special.Exprel.F32.P0.FmaLp
