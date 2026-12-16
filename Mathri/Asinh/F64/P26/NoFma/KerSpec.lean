/-
The kernel of the FMA-free binary64 `asinh_p26`, `acosh_p26` and `atanh_p26`
(`Mathri.Asinh.ln26N`): for a finite `th ≥ 1` with `log th ≥ 2^-28` and `off = 1024 - e`, `e ≤ 2`,
within `2^-28·|y|` of `y = log th + e·log 2`, as `Mathri.Asinh.ln26_spec`.
-/
module

public import Mathri.Asinh.F64.P26.NoFma.Kernel
public import Mathri.Asinh.F64.P26.NoFma.LnRed
public import Mathri.Log2.F64.P1.Core
import Mathri.Asinh.F64.P26.NoFma.Err
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- A sum below `B ≤ 2000`: finite, one rounding, at most `2B + 1`. -/
theorem add_stepN {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {B : ℝ}
    (hB : |val a + val b| ≤ B) (hB1 : B ≤ 2000) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 53 * |val a + val b| + 1 / 2 ^ 1075 ∧
      |val (a + b)| ≤ 2 * B + 1 := by
  have f := add_fin fa fb (big4096 (hB.trans (by linarith only [hB1])))
  have e := rn64 (val a + val b)
  rw [← add_val f] at e
  refine ⟨f, e, ?_⟩
  have := abs_sub_abs_le_abs_sub (val (a + b)) (val a + val b)
  have h0 := abs_nonneg (val a + val b)
  nlinarith only [this, e, hB, h0]

/-- The kernel, through its head. -/
private theorem ln26N_eq (P : LQ64Words) (th off : Binary64) :
    ln26N P th off = lnSN P th off + ((lnWN P th * lnWN P th) *
      ((lnWN P th * lnWN P th) * d64 wQ3 + (lnWN P th * d64 wQ2 + d64 wQ1)) + lnWN P th) := rfl

set_option maxHeartbeats 4000000 in
/-- **The kernel without FMA**: within `2^-28·|y|` of `y = log th + e·log 2`. -/
theorem ln26N_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst false P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {th off : Binary64}
    (fth : Fin64 th) (foff : Fin64 off) {e : ℕ} (he : e ≤ 2)
    (hoff : val off = 1024 - e) (h1 : 1 ≤ val th) (hY28 : 1 / 2 ^ 28 ≤ Real.log (val th)) :
    Fin64 (ln26N P th off) ∧
      |val (ln26N P th off) - (Real.log (val th) + e * Real.log 2)| ≤
        |Real.log (val th) + e * Real.log 2| / 2 ^ 28 := by
  obtain ⟨-, hch0, hch1, hcl, hCL⟩ := lq64Base_spec hI.base
  rw [baseL_false, div_one] at hCL
  obtain ⟨q, z, r, lh, ll, hz7, hz141, hzx, hr0, hlh, hll, hlam, hKb, fs, vs, fw, ew, hwm1, hwm2,
    hwsb, hone, hother⟩ := lnRedN_spec hI fth foff he hoff h1
  rw [ln26N_eq]
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  set K : ℤ := (q : ℤ) - 1024 + e with hKd
  set ws := z * r - 1 with hwsd
  set w := lnWN P th
  set s := lnSN P th off
  have hwb : |val w| ≤ 1 / 54 := abs_le.2 ⟨by linarith only [hwm1], hwm2⟩
  -- the words of the cubic
  obtain ⟨fq1, vq1⟩ := F64.of_decodes (w := wQ1) (q := q1) (by decide +kernel)
  obtain ⟨fq2, vq2⟩ := F64.of_decodes (w := wQ2) (q := q2) (by decide +kernel)
  obtain ⟨fq3, vq3⟩ := F64.of_decodes (w := wQ3) (q := q3) (by decide +kernel)
  have b1 : |((q1 : ℚ) : ℝ)| ≤ 51 / 100 := by
    rw [abs_le]; unfold q1; constructor <;> norm_num
  have b2 : |((q2 : ℚ) : ℝ)| ≤ 35 / 100 := by
    rw [abs_le]; unfold q2; constructor <;> norm_num
  have b3 : |((q3 : ℚ) : ℝ)| ≤ 26 / 100 := by
    rw [abs_le]; unfold q3; constructor <;> norm_num
  -- the tail, one operation at a time
  have bww : |val w * val w| ≤ 1 := by
    rw [abs_mul]; nlinarith only [hwb, abs_nonneg (val w)]
  obtain ⟨fw2, ew2, bw2⟩ := mul_step fw fw bww (by norm_num)
  obtain ⟨fm1, em1, bm1⟩ := mul_step fw fq2 (B := 1) (by
    rw [vq2, abs_mul]; nlinarith only [hwb, b2, abs_nonneg (val w)]) (by norm_num)
  rw [vq2] at em1
  obtain ⟨fi, ei, bi⟩ := add_stepN fm1 fq1 (B := 4) (by
    rw [vq1]; have := abs_add_le (val (w * d64 wQ2)) q1; linarith only [this, bm1, b1])
    (by norm_num)
  rw [vq1] at ei
  obtain ⟨fm2, em2, bm2⟩ := mul_step fw2 fq3 (B := 1) (by
    rw [vq3, abs_mul]; nlinarith only [bw2, b3, abs_nonneg (val (w * w))]) (by norm_num)
  rw [vq3] at em2
  obtain ⟨fp, ep, bp⟩ := add_stepN fm2 fi (B := 12) (by
    have := abs_add_le (val (w * w * d64 wQ3)) (val (w * d64 wQ2 + d64 wQ1))
    linarith only [this, bm2, bi]) (by norm_num)
  obtain ⟨fm3, em3, bm3⟩ := mul_step fw2 fp (B := 75) (by
    rw [abs_mul]; nlinarith only [bw2, bp, abs_nonneg (val (w * w)),
      abs_nonneg (val (w * w * d64 wQ3 + (w * d64 wQ2 + d64 wQ1)))]) (by norm_num)
  obtain ⟨ft, et, bt⟩ := add_stepN fm3 fw (B := 152) (by
    have := abs_add_le (val (w * w * (w * w * d64 wQ3 + (w * d64 wQ2 + d64 wQ1)))) (val w)
    linarith only [this, bm3, hwb]) (by norm_num)
  obtain ⟨hT, -⟩ := t26n_real hwb b1 b2 b3 ew2 em1 ei em2 ep em3 et
  set t := w * w * (w * w * d64 wQ3 + (w * d64 wQ2 + d64 wQ1)) + w
  -- the cubic against `log(1 + w)`
  have hφ := p1Approx (by norm_num : (0 : ℝ) < 1) q26_poly (w := val w) ⟨hwm1, hwm2⟩ hwb
    (by norm_num : (1 : ℝ) / 54 < 1)
  simp only [List.map_cons, List.map_nil, div_one, Rat.cast_one] at hφ
  -- `y`
  have hl2 := Real.log_two_gt_d9
  have hlzb := abs_log_le hz7 hz141
  have h2k : (0 : ℝ) < 2 ^ ((q : ℤ) - 1024) := zpow_pos (by norm_num) _
  have hYd : Real.log (val th) + e * Real.log 2 = K * Real.log 2 + Real.log z := by
    rw [← hzx, Real.log_mul hz0.ne' h2k.ne', Real.log_zpow, hKd]; push_cast; ring
  have hY28' : 1 / 2 ^ 28 ≤ |(K : ℝ) * Real.log 2 + Real.log z| := by
    have : 0 ≤ (e : ℝ) * Real.log 2 := mul_nonneg (Nat.cast_nonneg e) (by linarith only [hl2])
    rw [← hYd, abs_of_pos (by linarith only [hY28, this] : (0 : ℝ) < _)]
    linarith only [hY28, this]
  rw [hYd]
  -- the last addition
  have hSb : |val s| ≤ 1101 := by
    rw [vs]
    have := abs_add_le ((K : ℝ) * ch) lh
    rw [abs_mul, abs_of_nonneg hch0] at this
    have h2 := mul_le_mul hKb hch1 hch0 (by norm_num)
    linarith only [this, h2, hlh]
  have fr : Fin64 (s + t) := add_fin fs ft (big4096 (by
    have := abs_add_le (val s) (val t); linarith only [this, hSb, bt]))
  have er := rn64 (val s + val t)
  rw [← add_val fr] at er
  refine ⟨fr, k26n_real (K := K) (S := val s) (t := val t)
    (P0 := hornR [1, (q1 : ℝ), q2, q3] (val w)) hz0 hr0 hlzb hwb hwsb ew rfl
    (fun h => hother h) (fun h => hone h) hcl hCL hll hlam vs rfl hY28' (by norm_num) hφ hT er⟩

end Mathri.Asinh
