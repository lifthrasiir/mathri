/-
The CellPoly `log1pf` rounds `log(1 + x)` in every mode (`log1pfCRFn_spec`), under an axiom of the
form `Mathri.TMD.Log1pfCell` and the checks of `LpCPOK` (on the signed kernel `lpKerM`):

* `0 < |x| < 2^-25`: `x·(1 ∓ 2^-26)` (`lpTiny_pos`, `lpTiny_neg`);
* `2^-25 ≤ |x|`, `-1 < x`: the unified division-free signed kernel (`lpKer_ok`) is within
  `3·2^-50·|log(1 + x)|` of `log(1 + x)` in every mode; `lp_main` combines it with the exception
  table `E` and the evaluated inputs `ev`;
* `+∞`, `-1`, below `-1`, NaN and `±0` as `Log1pEnds32` has them.

In round-to-nearest the rounding is the family's promise `.cr` (`log1pSpec32CR_of_RM`).
-/
module

public import Mathri.Log1p.F32.CR.Cell
public import Mathri.Log1p.F32.CR.Tiny
public import Mathri.Log1p.F32.P0.Spec
public import Mathri.Log1p.Spec
public import Mathri.Asinh.F32.CR.CellPoly.Check
public import Mathri.Asinh.F32.CR.CellPoly.Main
import Mathri.Asinh.F32.CR.CellPoly.Poly
import Mathri.Asinh.F32.CR.CellPoly.Tab
import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.Asinh.F32.Core
import Mathri.Log1p.F32.Word
import Mathri.Log1p.Real
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.F64.Mode
import FloatLib.Tactic.Interval

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-- Rounds `log(1 + x)` in the mode `m` on `(-1, ∞)` minus `0`, with the ends of `Log1pEnds32`. -/
def Log1pSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → -1 < F32.val x → F32.val x ≠ 0 →
    F32.IsRound m (Real.log (1 + F32.val x)) (f x)) ∧ Log1pEnds32 f

/-- `|log(1 + x)| ≤ 2^25` on the binary32 above `-1`. -/
theorem lp_abs_le {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x) :
    |Real.log (1 + F32.val x)| ≤ 2 ^ 25 := by
  have hg := gt_neg_one hx h1
  rcases le_or_gt 0 (F32.val x) with hp | hn
  · have hm := F32.abs_val_le_max hx
    have hM : F32.maxR ≤ 2 ^ 130 := by rw [F32.maxR, F32.posMax_eq]; norm_num
    have hl := log_le_100 hp (by rw [abs_of_nonneg hp] at hm; linarith only [hm, hM])
    rw [abs_of_nonneg (Real.log_nonneg (by linarith only [hp]))]
    linarith only [hl]
  · have hp : 0 < 1 + F32.val x := by linarith only [h1]
    have k := Real.one_sub_inv_le_log_of_pos hp
    have hl : Real.log (1 + F32.val x) ≤ 0 := Real.log_nonpos hp.le (by linarith only [hn])
    rw [abs_of_nonpos hl]
    have hi : (1 + F32.val x)⁻¹ ≤ 2 ^ 24 := by
      rw [inv_le_comm₀ hp (by norm_num)]; linarith only [hg]
    linarith only [k, hi]

/-! ## Degree-6 minimax polynomial on `[-1/256 - 2^-50, 1/256 + 2^-50]` -/

private def lpQ2 : ℚ := -1 / 2
private def lpQ3 : ℚ := 6004799502973415 / 18014398509481984
private def lpQ4 : ℚ := -137438953463 / 549755813888
private def lpQ5 : ℚ := 900732196809237 / 4503599627370496
private def lpQ6 : ℚ := -3002451291187909 / 18014398509481984

private noncomputable def lpPoly6R (r : ℝ) : ℝ :=
  r * r * ((lpQ2 : ℝ) + r * ((lpQ3 : ℝ) + r * ((lpQ4 : ℝ) + r * ((lpQ5 : ℝ) + r * (lpQ6 : ℝ)))))

private theorem lpC2_spec : Fin64 (f64w wLpC2) ∧ val (f64w wLpC2) = (lpQ2 : ℝ) ∧ |(lpQ2 : ℝ)| ≤ 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLpC2) (q := lpQ2) (by decide +kernel)
  exact ⟨f, v, by unfold lpQ2; norm_num⟩

private theorem lpC3_spec : Fin64 (f64w wLpC3) ∧ val (f64w wLpC3) = (lpQ3 : ℝ) ∧ |(lpQ3 : ℝ)| ≤ 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLpC3) (q := lpQ3) (by decide +kernel)
  exact ⟨f, v, by unfold lpQ3; norm_num⟩

private theorem lpC4_spec : Fin64 (f64w wLpC4) ∧ val (f64w wLpC4) = (lpQ4 : ℝ) ∧ |(lpQ4 : ℝ)| ≤ 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLpC4) (q := lpQ4) (by decide +kernel)
  exact ⟨f, v, by unfold lpQ4; norm_num⟩

private theorem lpC5_spec : Fin64 (f64w wLpC5) ∧ val (f64w wLpC5) = (lpQ5 : ℝ) ∧ |(lpQ5 : ℝ)| ≤ 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLpC5) (q := lpQ5) (by decide +kernel)
  exact ⟨f, v, by unfold lpQ5; norm_num⟩

private theorem lpC6_spec : Fin64 (f64w wLpC6) ∧ val (f64w wLpC6) = (lpQ6 : ℝ) ∧ |(lpQ6 : ℝ)| ≤ 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLpC6) (q := lpQ6) (by decide +kernel)
  exact ⟨f, v, by unfold lpQ6; norm_num⟩

set_option maxHeartbeats 4000000 in
private theorem lpPoly6_real {r : ℝ} (hr : |r| ≤ 1 / 256 + 1 / 2 ^ 50) :
    |lpPoly6R r - (Real.log (1 + r) - r)| ≤ 2 / 10 * |r| / 2 ^ 52 + |r| / 2 ^ 97 := by
  have hrI : r ∈ Set.Icc (-(1 / 256 + 1 / 2 ^ 50 : ℝ)) (1 / 256 + 1 / 2 ^ 50) := abs_le.1 hr
  have hr127 : |r| ≤ 1 / 127 := hr.trans (by norm_num)
  have ht := Real.abs_log_sub_add_sum_range_le (x := -r) (by rw [abs_neg]; linarith only [hr127]) 14
  rw [abs_neg, sub_neg_eq_add] at ht
  have hs : ∑ i ∈ Finset.range 14, (-r) ^ (i + 1) / (i + 1) = -cpLogT r := by
    unfold cpLogT
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [neg_pow, pow_succ]; ring
  rw [hs] at ht
  have hl : |cpLogT r - Real.log (1 + r)| ≤ |r| ^ 15 / (1 - |r|) := by
    rw [abs_sub_comm]; convert ht using 2; ring
  have hb : |r| ^ 15 / (1 - |r|) ≤ |r| / 2 ^ 97 := by
    have ha := abs_nonneg r
    rw [div_le_div_iff₀ (by linarith only [hr127]) (by norm_num)]
    have h14 : |r| ^ 14 ≤ (1 / 127) ^ 14 := pow_le_pow_left₀ ha hr127 14
    have : |r| ^ 15 = |r| * |r| ^ 14 := by ring
    rw [this]
    have e : (1 / 127 : ℝ) ^ 14 * 2 ^ 97 ≤ 1 - 1 / 127 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left h14 ha]
  have e : lpPoly6R r - (cpLogT r - r) = r * (r * (r *
      (((6004799502973415 / 18014398509481984 : ℝ) - 1 / 3) +
      r * (((-137438953463 / 549755813888 : ℝ) + 1 / 4) +
      r * (((900732196809237 / 4503599627370496 : ℝ) - 1 / 5) +
      r * (((-3002451291187909 / 18014398509481984 : ℝ) + 1 / 6) +
      r * ((-1 / 7 : ℝ) + r * ((1 / 8 : ℝ) + r * ((-1 / 9 : ℝ) + r * ((1 / 10 : ℝ) +
      r * ((-1 / 11 : ℝ) + r * ((1 / 12 : ℝ) + r * ((-1 / 13 : ℝ) + r * (1 / 14 : ℝ)))))))))))))) := by
    simp only [lpPoly6R, lpQ2, lpQ3, lpQ4, lpQ5, lpQ6, cpLogT, Finset.sum_range_succ, Finset.sum_range_zero]
    push_cast; ring
  have hH : |r * (r * (((6004799502973415 / 18014398509481984 : ℝ) - 1 / 3) +
      r * (((-137438953463 / 549755813888 : ℝ) + 1 / 4) +
      r * (((900732196809237 / 4503599627370496 : ℝ) - 1 / 5) +
      r * (((-3002451291187909 / 18014398509481984 : ℝ) + 1 / 6) +
      r * ((-1 / 7 : ℝ) + r * ((1 / 8 : ℝ) + r * ((-1 / 9 : ℝ) + r * ((1 / 10 : ℝ) +
      r * ((-1 / 11 : ℝ) + r * ((1 / 12 : ℝ) + r * ((-1 / 13 : ℝ) + r * (1 / 14 : ℝ)))))))))))))| ≤
      2 / 10 / 2 ^ 52 := by
    interval (depth := 10) (precision := 128)
  have hp : |lpPoly6R r - (cpLogT r - r)| ≤ 2 / 10 * |r| / 2 ^ 52 := by
    rw [e, abs_mul]
    calc |r| * _ ≤ |r| * (2 / 10 / 2 ^ 52) := mul_le_mul_of_nonneg_left hH (abs_nonneg r)
      _ = 2 / 10 * |r| / 2 ^ 52 := by ring
  calc |lpPoly6R r - (Real.log (1 + r) - r)|
      = |(lpPoly6R r - (cpLogT r - r)) + (cpLogT r - Real.log (1 + r))| := by ring_nf
    _ ≤ |lpPoly6R r - (cpLogT r - r)| + |cpLogT r - Real.log (1 + r)| := abs_add_le _ _
    _ ≤ 2 / 10 * |r| / 2 ^ 52 + |r| / 2 ^ 97 := add_le_add hp (hl.trans hb)

/-- `a + r·b` for `|a|, |b| ≤ 1` and `|r| ≤ 1/255`. -/
private theorem lp_lin (m : Mode) {r a b : Binary64} (fr : Fin64 r) (fa : Fin64 a) (fb : Fin64 b)
    (hr : |val r| ≤ 1 / 255) (ha : |val a| ≤ 1) (hb : |val b| ≤ 1) :
    Fin64 (add64M m a (mul64M m r b)) ∧
      |val (add64M m a (mul64M m r b)) - (val a + val r * val b)| ≤ 102 / 100 / 2 ^ 52 ∧
      |val a + val r * val b| ≤ 1 + 1 / 255 := by
  have hrb : |val r * val b| ≤ 1 / 255 * 1 := pm hr hb
  obtain ⟨f1, e1⟩ := mulA m fr fb (ex0 r) hr (ex0 b) hb (S := 1 / 255) (by norm_num) (by norm_num)
  obtain ⟨f2, e2⟩ := addA m fa f1 (ex0 a) e1 (S := 1 + 1 / 255 + 1 / 2 ^ 50) (by
    norm_num at hrb e1 ⊢; linarith only [ha, hrb]) (by norm_num)
  refine ⟨f2, ?_, ?_⟩
  · norm_num at e2 ⊢; linarith only [e2]
  · have := abs_add_le (val a) (val r * val b); linarith only [this, ha, hrb]

/-- Degree-6 Estrin scheme in any mode on `|r| ≤ 1/255`. -/
private theorem lpPoly6M_err (m : Mode) {r : Binary64} (fr : Fin64 r) (hr : |val r| ≤ 1 / 255) :
    Fin64 (lpPoly6M m r) ∧
      |val (lpPoly6M m r) - lpPoly6R (val r)| ≤ |val r| / 2 ^ 56 + 1 / 2 ^ 995 := by
  obtain ⟨f2, v2, b2⟩ := lpC2_spec
  obtain ⟨f3, v3, b3⟩ := lpC3_spec
  obtain ⟨f4, v4, b4⟩ := lpC4_spec
  obtain ⟨f5, v5, b5⟩ := lpC5_spec
  obtain ⟨f6, v6, b6⟩ := lpC6_spec
  rw [← v2] at b2; rw [← v3] at b3; rw [← v4] at b4; rw [← v5] at b5; rw [← v6] at b6
  set R := val r
  have hR0 : 0 ≤ |R| := abs_nonneg R
  have hRR : |R * R| ≤ 1 / 255 * (1 / 255) := pm hr hr
  have hsq : |R * R| = |R| * |R| := abs_mul R R
  have hsq1 : |R| * |R| ≤ |R| / 255 := by
    have := mul_le_mul_of_nonneg_left hr hR0; linarith only [this]
  obtain ⟨fr2, er2, -⟩ := mulS m fr fr (S := |R * R|) le_rfl (by linarith only [hRR])
  set r2 := mul64M m r r
  have hRRb : |R * R| ≤ 1 / 2 ^ 15 := hRR.trans (by norm_num)
  have er2' : |val r2 - R * R| ≤ 1 / 2 ^ 60 := by norm_num at hRR er2 ⊢; linarith only [hRR, er2]
  obtain ⟨fr4, er4⟩ := mulA m fr2 fr2 er2' hRRb er2' hRRb (S := 1 / 2 ^ 29) (by norm_num) (by norm_num)
  set r4 := mul64M m r2 r2
  have er4' : |val r4 - R * R * (R * R)| ≤ 1 / 2 ^ 70 := by norm_num at er4 ⊢; linarith only [er4]
  have hR4 : |R * R * (R * R)| ≤ 1 / 2 ^ 15 * (1 / 2 ^ 15) := pm hRRb hRRb
  obtain ⟨fpa, epa, hpa⟩ := lp_lin m fr f2 f3 hr b2 b3
  obtain ⟨fpb, epb, hpb⟩ := lp_lin m fr f4 f5 hr b4 b5
  set pa := add64M m (f64w wLpC2) (mul64M m r (f64w wLpC3))
  set pb := add64M m (f64w wLpC4) (mul64M m r (f64w wLpC5))
  set A := val (f64w wLpC2) + R * val (f64w wLpC3)
  set B := val (f64w wLpC4) + R * val (f64w wLpC5)
  set C := val (f64w wLpC6)
  obtain ⟨fm1, em1⟩ := mulA m fr2 fpb er2' hRRb epb hpb (S := 1 / 2 ^ 14) (by norm_num) (by norm_num)
  set m1 := mul64M m r2 pb
  obtain ⟨fm2, em2⟩ := mulA m fr4 f6 er4' hR4 (ex0 _) b6 (S := 1 / 2 ^ 29) (by norm_num) (by norm_num)
  set m2 := mul64M m r4 (f64w wLpC6)
  have hm1 : |R * R * B| ≤ 1 / 2 ^ 15 * (1 + 1 / 255) := pm hRRb hpb
  have hm2 : |R * R * (R * R) * C| ≤ 1 / 2 ^ 15 * (1 / 2 ^ 15) * 1 := pm hR4 b6
  obtain ⟨ft1, et1⟩ := addA m fpa fm1 epa em1 (S := 102 / 100) (by
    norm_num at hpa hm1 em1 ⊢; linarith only [hpa, hm1]) (by norm_num)
  set t1 := add64M m pa m1
  obtain ⟨fS, eS⟩ := addA m ft1 fm2 et1 em2 (S := 103 / 100) (by
    have := abs_add_le A (R * R * B)
    norm_num at hpa hm1 hm2 em1 em2 this ⊢; linarith only [hpa, hm1, hm2, this]) (by norm_num)
  set Sv := add64M m t1 m2
  set Sx := A + R * R * B + R * R * (R * R) * C
  have eS' : |val Sv - Sx| ≤ 4 / 2 ^ 52 := by norm_num at em1 em2 eS ⊢; linarith only [em1, em2, eS]
  have hSx : |Sx| ≤ 102 / 100 := by
    have := abs_add_le (A + R * R * B) (R * R * (R * R) * C)
    have := abs_add_le A (R * R * B)
    linarith
  have hSv : |val Sv| ≤ 103 / 100 := by
    have := abs_le_of_sub eS'; norm_num at this ⊢; linarith only [this, hSx]
  have hr2a : |val r2| ≤ |R| * |R| * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000 := by
    have := abs_le_of_sub er2; rw [hsq] at this; linarith only [this]
  obtain ⟨fq, eq, -⟩ := mulS m fr2 fS (S := (|R| * |R| * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000) *
    (103 / 100)) (pm hr2a hSv) (by
      have : |R| * |R| ≤ 1 := by linarith only [hsq1, hr]
      nlinarith only [this])
  have hdiff : |val r2 * val Sv - R * R * Sx| ≤
      (|R| * |R| / 2 ^ 52 + 1 / 2 ^ 1000) * (103 / 100) + |R| * |R| * (4 / 2 ^ 52) := by
    have e1 : |val r2 - R * R| ≤ |R| * |R| / 2 ^ 52 + 1 / 2 ^ 1000 := by rw [hsq] at er2; exact er2
    have := err_mul e1 eS' (le_of_eq hsq) hSv
    linarith only [this]
  refine ⟨fq, ?_⟩
  have hpoly : lpPoly6R R = R * R * Sx := by
    simp only [Sx, A, B, C, lpPoly6R, v2, v3, v4, v5, v6]; ring
  have hdef : lpPoly6M m r = mul64M m r2 Sv := rfl
  rw [hdef, hpoly]
  have k := abs_sub_le (val (mul64M m r2 Sv)) (val r2 * val Sv) (R * R * Sx)
  have eq' : |val (mul64M m r2 Sv) - val r2 * val Sv| ≤
      (|R| * |R| * (1 + 1 / 2 ^ 52) + 1 / 2 ^ 1000) * (103 / 100) / 2 ^ 52 + 1 / 2 ^ 1000 := eq
  linarith only [eq', hdiff, k, hsq1, hR0]

/-- `s = r + lpPoly6M r` in any mode on `|r| ≤ 1/256 + 2^-50`: within `1.3·|r|/2^52 + 2^-990`. -/
private theorem lpS6_err (m : Mode) {r : Binary64} (fr : Fin64 r)
    (hr : |val r| ≤ 1 / 256 + 1 / 2 ^ 50) :
    Fin64 (add64M m r (lpPoly6M m r)) ∧
      |val (add64M m r (lpPoly6M m r)) - Real.log (1 + val r)| ≤
        13 / 10 * |val r| / 2 ^ 52 + 1 / 2 ^ 990 ∧
      |val (add64M m r (lpPoly6M m r))| ≤ 101 / 100 * |val r| + 1 / 2 ^ 990 := by
  set R := val r
  have hR0 := abs_nonneg R
  have hr255 : |R| ≤ 1 / 255 := hr.trans (by norm_num)
  have hsq1 : |R| * |R| ≤ |R| / 255 := by
    have := mul_le_mul_of_nonneg_left hr255 hR0; linarith only [this]
  obtain ⟨fq, eq⟩ := lpPoly6M_err m fr hr255
  set q := lpPoly6M m r
  have hp := lpPoly6_real hr
  have hl : |Real.log (1 + R) - R| ≤ |R| * |R| * (255 / 254) := by
    have h := Real.abs_log_sub_add_sum_range_le (x := -R) (by rw [abs_neg]; linarith only [hr255]) 1
    simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_neg,
      sub_neg_eq_add] at h
    rw [show Real.log (1 + R) - R = -R + Real.log (1 + R) by ring]
    refine h.trans ?_
    rw [div_le_iff₀ (by linarith only [hr255]), sq]
    have : |R| * |R| * |R| ≤ |R| * |R| * (1 / 255) := mul_le_mul_of_nonneg_left hr255 (by positivity)
    nlinarith only [this]
  have hq : |val q| ≤ |R| / 200 + 1 / 2 ^ 995 := by
    have k1 := abs_le_of_sub eq
    have k2 := abs_le_of_sub hp
    linarith only [k1, k2, hl, hsq1, hR0]
  have hRq : |R + val q| ≤ 1 := by
    have := abs_add_le R (val q); linarith only [this, hq, hr255]
  obtain ⟨fs, es, bs⟩ := addS m fr fq (S := |R + val q|) le_rfl (by linarith only [hRq])
  have hRq2 : |R + val q| ≤ |R| + |val q| := abs_add_le R (val q)
  refine ⟨fs, ?_, ?_⟩
  · have t1 := abs_sub_le (val (add64M m r q)) (R + val q) (R + lpPoly6R R)
    have t2 := abs_sub_le (val (add64M m r q)) (R + lpPoly6R R) (Real.log (1 + R))
    have e1 : |R + val q - (R + lpPoly6R R)| = |val q - lpPoly6R R| := by congr 1; ring
    have e2 : |R + lpPoly6R R - Real.log (1 + R)| = |lpPoly6R R - (Real.log (1 + R) - R)| := by
      congr 1; ring
    rw [e1] at t1; rw [e2] at t2
    linarith only [t1, t2, es, eq, hp, hRq2, hq, hR0]
  · linarith only [bs, hRq2, hq, hR0]

/-- Lipschitz bound on `|a|, |b| ≤ 1/255`. -/
private theorem lp_lip {a b : ℝ} (ha : |a| ≤ 1 / 255) (hb : |b| ≤ 1 / 255) :
    |Real.log (1 + a) - Real.log (1 + b)| ≤ 102 / 100 * |a - b| := by
  have ha' := abs_le.1 ha; have hb' := abs_le.1 hb
  have h1a : 0 < 1 + a := by linarith only [ha'.1]
  have h1b : 0 < 1 + b := by linarith only [hb'.1]
  set δ := (a - b) / (1 + b)
  have hδ : |δ| ≤ 1 / 127 := by
    rw [show δ = (a - b) / (1 + b) from rfl, abs_div, abs_of_pos h1b, div_le_iff₀ h1b]
    have : |a - b| ≤ 2 / 255 := by
      have := abs_sub_le a 0 b; rw [sub_zero, zero_sub, abs_neg] at this; linarith only [this, ha, hb]
    linarith only [this, hb'.1]
  have hdiv : (1 + a) / (1 + b) = 1 + δ := by
    rw [show δ = (a - b) / (1 + b) from rfl]; field_simp; ring
  rw [← Real.log_div h1a.ne' h1b.ne', hdiv]
  have hser := Real.abs_log_sub_add_sum_range_le (x := -δ) (by rw [abs_neg]; linarith only [hδ]) 1
  simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_neg,
    sub_neg_eq_add] at hser
  have h2 : |Real.log (1 + δ) - δ| ≤ |δ| ^ 2 / (1 - |δ|) := by
    rwa [show -δ + Real.log (1 + δ) = Real.log (1 + δ) - δ by ring] at hser
  have h3 : |Real.log (1 + δ)| ≤ |δ| + |δ| ^ 2 / (1 - |δ|) := by
    have := abs_sub_abs_le_abs_sub (Real.log (1 + δ)) δ; linarith only [this, h2]
  have h4 : |δ| ^ 2 / (1 - |δ|) ≤ |δ| / 126 := by
    rw [div_le_iff₀ (by linarith only [hδ])]
    have hδ0 := abs_nonneg δ; nlinarith only [hδ, hδ0]
  have h5 : |δ| ≤ 255 / 254 * |a - b| := by
    rw [show δ = (a - b) / (1 + b) from rfl, abs_div, abs_of_pos h1b, div_le_iff₀ h1b]
    have := abs_nonneg (a - b); nlinarith only [hb'.1, this]
  linarith only [h3, h4, h5, abs_nonneg (a - b)]

/-! ## The signed kernel `lpKerM` is within `3·2^-50·|log(1 + x)|` -/

theorem lpKer_ok (m : Mode) {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ}
    (hF : CPWordsFacts W c2 c3 c4 c5 c6 c7) {x : Binary32}
    (hx : F32.Fin32 x) (ht : 1 / 2 ^ 25 ≤ |F32.val x|) (h1 : -1 < F32.val x) :
    Fin64 (lpKerM m W (wordOf x)) ∧
      |val (lpKerM m W (wordOf x)) - Real.log (1 + F32.val x)| ≤
        Mathri.TMD.asinhfCellB (|Real.log (1 + F32.val x)|) := by
  unfold Mathri.TMD.asinhfCellB
  obtain ⟨fz, hlo, hhi, hexz, hlogz⟩ := lpZ_spec m hx h1 ht
  obtain ⟨e, j, ρ, he1, he2, hj, fkd, vkd, eLH, eLL, hvz, hρ, hexr, fr, er, hsep⟩ :=
    lpFastRed_spec m hF fz hlo hhi
  obtain ⟨f2H, f2L, h2M, h2H, h2L, h2E⟩ := hF.l2
  obtain ⟨-, fLH, fLL, E⟩ := hF.tab j hj
  set uz := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (lpZ m x))
  set ur := lpUr uz
  set r := lpRed m W uz ur
  have hr : |val r| ≤ 1 / 256 + 1 / 2 ^ 50 := by
    have := abs_le_of_sub er; linarith only [this, hρ]
  obtain ⟨fs, es, bs⟩ := lpS6_err m fr hr
  set s := add64M m r (lpPoly6M m r)
  obtain ⟨fA, vA⟩ := lp_A_signed m fkd vkd he1 he2 f2H h2M h2H fLH E.lhM E.lhB
  obtain ⟨fa2, ea2, ba2, ha2_0⟩ := lp_a2_signed m fkd vkd he1 he2 f2L h2L fLL E.llB
  set A := add64M m (mul64M m (lpKd m ur) (f64w W.wL2H)) (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat)
  set a2 := add64M m (mul64M m (lpKd m ur) (f64w W.wL2L)) (ExecFloat.Binary.ofNatBits (W.LL.getD j 0).toNat)
  have ha2s : |val a2 + val s| ≤ 134 / 2 ^ 44 + 101 / 100 * |val r| + 1 / 2 ^ 990 := by
    have := abs_add_le (val a2) (val s); linarith only [this, ba2, bs]
  obtain ⟨fB, eB, -⟩ := addS m fa2 fs (S := |val a2 + val s|) le_rfl (by linarith only [ha2s, hr])
  set B := add64M m a2 s
  have he_abs : |(e : ℝ)| ≤ 129 := by rw [abs_le]; constructor <;> exact_mod_cast (by omega : _)
  have hAB0 : |val A + val B| ≤ 2 ^ 1000 := by
    have h1' : |val A| ≤ 130 := by
      rw [vA]
      have := abs_add_le ((e : ℝ) * val (f64w W.wL2H)) (val (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat : Binary64))
      have hm : |(e : ℝ) * val (f64w W.wL2H)| ≤ 129 * 1 := by
        rw [abs_mul]; exact mul_le_mul he_abs h2H (abs_nonneg _) (by norm_num)
      linarith only [this, hm, E.lhB]
    have hB := abs_le_of_sub eB
    have h2' := abs_add_le (val A) (val B)
    linarith only [h1', hB, h2', ha2s, hr]
  obtain ⟨fy, ey, -⟩ := addS m fA fB (S := |val A + val B|) le_rfl hAB0
  have hdef : lpKerM m W (wordOf x) = add64M m A B := by
    unfold lpKerM; rw [ofNatBits_wordOf]; dsimp only [lpUz]
    change add64M m (add64M m (mul64M m (lpKd m ur) (f64w W.wL2H)) (cpTab W.LH ur))
      (add64M m (add64M m (mul64M m (lpKd m ur) (f64w W.wL2L)) (cpTab W.LL ur)) s) = _
    rw [eLH, eLL]
  rw [hdef]
  refine ⟨fy, ?_⟩
  set Lz := Real.log (val (lpZ m x))
  set Lx := Real.log (1 + F32.val x)
  have hLz_split : Lz = (e : ℝ) * Real.log 2 + Real.log (1 + (j : ℝ) / 128) + Real.log (1 + ρ) := by
    have h1j : (0 : ℝ) < 1 + (j : ℝ) / 128 := by positivity
    have h1ρ : 0 < 1 + ρ := by have := (abs_le.1 hρ).1; linarith only [this]
    have h2e : (0 : ℝ) < (2 : ℝ) ^ e := by positivity
    rw [show Lz = Real.log (val (lpZ m x)) from rfl, hvz, Real.log_mul (mul_pos h2e h1j).ne' h1ρ.ne',
      Real.log_mul h2e.ne' h1j.ne', Real.log_zpow]
  have hLz_err : |val (add64M m A B) - Lz| ≤ 29 / 10 / 2 ^ 50 * |Lz| := by
    by_cases h00 : e = 0 ∧ j = 0
    · obtain ⟨he0, hj0⟩ := h00
      obtain ⟨-, hlh0, hll0⟩ := E.zero hj0
      have hvA0 : val A = 0 := by rw [vA, he0, hlh0]; simp
      have hva20 : val a2 = 0 := ha2_0 ⟨he0, hll0⟩
      have hvB : val B = val s := by
        have hsum : val a2 + val s = val s := by rw [hva20, zero_add]
        have hg : OnGrid (val a2 + val s) := by rw [hsum]; exact onGrid_val fs
        have hb : |val a2 + val s| ≤ 2 ^ (1023 : ℤ) := by linarith only [ha2s, hr]
        rw [(addM_exact m fa2 fs hb hg).2, hsum]
      have hvy : val (add64M m A B) = val s := by
        have hsum : val A + val B = val B := by rw [hvA0, zero_add]
        have hg : OnGrid (val A + val B) := by rw [hsum]; exact onGrid_val fB
        have hb : |val A + val B| ≤ 2 ^ (1023 : ℤ) := hAB0.trans (by norm_num)
        rw [(addM_exact m fA fB hb hg).2, hsum, hvB]
      have hvr : val r = ρ := hexr ⟨he0, hj0⟩
      have hLz_eq : Lz = Real.log (1 + ρ) := by rw [hLz_split, he0, hj0]; simp
      have hρ_ge : 1 / 2 ^ 25 ≤ |ρ| := by
        have hlt52 : F32.val x < 2 ^ 52 := by
          by_contra hc; push Not at hc
          have h52 : (2 : ℝ) ^ 52 ≤ 1 + F32.val x := by linarith only [hc]
          have h1' : Real.log ((2 : ℝ) ^ 52) ≤ Lx := Real.log_le_log (by positivity) h52
          rw [Real.log_pow] at h1'
          have hl2 : (693 / 1000 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
          have hLxpos : 36 ≤ Lx := by push_cast at h1'; linarith only [h1', hl2]
          have hLzpos : 35 ≤ Lz := by
            have := abs_le.1 hlogz
            rw [abs_of_nonneg (by linarith only [hLxpos])] at this; linarith only [this.1, hLxpos]
          have hLz_hi : Lz ≤ 1 := by
            rw [hLz_eq]
            have := Real.log_le_sub_one_of_pos (show 0 < 1 + ρ by
              have := (abs_le.1 hρ).1; linarith only [this])
            have := (abs_le.1 hρ).2; linarith only [this, ‹Real.log (1 + ρ) ≤ 1 + ρ - 1›]
          linarith only [hLzpos, hLz_hi]
        have hzv : 1 + F32.val x = 1 + ρ := by rw [← hexz hlt52, hvz, he0, hj0]; norm_num
        have : ρ = F32.val x := by linarith only [hzv]
        rwa [this]
      have hLz_ge : 9 / 10 * |ρ| ≤ |Lz| := by
        rw [hLz_eq]
        have hlip := lp_lip (hρ.trans (by norm_num)) (by norm_num : |(0 : ℝ)| ≤ 1 / 255)
        have h1' := Real.abs_log_sub_add_sum_range_le (x := -ρ) (by rw [abs_neg]; linarith only [hρ]) 1
        simp only [Finset.sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_neg,
          sub_neg_eq_add] at h1'
        have h2' : |Real.log (1 + ρ) - ρ| ≤ |ρ| ^ 2 / (1 - |ρ|) := by
          rwa [show -ρ + Real.log (1 + ρ) = Real.log (1 + ρ) - ρ by ring] at h1'
        have h3' : |ρ| ^ 2 / (1 - |ρ|) ≤ |ρ| / 100 := by
          rw [div_le_iff₀ (by linarith only [hρ])]
          have := abs_nonneg ρ; nlinarith only [hρ, this]
        have t := abs_sub_abs_le_abs_sub ρ (Real.log (1 + ρ))
        rw [abs_sub_comm] at t
        linarith only [t, h2', h3', abs_nonneg ρ]
      have hη : (1 : ℝ) / 2 ^ 990 ≤ |ρ| / 2 ^ 900 := by
        rw [le_div_iff₀ (by norm_num)]; linarith only [hρ_ge]
      rw [hvy, hLz_eq]
      rw [hvr] at es
      rw [hLz_eq] at hLz_ge
      linarith only [es, hLz_ge, hη, abs_nonneg ρ]
    · have hne : e ≠ 0 ∨ j ≠ 0 := by tauto
      have hLz_ge : 1 / 513 ≤ |Lz| := hsep hne
      have hlip := lp_lip (hr.trans (by norm_num)) (hρ.trans (by norm_num))
      set l2h := val (f64w W.wL2H); set l2l := val (f64w W.wL2L)
      set lh := val (ExecFloat.Binary.ofNatBits (W.LH.getD j 0).toNat : Binary64)
      set ll := val (ExecFloat.Binary.ofNatBits (W.LL.getD j 0).toNat : Binary64)
      have T1 : |(e : ℝ) * (l2h + l2l - Real.log 2)| ≤ 129 / 2 ^ 80 := by
        rw [abs_mul]
        calc |(e : ℝ)| * |l2h + l2l - Real.log 2| ≤ 129 * (1 / 2 ^ 80) :=
              mul_le_mul he_abs h2E (abs_nonneg _) (by norm_num)
          _ = 129 / 2 ^ 80 := by ring
      have T6 : |val B - (val a2 + val s)| ≤
          (134 / 2 ^ 44 + 101 / 100 * (1 / 256 + 1 / 2 ^ 50) + 1 / 2 ^ 990) / 2 ^ 52 + 1 / 2 ^ 1000 := by
        have h1' : |val a2 + val s| ≤ 134 / 2 ^ 44 + 101 / 100 * (1 / 256 + 1 / 2 ^ 50) + 1 / 2 ^ 990 := by
          linarith only [ha2s, hr]
        have := div_le_div_of_nonneg_right h1' (show (0 : ℝ) ≤ 2 ^ 52 by norm_num)
        linarith only [eB, this]
      have key : val A + val B - Lz =
          (e : ℝ) * (l2h + l2l - Real.log 2) + (lh + ll - Real.log (1 + (j : ℝ) / 128)) +
          (val a2 - ((e : ℝ) * l2l + ll)) + (val s - Real.log (1 + val r)) +
          (Real.log (1 + val r) - Real.log (1 + ρ)) + (val B - (val a2 + val s)) := by
        rw [vA, hLz_split]; ring
      have hD : |val A + val B - Lz| ≤ 130 / 2 ^ 80 + 1 / 2 ^ 87 +
          (13 / 10 * (1 / 256 + 1 / 2 ^ 50) / 2 ^ 52 + 1 / 2 ^ 990) +
          102 / 100 * (16 / 10 * (1 / 256) / 2 ^ 52 + 1 / 2 ^ 1000) +
          ((134 / 2 ^ 44 + 101 / 100 * (1 / 256 + 1 / 2 ^ 50) + 1 / 2 ^ 990) / 2 ^ 52 + 1 / 2 ^ 1000) := by
        rw [key]
        have a1 := abs_le.1 T1; have a2' := abs_le.1 E.logE; have a3 := abs_le.1 ea2
        have a4 := abs_le.1 es; have a5 := abs_le.1 hlip; have a6 := abs_le.1 T6
        have hlip' : |Real.log (1 + val r) - Real.log (1 + ρ)| ≤
            102 / 100 * (16 / 10 * (1 / 256) / 2 ^ 52 + 1 / 2 ^ 1000) := by
          linarith only [hlip, er, hρ]
        have a5' := abs_le.1 hlip'
        rw [abs_le]; constructor <;>
          linarith only [a1.1, a1.2, a2'.1, a2'.2, a3.1, a3.2, a4.1, a4.2, a5'.1, a5'.2, a6.1, a6.2, hr]
      have hAB_le : |val A + val B| ≤ |Lz| + |val A + val B - Lz| := by
        have := abs_sub_abs_le_abs_sub (val A + val B) Lz; linarith only [this]
      have t := abs_sub_le (val (add64M m A B)) (val A + val B) Lz
      linarith only [t, ey, hAB_le, hD, hLz_ge]
  -- Combine with `|Lz - Lx| ≤ |Lx| / 2^56`
  have hLz_le_Lx : |Lz| ≤ |Lx| + |Lx| / 2 ^ 56 := by
    have := abs_sub_abs_le_abs_sub Lz Lx; linarith only [this, hlogz]
  have t := abs_sub_le (val (add64M m A B)) Lz Lx
  linarith only [t, hLz_err, hlogz, hLz_le_Lx, abs_nonneg Lx]

/-! ## Signed CellPoly checks and `lp_main` -/

/-- Every evaluated input `(w, ys)` is listed in `near` with a cell `n` that holds `±y` (with the
sign of `w`) strictly in every mode `m`. -/
def lpEvalOK (near : List (ℕ × ℕ)) (ev : List (ℕ × List ℕ)) : Bool :=
  ev.all fun p => match near.lookup p.1 with
    | some n => allModes.all fun m =>
        let y := f64w (p.2.getD (modeIx m) 0)
        if p.1 < 2 ^ 31 then cpInCell n y else cpInCell n (-y)
    | none => false

/-- Bundle of rational and evaluation checks for `mathri_log1pf_cr`. -/
structure LpCPOK (W : CPWords) (c2 c3 c4 c5 c6 c7 : ℚ) (E near : List (ℕ × ℕ))
    (ev : List (ℕ × List ℕ)) : Prop where
  words : cpWordsOK W c2 c3 c4 c5 c6 c7 = true
  excOK : cpExcOKS E near = true
  evalOK : lpEvalOK near ev = true
  cover : cpCover near (ev.map Prod.fst ++ E.map Prod.fst) = true
  run : ∀ m : Mode, cpEvalRun m (lpKerM m W) ev = true

private theorem cpLook_none' {E : List (ℕ × ℕ)} {a : BitVec 32} (h : cpLook E a = none) :
    ∀ p ∈ E, a ≠ BitVec.ofNat 32 p.1 := by
  induction E with
  | nil => simp
  | cons p l ih =>
    by_cases hw : a = BitVec.ofNat 32 p.1
    · simp only [cpLook, hw, ↓reduceIte, reduceCtorEq] at h
    · simp only [cpLook, hw, ↓reduceIte] at h
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hw
      · exact ih h q hq

private theorem cpLook_some' {E : List (ℕ × ℕ)} {a : BitVec 32} {z : ℕ} (h : cpLook E a = some z) :
    ∃ p ∈ E, BitVec.ofNat 32 p.1 = a ∧ p.2 = z := by
  induction E with
  | nil => simp [cpLook] at h
  | cons p l ih =>
    by_cases hw : a = BitVec.ofNat 32 p.1
    · simp only [cpLook, hw, ↓reduceIte, Option.some_inj] at h
      exact ⟨p, List.mem_cons_self, hw.symm, h⟩
    · simp only [cpLook, hw, ↓reduceIte] at h
      obtain ⟨q, hq, e⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

private theorem lp_sgn {x : Binary32} (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0) :
    (wordOf x).toNat < (0#32 - (wordOf x >>> 31)).toNat ↔ F32.val x < 0 := by
  have hw := F32.bits32_lt x
  obtain ⟨s0, s1, -, -⟩ := F32.val_word_sign x hx
  have hf := F32.fin_ax hx
  rw [F32.ax_toNat, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at hf
  have e : (0#32 - (wordOf x >>> 31)).toNat =
      if ExecFloat.Binary.toNatBits x < 2 ^ 31 then 0 else 2 ^ 32 - 1 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, F32.wordOf_toNat, Nat.shiftRight_eq_div_pow]
    split_ifs with h
    · rw [Nat.div_eq_of_lt h]; simp
    · rw [show ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 by omega]; simp
  rw [e, F32.wordOf_toNat]
  split_ifs with h
  · simp only [Nat.not_lt_zero, false_iff, not_lt]; exact s0 h
  · have hn := s1 (not_lt.1 h)
    constructor
    · intro _; exact lt_of_le_of_ne hn hx0
    · intro _; omega

/-- Signed cell rounding helper: if `y` is finite with the same sign as `V ≠ 0` and `|y|, |V|` lie
in `(g25 n, g25 (n + 1))`, then `rndM m y` rounds `V`. -/
private theorem lp_round_signed (m : Mode) (n : ℕ) {y : Binary64} (hy : Fin64 y) {V : ℝ}
    (hsgn : (val y < 0 ↔ V < 0))
    (hy1 : F32.g25 n < |val y|) (hy2 : |val y| < F32.g25 (n + 1)) (hymax : |val y| ≤ F32.maxR)
    (hV1 : F32.g25 n < |V|) (hV2 : |V| < F32.g25 (n + 1)) :
    F32.IsRound m V (rndM m y) := by
  have hg := g25_nonneg n
  have hy0 : val y ≠ 0 := by
    intro h; rw [h, abs_zero] at hy1; linarith only [hg, hy1]
  exact F32.isRound_of_cell_signed m n hy hy0 hsgn hymax hy1 hy2 hV1 hV2

/-- `±a` with positive `a` in cell `n` rounds `V` when `neg ↔ V < 0`. -/
private theorem lp_round_exc (m : Mode) (neg : Prop) [Decidable neg] {a : Binary64} (ha : Fin64 a)
    {V : ℝ} {n : ℕ} (hneg : neg ↔ V < 0)
    (ha1 : F32.g25 n < val a) (ha2 : val a < F32.g25 (n + 1)) (hmax : val a ≤ F32.maxR)
    (hV1 : F32.g25 n < |V|) (hV2 : |V| < F32.g25 (n + 1)) :
    F32.IsRound m V (rndM m (if neg then -a else a)) := by
  have hg := g25_nonneg n
  have ha0 : 0 < val a := by linarith only [hg, ha1]
  by_cases hn : neg
  · simp only [hn, ↓reduceIte]
    have hv := val_neg ha
    exact lp_round_signed m n (neg_fin ha)
      (by rw [hv]; exact ⟨fun _ => hneg.1 hn, fun _ => by linarith only [ha0]⟩)
      (by rw [hv, abs_neg, abs_of_pos ha0]; exact ha1)
      (by rw [hv, abs_neg, abs_of_pos ha0]; exact ha2)
      (by rw [hv, abs_neg, abs_of_pos ha0]; exact hmax) hV1 hV2
  · simp only [hn, ↓reduceIte]
    exact lp_round_signed m n ha
      (by exact ⟨fun h => absurd h (not_lt.2 ha0.le), fun h => absurd (hneg.2 h) hn⟩)
      (by rw [abs_of_pos ha0]; exact ha1)
      (by rw [abs_of_pos ha0]; exact ha2)
      (by rw [abs_of_pos ha0]; exact hmax) hV1 hV2

/-- **The signed kernel path of `log1pf_cr`.** -/
private theorem lp_main {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : LpCPOK W c2 c3 c4 c5 c6 c7 E near ev)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x)
    (ht : 1 / 2 ^ 25 ≤ |F32.val x|) (hx0 : F32.val x ≠ 0)
    (hT : match near.lookup (wordOf x).toNat with
      | some n => F32.g25 n < |Real.log (1 + F32.val x)| ∧
          |Real.log (1 + F32.val x)| < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < |Real.log (1 + F32.val x)| -
            Mathri.TMD.asinhfCellB (|Real.log (1 + F32.val x)|) ∧
          |Real.log (1 + F32.val x)| + Mathri.TMD.asinhfCellB (|Real.log (1 + F32.val x)|) <
            F32.g25 (n + 1)) :
    F32.IsRound m (Real.log (1 + F32.val x))
      (cpExcS m E (0#32 - (wordOf x >>> 31)) (wordOf x) (rndM m (lpKerM m W (wordOf x)))) := by
  set V := Real.log (1 + F32.val x)
  have hux : BitVec.ofNat 32 (wordOf x).toNat = wordOf x := by
    apply BitVec.eq_of_toNat_eq; simp
  have hVneg : F32.val x < 0 ↔ V < 0 := by
    constructor
    · intro hn; exact Real.log_neg (by linarith only [h1]) (by linarith only [hn])
    · intro hV; by_contra hp; push Not at hp
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + F32.val x by linarith only [hp])
      linarith only [this, hV]
  unfold cpExcS
  cases hL : cpLook E (wordOf x) with
  | some z =>
    simp only
    obtain ⟨p, hpE, hp1, hp2⟩ := cpLook_some' hL
    obtain ⟨hp32, n, hl, zf, z1, z2, zmax⟩ := cpExcOKS_spec h.excOK hpE
    have hpa : p.1 = (wordOf x).toNat := by
      rw [← hp1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32]
    rw [hpa] at hl; rw [hl] at hT; rw [hp2] at zf z1 z2 zmax
    exact lp_round_exc m _ zf ((lp_sgn hx hx0).trans hVneg) z1 z2 zmax hT.1 hT.2
  | none =>
    simp only
    have hnone := cpLook_none' hL
    cases hl : near.lookup (wordOf x).toNat with
    | some n =>
      rw [hl] at hT
      have hmem := cpCover_spec h.cover hl
      rcases List.mem_append.1 hmem with hm | hm
      · obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
        have hrun := List.all_eq_true.1 (h.run m) p hp
        simp only [decide_eq_true_eq] at hrun
        have hok := List.all_eq_true.1 h.evalOK p hp
        rw [hp1, hl] at hok
        have hcm := List.all_eq_true.1 hok m (mem_allModes m)
        set y := lpKerM m W (wordOf x)
        have hy_eq : y = f64w (p.2.getD (modeIx m) 0) := by
          rw [show y = lpKerM m W (wordOf x) from rfl, ← hux, ← hp1]; exact hrun
        rw [← hy_eq] at hcm
        obtain ⟨s0, s1, -, -⟩ := F32.val_word_sign x hx
        by_cases hpos : (wordOf x).toNat < 2 ^ 31
        · simp only [hpos, ↓reduceIte] at hcm
          obtain ⟨fy, y1, y2, ymax⟩ := cpInCell_spec hcm
          have hg := g25_nonneg n
          have hy0 : 0 < val y := by linarith only [hg, y1]
          have hxp : 0 ≤ F32.val x := s0 (by rwa [← F32.wordOf_toNat])
          have hVp : 0 ≤ V := Real.log_nonneg (by linarith only [hxp])
          exact lp_round_signed m n fy
            ⟨fun h => absurd h (not_lt.2 hy0.le), fun h => absurd h (not_lt.2 hVp)⟩
            (by rw [abs_of_pos hy0]; exact y1) (by rw [abs_of_pos hy0]; exact y2)
            (by rw [abs_of_pos hy0]; exact ymax) hT.1 hT.2
        · simp only [hpos, ↓reduceIte] at hcm
          obtain ⟨fny, ny1, ny2, nymax⟩ := cpInCell_spec hcm
          have fy : Fin64 y := (lpKer_ok m (cpWordsOK_spec h.words) hx ht h1).1
          have hvn : val (-y) = -val y := val_neg fy
          rw [hvn] at ny1 ny2 nymax
          have hg := g25_nonneg n
          have hyn : val y < 0 := by linarith only [hg, ny1]
          have hxn : F32.val x < 0 := lt_of_le_of_ne
            (s1 (by rw [← F32.wordOf_toNat]; omega)) hx0
          have hVn : V < 0 := hVneg.1 hxn
          exact lp_round_signed m n fy ⟨fun _ => hVn, fun _ => hyn⟩
            (by rw [abs_of_neg hyn]; exact ny1) (by rw [abs_of_neg hyn]; exact ny2)
            (by rw [abs_of_neg hyn]; exact nymax) hT.1 hT.2
      · obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
        exact absurd (by rw [hp1, hux]) (hnone p hp)
    | none =>
      rw [hl] at hT
      obtain ⟨n, c1, c2⟩ := hT
      obtain ⟨yf, ye⟩ := lpKer_ok m (cpWordsOK_spec h.words) hx ht h1
      set y := lpKerM m W (wordOf x)
      have hg := g25_nonneg n
      have hB0 : 0 ≤ Mathri.TMD.asinhfCellB (|V|) := by
        unfold Mathri.TMD.asinhfCellB; positivity
      have hVpos : 0 < |V| := by linarith only [hg, c1, hB0]
      have hB_lt : Mathri.TMD.asinhfCellB (|V|) < |V| := by
        unfold Mathri.TMD.asinhfCellB; linarith only [hVpos]
      have ye' := abs_le.1 ye
      have hsgn : val y < 0 ↔ V < 0 := by
        rcases lt_or_gt_of_ne (abs_pos.1 hVpos) with hVn | hVp
        · rw [abs_of_neg hVn] at ye' hB_lt
          exact ⟨fun _ => hVn, fun _ => by linarith only [ye'.2, hB_lt]⟩
        · rw [abs_of_pos hVp] at ye' hB_lt
          exact ⟨fun h => absurd h (not_lt.2 (by linarith only [ye'.1, hB_lt])),
                 fun h => absurd h (not_lt.2 hVp.le)⟩
      have habs : abs (|val y| - |V|) ≤ Mathri.TMD.asinhfCellB (|V|) :=
        (abs_abs_sub_abs_le (val y) V).trans ye
      have habs' := abs_le.1 habs
      have hy1 : F32.g25 n < |val y| := by linarith only [c1, habs'.1]
      have hy2 : |val y| < F32.g25 (n + 1) := by linarith only [c2, habs'.2]
      have hymax : |val y| ≤ F32.maxR := by
        have hVm : |V| ≤ 2 ^ 25 := lp_abs_le hx h1
        have hB : Mathri.TMD.asinhfCellB (|V|) ≤ 1 := by
          unfold Mathri.TMD.asinhfCellB; linarith only [hVm]
        rw [F32.maxR, F32.posMax_eq]; norm_num at hVm hB ⊢; linarith only [habs'.2, hVm, hB]
      exact lp_round_signed m n yf hsgn hy1 hy2 hymax
        (by linarith only [c1, hB0]) (by linarith only [c2, hB0])

/-! ## The shell -/

private theorem ifT {c : Prop} [Decidable c] (h : c) {α : Sort _} (a b : α) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ifF {c : Prop} [Decidable c] (h : ¬ c) {α : Sort _} (a b : α) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

/-- **Every finite `x ≠ 0` above `-1`.** -/
theorem log1pfCRM_isRound {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : LpCPOK W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.Log1pfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : -1 < F32.val x) (hx0 : F32.val x ≠ 0) :
    F32.IsRound m (Real.log (1 + F32.val x)) (log1pfCRM m W E x) := by
  have w25 : F32.wordAbs32 0x33000000 = 1 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
  obtain ⟨s0, s1, -, -⟩ := F32.val_word_sign x hx
  unfold log1pfCRM; dsimp only
  change (if ((if ((wordOf x &&& 0x7fffffff#32) - 0x33000000#32).toNat < (0x4c800000#32).toNat
        then 1#32 else 0#32) &&& (if (wordOf x).toNat < (0xbf800000#32).toNat then 1#32 else 0#32)) = 1#32
      then _ else _) |> F32.IsRound m (Real.log (1 + F32.val x))
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000
  · rw [ifF (by rw [fastFlag_iff]; omega),
      ifT (by rw [F32.ax_toNat]; show _ < 0x33000000; exact ht)]
    have ht' := (ax_lt_iff hx (by norm_num)).1 ht
    rw [w25] at ht'
    by_cases hp : ExecFloat.Binary.toNatBits x < 0x80000000
    · rw [ifT (by rw [F32.wordOf_toNat]; show _ < 0x80000000; exact hp)]
      exact lpTiny_pos m hx (lt_of_le_of_ne (s0 hp) (Ne.symm hx0)) ht'
    · rw [ifF (by rw [F32.wordOf_toNat]; show ¬ _ < 0x80000000; exact hp)]
      exact lpTiny_neg m hx (lt_of_le_of_ne (s1 (by omega)) hx0) ht'
  · have hf_ax : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
      have := F32.fin_ax hx; rwa [F32.ax_toNat] at this
    have hf_ux := dom_lt hx h1
    rw [ifT (by rw [fastFlag_iff]; exact ⟨by omega, hf_ax, hf_ux⟩)]
    have ht' := not_lt.1 (mt (ax_lt_iff hx (by norm_num)).2 ht)
    rw [w25] at ht'
    have hT := hax x hx ht' h1
    rw [← F32.wordOf_toNat] at hT
    exact lp_main h m hx h1 ht' hx0 hT

/-- The ends. -/
theorem log1pfCRM_ends (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) :
    Log1pEnds32 (log1pfCRM m W E) := by
  refine ⟨?_, ?_, fun x h hi => ?_, fun x hx h0 => ?_⟩
  · unfold log1pfCRM; simp +decide only [ite_true, ite_false]
  · unfold log1pfCRM; simp +decide only [ite_true, ite_false, F32.ninf32]
    cases m <;> decide
  · obtain ⟨ha, hc⟩ := off_dom h hi
    unfold log1pfCRM; dsimp only
    change ExecFloat.Binary.isNaN (if ((if ((wordOf x &&& 0x7fffffff#32) - 0x33000000#32).toNat < (0x4c800000#32).toNat
          then 1#32 else 0#32) &&& (if (wordOf x).toNat < (0xbf800000#32).toNat then 1#32 else 0#32)) = 1#32
        then _ else _) = true
    rw [ifF (by rw [fastFlag_iff]; rcases hc with ⟨_, k2, _⟩ | k <;> omega),
      ifF (by rw [F32.ax_toNat]; show ¬ _ < 0x33000000; omega),
      ifF (by rw [wordOf_eq_iff x 0x7f800000 (by norm_num)]; rcases hc with ⟨_, _, k3⟩ | k <;> omega),
      ifF (by rw [wordOf_eq_iff x 0xbf800000 (by norm_num)]; rcases hc with ⟨k1, _, _⟩ | k <;> omega)]
    decide
  · have hz := zero_ax hx h0
    have hw := F32.bits32_lt x
    have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
      · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
      · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    rcases hx' with rfl | rfl <;>
    · unfold log1pfCRM; simp +decide only [ite_true, ite_false]
      cases m <;> float_decide [extM, rndM, mul64M, f64w, wTp, wTinyAt]

/-- **`log1pf` in every mode.** -/
theorem log1pfCRFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : LpCPOK W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.Log1pfCell near) {H : ExHash} (hok : E ≠ [] → cpHashOK H E = true)
    (name : String) (m : Mode) : Log1pSpec32RM m ((log1pfCRFn W E H name).runM m) := by
  rw [show (log1pfCRFn W E H name).runM m = log1pfCRM m W E from
    funext (log1pfCRFn_runM m W hok name)]
  exact ⟨fun x hx h1 hx0 => log1pfCRM_isRound h hax m hx h1 hx0, log1pfCRM_ends m W E⟩

end Mathri.Log1p
