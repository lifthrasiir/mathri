/-
The degree-six cbrt kernel in the caller's rounding mode. With or without FMA,
the reduced argument rounds once. A bound in ulps of the leading term handles
the two roundings of c1*t + lam, leaving room for the last product and sum.
-/
module

public import Mathri.Cbrt.F64.CR.FastNoFmaErr
public import Mathri.F64.MulAddM
public import Mathri.Cbrt.F64.Red
import Mathri.Cbrt.Dec
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.ModeDD
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Cbrt.F64.Directed

open Mathri.IR Mathri.F64 Mathri.Real Mathri.Cbrt
  FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

open FloatLib.Floats.Formats.Flocq FloatLib.Numerics in
private theorem tight (m : Mode) {z : ℝ} {e : ℤ} (he : -1021 ≤ e) (hz : |z| < 2 ^ e) :
    |Model.roundAt fmt z m - z| ≤ 2 ^ (e - 53) := by
  by_cases h : z = 0
  · rw [h, roundAtM_of_onGrid m onGrid_zero, sub_zero, abs_zero]
    exact (two_zpow_pos _).le
  rw [Model.roundAt_eq_round]
  exact (round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ z).trans
    (ulp_le_of_lt h he hz)

private theorem lead (m : Mode) (fma : Bool) {a t l : Binary64} (fa : Fin64 a)
    (ft : Fin64 t) (fl : Fin64 l) (ha : |val a| ≤ 334 / 1000)
    (ht : |val t| ≤ 46 / 10000) (hl : |val l| ≤ 1 / 2 ^ 53) :
    Fin64 (maM m fma a t l) ∧
      |val (maM m fma a t l) - (val a * val t + val l)| ≤ 8 / 2 ^ 64 := by
  have k := (pm ha ht).trans_lt (by norm_num : _ < (2 : ℝ) ^ (-9 : ℤ))
  have big : (2 : ℝ) ^ (-9 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have bound (z : ℝ) (h : |z| < 2 ^ (-9 : ℤ)) :
      |Model.roundAt fmt z m - z| ≤ 4 / 2 ^ 64 :=
    (tight m (by norm_num) h).trans (by norm_num)
  cases fma
  · obtain ⟨fp, vp⟩ := mulM_spec m fa ft (k.le.trans big)
    have ep := bound _ k
    rw [← vp] at ep
    have b := (abs_le_of_sub ep).trans (add_le_add_left (pm ha ht) _)
    have s := ((abs_add_le _ _).trans (add_le_add b hl)).trans_lt
      (by norm_num : _ < (2 : ℝ) ^ (-9 : ℤ))
    obtain ⟨fs, vs⟩ := addM_spec m fp fl (s.le.trans big)
    refine ⟨fs, ?_⟩
    change |val (ExecFloat.Binary.add (ExecFloat.Binary.mul a t m) l m) - _| ≤ _
    rw [vs]
    exact (abs_sub_le _ (val (ExecFloat.Binary.mul a t m) + val l) _).trans
      ((add_le_add (bound _ s) (by rw [add_sub_add_right_eq_sub]; exact ep :
        |val (ExecFloat.Binary.mul a t m) + val l - (val a * val t + val l)| ≤ 4 / 2 ^ 64)).trans
        (by norm_num))
  · have s := ((abs_add_le _ _).trans (add_le_add (pm ha ht) hl)).trans_lt
      (by norm_num : _ < (2 : ℝ) ^ (-9 : ℤ))
    obtain ⟨fs, vs⟩ := fmaM_val m fa ft fl (s.le.trans big)
    refine ⟨fs, ?_⟩
    change |val (ExecFloat.Binary.fma a t l m) - _| ≤ _
    rw [vs]; exact (bound _ s).trans (by norm_num)

private theorem coef {w : ℕ} {q : ℚ} (h : cbQ w = some q) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (d64 w) ∧ |val (d64 w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := cbQ_spec h
  refine ⟨f, by rw [show val (d64 w) = _ from v, sub_self, abs_zero], ?_⟩
  have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this

private theorem self (a : ℝ) : |a - a| ≤ 0 := by rw [sub_self, abs_zero]

private theorem poly_err (m : Mode) (fma : Bool) {t lam : Binary64} (ft : Fin64 t) (fl : Fin64 lam)
    (ht : |val t| ≤ 46 / 10000) (hl : |val lam| ≤ 1 / 2 ^ 53) :
    Fin64 (poly m fma t lam) ∧
      |val (poly m fma t lam) - (val lam + D6Data.poly (val t))| ≤ 146 / 10 / 2 ^ 64 := by
  obtain ⟨f1, e1, b1⟩ := coef D6Data.c1_q (334 / 1000) (by unfold D6Data.qC1; norm_num [abs_le])
  obtain ⟨f2, e2, b2⟩ := coef D6Data.c2_q (1 / 8) (by unfold D6Data.qC2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef D6Data.c3_q (1 / 16) (by unfold D6Data.qC3; norm_num [abs_le])
  obtain ⟨f4, e4, b4⟩ := coef D6Data.c4_q (1 / 16) (by unfold D6Data.qC4; norm_num [abs_le])
  obtain ⟨f5, e5, b5⟩ := coef D6Data.c5_q (1 / 16) (by unfold D6Data.qC5; norm_num [abs_le])
  obtain ⟨f6, e6, b6⟩ := coef D6Data.c6_q (1 / 16) (by unfold D6Data.qC6; norm_num [abs_le])
  push_cast at b1 b2 b3 b4 b5 b6
  have v1 : val (d64 D6Data.wC1) = D6Data.qC1 := sub_eq_zero.1 (abs_nonpos_iff.1 e1)
  have k2 : |val t * val t| ≤ 1 / 40000 := (pm ht ht).trans (by norm_num)
  obtain ⟨g2, h2⟩ := mulM_err m ft ft (k2.trans (by norm_num))
  replace h2 := h2.trans ((add_le_add_left
    (mul_le_mul_of_nonneg_left k2 (by norm_num [u] : (0 : ℝ) ≤ 2 * u)) _).trans
      (show _ ≤ (1 : ℝ) / 2 ^ 67 by norm_num [u, η]))
  set T := val t
  obtain ⟨g3, h3⟩ := maME m fma f5 ft f4 e5 (self _) e4 b5 ht b4 (by norm_num)
  replace h3 := h3.trans (show _ ≤ (1 : ℝ) / 2 ^ 55 by norm_num)
  have k3 : |(D6Data.qC5 : ℝ) * T + D6Data.qC4| ≤ 1 / 8 :=
    (abs_add_le _ _).trans ((add_le_add (pm b5 ht) b4).trans (by norm_num))
  obtain ⟨g4, h4⟩ := maME m fma f6 g2 g3 e6 h2 h3 b6 k2 k3 (by norm_num)
  replace h4 := h4.trans (show _ ≤ (1 : ℝ) / 2 ^ 53 by norm_num)
  have k4 : |(D6Data.qC6 : ℝ) * (T * T) + (D6Data.qC5 * T + D6Data.qC4)| ≤ 1 / 4 :=
    (abs_add_le _ _).trans ((add_le_add (pm b6 k2) k3).trans (by norm_num))
  obtain ⟨g5, h5⟩ := maME m fma f3 ft f2 e3 (self _) e2 b3 ht b2 (by norm_num)
  replace h5 := h5.trans (show _ ≤ (1 : ℝ) / 2 ^ 54 by norm_num)
  have k5 : |(D6Data.qC3 : ℝ) * T + D6Data.qC2| ≤ 126 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b3 ht) b2).trans (by norm_num))
  obtain ⟨g6, h6⟩ := maME m fma g4 g2 g5 h4 h2 h5 k4 k2 k5 (by norm_num)
  replace h6 := h6.trans (show _ ≤ (1 : ℝ) / 2 ^ 53 by norm_num)
  have k6 := (abs_add_le _ _).trans ((add_le_add (pm k4 k2) k5).trans
    (show _ ≤ (127 / 1000 : ℝ) by norm_num))
  obtain ⟨g7, h7⟩ := lead m fma f1 ft fl (by rwa [v1]) ht hl
  rw [v1] at h7
  have b7 := (abs_add_le _ _).trans (add_le_add (pm b1 ht) hl)
  obtain ⟨fg, eg⟩ := maME m fma g2 g6 g7 h2 h6 h7 k2 k6 b7 (by norm_num)
  refine ⟨fg, ?_⟩
  unfold poly D6Data.poly
  convert eg.trans (show _ ≤ (146 : ℝ) / 10 / 2 ^ 64 by norm_num) using 2
  unfold T
  ring

private theorem arg_err (m : Mode) (fma : Bool) {x : Binary64} {W V : ℝ}
    (R : Red (bits64 x) (cbrt (val x)) W V) :
    Fin64 (arg m fma (bits64 x)) ∧
      |val (arg m fma (bits64 x)) - (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1)| ≤
        16 / 2 ^ 64 := by
  have h : Fin64 (arg m fma (bits64 x)) ∧ val (arg m fma (bits64 x)) =
      Model.roundAt fmt (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1) m := by
    cases fma
    · exact nTM_spec m (toNatBits_lt64 x) R.fr R.r1 R.r2 R.rM R.t
    obtain ⟨fo, vo⟩ := of_decodes (show decodes wNeg1 (-1) = true by decide +kernel)
    have e : val (d64 wNeg1) = -1 := vo.trans (by norm_num)
    have r := fmaM_val m R.fs R.fr fo (by rw [e, ← sub_eq_add_neg]; exact R.t.trans (by norm_num))
    rw [e, ← sub_eq_add_neg] at r
    exact r
  refine ⟨h.1, ?_⟩
  rw [h.2]
  exact (tight m (e := -7) (by norm_num) (R.t.trans_lt (by norm_num))).trans (by norm_num)

/-- The correction P is within 25 units of 2^-64 of the exact correction W. -/
theorem corr_err (m : Mode) (fma : Bool) {x : Binary64} {W V : ℝ}
    (R : Red (bits64 x) (cbrt (val x)) W V) :
    Fin64 (corr m fma (bits64 x)) ∧
      |val (corr m fma (bits64 x)) - W| ≤ 25 / 2 ^ 64 := by
  obtain ⟨ft, et⟩ := arg_err m fma R
  have ht : |val (arg m fma (bits64 x))| ≤ 29901 / 6553600 :=
    (abs_le_of_sub et).trans ((add_le_add_left R.t _).trans (by norm_num))
  have hc := D6Data.poly_cube (abs_le.1 ht).1 (abs_le.1 ht).2
  unfold corr
  have hV := R.vs
  have hvc := R.vc
  have wv := R.wv
  have hl := R.l
  have fl := R.fl
  generalize arg m fma (bits64 x) = t at *
  generalize val (cbSig (bits64 x)) * val (cbR (bits64 x)) = X at *
  generalize dL (bits64 x) = lam at *
  have hp := near_of_cube (A := 1 + D6Data.poly (val t)) (B := 1 + V)
    (by rwa [add_sub_cancel_left]) (e := 2101 / 100 / 2 ^ 64) (by
      rw [show (1 + D6Data.poly (val t)) ^ 3 - (1 + V) ^ 3 =
        ((1 + D6Data.poly (val t)) ^ 3 - (1 + val t)) + (val t - (X - 1)) + -((1 + V) ^ 3 - X) by ring]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg]
      exact (add_le_add (add_le_add hc et) hvc).trans (by norm_num)) (by norm_num)
  rw [show 1 + D6Data.poly (val t) - (1 + V) = D6Data.poly (val t) - V by ring] at hp
  obtain ⟨fP, eP⟩ := poly_err m fma ft fl (ht.trans (by norm_num)) hl
  refine ⟨fP, ?_⟩
  rw [show val (poly m fma t lam) - W = (val (poly m fma t lam) - (val lam + D6Data.poly (val t))) +
    (D6Data.poly (val t) - V) + -(val lam * V) by linear_combination -wv]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add (add_le_add eP hp) (pm hl hV)).trans (by norm_num)

/-- Allow for the rounding of g*q in the FMA-free program. -/
noncomputable def guard (fma : Bool) : ℝ := if fma then 0 else 9 / 2 ^ 64

private theorem offsets (m : Mode) (fma : Bool) {P : Binary64} {W : ℝ} (fp : Fin64 P)
    (hw : |W| ≤ 16 / 10000) (ep : |val P - W| ≤ 25 / 2 ^ 64) :
    let a := ExecFloat.Binary.sub P (d64 (eps fma)) m
    let b := ExecFloat.Binary.add P (d64 (eps fma)) m
    Fin64 a ∧ Fin64 b ∧ val a + guard fma < W ∧ W < val b - guard fma ∧
      |val a| ≤ 1 / 2 ^ 9 ∧ |val b| ≤ 1 / 2 ^ 9 := by
  have h : Fin64 (d64 (eps fma)) ∧ 31 / 2 ^ 64 ≤ val (d64 (eps fma)) - guard fma ∧
      val (d64 (eps fma)) ≤ 40 / 2 ^ 64 := by
    cases fma
    · obtain ⟨f, v⟩ := of_decodes (w := eps false) (q := 40 / 2 ^ 64) (by decide +kernel)
      refine ⟨f, ?_⟩; rw [show val (d64 (eps false)) = _ from v]; norm_num [guard]
    · obtain ⟨f, v⟩ := of_decodes (w := eps true) (q := 32 / 2 ^ 64) (by decide +kernel)
      refine ⟨f, ?_⟩; rw [show val (d64 (eps true)) = _ from v]; norm_num [guard]
  have hg : 0 ≤ guard fma := by cases fma <;> norm_num [guard]
  have k := abs_le.mp hw
  have e := abs_le.mp ep
  have ha : |val P - val (d64 (eps fma))| < 2 ^ (-9 : ℤ) := by
    rw [abs_lt, show (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 by norm_num]
    constructor <;> linarith only [h.2.1, h.2.2, hg, k.1, k.2, e.1, e.2]
  have hb : |val P + val (d64 (eps fma))| < 2 ^ (-9 : ℤ) := by
    rw [abs_lt, show (2 : ℝ) ^ (-9 : ℤ) = 1 / 512 by norm_num]
    constructor <;> linarith only [h.2.1, h.2.2, hg, k.1, k.2, e.1, e.2]
  have big : (2 : ℝ) ^ (-9 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fa, va⟩ := subM_spec m fp h.1 (ha.le.trans big)
  obtain ⟨fb, vb⟩ := addM_spec m fp h.1 (hb.le.trans big)
  have ea := abs_le.mp (tight m (by norm_num) ha)
  have eb := abs_le.mp (tight m (by norm_num) hb)
  refine ⟨fa, fb, ?_⟩
  rw [va, vb, abs_le, abs_le]
  norm_num at ea eb
  refine ⟨by linarith only [ea.2, h.2.1, e.2], by linarith only [eb.1, h.2.1, e.1], ?_⟩
  constructor <;> constructor <;>
    linarith only [ea.1, ea.2, eb.1, eb.2, h.2.1, h.2.2, hg, k.1, k.2, e.1, e.2]

private theorem finish_spec (m : Mode) (fma : Bool) {g q : Binary64}
    (fg : Fin64 g) (fq : Fin64 q) (g1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val g|)
    (g2 : |val g| ≤ 2 ^ (400 : ℤ)) (hq : |val q| ≤ 1 / 2 ^ 9) :
    Fin64 (finish m fma g q) ∧ ∃ t : ℝ, |t - val g * val q| ≤ |val g| * guard fma ∧
      val (finish m fma g q) = Model.roundAt fmt (val g + t) m := by
  have hg0 := abs_nonneg (val g)
  have hz : |val g * val q| ≤ |val g| * (1 / 2 ^ 9) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq hg0
  have big : (2 : ℝ) ^ (400 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  cases fma
  · obtain ⟨f, e⟩ := mulM_err m fg fq (by linarith only [hz, g2, big, hg0])
    have hη : η ≤ 1 / 2 ^ 100 * |val g| := by
      have : η ≤ 1 / 2 ^ 100 * (2 : ℝ) ^ (-900 : ℤ) := by norm_num [η]
      exact this.trans (mul_le_mul_of_nonneg_left g1 (by norm_num))
    rw [show u = 1 / 2 ^ 53 by norm_num [u]] at e
    have h : |val (ExecFloat.Binary.mul g q m) - val g * val q| ≤ |val g| * (9 / 2 ^ 64) := by
      linarith only [e, hz, hη, hg0]
    obtain ⟨fa, va⟩ := addM_spec m fg f (by
      linarith only [abs_le_of_sub h, abs_add_le (val g) (val (ExecFloat.Binary.mul g q m)),
        hz, g2, big, hg0])
    exact ⟨fa, _, h, va⟩
  · obtain ⟨f, v⟩ := fmaM_val m fg fq fg (by
      linarith only [abs_add_le (val g * val q) (val g), hz, g2, big, hg0])
    rw [add_comm (val g * val q)] at v
    exact ⟨f, val g * val q, by simp [guard], v⟩

/-- The common rounding holds on an open interval about the root. In particular,
agreement in a directed mode excludes exact roots. -/
theorem agree_bounds (m : Mode) (fma : Bool) {x : Binary64} (h : dNormal (bits64 x))
    (he : bits64 (lo m fma (bits64 x)) = bits64 (hi m fma (bits64 x))) :
    Fin64 (lo m fma (bits64 x)) ∧ ∃ a b : ℝ, a < cbrt (val x) ∧ cbrt (val x) < b ∧
      val (lo m fma (bits64 x)) = Model.roundAt fmt a m ∧
      val (lo m fma (bits64 x)) = Model.roundAt fmt b m := by
  obtain ⟨-, -, W, V, R⟩ := w_red h
  obtain ⟨fp, ep⟩ := corr_err m fma R
  obtain ⟨fa, fb, sa, sb, ba, bb⟩ := offsets m fma fp R.w ep
  obtain ⟨fl, t, et, vl⟩ := finish_spec m fma R.fg fa R.g1 R.g2 ba
  obtain ⟨_, u, eu, vu⟩ := finish_spec m fma R.fg fb R.g1 R.g2 bb
  have eq : lo m fma (bits64 x) = hi m fma (bits64 x) := by
    have e := congrArg BitVec.toNat he
    rw [sp64_bits, sp64_bits] at e
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (lo m fma (bits64 x)), e,
      ExecFloat.Binary.ofNatBits_toNatBits]
  have er := vl.symm.trans ((congrArg val eq).trans vu)
  have hv := R.v
  have hG := abs_pos.mp (lt_of_lt_of_le (two_zpow_pos _) R.g1)
  refine ⟨fl, ?_⟩
  rw [hv]
  generalize val (dG (bits64 x)) = G at vl er et eu hG ⊢
  rcases lt_or_gt_of_ne hG with hg | hg
  · rw [abs_of_neg hg, abs_le] at et eu
    have a := mul_lt_mul_of_neg_left sa hg
    have b := mul_lt_mul_of_neg_left sb hg
    exact ⟨G + u, G + t, by linarith only [b, eu.2], by linarith only [a, et.1], vl.trans er, vl⟩
  · rw [abs_of_pos hg, abs_le] at et eu
    have a := mul_lt_mul_of_pos_left sa hg
    have b := mul_lt_mul_of_pos_left sb hg
    exact ⟨G + t, G + u, by linarith only [a, et.2], by linarith only [b, eu.1], vl, vl.trans er⟩

/-- Equal rounded endpoints certify the rounding of the cube root in m. -/
theorem agree (m : Mode) (fma : Bool) {x : Binary64} (h : dNormal (bits64 x))
    (he : bits64 (lo m fma (bits64 x)) = bits64 (hi m fma (bits64 x))) :
    Fin64 (lo m fma (bits64 x)) ∧
      val (lo m fma (bits64 x)) = Model.roundAt fmt (cbrt (val x)) m := by
  obtain ⟨fl, _, _, ha, hb, va, vb⟩ := agree_bounds m fma h he
  exact ⟨fl, le_antisymm (va.le.trans (Model.roundAt_mono fmt ha.le m))
    ((Model.roundAt_mono fmt hb.le m).trans vb.ge)⟩

end Mathri.Cbrt.F64.Directed
