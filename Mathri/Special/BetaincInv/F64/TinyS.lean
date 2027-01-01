/-
`scTT`, the root for two parameters below `2^-100` (`scT_spec`).
-/
module

public import Mathri.Special.BetaincInv.F64.IrC
public import Mathri.Special.BetaincInv.F64.Enc
public import Mathri.Special.BetaincReg.Spec
import Mathri.Special.BetaincInv.F64.TinyN
import Mathri.Special.BetaincInv.F64.TinyZ
import Mathri.Special.BetaincInv.F64.TinyP
import Mathri.Special.BetaincInv.F64.Pow2
import Mathri.Special.GammaIncInv.F64.StepOk
import Mathri.Special.BetaincReg.F64.Tiny
import Mathri.Special.F64.RootScale
import Mathri.Special.BetaincReg.F64.KerR
import Mathri.F64.EnclNeg
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

open Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg.F64 Mathri.Special.BetaincInv
open Mathri.Special.GammaIncInv.F64 (absD absD_val)
open Mathri.Special.GammaInc.F64 (bnd)

set_option exponentiation.threshold 2000

/-- The heads of `v` and `1 - v`: the smaller one is exact. -/
structure Hd2 (v : ℝ) (vh wh : Binary64) : Prop where
  fv : Fin64 vh
  fw : Fin64 wh
  lo : val vh ≤ val wh → val vh = v ∧ v ≤ 1 / 2
  hi : val wh < val vh → val wh = 1 - v ∧ 1 / 2 ≤ v

/-- The logistic value as the program picks it. -/
noncomputable def lgZ (f : Bool) (m0 m1 A1 B : Binary64) : Binary64 :=
  if (if (if (decide (m0 < (d64 0x0))) = true then false else true) = true then (if (decide ((d64 0x0) < m0)) = true then false else true) else
    false) = true then (d64 0x3fe0000000000000) else (if (if (decide (((absD m0) / A1) < ((d64 0x4090000000000000) * B))) = true then false else
    true) = true then (d64 0x0) else (tnZT f m0 m1 A1 B))

private theorem lgZ_eq (f : Bool) {m0 m1 A1 B : Binary64} (f0 : Fin64 m0) (fA : Fin64 A1) (fB : Fin64 B) (h0 : |val m0| ≤ 100) (a0 : 1 ≤ val A1)
    (B0 : 0 < val B) (B1 : val B ≤ 1 / 2 ^ 100) :
    (val m0 = 0 → lgZ f m0 m1 A1 B = d64 0x3fe0000000000000) ∧
    (val m0 ≠ 0 → |val m0| / val A1 ≤ 2049 / 2 * val B + 1 / 2 ^ 1000 ∧ lgZ f m0 m1 A1 B = tnZT f m0 m1 A1 B ∨
      1022 * val B ≤ |val m0| / val A1 ∧ lgZ f m0 m1 A1 B = d64 0x0) := by
  obtain ⟨fz, vz⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel)
  obtain ⟨fc, vc⟩ := of_decodes (w := 0x4090000000000000) (q := 2 ^ 10) (by decide +kernel)
  push_cast at vz vc
  have ap : 0 < val A1 := by linarith only [a0]
  unfold lgZ
  constructor
  · intro h
    have h1 : ¬ decide (m0 < (d64 0x0)) = true := by rw [decide_eq_true_eq, lt_iff f0 fz, vz, h]; exact lt_irrefl _
    have h2 : ¬ decide ((d64 0x0) < m0) = true := by rw [decide_eq_true_eq, lt_iff fz f0, vz, h]; exact lt_irrefl _
    have h1' := Bool.eq_false_iff.2 h1
    have h2' := Bool.eq_false_iff.2 h2
    simp [h1', h2']
  · intro h
    have h1 : ¬ (if (if (decide (m0 < (d64 0x0))) = true then false else true) = true then (if (decide ((d64 0x0) < m0)) = true then false else true) else
        false) = true := by
      rcases lt_or_gt_of_ne h with c | c
      · have : decide (m0 < (d64 0x0)) = true := decide_eq_true ((lt_iff f0 fz).2 (by rw [vz]; exact c))
        simp [this]
      · have : decide ((d64 0x0) < m0) = true := decide_eq_true ((lt_iff fz f0).2 (by rw [vz]; exact c))
        simp [this]
    rw [ite_eq_right h1]
    obtain ⟨g1, g2⟩ := absD_val f0
    have q0 : 0 ≤ |val m0| / val A1 := by positivity
    have q1 : |val m0| / val A1 ≤ 100 := by rw [div_le_iff₀ ap]; linarith only [h0, a0]
    have fq := div_fin g1 fA ap.ne' (by rw [g2, abs_of_nonneg q0]; exact q1.trans (le_trans (by norm_num) big900))
    have vq := div_val fA fq
    have rq := round_err (val (absD m0) / val A1)
    rw [← vq, g2, abs_of_nonneg q0] at rq
    have gb : OnGrid (val (d64 0x4090000000000000) * val B) := by
      rw [vc, mul_comm, show (2 : ℝ) ^ 10 = 2 ^ (10 : ℤ) by norm_num]
      exact Mathri.Special.RootFaithful.onGrid_scale_up (onGrid_val fB) (by norm_num)
    have fr := mul_fin fc fB (by
      rw [vc, abs_of_pos (by positivity)]
      exact (mul_le_mul_of_nonneg_left B1 (by positivity)).trans (le_trans (by norm_num) big900))
    have vr := mul_exact fr gb
    rw [vc] at vr
    have u' : u = 1 / 2 ^ 53 := by norm_num
    have e' : η = 1 / 2 / 2 ^ 1074 := by norm_num
    rw [u', e'] at rq
    have r := abs_le.1 rq
    by_cases c : val (absD m0 / A1) < 2 ^ 10 * val B
    · left
      have hc : decide (((absD m0) / A1) < ((d64 0x4090000000000000) * B)) = true := decide_eq_true ((lt_iff fq fr).2 (by rw [vr]; exact c))
      refine ⟨?_, by simp [hc]⟩
      have n : (1 : ℝ) / 2 / 2 ^ 1074 ≤ 1 / 2 * (1 / 2 ^ 1000) := by norm_num
      have n0 : (0 : ℝ) < 1 / 2 ^ 1000 := by positivity
      linarith only [r.1, c, n, n0, B0]
    · right
      have hc : ¬ decide (((absD m0) / A1) < ((d64 0x4090000000000000) * B)) = true := by rw [decide_eq_true_eq, lt_iff fq fr, vr]; exact c
      refine ⟨?_, by simp [hc]⟩
      have l := ge_least fB B0
      rw [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by norm_num] at l
      have c := not_lt.1 c
      linarith only [r.2, c, l, B0, q0]

/-- **The smaller side** `y` of a root with `log(y/(1-y)) ≈ -T`, `T = (A - (A + B) p)/(A B)`, for `m₀ ≥ 0`; `1 - y` for `m₀ < 0`. -/
private theorem side_ok (f : Bool) {A B p : Binary64} (fA : Fin64 A) (fB : Fin64 B) (fp : Fin64 p) (A0 : 0 < val A) (A1 : val A ≤ 1 / 2 ^ 100) (B0 : 0 < val B)
    (B1 : val B ≤ 1 / 2 ^ 100) (p0 : 0 < val p) (p1 : val p ≤ 1 / 2) {y : ℝ} (y0 : 0 < y) (y1 : y < 1)
    (h : Qr y ((val A - (val A + val B) * val p) / (val A * val B))) :
    ∃ (m0 m1 a : Binary64), tnMT f A B p = (m0, m1, a, d64 0x0, ()) ∧ Fin64 m0 ∧ Fin64 (lgZ f m0 m1 a B) ∧ signBit (lgZ f m0 m1 a B) = false ∧
      (¬ val m0 < 0 → Nr (val (lgZ f m0 m1 a B)) y) ∧ (val m0 < 0 → Nr (val (lgZ f m0 m1 a B)) (1 - y)) := by
  obtain ⟨m, a, Z, em, f0, f1, nm, fa, Z0, ea, a1, a2, h100, ok⟩ := tnM_spec f fA fB fp A0 A1 B0 B1 p0 p1
  refine ⟨m.1, m.2, a, em, f0, ?_⟩
  obtain ⟨fz, vz⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel)
  obtain ⟨fh, vh⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
  push_cast at vz vh
  have sz : signBit (d64 0x0) = false := by decide +kernel
  have ap : 0 < val a := by linarith only [a1]
  have s0 : 0 < val a * val B := mul_pos ap B0
  have s1 : val a * val B ≤ 2 / 2 ^ 100 := (mul_le_mul a2.le B1 B0.le (by norm_num)).trans (by norm_num)
  have eT : (val A - (val A + val B) * val p) / (val A * val B) = (val A - (val A + val B) * val p) * Z / (val a * val B) := by rw [ea]; field_simp
  obtain ⟨L1, L2⟩ := lgZ_eq f (m1 := m.2) f0 fa fB h100 a1 B0 B1
  rw [eT] at h
  have hs := h.symm
  have y1' : 0 < 1 - y := by linarith only [y1]
  -- far from 0
  have F : ∀ s : ℝ, 1 / 8 ≤ s → 1022 * val B ≤ s / val a ∧ 2049 / 2 * val B + 1 / 2 ^ 1000 < s / val a := fun s hs => by
    have t : 1 / 16 ≤ s / val a := by rw [le_div_iff₀ ap]; linarith only [hs, a2]
    have n : (2049 : ℝ) / 2 * (1 / 2 ^ 100) + 1 / 2 ^ 1000 < 1 / 16 := by norm_num
    constructor <;> linarith only [t, n, B1, B0, (by positivity : (0 : ℝ) < 1 / 2 ^ 1000)]
  have big : ∀ s : ℝ, 1 / 8 ≤ s → 1000 ≤ s / (val a * val B) := fun s hs => by
    rw [le_div_iff₀ s0]
    have n : (1000 : ℝ) * (2 / 2 ^ 100) ≤ 1 / 8 := by norm_num
    linarith only [s1, n, hs]
  have zr : lgZ f m.1 m.2 a B = d64 0x0 → Fin64 (lgZ f m.1 m.2 a B) ∧ signBit (lgZ f m.1 m.2 a B) = false ∧ val (lgZ f m.1 m.2 a B) = 0 := fun e => by
    rw [e]; exact ⟨fz, sz, vz⟩
  rcases ok with ⟨g1, g2⟩ | ⟨g1, g2⟩ | ⟨δ, D, δ0, al⟩
  · have e := (L2 (by linarith only [g1])).resolve_left fun t => absurd t.1 (not_le.2 (F _ (g1.trans (le_abs_self _))).2)
    obtain ⟨u1, u2, u3⟩ := zr e.2
    refine ⟨u1, u2, fun _ => ?_, fun c => absurd g1 (not_le.2 (by linarith only [c]))⟩
    rw [u3]; exact pick0 y0 h (big _ g2)
  · have ab : 1 / 8 ≤ |val m.1| := by rw [abs_of_neg (by linarith only [g1])]; linarith only [g1]
    have e := (L2 (by linarith only [g1])).resolve_left fun t => absurd t.1 (not_le.2 (F _ ab).2)
    obtain ⟨u1, u2, u3⟩ := zr e.2
    refine ⟨u1, u2, fun c => absurd g1 (not_le.2 (by linarith only [not_lt.1 c])), fun _ => ?_⟩
    rw [u3]; refine pick0 y1' hs ?_
    rw [← neg_div]; exact big _ (by linarith only [g2])
  -- near 0
  have N : Num (val A) (val B) (val p) (val a) ((val A - (val A + val B) * val p) * Z) δ (val m.1 + val m.2) (val m.1) :=
    { A0 := by have := ge_least fA A0; rwa [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by norm_num] at this
      B0 := B0, B1 := B1, p0 := p0, a0 := a1, a2 := a2.le
      eV := D.err.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
      hδ := δ0
      hm := by rw [add_sub_cancel_left]; exact D.sh
      alt := by
        rcases al with k | k | k
        · exact .inl k
        · exact .inr (.inl k)
        · refine .inr (.inr ⟨k, ?_⟩)
          rw [ea]; linear_combination Z * k }
  have sg : (val m.1 = 0 → val m.1 + val m.2 = 0) ∧ (val m.1 < 0 → val m.1 + val m.2 < 0) ∧ (0 < val m.1 → 0 < val m.1 + val m.2) := by
    have := D.sh
    refine ⟨fun c => ?_, fun c => ?_, fun c => ?_⟩
    · rw [c, abs_zero, zero_div] at this; rw [c, abs_nonpos_iff.1 this, add_zero]
    · rw [abs_of_neg c] at this; linarith only [(abs_le.1 this).2, c]
    · rw [abs_of_pos c] at this; linarith only [(abs_le.1 this).1, c]
  generalize (val A - (val A + val B) * val p) * Z = M at *
  by_cases z0 : val m.1 = 0
  · have q := num_zero N (sg.1 z0)
    have e := L1 z0
    rw [e]
    refine ⟨fh, by decide +kernel, fun _ => ?_, fun c => absurd c (by rw [z0]; exact lt_irrefl _)⟩
    refine pick y0 y1 h le_rfl (by rwa [zero_sub, abs_neg]) ?_
    rw [vh, Real.exp_zero, show (1 : ℝ) / 2 - 1 / (1 + 1) = 0 by norm_num, abs_zero]
    positivity
  have V0 : val m.1 + val m.2 ≠ 0 := by
    rcases lt_or_gt_of_ne z0 with c | c
    · exact (sg.2.1 c).ne
    · exact (sg.2.2 c).ne'
  rcases L2 z0 with ⟨q, e⟩ | ⟨q, e⟩
  · obtain ⟨b1, b2, b3⟩ := near_num N V0 q
    obtain ⟨z1, z2, z3⟩ := tnZ_spec f f0 f1 D.sh fa fB a1 a2.le b1 B1 b2
    have sb : signBit (tnZT f m.1 m.2 a B) = false := absD_sb _
    rw [e]
    refine ⟨z1, sb, fun c => ?_, fun c => ?_⟩
    · have c := sg.2.2 (lt_of_le_of_ne (not_lt.1 c) (Ne.symm z0))
      rw [abs_of_pos c] at z3
      exact pick y0 y1 h (by positivity) b3 z3
    · have c := sg.2.1 c
      rw [abs_of_neg c] at z3
      refine pick (T := -(M / (val a * val B))) y1' (by linarith only [y0]) hs (div_nonneg (by linarith only [c]) s0.le) ?_ z3
      rw [neg_div, ← neg_sub', abs_neg]; exact b3
  · obtain ⟨u1, u2, u3⟩ := zr e
    refine ⟨u1, u2, fun c => ?_, fun c => ?_⟩
    · have c := sg.2.2 (lt_of_le_of_ne (not_lt.1 c) (Ne.symm z0))
      rw [u3]
      exact pick0 y0 h ((far_num N V0 q).resolve_right fun k => absurd c (not_lt.2 k.1.le)).2
    · have c := sg.2.1 c
      rw [u3]
      exact pick0 y1' hs (by linarith only [((far_num N V0 q).resolve_left fun k => absurd c (not_lt.2 k.1.le)).2])

/-- `z` for `x`, or `-z` for `1 - x`. -/
private theorem enc_of {z : Binary64} {x : ℝ} (fz : Fin64 z) (sz : signBit z = false) (up : Bool) (x0 : 0 < x) (h : up = true → Nr (val z) x)
    (h' : up = false → Nr (val z) (1 - x)) : Enc 7 (if up = true then z else -z) x := by
  have u53 := ulp_ge x
  rw [abs_of_pos x0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at u53
  have u74 := ulp64_ge_min x
  rw [show (2 : ℝ) ^ (-1074 : ℤ) = 1 / 2 ^ 1074 by norm_num] at u74
  have z0 := sb_nn fz sz
  cases up
  · obtain ⟨h1, h2⟩ := h' rfl
    have v := val_neg fz
    rw [ite_eq_right (by decide)]
    refine ⟨neg_fin fz, .inr ⟨by rw [signBit_neg, sz]; rfl, by rw [v]; linarith only [z0], ?_⟩⟩
    rw [v, show 1 + -val z - x = -(val z - (1 - x)) by ring, abs_neg]
    linarith only [h1, h2, u53, u74]
  · obtain ⟨h1, -⟩ := h rfl
    rw [ite_eq_left rfl]
    exact ⟨fz, .inl ⟨sz, z0, by linarith only [h1, u53, u74]⟩⟩

/-- **Two parameters below `2^-100`.** -/
theorem scT_spec (f : Bool) {a b vh vl wh wl : Binary64} {x : ℝ} (fa : Fin64 a) (fb : Fin64 b) (a0 : 0 < val a) (b0 : 0 < val b) (a1 : val a ≤ 1 / 2 ^ 100)
    (b1 : val b ≤ 1 / 2 ^ 100) (x0 : 0 < x) (x1 : x < 1) (H : Hd2 (betainc (val a) (val b) x) vh wh) : Enc 7 (scTT f a b vh vl wh wl) x := by
  have R := root_or a0 b0 a1 b1 x0 x1
  have Q : Qr x (-(sT (val a) (val b) x)) := by
    rcases R with ⟨r1, r2⟩ | ⟨r1, r2⟩ | ⟨r1, r2⟩
    · exact .inl ⟨by rwa [← sub_eq_add_neg], r2⟩
    · exact .inr (.inl ⟨r1, by linarith only [r2]⟩)
    · exact .inr (.inr ⟨r1, by linarith only [r2]⟩)
  have v0 := betainc_pos a0 b0 x0 x1.le
  have v1 : betainc (val a) (val b) x < 1 := by
    have p := iJ_pos (b := val b) a0 x0 x1
    have q := iJ_pos (b := val a) b0 (by linarith only [x1] : 0 < 1 - x) (by linarith only [x0] : 1 - x < 1)
    rw [inc_iJ a0 b0 x0 x1, div_lt_one (by linarith only [p, q])]
    linarith only [q]
  unfold sT at Q
  generalize betainc (val a) (val b) x = v at *
  obtain ⟨fz, vz⟩ := of_decodes (w := 0x0) (q := 0) (by decide +kernel)
  push_cast at vz
  have y1 : 0 < 1 - x := by linarith only [x1]
  by_cases c : val wh < val vh
  · obtain ⟨p1, p2⟩ := H.hi c
    have hc : (if (decide (wh < vh)) = true then false else true) = false := by rw [ite_eq_left (decide_eq_true ((lt_iff H.fw H.fv).2 c))]
    have T : (val a - (val a + val b) * val wh) / (val a * val b) = - -(v / val b - (1 - v) / val a) := by rw [p1]; field_simp; ring
    obtain ⟨m0, m1, A1, em, f0, k1, k2, k3, k4⟩ := side_ok f (y := 1 - x) fa fb H.fw a0 a1 b0 b1 (by rw [p1]; linarith only [v1]) (by rw [p1]; linarith only [p2]) y1
      (by linarith only [x0]) (by rw [T]; exact Q.symm)
    rw [sub_sub_cancel] at k4
    have E : scTT f a b vh vl wh wl = if (decide (m0 < (d64 0x0))) = true then lgZ f m0 m1 A1 b else -(lgZ f m0 m1 A1 b) := by
      unfold scTT bnd
      simp only [hc, Bool.false_eq_true, ite_false, em]
      rfl
    rw [E]
    refine enc_of k1 k2 _ x0 (fun d => k4 ?_) (fun d => k3 ?_)
    · have := (lt_iff f0 fz).1 (of_decide_eq_true d); rwa [vz] at this
    · intro d'
      exact absurd (decide_eq_true ((lt_iff f0 fz).2 (by rw [vz]; exact d'))) (by rw [d]; decide)
  · obtain ⟨p1, p2⟩ := H.lo (not_lt.1 c)
    have hc : (if (decide (wh < vh)) = true then false else true) = true := by
      rw [ite_eq_right (by rw [decide_eq_true_eq, lt_iff H.fw H.fv]; exact c)]
    have T : (val b - (val b + val a) * val vh) / (val b * val a) = -(v / val b - (1 - v) / val a) := by rw [p1]; field_simp; ring
    obtain ⟨m0, m1, A1, em, f0, k1, k2, k3, k4⟩ := side_ok f (y := x) fb fa H.fv b0 b1 a0 a1 (by rw [p1]; exact v0) (by rw [p1]; exact p2) x0 x1
      (by rw [T]; exact Q)
    have E : scTT f a b vh vl wh wl = if (if (decide (m0 < (d64 0x0))) = true then false else true) = true then lgZ f m0 m1 A1 a else -(lgZ f m0 m1 A1 a) := by
      unfold scTT bnd
      simp only [hc, ite_true, em]
      rfl
    rw [E]
    refine enc_of k1 k2 _ x0 (fun d => k3 ?_) (fun d => k4 ?_)
    · intro d'
      rw [ite_eq_left (decide_eq_true ((lt_iff f0 fz).2 (by rw [vz]; exact d')))] at d
      exact absurd d (by decide)
    · by_contra d'
      rw [ite_eq_right (by rw [decide_eq_true_eq, lt_iff f0 fz, vz]; exact d')] at d
      exact absurd d (by decide)

end Mathri.Special.BetaincInv.F64
