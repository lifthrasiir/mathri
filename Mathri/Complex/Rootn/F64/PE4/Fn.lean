/-
`crootn_pe4`: the principal `n`-th root of a complex binary64, each part within 16 ulp (`fn_spec`),
from the program of `Mathri.Complex.Rootn.F64.PE4.Core` and the errors of its magnitudes
(`mags_res`): the signs, and the special values.
-/
module

public import Mathri.Complex.Rootn.F64.PE4.Core
import Mathri.Complex.Rootn.F64.PE4.Err
import Mathri.Complex.Sinh.Special
import Mathri.F64.Exact
import Mathri.F64.Class
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Complex.Rootn.F64.PE4

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val zero64 inf64 ninf64)

/-! ## Signs -/

private theorem res_neg {w : Binary64} {r : ℝ} (h : Res w r) : Res (-w) (-r) := by
  have hz : -r = 0 → Fin64 (-w) ∧ val (-w) = 0 := fun h0 => by
    obtain ⟨f, v⟩ := h.zero (neg_eq_zero.1 h0)
    exact ⟨F64.neg_fin f, by rw [F64.val_neg f, v, neg_zero]⟩
  refine ⟨?_, hz⟩
  by_cases h0 : r = 0
  · obtain ⟨f, v⟩ := hz (neg_eq_zero.2 h0)
    refine .inl ⟨f, ?_⟩
    rw [v, h0, neg_zero, sub_self, abs_zero]
    exact mul_nonneg (by positivity) (ulp64_nonneg _)
  rcases h.close with ⟨f, c⟩ | ⟨rfl, c⟩
  · refine .inl ⟨F64.neg_fin f, ?_⟩
    rw [F64.val_neg f, F64.ulp_neg, show -val w - -r = -(val w - r) by ring, abs_neg]; exact c
  · refine .inr ⟨?_, by rw [abs_neg, F64.ulp_neg]; exact c⟩
    rcases lt_or_gt_of_ne h0 with k | k
    · rw [infOf64_neg k, infOf64_pos (neg_pos.2 k)]; decide
    · rw [infOf64_pos k, infOf64_neg (neg_lt_zero.2 k)]; decide

private theorem res_abs {w : Binary64} {r : ℝ} (h : Res w r) (h0 : 0 ≤ r) : Res (abs64F w) r := by
  refine ⟨?_, fun k => ?_⟩
  · rcases h.close with ⟨f, c⟩ | ⟨rfl, c⟩
    · obtain ⟨f', v⟩ := abs64F_spec f
      refine .inl ⟨f', ?_⟩
      rw [v]
      have := abs_abs_sub_abs_le (val w) r
      rw [abs_of_nonneg h0] at this
      exact this.trans c
    · refine .inr ⟨?_, c⟩
      unfold F64.infOf64; rw [ite_eq_right (not_lt.2 h0)]; decide
  · obtain ⟨f, v⟩ := h.zero k
    obtain ⟨f', v'⟩ := abs64F_spec f
    exact ⟨f', by rw [v', v, abs_zero]⟩

/-- A zero magnitude is `+0`. -/
private theorem res_zero {w : Binary64} (h : Res w 0) : abs64F w = zero64 := by
  obtain ⟨f, v⟩ := h.zero rfl
  exact (abs64F_pz _).zero (abs64F_spec f).1 (by rw [(abs64F_spec f).2, v, abs_zero])

private theorem res_sg {w : Binary64} {r : ℝ} (h : Res w r) (y : Binary64) :
    Res (sg64 y w) (if neg64 y then -r else r) := by
  unfold sg64; cases neg64 y
  · exact h
  · exact res_neg h

/-- The exact value on the side that a zero `y` says. -/
private theorem side_parts {x y : Binary64} {n : BitVec 64} (hy : Fin64 y)
    (hz : ¬ (val x = 0 ∧ val y = 0)) (hn : n.toInt ≠ 0) :
    (sideIm (crootC (c64 (x, y)) n.toInt) (val y) (sn64 y n)).re =
        (crootC (c64 (x, y)) n.toInt).re ∧
      (sideIm (crootC (c64 (x, y)) n.toInt) (val y) (sn64 y n)).im =
        if sn64 y n then -|(crootC (c64 (x, y)) n.toInt).im|
          else |(crootC (c64 (x, y)) n.toInt).im| := by
  obtain ⟨-, -, p1, p2⟩ := root_polar hz hn
  obtain ⟨n1, n2⟩ := neg64_val hy
  change (_ → 0 ≤ (crootC (c64 (x, y)) n.toInt).im) at p1
  change (_ → (crootC (c64 (x, y)) n.toInt).im ≤ 0) at p2
  generalize crootC (c64 (x, y)) n.toInt = w at p1 p2 ⊢
  unfold sideIm sn64
  rcases lt_trichotomy (val y) 0 with k | k | k
  · rw [ite_eq_right k.ne, n2 k]
    refine ⟨rfl, ?_⟩
    rcases lt_or_gt_of_ne hn with j | j
    · rw [decide_eq_true j]; exact (abs_of_nonneg (p1 (.inr ⟨k, j⟩))).symm
    · rw [decide_eq_false (not_lt.2 j.le)]
      change w.im = -|w.im|
      rw [abs_of_nonpos (p2 (.inr ⟨k, j⟩)), neg_neg]
  · rw [ite_eq_left k]; exact ⟨rfl, rfl⟩
  · rw [ite_eq_right k.ne', n1 k]
    refine ⟨rfl, ?_⟩
    rcases lt_or_gt_of_ne hn with j | j
    · rw [decide_eq_true j]
      change w.im = -|w.im|
      rw [abs_of_nonpos (p2 (.inl ⟨k.le, j⟩)), neg_neg]
    · rw [decide_eq_false (not_lt.2 j.le)]; exact (abs_of_nonneg (p1 (.inl ⟨k.le, j⟩))).symm

section

variable (h : Hypot.CertifiedHypotCR) (a : Atan2.CertifiedAtan2CR)
  (g : _root_.Mathri.Rootn.CertifiedRootn) (s : Sin.CertifiedSin64CR)
  (c : Cos.CertifiedCos64CR)

/-! ## Finite arguments -/

/-- The parts before the signs. -/
private theorem parts_res (hg : g.p ≤ 0) {x y : Binary64} {n : BitVec 64} (hx : Fin64 x)
    (hy : Fin64 y) (hz : ¬ (val x = 0 ∧ val y = 0)) (h0 : n.toInt ≠ 0) (h1 : n.toInt ≠ 1) :
    Res (if SwpF x (abs64F x) (abs64F y) n then (magsF h a g s c x (abs64F x) (abs64F y) n).2
        else (magsF h a g s c x (abs64F x) (abs64F y) n).1)
      |(crootC ⟨val x, val y⟩ n.toInt).re| ∧
    Res (if SwpF x (abs64F x) (abs64F y) n then (magsF h a g s c x (abs64F x) (abs64F y) n).1
        else (magsF h a g s c x (abs64F x) (abs64F y) n).2)
      |(crootC ⟨val x, val y⟩ n.toInt).im| := by
  obtain ⟨r1, r2⟩ := mags_res h a g s c hg hx hy hz h0 h1
  obtain ⟨-, e1, e2, -⟩ := root_mag hz h0 h1
  obtain ⟨fX, vX⟩ := abs64F_spec hx
  obtain ⟨fY, vY⟩ := abs64F_spec hy
  have z0 : Fin64 (kw 0) ∧ val (kw 0) = 0 := F64.zero_of_magword (by decide)
  have sw : SwpF x (abs64F x) (abs64F y) n ↔ Swp (val x) (val y) n.toInt := by
    unfold SwpF Swp TallF Tall
    rw [F64.lt_iff fX fY, vX, vY, F64.lt_iff hx z0.1, z0.2]
  by_cases t : SwpF x (abs64F x) (abs64F y) n
  · obtain ⟨e1, e2⟩ := e1 (sw.1 t)
    rw [ite_eq_left t, ite_eq_left t, e1, e2]; exact ⟨r2, r1⟩
  · obtain ⟨e1, e2⟩ := e2 (fun h => t (sw.2 h))
    rw [ite_eq_right t, ite_eq_right t, e1, e2]; exact ⟨r1, r2⟩

private theorem run_def (x y : Binary64) (n : BitVec 64) : (fn h a g s c).run x y n =
    (((fn h a g s c).body.eval (env0 x y n)).1, ((fn h a g s c).body.eval (env0 x y n)).2.1) :=
  rfl

private theorem run_one (x y : Binary64) : (fn h a g s c).run x y 1#64 = (x, y) := by
  rw [run_def, body_eval, ite_eq_left rfl]

private theorem run_main {x y : Binary64} {n : BitVec 64} (hx : Fin64 x) (hy : Fin64 y)
    (hz : ¬ (val x = 0 ∧ val y = 0)) (h0 : n ≠ 0#64) (h1 : n ≠ 1#64) :
    (fn h a g s c).run x y n = mainV h a g s c x y n := by
  rw [run_def, body_eval, ite_eq_right h1, ite_eq_right h0, ite_eq_left ⟨hx, hy⟩,
    ite_eq_right (fun k => hz ⟨k.1.2, k.2.2⟩)]
  rfl

private theorem run_zero {x y : Binary64} {n : BitVec 64} (hx : Zero x) (hy : Zero y)
    (h0 : n ≠ 0#64) (h1 : n ≠ 1#64) :
    (fn h a g s c).run x y n = if n.toInt < 0 then (inf64, -y) else (zero64, y) := by
  rw [run_def, body_eval, ite_eq_right h1, ite_eq_right h0, ite_eq_left ⟨hx.1, hy.1⟩,
    ite_eq_left ⟨hx, hy⟩]
  split_ifs <;> rfl

private theorem run_special {x y : Binary64} {n : BitVec 64} (hf : ¬ (Fin64 x ∧ Fin64 y))
    (h0 : n ≠ 0#64) (h1 : n ≠ 1#64) :
    (fn h a g s c).run x y n = ((specialV x y n).1, (specialV x y n).2.1) := by
  rw [run_def, body_eval, ite_eq_right h1, ite_eq_right h0, ite_eq_right hf]

private theorem crootn_fin (hg : g.p ≤ 0) {x y : Binary64} {n : BitVec 64} (hx : Fin64 x)
    (hy : Fin64 y) (hz : ¬ (val x = 0 ∧ val y = 0)) (h0 : n ≠ 0) :
    CClose64 ((fn h a g s c).run x y n)
      (sideIm (crootC (c64 (x, y)) n.toInt) (val y) (sn64 y n)) 4 := by
  by_cases h1 : n = 1#64
  · subst h1
    have hs : sn64 y 1#64 = neg64 y := by
      unfold sn64; rw [show decide ((1#64 : BitVec 64).toInt < 0) = false by decide]; simp
    rw [run_one, show (1#64 : BitVec 64).toInt = 1 by decide, crootC_one, hs]
    have hc : ∀ {z : Binary64}, Fin64 z → F64.Close64 z (val z) 4 := fun {z} hz =>
      .inl ⟨hz, by rw [sub_self, abs_zero]; exact mul_nonneg (by positivity) (ulp64_nonneg _)⟩
    refine ⟨?_, ?_⟩
    · have : (sideIm (c64 (x, y)) (val y) (neg64 y)).re = val x := by
        unfold sideIm; split_ifs <;> rfl
      rw [this]; exact hc hx
    · have : (sideIm (c64 (x, y)) (val y) (neg64 y)).im = val y := by
        unfold sideIm
        split_ifs with k j
        · change -|val y| = _; rw [k]; simp
        · change |val y| = _; rw [k]; simp
        · rfl
      rw [this]; exact hc hy
  have t0 : n.toInt ≠ 0 := fun k => h0 (BitVec.toInt_inj.1 k)
  have t1 : n.toInt ≠ 1 := fun k => h1 (BitVec.toInt_inj.1 (k.trans (by decide)))
  obtain ⟨r1, r2⟩ := parts_res h a g s c hg hx hy hz t0 t1
  obtain ⟨s1, s2⟩ := side_parts hy hz t0
  have hre := (root_mag hz t0 t1).2.2.2
  change _ → 0 ≤ (crootC (c64 (x, y)) n.toInt).re at hre
  rw [run_main h a g s c hx hy hz h0 h1]
  unfold CClose64 mainV signsF
  dsimp only
  rw [s1, s2]
  change Res _ |(crootC (c64 (x, y)) n.toInt).re| at r1
  change Res _ |(crootC (c64 (x, y)) n.toInt).im| at r2
  have r1 := res_abs r1 (abs_nonneg _)
  have r2 := res_sg (res_abs r2 (abs_nonneg _)) y
  constructor
  · by_cases k : n.toInt = -1
    · rw [ite_eq_left k]
      have e : (crootC (c64 (x, y)) n.toInt).re = if neg64 x then -|(crootC (c64 (x, y)) n.toInt).re|
          else |(crootC (c64 (x, y)) n.toInt).re| := by
        obtain ⟨n1, n2⟩ := neg64_val hx
        rw [k]
        have e := (root_neg_one (val x) (val y)).1
        change (crootC (c64 (x, y)) (-1)).re = _ at e
        have hD := add_nonneg (mul_self_nonneg (val x)) (mul_self_nonneg (val y))
        rw [e]
        rcases lt_trichotomy (val x) 0 with j | j | j
        · rw [n2 j, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg j.le hD)]; simp
        · rw [j]; simp
        · rw [n1 j, abs_of_nonneg (div_nonneg j.le hD)]; simp
      rw [e]; exact (res_sg r1 x).close
    · rw [ite_eq_right k, ← abs_of_nonneg (hre k)]; exact r1.close
  · unfold sn64
    by_cases k : n.toInt < 0
    · rw [ite_eq_left k, decide_eq_true k]
      have := (res_neg r2).close
      cases hs : neg64 y
      · rw [hs] at this; exact this
      · rw [hs] at this; simpa using this
    · rw [ite_eq_right k, decide_eq_false k]
      have := r2.close
      cases hs : neg64 y
      · rw [hs] at this; exact this
      · rw [hs] at this; exact this

/-! ## Special values -/

private theorem sgN_zero {y : Binary64} (hy : Fin64 y) (h : val y = 0) (n : BitVec 64) :
    (if n.toInt < 0 then -sg64 y zero64 else sg64 y zero64) = flip64 y n := by
  unfold flip64; rw [sg64_zero hy h]

private theorem ang_zero {x : ℝ} {n : ℤ} (hn : 0 < x ∨ n = 2 ∨ n = -2) :
    ang x 0 n = 0 := by
  have t : ¬ Tall x 0 n := fun h => absurd h.2 (not_lt.2 (by rw [abs_zero]; exact abs_nonneg x))
  unfold ang angA angB
  rw [ite_eq_right t, ite_eq_right t, abs_zero, Complex.arg_eq_zero_iff.2 ⟨?_, rfl⟩, zero_div]
  change 0 ≤ if n = -1 ∨ n = 2 ∨ n = -2 then |x| else x
  split_ifs with k
  · exact abs_nonneg x
  · exact (hn.resolve_right fun h => k (.inr h)).le

private theorem crootn_pos (hg : g.p ≤ 0) {x y : Binary64} {n : BitVec 64} (hx : Fin64 x)
    (hx0 : 0 < val x) (hy : Fin64 y) (hy0 : val y = 0) (hn : n.toInt ≠ 0) :
    ((fn h a g s c).run x y n).2 = flip64 y n := by
  have h0 : n ≠ 0#64 := by rintro rfl; exact hn (by decide)
  by_cases h1 : n = 1#64
  · subst h1; rw [run_one]; exact (ite_eq_right (by decide)).symm
  have t1 : n.toInt ≠ 1 := fun k => h1 (BitVec.toInt_inj.1 (k.trans (by decide)))
  have hz : ¬ (val x = 0 ∧ val y = 0) := fun k => hx0.ne' k.1
  have r := (parts_res h a g s c hg hx hy hz hn t1).2
  have hs : ¬ Swp (val x) (val y) n.toInt := by
    rintro (k | k)
    · exact absurd k.2 (not_lt.2 (by rw [hy0, abs_zero]; exact abs_nonneg _))
    · exact absurd k.2 (not_lt.2 hx0.le)
  have e0 : |(crootC ⟨val x, val y⟩ n.toInt).im| = 0 := by
    rw [((root_mag hz hn t1).2.2.1 hs).2, hy0, ang_zero (.inl hx0), Real.sin_zero, mul_zero]
  rw [e0] at r
  rw [run_main h a g s c hx hy hz h0 h1]
  unfold mainV signsF
  dsimp only
  rw [res_zero r]
  exact sgN_zero hy hy0 n

/-- On the negative real axis the square root has the real part `+0`. -/
private theorem crootn_two_neg (hg : g.p ≤ 0) {x y : Binary64} (hx : Fin64 x) (hx0 : val x < 0)
    (hy : Fin64 y) (hy0 : val y = 0) : ((fn h a g s c).run x y 2#64).1 = zero64 := by
  have t : (2#64 : BitVec 64).toInt = 2 := by decide
  have hz : ¬ (val x = 0 ∧ val y = 0) := fun k => hx0.ne k.1
  have r := (parts_res h a g s c hg (n := 2#64) hx hy hz (by decide) (by decide)).1
  have e0 : |(crootC ⟨val x, val y⟩ (2#64 : BitVec 64).toInt).re| = 0 := by
    rw [t, ((root_mag hz (by decide) (by decide)).2.1 (.inr ⟨.inl rfl, hx0⟩)).1, hy0,
      ang_zero (.inr (.inl rfl)), Real.sin_zero, mul_zero]
  rw [e0] at r
  rw [run_main h a g s c hx hy hz (by decide) (by decide)]
  unfold mainV signsF
  dsimp only
  rw [res_zero r]
  exact ite_eq_right (by decide)

private theorem zero_sg (y : Binary64) :
    Fin64 (-sg64 y zero64) ∧ val (-sg64 y zero64) = 0 := by
  unfold sg64
  cases neg64 y <;> exact F64.zero_of_magword (by decide)

private theorem nan_not_fin {x : Binary64} (h : NaN64 x) : ¬ Fin64 x := fun f => by
  have := F64.not_nan_of_fin f
  exact Bool.false_ne_true (this.symm.trans h)

private theorem nan_not_inf {x : Binary64} (h : NaN64 x) : ¬ Inf64 x := by
  rintro (rfl | rfl) <;> revert h <;> unfold NaN64 <;> decide

private theorem inf_ne : inf64 ≠ ninf64 := by decide

private theorem crootn_ends (hg : g.p ≤ 0) : CrootnEnds64 (fn h a g s c).run := by
  have big : ∀ {n : BitVec 64}, 3 ≤ n.toInt → n ≠ 0#64 ∧ n ≠ 1#64 ∧ n ≠ 2#64 := fun {n} hn =>
    ⟨by rintro rfl; revert hn; decide, by rintro rfl; revert hn; decide,
      by rintro rfl; revert hn; decide⟩
  have neg : ∀ {n : BitVec 64}, n.toInt < 0 → n ≠ 0#64 ∧ n ≠ 1#64 := fun {n} hn =>
    ⟨by rintro rfl; revert hn; decide, by rintro rfl; revert hn; decide⟩
  have fp : ¬ Fin64 inf64 := by decide
  have fn' : ¬ Fin64 ninf64 := by decide
  have two : ¬ (2#64 : BitVec 64).toInt < 0 := by decide
  refine ⟨run_one h a g s c, fun x y => ?_, fun x y n hx h0 hy h1 => ⟨fun hn => ?_, fun hn => ?_⟩,
    fun x y n hx hx0 hy hy0 hn => crootn_pos h a g s c hg hx hx0 hy hy0 hn,
    ⟨fun x y hx hx0 hy hy0 => ?_, fun x y hy => ?_, fun y hy => ⟨?_, ?_⟩, fun y hy => ?_⟩, fun n hn =>
      ⟨fun y hy => ⟨?_, ?_⟩, fun x y hx hy => ?_, fun x y hxy => ?_⟩, fun x y n hi hn => ?_,
    fun x y n hn hx hy h1 => ?_⟩
  · change NaN64 ((fn h a g s c).run x y 0#64).1 ∧ NaN64 ((fn h a g s c).run x y 0#64).2
    rw [run_def, body_eval, ite_eq_right (by decide), ite_eq_left rfl]
    unfold NaN64; exact ⟨by decide, by decide⟩
  · rw [run_zero h a g s c ⟨hx, h0⟩ ⟨hy, h1⟩ (by rintro rfl; revert hn; decide)
      (by rintro rfl; revert hn; decide), ite_eq_right (by omega)]
  · obtain ⟨b0, b1⟩ := neg hn
    rw [run_zero h a g s c ⟨hx, h0⟩ ⟨hy, h1⟩ b0 b1, ite_eq_left hn]
  · -- `n = 2`
    rcases hx0.lt_or_eq with k | k
    · exact crootn_two_neg h a g s c hg hx k hy hy0
    · change ((fn h a g s c).run x y 2#64).1 = _
      rw [run_zero h a g s c ⟨hx, k⟩ ⟨hy, hy0⟩ (by decide) (by decide), ite_eq_right two]
  · change (fn h a g s c).run x y 2#64 = _
    rw [run_special h a g s c (fun k => not_fin_inf64 hy k.2) (by decide) (by decide)]
    unfold specialV
    rw [ite_eq_left (.inr hy), ite_eq_right two, ite_eq_left rfl, ite_eq_left hy]
  · change (fn h a g s c).run inf64 y 2#64 = _
    rw [run_special h a g s c (fun k => fp k.1) (by decide) (by decide)]
    unfold specialV
    rw [ite_eq_left (.inl (.inl rfl)), ite_eq_right two, ite_eq_left rfl,
      ite_eq_right (fun k => not_fin_inf64 k hy), ite_eq_left hy, ite_eq_right inf_ne]
  · change (fn h a g s c).run ninf64 y 2#64 = _
    rw [run_special h a g s c (fun k => fn' k.1) (by decide) (by decide)]
    unfold specialV
    rw [ite_eq_left (.inl (.inr rfl)), ite_eq_right two, ite_eq_left rfl,
      ite_eq_right (fun k => not_fin_inf64 k hy), ite_eq_left hy, ite_eq_left rfl]
  · change ((fn h a g s c).run inf64 y 2#64).1 = _ ∧ NaN64 ((fn h a g s c).run inf64 y 2#64).2 ∧
      NaN64 ((fn h a g s c).run ninf64 y 2#64).1 ∧ Inf64 ((fn h a g s c).run ninf64 y 2#64).2
    rw [run_special h a g s c (fun k => fp k.1) (by decide) (by decide),
      run_special h a g s c (fun k => fn' k.1) (by decide) (by decide)]
    unfold specialV
    rw [ite_eq_left (.inl (.inl rfl)), ite_eq_right two, ite_eq_left rfl,
      ite_eq_right (nan_not_inf hy), ite_eq_right (nan_not_fin hy), ite_eq_right inf_ne,
      ite_eq_left (.inl (.inr rfl)), ite_eq_right two, ite_eq_left rfl,
      ite_eq_right (nan_not_inf hy), ite_eq_right (nan_not_fin hy), ite_eq_left rfl]
    exact ⟨rfl, nan_sub (.inl hy), nan_sub (.inl hy), .inl rfl⟩
  · obtain ⟨b0, b1, b2⟩ := big hn
    rw [run_special h a g s c (fun k => fp k.1) b0 b1]
    unfold specialV
    rw [ite_eq_left (.inl (.inl rfl)), ite_eq_right (by omega), ite_eq_right b2,
      ite_eq_right (fun k => not_fin_inf64 k hy), ite_eq_left hy, ite_eq_right inf_ne]
  · obtain ⟨b0, b1, b2⟩ := big hn
    rw [run_special h a g s c (fun k => fn' k.1) b0 b1]
    unfold specialV
    rw [ite_eq_left (.inl (.inr rfl)), ite_eq_right (by omega), ite_eq_right b2,
      ite_eq_right (fun k => not_fin_inf64 k hy), ite_eq_left hy, ite_eq_left rfl]
  · obtain ⟨b0, b1, b2⟩ := big hn
    rw [run_special h a g s c (fun k => not_fin_inf64 hy k.2) b0 b1]
    unfold specialV
    rw [ite_eq_left (.inr hy), ite_eq_right (by omega), ite_eq_right b2, ite_eq_left hy]
    by_cases fx : Fin64 x
    · rw [ite_eq_left fx]
    · rw [ite_eq_right fx, ite_eq_left ((inf_or_nan64 fx).resolve_right hx)]
  · obtain ⟨b0, b1, b2⟩ := big hn
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [run_special h a g s c (fun k => not_fin_inf64 hy k.2) b0 b1]
      unfold specialV
      rw [ite_eq_left (.inr hy), ite_eq_right (by omega), ite_eq_right b2, ite_eq_left hy,
        ite_eq_right (nan_not_fin hx), ite_eq_right (nan_not_inf hx)]
      exact ⟨rfl, nan_sub (.inl hx)⟩
    · rw [run_special h a g s c (fun k => nan_not_fin hy k.2) b0 b1]
      unfold specialV
      rw [ite_eq_left (.inl hx), ite_eq_right (by omega), ite_eq_right b2,
        ite_eq_right (nan_not_inf hy), ite_eq_right (nan_not_fin hy)]
      exact ⟨rfl, nan_sub (.inl hy)⟩
  · obtain ⟨b0, b1⟩ := neg hn
    rw [run_special h a g s c (fun k => hi.elim (not_fin_inf64 · k.1) (not_fin_inf64 · k.2)) b0 b1]
    unfold specialV
    rw [ite_eq_left hi, ite_eq_left hn]
    exact ⟨rfl, (zero_sg y).1, (zero_sg y).2, fun _ => rfl⟩
  · by_cases h0 : n = 0#64
    · subst h0
      rw [run_def, body_eval, ite_eq_right (by decide), ite_eq_left rfl]
      unfold NaN64; exact ⟨by decide, by decide⟩
    rw [run_special h a g s c (fun k => hn.elim (nan_not_fin · k.1) (nan_not_fin · k.2)) h0 h1]
    unfold specialV
    rw [ite_eq_right (not_or.2 ⟨hx, hy⟩)]
    exact ⟨nan_sub hn, nan_sub hn⟩

/-- **`crootn_pe4`.** Each part within 16 ulp at every finite `z ≠ 0` and `n ≠ 0`, and the special
values. -/
theorem fn_spec (hg : g.p ≤ 0) : CrootnSpec64 (fn h a g s c).run 4 :=
  ⟨fun _ _ _ hx hy hz hn => crootn_fin h a g s c hg hx hy hz hn, crootn_ends h a g s c hg⟩

/-- `mathri_crootn_pe4` on the certified real functions, with a real `rootn` within one ulp. -/
def impl (hg : g.p ≤ 0) : CImpl crootn where
  fn := fn h a g s c
  p := 4
  theorem_ := "Mathri.Complex.Rootn.F64.PE4.fn_spec"
  sound := fn_spec h a g s c hg

end

end Mathri.Complex.Rootn.F64.PE4
