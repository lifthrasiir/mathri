/-
`crootnf_pe0`: the principal `n`-th root of a complex binary32, in binary64 up to the last rounding.

* `n = 1`: the argument; `n = 2`: `csqrtf`.
* `n = -1`: `(x, -y)/(x² + y²)`; `n = -2`: the parts of `√z` over `|z|`.
* `|n| ≥ 3`: `e^(log|z|/n)` times the cosine and the sine of `arg(z)/|n|`, which is at most `π/3`:
  neither part is small beside its argument.

The argument is taken of `x + i|y|`, and the imaginary part gets the sign of `y·n` last. Everything
stays far from the ends of binary64, and each part within `2^-30`, relatively. Zeros, infinities and
NaNs take other arms.
-/
module

public import Mathri.Complex.Rootn.F32.PE0.Core
import Mathri.Complex.Sinh.Special
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Rootn.F32.PE0

open Mathri.IR FloatLib.Floats
open Mathri.F64 (Fin64 val zero64 rndF extF cvt64F)

section

variable (h : Hypot.CertifiedHypotCR) (a : Atan2.CertifiedAtan2CR)
  (l : _root_.Mathri.Log.CertifiedLogCR) (e : _root_.Mathri.Exp.CertifiedExpCR)
  (s : Sin.CertifiedSin64CR) (c : Cos.CertifiedCos64CR)

/-! ## Finite arguments -/

/-- `mainV` is near the parts. -/
private theorem main_near {x y : Binary32} {n : BitVec 64} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (hz : ¬ (F32.val x = 0 ∧ F32.val y = 0)) (h0 : n ≠ 0#64) (h1 : n ≠ 1#64) (h2 : n ≠ 2#64) :
    Rel (mainV h a l e s c x y n).1 (crootC ⟨F32.val x, F32.val y⟩ n.toInt).re (2 ^ (-30 : ℤ)) ∧
      Rel (mainV h a l e s c x y n).2 |(crootC ⟨F32.val x, F32.val y⟩ n.toInt).im|
        (2 ^ (-30 : ℤ)) := by
  have hX : Rel (extF x) (F32.val x) ((0 : ℕ) * U) := by
    obtain ⟨h1, h2⟩ := F64.ext_spec hx
    exact ⟨h1, by rw [h2]; simp⟩
  have hY := ext_abs hy
  have hU : ∀ k : ℕ, k ≤ 1000 → (k : ℝ) * U ≤ 2 ^ (-30 : ℤ) := fun k hk =>
    (nU_le hk).2.trans (by norm_num)
  have hN := hypot_near h.sound hX hY.rel (rg32 hx) hY.rg (by norm_num) (by norm_num)
  rw [norm_abs] at hN
  have hNp : 0 < Hypot.norm (F32.val x) (F32.val y) := by
    refine lt_of_le_of_ne hN.nn fun h => hz ?_
    have a := abs_le_norm (F32.val x) (F32.val y)
    have b := abs_le_norm' (F32.val x) (F32.val y)
    rw [← h] at a b
    exact ⟨abs_nonpos_iff.1 a, abs_nonpos_iff.1 b⟩
  unfold mainV
  by_cases n1 : n = 0xffffffffffffffff#64
  · dsimp only
    rw [ite_eq_left n1, show n.toInt = -1 by rw [n1]; decide]
    obtain ⟨r1, r2⟩ := root_neg_one (F32.val x) (F32.val y)
    rw [r1, r2]
    have hX' := hX
    rw [Nat.cast_zero, zero_mul] at hX'
    have hY' := hY.rel
    rw [Nat.cast_zero, zero_mul] at hY'
    have gx := (rg32 hx).mul (rg32 hx)
    have gy := (rg32 hy).mul (rg32 hy)
    have X2 : Rel (extF x * extF x) (F32.val x * F32.val x) (2 ^ (-52 : ℤ)) :=
      hX'.mul hX' le_rfl (by norm_num) (gx.nml (by norm_num)) (by norm_num)
    have Y2 : Rel (abs64F (extF y) * abs64F (extF y)) (F32.val y * F32.val y) (2 ^ (-52 : ℤ)) := by
      have := hY'.mul (l := 2 ^ (-52 : ℤ)) hY' le_rfl (by norm_num)
        (by rw [abs_mul_abs_self]; exact gy.nml (by norm_num)) (by norm_num)
      rwa [abs_mul_abs_self] at this
    have px := mul_self_nonneg (F32.val x)
    have py := mul_self_nonneg (F32.val y)
    have gD := gx.add gy px py
    have D : Rel (extF x * extF x + abs64F (extF y) * abs64F (extF y))
        (F32.val x * F32.val x + F32.val y * F32.val y) (2 ^ (-50 : ℤ)) :=
      X2.add Y2 (mul_nonneg px py) (by norm_num) (gD.nml (by norm_num)) (by norm_num)
    have D0 : F32.val x * F32.val x + F32.val y * F32.val y ≠ 0 := by
      intro h
      exact hz ⟨mul_self_eq_zero.1 (by linarith only [h, px, py]),
        mul_self_eq_zero.1 (by linarith only [h, px, py])⟩
    exact ⟨hX'.div D D0 (by norm_num) (by norm_num) (((rg32 hx).div gD).nml (by norm_num))
        (by norm_num),
      hY'.div D D0 (by norm_num) (by norm_num) ((hY.rg.div gD).nml (by norm_num)) (by norm_num)⟩
  by_cases n2 : n = 0xfffffffffffffffe#64
  · dsimp only
    rw [ite_eq_right n1, ite_eq_left n2, show n.toInt = -2 by rw [n2]; decide]
    obtain ⟨r1, r2⟩ := root_neg_two (F32.val x) (F32.val y)
    rw [r1, r2]
    have p := partRe_near h.sound hX (rg32 hx) hY (by norm_num) (by norm_num)
    have q := partIm_near h.sound hX (rg32 hx) hY (by norm_num) (by norm_num)
    exact ⟨(p.div hN hNp.ne' (by norm_num) (by norm_num)).rel.mono (hU _ (by norm_num)),
      (q.div hN hNp.ne' (by norm_num) (by norm_num)).rel.mono (hU _ (by norm_num))⟩
  · dsimp only
    rw [ite_eq_right n1, ite_eq_right n2]
    have ne : ∀ {m : BitVec 64}, n ≠ m → n.toInt ≠ m.toInt := fun h h' => h (BitVec.toInt_inj.1 h')
    have t0 : n.toInt ≠ 0 := ne h0
    have t1 : n.toInt ≠ 1 := ne h1
    have t2 : n.toInt ≠ 2 := ne h2
    have t3 : n.toInt ≠ -1 := ne n1
    have t4 : n.toInt ≠ -2 := ne n2
    have hn : 3 ≤ |(n.toInt : ℝ)| := by
      rw [← Int.cast_abs]
      have : 3 ≤ |n.toInt| := by rcases abs_cases n.toInt with h | h <;> omega
      exact_mod_cast this
    obtain ⟨r1, r2, -, -⟩ := root_polar hz t0
    rw [r1, r2]
    obtain ⟨m1, m2, m3⟩ := modulus_rel h.sound l.sound e.sound hx hy hz hn
    obtain ⟨k1, k2⟩ := theta_near a.sound hx hy hz
    exact polar_near s.sound c.sound m1 m2 m3 k1 (arg_abs_nonneg _ _) k2 (cvt_rel t0).2 hn
      (rootA_le hn)

/-- The sign that `sgN` sets. -/
private theorem sgN_rel {m : Binary64} {r k : ℝ} (hm : Rel m r k) (y : Binary32) (n : BitVec 64) :
    Rel (sgN y n m) (if sn32 y n then -r else r) k := by
  unfold sgN sgX sn32
  by_cases hn : n.toInt < 0
  · rw [ite_eq_left hn, decide_eq_true hn]
    cases neg32 y
    · exact hm.neg
    · have := hm.neg.neg
      rwa [neg_neg] at this
  · rw [ite_eq_right hn, decide_eq_false hn]
    cases neg32 y
    · exact hm
    · exact hm.neg

private theorem abs_rel {m : Binary64} {r k : ℝ} (hm : Rel m |r| k) : Rel (abs64F m) |r| k := by
  obtain ⟨h1, h2⟩ := abs64F_spec hm.1
  refine ⟨h1, ?_⟩
  rw [h2]
  have := abs_abs_sub_abs_le (val m) |r|
  rw [abs_abs] at this
  exact this.trans hm.2

/-- The exact value on the side that a zero `y` says. -/
private theorem side_parts {x y : Binary32} {n : BitVec 64} (hy : F32.Fin32 y)
    (hz : ¬ (F32.val x = 0 ∧ F32.val y = 0)) (hn : n.toInt ≠ 0) :
    (sideIm (crootC (c32 (x, y)) n.toInt) (F32.val y) (sn32 y n)).re =
        (crootC (c32 (x, y)) n.toInt).re ∧
      (sideIm (crootC (c32 (x, y)) n.toInt) (F32.val y) (sn32 y n)).im =
        if sn32 y n then -|(crootC (c32 (x, y)) n.toInt).im|
          else |(crootC (c32 (x, y)) n.toInt).im| := by
  obtain ⟨-, -, p1, p2⟩ := root_polar hz hn
  obtain ⟨n1, n2⟩ := neg32_val hy
  change (_ → 0 ≤ (crootC (c32 (x, y)) n.toInt).im) at p1
  change (_ → (crootC (c32 (x, y)) n.toInt).im ≤ 0) at p2
  generalize crootC (c32 (x, y)) n.toInt = w at p1 p2 ⊢
  unfold sideIm sn32
  rcases lt_trichotomy (F32.val y) 0 with k | k | k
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

private theorem run_def (x y : Binary32) (n : BitVec 64) : (fn h a l e s c).run x y n =
    (((fn h a l e s c).body.eval (env0 x y n)).1, ((fn h a l e s c).body.eval (env0 x y n)).2.1) :=
  rfl

private theorem run_one (x y : Binary32) : (fn h a l e s c).run x y 1#64 = (x, y) := by
  rw [run_def, body_eval, ite_eq_left rfl]

private theorem run_two (x y : Binary32) :
    (fn h a l e s c).run x y 2#64 = (Sqrt.F32.PE0.fn h).run x y := by
  rw [run_def, body_eval, ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
  rfl

private theorem run_main {x y : Binary32} {n : BitVec 64} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (hz : ¬ (F32.val x = 0 ∧ F32.val y = 0)) (h0 : n ≠ 0#64) (h1 : n ≠ 1#64) (h2 : n ≠ 2#64) :
    (fn h a l e s c).run x y n = (rndF (mainV h a l e s c x y n).1,
      rndF (sgN y n (abs64F (mainV h a l e s c x y n).2))) := by
  rw [run_def, body_eval, ite_eq_right h1, ite_eq_right h0, ite_eq_right h2, ite_eq_left ⟨hx, hy⟩,
    ite_eq_right (fun k => hz ⟨k.1.2, k.2.2⟩)]
  rfl

private theorem run_zero {x y : Binary32} {n : BitVec 64} (hx : Zero x) (hy : Zero y)
    (h0 : n ≠ 0#64) (h1 : n ≠ 1#64) (h2 : n ≠ 2#64) :
    (fn h a l e s c).run x y n = if n.toInt < 0 then (F32.inf32, -y) else (F32.zero32, y) := by
  rw [run_def, body_eval, ite_eq_right h1, ite_eq_right h0, ite_eq_right h2,
    ite_eq_left ⟨hx.1, hy.1⟩, ite_eq_left ⟨hx, hy⟩]
  split_ifs <;> rfl

private theorem run_special {x y : Binary32} {n : BitVec 64} (hf : ¬ (F32.Fin32 x ∧ F32.Fin32 y))
    (h0 : n ≠ 0#64) (h1 : n ≠ 1#64) (h2 : n ≠ 2#64) :
    (fn h a l e s c).run x y n = ((specialV x y n).1, (specialV x y n).2.1) := by
  rw [run_def, body_eval, ite_eq_right h1, ite_eq_right h0, ite_eq_right h2, ite_eq_right hf]

private theorem crootnf_fin {x y : Binary32} {n : BitVec 64} (hx : F32.Fin32 x) (hy : F32.Fin32 y)
    (hz : ¬ (F32.val x = 0 ∧ F32.val y = 0)) (h0 : n ≠ 0) :
    CClose32 ((fn h a l e s c).run x y n)
      (sideIm (crootC (c32 (x, y)) n.toInt) (F32.val y) (sn32 y n)) 0 := by
  by_cases h1 : n = 1#64
  · subst h1
    have hs : sn32 y 1#64 = neg32 y := by
      unfold sn32; rw [show decide ((1#64 : BitVec 64).toInt < 0) = false by decide]; simp
    rw [run_one, show (1#64 : BitVec 64).toInt = 1 by decide, crootC_one, hs]
    have hc : ∀ {z : Binary32}, F32.Fin32 z → Close32 z (F32.val z) 0 := fun {z} hz =>
      .inl ⟨hz, by rw [sub_self, abs_zero, zpow_zero, one_mul]; exact ulp32_nonneg _⟩
    refine ⟨?_, ?_⟩
    · have : (sideIm (c32 (x, y)) (F32.val y) (neg32 y)).re = F32.val x := by
        unfold sideIm; split_ifs <;> rfl
      rw [this]; exact hc hx
    · have : (sideIm (c32 (x, y)) (F32.val y) (neg32 y)).im = F32.val y := by
        unfold sideIm
        split_ifs with k j
        · change -|F32.val y| = _; rw [k]; simp
        · change |F32.val y| = _; rw [k]; simp
        · rfl
      rw [this]; exact hc hy
  by_cases h2 : n = 2#64
  · subst h2
    have hs : sn32 y 2#64 = neg32 y := by
      unfold sn32; rw [show decide ((2#64 : BitVec 64).toInt < 0) = false by decide]; simp
    rw [run_two, show (2#64 : BitVec 64).toInt = 2 by decide, crootC_two, hs]
    exact (Sqrt.F32.PE0.fn_spec h).1 x y hx hy
  have t0 : n.toInt ≠ 0 := fun k => h0 (BitVec.toInt_inj.1 k)
  obtain ⟨m1, m2⟩ := main_near h a l e s c hx hy hz h0 h1 h2
  obtain ⟨s1, s2⟩ := side_parts hy hz t0
  rw [run_main h a l e s c hx hy hz h0 h1 h2]
  unfold CClose32
  rw [s1, s2]
  exact ⟨m1.close32 (by norm_num), (sgN_rel (abs_rel m2) y n).close32 (by norm_num)⟩

/-! ## Special values -/

private theorem sgN_zero {y : Binary32} (hy : F32.Fin32 y) (h : F32.val y = 0) (n : BitVec 64) :
    rndF (sgN y n zero64) = flip32 y n := by
  unfold sgN flip32
  by_cases hn : n.toInt < 0
  · rw [ite_eq_left hn, ite_eq_left hn]
    rcases eq_zero32' hy h with rfl | rfl <;> decide
  · rw [ite_eq_right hn, ite_eq_right hn]
    rcases eq_zero32' hy h with rfl | rfl <;> decide

private theorem crootnf_pos {x y : Binary32} {n : BitVec 64} (hx : F32.Fin32 x)
    (hx0 : 0 < F32.val x) (hy : F32.Fin32 y) (hy0 : F32.val y = 0) (hn : n.toInt ≠ 0) :
    ((fn h a l e s c).run x y n).2 = flip32 y n := by
  have h0 : n ≠ 0#64 := by rintro rfl; exact hn (by decide)
  by_cases h1 : n = 1#64
  · subst h1; rw [run_one]; exact (ite_eq_right (by decide)).symm
  by_cases h2 : n = 2#64
  · subst h2; rw [run_two]
    exact (((Sqrt.F32.PE0.fn_spec h).2.1 x y hx hy hy0).1 hx0.le).trans (ite_eq_right (by decide)).symm
  have hz : ¬ (F32.val x = 0 ∧ F32.val y = 0) := fun k => hx0.ne' k.1
  have m := (main_near h a l e s c hx hy hz h0 h1 h2).2
  have e0 : |(crootC ⟨F32.val x, F32.val y⟩ n.toInt).im| = 0 := by
    rw [(root_polar hz hn).2.1]
    have : rootA (F32.val x) (F32.val y) n.toInt = 0 := by
      unfold rootA
      rw [hy0, abs_zero, show Complex.arg ⟨F32.val x, 0⟩ = 0 from
        Complex.arg_eq_zero_iff.2 ⟨hx0.le, rfl⟩, zero_div]
    rw [this, Real.sin_zero, mul_zero]
  rw [e0] at m
  have v0 : val (mainV h a l e s c x y n).2 = 0 := by have := m.2; simpa using this
  have z0 : abs64F (mainV h a l e s c x y n).2 = zero64 :=
    (abs64F_pz _).zero (abs64F_spec m.1).1 (by rw [(abs64F_spec m.1).2, v0, abs_zero])
  rw [run_main h a l e s c hx hy hz h0 h1 h2, z0]
  exact sgN_zero hy hy0 n

private theorem zero_sg (y : Binary32) :
    F32.Fin32 (-sg32 y F32.zero32) ∧ F32.val (-sg32 y F32.zero32) = 0 := by
  unfold sg32
  cases neg32 y <;> exact F32.zero_of_magword (by decide)

private theorem crootnf_ends : CrootnEnds32 (fn h a l e s c).run := by
  have big : ∀ {n : BitVec 64}, 3 ≤ n.toInt → n ≠ 0#64 ∧ n ≠ 1#64 ∧ n ≠ 2#64 := fun {n} hn =>
    ⟨by rintro rfl; revert hn; decide, by rintro rfl; revert hn; decide,
      by rintro rfl; revert hn; decide⟩
  have neg : ∀ {n : BitVec 64}, n.toInt < 0 → n ≠ 0#64 ∧ n ≠ 1#64 ∧ n ≠ 2#64 := fun {n} hn =>
    ⟨by rintro rfl; revert hn; decide, by rintro rfl; revert hn; decide,
      by rintro rfl; revert hn; decide⟩
  have fp : ¬ F32.Fin32 F32.inf32 := by decide
  have fn' : ¬ F32.Fin32 F32.ninf32 := by decide
  refine ⟨run_one h a l e s c, fun x y => ?_, fun x y n hx h0 hy h1 => ⟨fun hn => ?_, fun hn => ?_⟩,
    fun x y n hx hx0 hy hy0 hn => crootnf_pos h a l e s c hx hx0 hy hy0 hn, ?_, fun n hn =>
      ⟨fun y hy => ⟨?_, ?_⟩, fun x y hx hy => ?_, fun x y hxy => ?_⟩, fun x y n hi hn => ?_,
    fun x y n hn hx hy h1 => ?_⟩
  · change NaN32 ((fn h a l e s c).run x y 0#64).1 ∧ NaN32 ((fn h a l e s c).run x y 0#64).2
    rw [run_def, body_eval, ite_eq_right (by decide), ite_eq_left rfl]
    unfold NaN32; exact ⟨by decide, by decide⟩
  · by_cases h2 : n = 2#64
    · subst h2
      rw [run_two]
      obtain ⟨a1, a2⟩ := (Sqrt.F32.PE0.fn_spec h).2.1 x y hx hy h1
      exact Prod.ext (a2 h0.le) (a1 h0.ge)
    · rw [run_zero h a l e s c ⟨hx, h0⟩ ⟨hy, h1⟩ (by rintro rfl; revert hn; decide)
        (by rintro rfl; revert hn; decide) h2, ite_eq_right (by omega)]
  · obtain ⟨b0, b1, b2⟩ := neg hn
    rw [run_zero h a l e s c ⟨hx, h0⟩ ⟨hy, h1⟩ b0 b1 b2, ite_eq_left hn]
  · have : (fun x y => (fn h a l e s c).run x y 2) = (Sqrt.F32.PE0.fn h).run :=
      funext fun x => funext fun y => run_two h a l e s c x y
    rw [this]; exact (Sqrt.F32.PE0.fn_spec h).2
  · obtain ⟨b0, b1, b2⟩ := big hn
    rw [run_special h a l e s c (fun k => fp k.1) b0 b1 b2]
    unfold specialV
    rw [ite_eq_left (.inl (.inl rfl)), ite_eq_right (by omega), ite_eq_right (not_inf_fin hy),
      ite_eq_left hy, ite_eq_right (by decide)]
  · obtain ⟨b0, b1, b2⟩ := big hn
    rw [run_special h a l e s c (fun k => fn' k.1) b0 b1 b2]
    unfold specialV
    rw [ite_eq_left (.inl (.inr rfl)), ite_eq_right (by omega), ite_eq_right (not_inf_fin hy),
      ite_eq_left hy, ite_eq_left rfl]
  · obtain ⟨b0, b1, b2⟩ := big hn
    rw [run_special h a l e s c (fun k => not_fin_inf hy k.2) b0 b1 b2]
    unfold specialV
    rw [ite_eq_left (.inr hy), ite_eq_right (by omega), ite_eq_left hy]
    by_cases fx : F32.Fin32 x
    · rw [ite_eq_left fx]
    · rw [ite_eq_right fx, ite_eq_left ((inf_or_nan32 fx).resolve_right hx)]
  · obtain ⟨b0, b1, b2⟩ := big hn
    rcases hxy with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rw [run_special h a l e s c (fun k => not_fin_inf hy k.2) b0 b1 b2]
      unfold specialV
      rw [ite_eq_left (.inr hy), ite_eq_right (by omega), ite_eq_left hy,
        ite_eq_right (not_fin_nan hx), ite_eq_right (not_inf_nan hx)]
      exact ⟨rfl, nan_sub' (.inl hx)⟩
    · rw [run_special h a l e s c (fun k => not_fin_nan hy k.2) b0 b1 b2]
      unfold specialV
      rw [ite_eq_left (.inl hx), ite_eq_right (by omega), ite_eq_right (not_inf_nan hy),
        ite_eq_right (not_fin_nan hy)]
      exact ⟨rfl, nan_sub' (.inl hy)⟩
  · obtain ⟨b0, b1, b2⟩ := neg hn
    rw [run_special h a l e s c (fun k => hi.elim (not_fin_inf · k.1) (not_fin_inf · k.2)) b0 b1 b2]
    unfold specialV
    rw [ite_eq_left hi, ite_eq_left hn]
    refine ⟨?_, (zero_sg y).1, (zero_sg y).2, fun _ => rfl⟩
    by_cases k : n = 0xffffffffffffffff#64
    · rw [ite_eq_left k, ite_eq_left (by rw [k]; decide)]
    · rw [ite_eq_right k, ite_eq_right (fun k' => k (BitVec.toInt_inj.1 (k'.trans (by decide))))]
  · by_cases h0 : n = 0#64
    · subst h0
      rw [run_def, body_eval, ite_eq_right (by decide), ite_eq_left rfl]
      unfold NaN32; exact ⟨by decide, by decide⟩
    by_cases h2 : n = 2#64
    · subst h2
      rw [run_two]
      exact (Sqrt.F32.PE0.fn_spec h).2.2.2.2.2 x y hx hy hn
    · rw [run_special h a l e s c (fun k => hn.elim (not_fin_nan · k.1) (not_fin_nan · k.2)) h0 h1 h2]
      unfold specialV
      rw [ite_eq_right (not_or.2 ⟨hx, hy⟩)]
      exact ⟨nan_sub' hn, nan_sub' hn⟩

/-- **`crootnf_pe0`.** Each part within one ulp at every finite `z ≠ 0` and `n ≠ 0`, and the special
values. -/
theorem fn_spec : CrootnSpec32 (fn h a l e s c).run 0 :=
  ⟨fun _ _ _ hx hy hz hn => crootnf_fin h a l e s c hx hy hz hn, crootnf_ends h a l e s c⟩

/-- `mathri_crootnf_pe0` on the certified real functions. -/
def impl : CImpl crootnf where
  fn := fn h a l e s c
  p := 0
  theorem_ := "Mathri.Complex.Rootn.F32.PE0.fn_spec"
  sound := fn_spec h a l e s c

end

end Mathri.Complex.Rootn.F32.PE0
