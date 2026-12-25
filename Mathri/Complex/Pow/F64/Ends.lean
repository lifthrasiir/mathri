/-
The special values of the binary64 complex powers (`core_ends`, `core_zero`).
-/
module

public import Mathri.Complex.Pow.F64.Core

@[expose] public section

namespace Mathri.Complex.Pow.F64

open FloatLib.Floats Mathri.IR
open Mathri.F64 (Fin64 val d64)
open Mathri.Complex.Log (off)

section

variable {one powr : Bool} {name sp : String} {lg ex : Fn2DI} {x y c d : Binary64}

/-- A pair as `Fn4DI.run` returns it. -/
abbrev pr (r : (Ty.tup [.f64, .f64]).denote) : Binary64 × Binary64 := (r.1, r.2.1)

private theorem nan_w : NaN64 (d64 wNaNW) := by unfold NaN64; decide

private theorem nan2_ev : Nan2_64 (pr (nan2E.eval (env4 x y c d))) := ⟨nan_w, nan_w⟩

private theorem zero_spec : Fin64 (d64 0) ∧ val (d64 0) = 0 := F64.zero_of_magword (by decide)

private theorem posE_iff (hc : Fin64 c) : posE.eval (env4 x y c d) = true ↔ 0 < val c := by
  refine decide_eq_true_iff.trans ((F64.lt_iff zero_spec.1 hc).trans ?_)
  rw [zero_spec.2]

private theorem negE_iff (hc : Fin64 c) : negE.eval (env4 x y c d) = true ↔ val c < 0 := by
  refine decide_eq_true_iff.trans ((F64.lt_iff hc zero_spec.1).trans ?_)
  rw [zero_spec.2]

private theorem limE_ev {p q : Exp [.f64, .f64, .f64, .f64] .bool}
    {i : Exp [.f64, .f64, .f64, .f64] .f64} {s : ℝ}
    (hp : p.eval (env4 x y c d) = true ↔ 0 < s) (hq : q.eval (env4 x y c d) = true ↔ s < 0)
    (hi : i.eval (env4 x y c d) = F64.inf64) : Lim64 (pr ((limE p q i).eval (env4 x y c d))) s := by
  unfold limE
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · rw [ite_t (hp.2 h)]; rfl
  · rw [ite_f (fun k => absurd (hp.1 k) (not_lt.2 h.le)), ite_t (hq.2 h)]
    exact ⟨hi, nan_w⟩
  · rw [ite_f (fun k => absurd (hp.1 k) (not_lt.2 h.le)),
      ite_f (fun k => absurd (hq.1 k) (not_lt.2 h.ge))]
    exact nan2_ev

private theorem finZE_iff : finZE.eval (env4 x y c d) = true ↔ Fin64 x ∧ Fin64 y :=
  andE_iff.trans (and_congr (isFin64E_iff (env4 x y c d) (v# 3)) (isFin64E_iff (env4 x y c d) (v# 2)))

private theorem finWE_iff : finWE.eval (env4 x y c d) = true ↔ FinW c d :=
  andE_iff.trans (and_congr (isFin64E_iff (env4 x y c d) (v# 1)) (isFin64E_iff (env4 x y c d) (v# 0)))

private theorem infZE_iff : infZE.eval (env4 x y c d) = true ↔ Inf64 x ∨ Inf64 y :=
  orE_iff.trans (or_congr (isInf64E_iff (env4 x y c d) (v# 3)) (isInf64E_iff (env4 x y c d) (v# 2)))

private theorem zero_taut {A B C D : Prop} (a : A) (b : B) :
    (A ∧ C) ∧ (B ∧ D) ↔ ¬ (¬ C ∨ ¬ D) := by tauto

private theorem zeroWE_iff (hc : FinW c d) : zeroWE.eval (env4 x y c d) = true ↔ ¬ NzW c d :=
  (andE_iff.trans (and_congr (isZero64E_iff (env4 x y c d) (v# 1))
    (isZero64E_iff (env4 x y c d) (v# 0)))).trans (zero_taut hc.1 hc.2)

/-- An exponent that is not finite. -/
private theorem sp_nfin (h : ¬ FinW c d) :
    (specialE powr).eval (env4 x y c d) = nan2E.eval (env4 x y c d) :=
  ite_f (fun k => h (finWE_iff.1 k))

private theorem sp_rest (h : FinW c d) (h0 : NzW c d) :
    (specialE powr).eval (env4 x y c d) = restE.eval (env4 x y c d) :=
  (ite_t (finWE_iff.2 h)).trans (ite_f (fun k => (zeroWE_iff h).1 k h0))

private theorem sp_unit (h : FinW c d) (h0 : ¬ NzW c d) :
    (specialE powr).eval (env4 x y c d) = (unitE powr).eval (env4 x y c d) :=
  (ite_t (finWE_iff.2 h)).trans (ite_t ((zeroWE_iff h).2 h0))

private theorem inf_nfin {z : Binary64} (h : Inf64 z) : ¬ Fin64 z := by
  rcases h with rfl | rfl <;> decide

private theorem nan_nfin {z : Binary64} (h : NaN64 z) : ¬ Fin64 z := fun f => by
  have := F64.not_nan_of_fin f
  rw [NaN64, this] at h; cases h

private theorem rest_inf (h : Inf64 x ∨ Inf64 y) : restE.eval (env4 x y c d) =
    (limE negE posE (.f64 wInfW)).eval (env4 x y c d) := ite_t (infZE_iff.2 h)

private theorem rest_fin (h : Fin64 x ∧ Fin64 y) : restE.eval (env4 x y c d) =
    (limE posE negE (.flag .divByZero (v# 2) (.f64 wInfW))).eval (env4 x y c d) :=
  (ite_f (fun k => (infZE_iff.1 k).elim (fun k => inf_nfin k h.1) (fun k => inf_nfin k h.2))).trans
    (ite_t (finZE_iff.2 h))

private theorem rest_nan (h : ¬ (Fin64 x ∧ Fin64 y)) (h1 : ¬ (Inf64 x ∨ Inf64 y)) :
    restE.eval (env4 x y c d) = nan2E.eval (env4 x y c d) :=
  (ite_f (fun k => h1 (infZE_iff.1 k))).trans (ite_f (fun k => h (finZE_iff.1 k)))

/-- **The special values with `w ≠ 0`.** -/
theorem core_ends : PowEnds64 one (coreFn name one powr sp lg ex).run := by
  refine ⟨fun x y c d hx hy hu hv hc hd h0 => ?_, fun x y c d hi hc hd h0 => ?_,
    fun x y c d h => ?_, fun x y c d h h1 h2 hc hd h0 => ?_⟩
  · rw [core_special (fun k => k.2.2.2.2.elim (fun k => k hu) (fun k => k hv)),
      sp_rest ⟨hc, hd⟩ h0, rest_fin ⟨hx, hy⟩]
    exact limE_ev (posE_iff hc) (negE_iff hc) rfl
  · rw [core_special (fun k => hi.elim (fun h => inf_nfin h k.2.2.1) (fun h => inf_nfin h k.2.2.2.1)),
      sp_rest ⟨hc, hd⟩ h0, rest_inf hi]
    exact limE_ev ((negE_iff hc).trans neg_pos.symm) ((posE_iff hc).trans neg_lt_zero.symm) rfl
  · have h : ¬ FinW c d := fun k => h.elim (fun h => h k.1) (fun h => h k.2)
    rw [core_special (fun k => h k.1), sp_nfin h]
    exact nan2_ev
  · have hn : ¬ (Fin64 x ∧ Fin64 y) := fun k =>
      h.elim (fun h => nan_nfin h k.1) (fun h => nan_nfin h k.2)
    rw [core_special (fun k => hn ⟨k.2.2.1, k.2.2.2.1⟩), sp_rest ⟨hc, hd⟩ h0,
      rest_nan hn (fun k => k.elim h1 h2)]
    exact nan2_ev

private theorem reg_iff : (regE false (v# 3) (v# 2) : Exp [.f64, .f64, .f64, .f64] .bool).eval
    (env4 x y c d) = true ↔ Fin64 x ∧ Fin64 y ∧ (val x ≠ 0 ∨ val y ≠ 0) := by
  refine (regE_iff (one := false) (ρ := env4 x y c d) (x := v# 3) (y := v# 2)).trans ?_
  change Fin64 x ∧ Fin64 y ∧ (off false + val x ≠ 0 ∨ val y ≠ 0) ↔ _
  rw [show off false + val x = val x by simp [off]]

private theorem unit_t (h : Fin64 x ∧ Fin64 y ∧ (val x ≠ 0 ∨ val y ≠ 0)) :
    (unitE true).eval (env4 x y c d) =
      (pairE (.f64 wOneW) (.f64 0) : Exp [.f64, .f64, .f64, .f64] _).eval (env4 x y c d) :=
  ite_t (reg_iff.2 h)

private theorem unit_f (h : ¬ (Fin64 x ∧ Fin64 y ∧ (val x ≠ 0 ∨ val y ≠ 0))) :
    (unitE true).eval (env4 x y c d) = nan2E.eval (env4 x y c d) :=
  ite_f (fun k => h (reg_iff.1 k))

/-- **`w = 0`.** -/
theorem core_zero : PowZero64 powr (coreFn name one powr sp lg ex).run := by
  intro x y c d hc hd h1 h2
  have h0 : ¬ NzW c d := fun k => k.elim (fun k => k h1) (fun k => k h2)
  rw [core_special (fun k => h0 k.2.1), sp_unit ⟨hc, hd⟩ h0]
  cases powr
  · rw [ite_eq_right (by simp)]; rfl
  · by_cases h : Fin64 x ∧ Fin64 y ∧ (val x ≠ 0 ∨ val y ≠ 0)
    · rw [ite_eq_right (fun k => k.2 h), unit_t h]; rfl
    · rw [ite_eq_left ⟨rfl, h⟩, unit_f h]; exact nan2_ev

end

/-- An exact result. -/
theorem nclose_exact {r : Binary64 × Binary64} {v : ℂ} {e : ℝ} (he : 0 ≤ e) (h1 : Fin64 r.1)
    (h2 : Fin64 r.2) (h : c64 r = v) : NClose64 r v e := by
  have h0 := mul_nonneg he (ulp64_nonneg ‖v‖)
  have a : val r.1 = v.re := congrArg Complex.re h
  have b : val r.2 = v.im := congrArg Complex.im h
  exact ⟨.inl ⟨h1, by rw [a, sub_self, abs_zero]; exact h0⟩,
    .inl ⟨h2, by rw [b, sub_self, abs_zero]; exact h0⟩⟩

/-- The value for `w = 0`. -/
theorem nclose_one {e : ℝ} (he : 0 ≤ e) :
    NClose64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000, F64.zero64) 1 e := by
  have o := F64.of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  have z := zero_spec
  refine nclose_exact he o.1 z.1 (Complex.ext ?_ z.2)
  exact o.2.trans (by norm_num)

end Mathri.Complex.Pow.F64
