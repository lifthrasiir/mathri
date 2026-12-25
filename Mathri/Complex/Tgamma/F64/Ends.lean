/-
The binary64 `ctgamma` on the real axis (`core_real`), at the infinities and at NaN (`core_ends`).
-/
module

public import Mathri.Complex.Tgamma.F64.Prog
public import Mathri.Complex.Tgamma.Spec
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Sign
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Complex.Tgamma.F64

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64 Fin64 val inf64 ninf64 zero64)
open Mathri.Complex.Log (isNegZero64)
open _root_.Mathri.Tgamma (Reg TgammaSpec64CR)

variable {name : String} {lg ex : Fn2DI} {r : Fns} {x y : Binary64}

private theorem regE_iff : regE.eval (env2 x y) = true ↔ (Fin64 x ∧ Fin64 y) ∧ ¬ (Fin64 y ∧ val y = 0) :=
  andE_iff.trans (and_congr
    (andE_iff.trans (and_congr (isFin64E_iff (env2 x y) (v# 1)) (isFin64E_iff (env2 x y) (v# 0))))
    (notE_iff.trans (not_congr (isZero64E_iff (env2 x y) (v# 0)))))

private theorem nan_w : NaN64 (d64 wNaN) := by unfold NaN64; decide
private theorem inf_w : d64 wInf = inf64 := rfl

private theorem not_inf_of_nan {x : Binary64} (h : NaN64 x) : ¬ Inf64 x := by
  rintro (rfl | rfl) <;> exact absurd h (by unfold NaN64; decide)

private theorem not_fin_of_nan {x : Binary64} (h : NaN64 x) : ¬ Fin64 x := fun f => by
  have a := Mathri.F64.not_nan_of_fin f
  have b : ExecFloat.Binary.isNaN x = true := h
  rw [a] at b; cases b

private theorem not_fin_of_inf {x : Binary64} (h : Inf64 x) : ¬ Fin64 x := by
  rcases h with rfl | rfl <;> decide

/-! ## The real axis -/

/-- On the real axis, `t = tgamma x`. -/
private def realF (t x y : Binary64) : Binary64 × Binary64 :=
  (t, if (poleAtE.eval (.cons (t := .f64) t (env2 x y))) = true then d64 wNaN else y)

private theorem run_real (hy : Fin64 y) (h0 : val y = 0) :
    (tgFn name lg ex r).run x y = realF (r.tg.run x) x y := by
  have a := ite_f (ρ := env2 x y) (b := .expect regE true) (p := mainE lg ex r)
    (q := .ite (isZero64E (v# 0)) (realE r.tg) (arm2 "ctgamma_special" .cold specialE))
    (fun h => (regE_iff.1 h).2 ⟨hy, h0⟩)
  have b := ite_t (ρ := env2 x y) (p := realE r.tg) (q := arm2 "ctgamma_special" .cold specialE)
    ((isZero64E_iff (env2 x y) (v# 0)).2 ⟨hy, h0⟩)
  exact congrArg pr (a.trans b)

private theorem pole_iff {t : Binary64} : poleAtE.eval (.cons (t := .f64) t (env2 x y)) = true ↔
    (Fin64 x ∧ val x = 0) ∨ NaN64 t := by
  refine orE_iff.trans (or_congr (isZero64E_iff _ (v# 2)) (notE_iff.trans
    ((not_congr (orE_iff.trans (or_congr (isFin64E_iff _ (v# 0)) (isInf64E_iff _ (v# 0))))).trans ?_)))
  change ¬ (Fin64 t ∨ Inf64 t) ↔ NaN64 t
  constructor
  · intro h
    rcases class64 t with k | k | k | k
    · exact absurd (.inl k) h
    · exact absurd (.inr (.inl k)) h
    · exact absurd (.inr (.inr k)) h
    · exact k
  · rintro h (k | k)
    · exact not_fin_of_nan h k
    · exact not_inf_of_nan h k

private theorem realF_nan {t : Binary64} (h : (Fin64 x ∧ val x = 0) ∨ NaN64 t) :
    NaN64 (realF t x y).2 := by
  have e : (realF t x y).2 = d64 wNaN := ite_eq_left (pole_iff.2 h)
  rw [e]; exact nan_w

private theorem realF_im {t : Binary64} (h : ¬ ((Fin64 x ∧ val x = 0) ∨ NaN64 t)) :
    (realF t x y).2 = y := ite_eq_right fun k => h (pole_iff.1 k)

private theorem eq_zero64 (hx : Fin64 x) (h : val x = 0) :
    x = d64 0 ∨ x = d64 0x8000000000000000 := by
  have a := Mathri.F64.sp64_zero hx h
  have b : ExecFloat.Binary.toNatBits x < 2 ^ 64 :=
    (ExecFloat.Binary.toModel x).toNatBits_lt_two_pow
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨
    ExecFloat.Binary.toNatBits x = 0x8000000000000000) with h | h
  · exact .inl ((ExecFloat.Binary.ofNatBits_toNatBits x).symm.trans (congrArg _ h))
  · exact .inr ((ExecFloat.Binary.ofNatBits_toNatBits x).symm.trans (congrArg _ h))

private theorem negz_facts : isNegZero64 (d64 0) = false ∧
    isNegZero64 (d64 0x8000000000000000) = true := by decide

theorem core_real (hg : TgammaSpec64CR r.tg.run) : GammaReal64 (tgFn name lg ex r).run := by
  obtain ⟨g1, gN, g0, gn0, gI, gnI, gP⟩ := hg
  intro x y hy h0
  rw [run_real hy h0]
  refine ⟨fun hx hr => ?_, fun hx => ?_, fun hx hz => ?_, fun h => ?_⟩
  · have a := g1 x hx hr
    refine ⟨a, realF_im fun k => ?_⟩
    rcases k with ⟨-, k⟩ | k
    · exact hr 0 (by rw [k]; simp)
    · rcases (Mathri.F64.RN64.close a le_rfl) with ⟨f, -⟩ | ⟨f, -⟩
      · exact not_fin_of_nan k f
      · refine not_inf_of_nan k ?_
        rw [f]; unfold Mathri.F64.infOf64
        split_ifs
        · exact .inr rfl
        · exact .inl rfl
  · subst hx
    have e : r.tg.run inf64 = inf64 := gI
    rw [e]
    refine Prod.ext rfl (realF_im fun k => ?_)
    rcases k with ⟨k, -⟩ | k
    · exact not_fin_of_inf (.inl rfl) k
    · exact not_inf_of_nan k (.inl rfl)
  · refine ⟨?_, realF_nan (.inl ⟨hx, hz⟩)⟩
    rcases eq_zero64 hx hz with rfl | rfl
    · rw [negz_facts.1]; exact g0
    · rw [negz_facts.2]; exact gn0
  · have a : NaN64 (r.tg.run x) := by
      rcases h with ⟨hx, n, hn, hv⟩ | rfl | h
      · exact gP x hx n hn hv
      · exact gnI
      · exact gN x h
    exact ⟨a, realF_nan (.inr a)⟩

/-! ## The infinities and NaN -/

private theorem run_special (h1 : ¬ (Fin64 x ∧ Fin64 y)) (h2 : ¬ (Fin64 y ∧ val y = 0)) :
    (tgFn name lg ex r).run x y = pr (specialE.eval (env2 x y)) := by
  have a := ite_f (ρ := env2 x y) (b := .expect regE true) (p := mainE lg ex r)
    (q := .ite (isZero64E (v# 0)) (realE r.tg) (arm2 "ctgamma_special" .cold specialE))
    (fun h => h1 (regE_iff.1 h).1)
  have b := ite_f (ρ := env2 x y) (p := realE r.tg) (q := arm2 "ctgamma_special" .cold specialE)
    (fun h => h2 ((isZero64E_iff (env2 x y) (v# 0)).1 h))
  exact congrArg pr (a.trans b)

private theorem vanish_iff : vanishE.eval (env2 x y) = true ↔
    (x = ninf64 ∧ (Fin64 y ∨ Inf64 y)) ∨ (Fin64 x ∧ Inf64 y) :=
  orE_iff.trans (or_congr
    (andE_iff.trans (and_congr (isNInf64E_iff _ (v# 1))
      (orE_iff.trans (or_congr (isFin64E_iff _ (v# 0)) (isInf64E_iff _ (v# 0))))))
    (andE_iff.trans (and_congr (isFin64E_iff _ (v# 1)) (isInf64E_iff _ (v# 0)))))

private theorem up_iff : (andE (isPInf64E (v# 1)) (isFin64E (v# 0)) : Exp [.f64, .f64] .bool).eval
    (env2 x y) = true ↔ x = inf64 ∧ Fin64 y :=
  andE_iff.trans (and_congr (isPInf64E_iff _ (v# 1)) (isFin64E_iff _ (v# 0)))

private theorem sp_zero (h : (x = ninf64 ∧ (Fin64 y ∨ Inf64 y)) ∨ (Fin64 x ∧ Inf64 y)) :
    pr (specialE.eval (env2 x y)) = (zero64, zero64) :=
  congrArg pr (ite_t (vanish_iff.2 h))

private theorem sp_up (h : x = inf64 ∧ Fin64 y) :
    (pr (specialE.eval (env2 x y))).1 = inf64 ∧ NaN64 (pr (specialE.eval (env2 x y))).2 := by
  have n : ¬ vanishE.eval (env2 x y) = true := fun k => by
    rcases vanish_iff.1 k with ⟨k, -⟩ | ⟨k, -⟩
    · rw [h.1] at k; exact absurd k (by decide)
    · exact not_fin_of_inf (.inl h.1) k
  have e := (ite_f (ρ := env2 x y) (p := pairE (.f64 0) (.f64 0))
    (q := .ite (andE (isPInf64E (v# 1)) (isFin64E (v# 0))) (pairE (.f64 wInf) (.f64 wNaN))
      (.let_ "q" (.flag .invalid (.mul64 (v# 1) (v# 0)) (.f64 wNaN)) (pairE (v# 0) (v# 0)))) n).trans
    (ite_t (up_iff.2 h))
  have e' : pr (specialE.eval (env2 x y)) = (inf64, d64 wNaN) := congrArg pr e
  rw [e']; exact ⟨rfl, nan_w⟩

private theorem sp_nan (h1 : ¬ ((x = ninf64 ∧ (Fin64 y ∨ Inf64 y)) ∨ (Fin64 x ∧ Inf64 y)))
    (h2 : ¬ (x = inf64 ∧ Fin64 y)) :
    NaN64 (pr (specialE.eval (env2 x y))).1 ∧ NaN64 (pr (specialE.eval (env2 x y))).2 := by
  have e := (ite_f (ρ := env2 x y) (p := pairE (.f64 0) (.f64 0))
    (q := .ite (andE (isPInf64E (v# 1)) (isFin64E (v# 0))) (pairE (.f64 wInf) (.f64 wNaN))
      (.let_ "q" (.flag .invalid (.mul64 (v# 1) (v# 0)) (.f64 wNaN)) (pairE (v# 0) (v# 0))))
    (fun k => h1 (vanish_iff.1 k))).trans (ite_f (fun k => h2 (up_iff.1 k)))
  have e' : pr (specialE.eval (env2 x y)) = (d64 wNaN, d64 wNaN) := congrArg pr e
  rw [e']; exact ⟨nan_w, nan_w⟩

theorem core_ends (hg : TgammaSpec64CR r.tg.run) : GammaEnds64 (tgFn name lg ex r).run := by
  refine ⟨fun y hy h0 => ⟨?_, ?_⟩, fun x y hy => ⟨fun hx => ?_, fun hx => ?_⟩, fun x y h => ?_⟩
  · rw [run_special (fun k => not_fin_of_inf (.inl rfl) k.1) (fun k => h0 k.2)]
    exact sp_up ⟨rfl, hy⟩
  · rw [run_special (fun k => not_fin_of_inf (.inr rfl) k.1) (fun k => h0 k.2)]
    exact sp_zero (.inl ⟨rfl, .inl hy⟩)
  · rw [run_special (fun k => not_fin_of_inf hy k.2) (fun k => not_fin_of_inf hy k.1)]
    exact sp_zero (hx.elim (fun h => .inr ⟨h, hy⟩) (fun h => .inl ⟨h, .inr hy⟩))
  · rw [run_special (fun k => not_fin_of_inf hy k.2) (fun k => not_fin_of_inf hy k.1)]
    refine sp_nan ?_ (fun k => not_fin_of_inf hy k.2)
    rintro (⟨k, -⟩ | ⟨k, -⟩)
    · rw [hx] at k; exact absurd k (by decide)
    · exact not_fin_of_inf (.inl hx) k
  · by_cases h2 : Fin64 y ∧ val y = 0
    · exact ((core_real hg) x y h2.1 h2.2).2.2.2
        (.inr (.inr (h.resolve_right fun k => not_fin_of_nan k h2.1)))
    rw [run_special (fun k => h.elim (fun q => not_fin_of_nan q k.1) (fun q => not_fin_of_nan q k.2)) h2]
    refine sp_nan ?_ ?_
    · rintro (⟨k, l⟩ | ⟨k, l⟩)
      · rcases h with h | h
        · exact not_inf_of_nan h (.inr k)
        · exact l.elim (not_fin_of_nan h) (not_inf_of_nan h)
      · rcases h with h | h
        · exact not_fin_of_nan h k
        · exact not_inf_of_nan h l
    · rintro ⟨k, l⟩
      rcases h with h | h
      · exact not_inf_of_nan h (.inl k)
      · exact not_fin_of_nan h l

end Mathri.Complex.Tgamma.F64
