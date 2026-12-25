/-
A fast path in front of a whole program, for the binary64 functions of two arguments (`x` and a
binary64 or an integer): `g` tells where the fast path `k` runs, `k` gives its value and a flag, and
`slow` runs, cold, where `g` fails or the flag is not `0`.

* `front1`: one value; `front2`: the two ends of an interval version;
* `front1_eval`, `front2_eval`: what they compute; `front1_fails`, `front2_fails`: they fail only
  where `slow` runs and fails.
-/
module

public import Mathri.IR
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Pow.F64

open Mathri.IR FloatLib.Floats

/-- The fast path in front of `slow`: one value. -/
def front1 {α : Ty} (g : Exp [α, .f64] .bool) (k : Exp [α, .f64] (.tup [.f64, .u64])) (name : String)
    (slow : Exp [α, .f64] .f64) : Exp [α, .f64] .f64 :=
  .ite g (.unpack k (.ite (.eq (.var .zero) (.word 0#64)) (.var (.succ .zero))
      (.call (ps := [.f64, α]) name .cold slow
        (.tcons (.var (.succ (.succ (.succ .zero)))) (.tcons (.var (.succ (.succ .zero))) .tnil)))))
    (.call (ps := [.f64, α]) name .cold slow (.tcons (.var (.succ .zero)) (.tcons (.var .zero) .tnil)))

/-- The fast path in front of `slow`: two ends. -/
def front2 {α : Ty} (g : Exp [α, .f64] .bool) (k : Exp [α, .f64] (.tup [.f64, .f64, .u64]))
    (name : String) (slow : Exp [α, .f64] (.tup [.f64, .f64])) : Exp [α, .f64] (.tup [.f64, .f64]) :=
  .ite g (.unpack k (.ite (.eq (.var .zero) (.word 0#64))
      (.tcons (.var (.succ (.succ .zero))) (.tcons (.var (.succ .zero)) .tnil))
      (.call (ps := [.f64, α]) name .cold slow (.tcons (.var (.succ (.succ (.succ (.succ .zero)))))
        (.tcons (.var (.succ (.succ (.succ .zero)))) .tnil)))))
    (.call (ps := [.f64, α]) name .cold slow (.tcons (.var (.succ .zero)) (.tcons (.var .zero) .tnil)))

variable {α : Ty} {pool : Nat → Binary32} (g : Exp [α, .f64] .bool) (name : String)

theorem front1_eval (k : Exp [α, .f64] (.tup [.f64, .u64])) (slow : Exp [α, .f64] .f64)
    (ρ : Env [α, .f64]) : (front1 g k name slow).evalP pool ρ =
      if g.evalP pool ρ = true ∧ (k.evalP pool ρ).2.1 = 0#64 then (k.evalP pool ρ).1
      else slow.evalP pool ρ := by
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [front1, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem front2_eval (k : Exp [α, .f64] (.tup [.f64, .f64, .u64])) (slow : Exp [α, .f64] (.tup [.f64, .f64]))
    (ρ : Env [α, .f64]) : (front2 g k name slow).evalP pool ρ =
      if g.evalP pool ρ = true ∧ (k.evalP pool ρ).2.2.1 = 0#64 then
        ((k.evalP pool ρ).1, (k.evalP pool ρ).2.1, ())
      else slow.evalP pool ρ := by
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [front2, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem front1_fails (hg : g.hasFail = false) (k : Exp [α, .f64] (.tup [.f64, .u64]))
    (hk : k.hasFail = false) (slow : Exp [α, .f64] .f64) (ρ : Env [α, .f64]) :
    (front1 g k name slow).failsP pool ρ =
      if g.evalP pool ρ = true ∧ (k.evalP pool ρ).2.1 = 0#64 then false else slow.failsP pool ρ := by
  have e1 := Exp.failsP_of_hasFail pool _ hg ρ
  have e2 := Exp.failsP_of_hasFail pool _ hk ρ
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [front1, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, e1, e2,
    Bool.false_or, Bool.or_false]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem front2_fails (hg : g.hasFail = false) (k : Exp [α, .f64] (.tup [.f64, .f64, .u64]))
    (hk : k.hasFail = false) (slow : Exp [α, .f64] (.tup [.f64, .f64])) (ρ : Env [α, .f64]) :
    (front2 g k name slow).failsP pool ρ =
      if g.evalP pool ρ = true ∧ (k.evalP pool ρ).2.2.1 = 0#64 then false else slow.failsP pool ρ := by
  have e1 := Exp.failsP_of_hasFail pool _ hg ρ
  have e2 := Exp.failsP_of_hasFail pool _ hk ρ
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [front2, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, e1, e2,
    Bool.false_or, Bool.or_false]
  split_ifs <;> first | rfl | (exfalso; tauto)

end Mathri.Pow.F64
