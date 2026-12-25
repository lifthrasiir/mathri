/-
A fast path in front of a whole program, for the binary64 and binary32 functions of two arguments (`x` and
a number of its format or an integer): `g` tells where the fast path `k` runs, `k` gives its value and a flag, and
`slow` runs, cold, where `g` fails or the flag is not `0`.

* `front1`: one value; `front2`: the two ends of an interval version;
* `front1q`, `front2q`: the same with a value `a` for the arguments that fail `g` but pass a second test `q`;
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
def front1 {α β : Ty} (g : Exp [α, β] .bool) (k : Exp [α, β] (.tup [β, .u64])) (name : String)
    (slow : Exp [α, β] β) : Exp [α, β] β :=
  .ite g (.unpack k (.ite (.eq (.var .zero) (.word 0#64)) (.var (.succ .zero))
      (.call (ps := [β, α]) name .cold slow
        (.tcons (.var (.succ (.succ (.succ .zero)))) (.tcons (.var (.succ (.succ .zero))) .tnil)))))
    (.call (ps := [β, α]) name .cold slow (.tcons (.var (.succ .zero)) (.tcons (.var .zero) .tnil)))

/-- The fast path in front of `slow`: two ends. -/
def front2 {α β : Ty} (g : Exp [α, β] .bool) (k : Exp [α, β] (.tup [β, β, .u64]))
    (name : String) (slow : Exp [α, β] (.tup [β, β])) : Exp [α, β] (.tup [β, β]) :=
  .ite g (.unpack k (.ite (.eq (.var .zero) (.word 0#64))
      (.tcons (.var (.succ (.succ .zero))) (.tcons (.var (.succ .zero)) .tnil))
      (.call (ps := [β, α]) name .cold slow (.tcons (.var (.succ (.succ (.succ (.succ .zero)))))
        (.tcons (.var (.succ (.succ (.succ .zero)))) .tnil)))))
    (.call (ps := [β, α]) name .cold slow (.tcons (.var (.succ .zero)) (.tcons (.var .zero) .tnil)))

/-- `front1` with `a` where `g` fails and `q` holds. -/
def front1q {α β : Ty} (g : Exp [α, β] .bool) (k : Exp [α, β] (.tup [β, .u64])) (q : Exp [α, β] .bool)
    (a : Exp [α, β] β) (name : String) (slow : Exp [α, β] β) : Exp [α, β] β :=
  .ite g (.unpack k (.ite (.eq (.var .zero) (.word 0#64)) (.var (.succ .zero))
      (.call (ps := [β, α]) name .cold slow
        (.tcons (.var (.succ (.succ (.succ .zero)))) (.tcons (.var (.succ (.succ .zero))) .tnil)))))
    (.ite q a (.call (ps := [β, α]) name .cold slow (.tcons (.var (.succ .zero)) (.tcons (.var .zero) .tnil))))

/-- `front2` with `a` where `g` fails and `q` holds. -/
def front2q {α β : Ty} (g : Exp [α, β] .bool) (k : Exp [α, β] (.tup [β, β, .u64])) (q : Exp [α, β] .bool)
    (a : Exp [α, β] (.tup [β, β])) (name : String) (slow : Exp [α, β] (.tup [β, β])) : Exp [α, β] (.tup [β, β]) :=
  .ite g (.unpack k (.ite (.eq (.var .zero) (.word 0#64))
      (.tcons (.var (.succ (.succ .zero))) (.tcons (.var (.succ .zero)) .tnil))
      (.call (ps := [β, α]) name .cold slow (.tcons (.var (.succ (.succ (.succ (.succ .zero)))))
        (.tcons (.var (.succ (.succ (.succ .zero)))) .tnil)))))
    (.ite q a (.call (ps := [β, α]) name .cold slow (.tcons (.var (.succ .zero)) (.tcons (.var .zero) .tnil))))

variable {α β : Ty} {pool : Nat → Binary32} (g : Exp [α, β] .bool) (name : String)

theorem front1_eval (k : Exp [α, β] (.tup [β, .u64])) (slow : Exp [α, β] β)
    (ρ : Env [α, β]) : (front1 g k name slow).evalP pool ρ =
      if g.evalP pool ρ = true ∧ (k.evalP pool ρ).2.1 = 0#64 then (k.evalP pool ρ).1
      else slow.evalP pool ρ := by
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [front1, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem front2_eval (k : Exp [α, β] (.tup [β, β, .u64])) (slow : Exp [α, β] (.tup [β, β]))
    (ρ : Env [α, β]) : (front2 g k name slow).evalP pool ρ =
      if g.evalP pool ρ = true ∧ (k.evalP pool ρ).2.2.1 = 0#64 then
        ((k.evalP pool ρ).1, (k.evalP pool ρ).2.1, ())
      else slow.evalP pool ρ := by
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [front2, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  split_ifs <;> first | rfl | (exfalso; tauto)

theorem front1_fails (hg : g.hasFail = false) (k : Exp [α, β] (.tup [β, .u64]))
    (hk : k.hasFail = false) (slow : Exp [α, β] β) (ρ : Env [α, β]) :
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

theorem front2_fails (hg : g.hasFail = false) (k : Exp [α, β] (.tup [β, β, .u64]))
    (hk : k.hasFail = false) (slow : Exp [α, β] (.tup [β, β])) (ρ : Env [α, β]) :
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

theorem front1q_eval (k : Exp [α, β] (.tup [β, .u64])) (q : Exp [α, β] .bool) (a slow : Exp [α, β] β)
    (ρ : Env [α, β]) : (front1q g k q a name slow).evalP pool ρ =
      if g.evalP pool ρ = true ∧ (k.evalP pool ρ).2.1 = 0#64 then (k.evalP pool ρ).1
      else if g.evalP pool ρ = false ∧ q.evalP pool ρ = true then a.evalP pool ρ else slow.evalP pool ρ := by
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [front1q, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  split_ifs <;> first | rfl | (exfalso; simp_all)

theorem front2q_eval (k : Exp [α, β] (.tup [β, β, .u64])) (q : Exp [α, β] .bool) (a slow : Exp [α, β] (.tup [β, β]))
    (ρ : Env [α, β]) : (front2q g k q a name slow).evalP pool ρ =
      if g.evalP pool ρ = true ∧ (k.evalP pool ρ).2.2.1 = 0#64 then
        ((k.evalP pool ρ).1, (k.evalP pool ρ).2.1, ())
      else if g.evalP pool ρ = false ∧ q.evalP pool ρ = true then a.evalP pool ρ else slow.evalP pool ρ := by
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [front2q, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  split_ifs <;> first | rfl | (exfalso; simp_all)

theorem front1q_fails (hg : g.hasFail = false) (k : Exp [α, β] (.tup [β, .u64])) (hk : k.hasFail = false)
    (q : Exp [α, β] .bool) (hq : q.hasFail = false) (a : Exp [α, β] β) (ha : a.hasFail = false)
    (slow : Exp [α, β] β) (ρ : Env [α, β]) (hs : slow.failsP pool ρ = false) :
    (front1q g k q a name slow).failsP pool ρ = false := by
  have e1 := Exp.failsP_of_hasFail pool _ hg ρ
  have e2 := Exp.failsP_of_hasFail pool _ hk ρ
  have e3 := Exp.failsP_of_hasFail pool _ hq ρ
  have e4 := Exp.failsP_of_hasFail pool _ ha ρ
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [front1q, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, e1, e2, e3, e4,
    Bool.false_or, Bool.or_false]
  split_ifs <;> first | rfl | exact hs

theorem front2q_fails (hg : g.hasFail = false) (k : Exp [α, β] (.tup [β, β, .u64])) (hk : k.hasFail = false)
    (q : Exp [α, β] .bool) (hq : q.hasFail = false) (a : Exp [α, β] (.tup [β, β])) (ha : a.hasFail = false)
    (slow : Exp [α, β] (.tup [β, β])) (ρ : Env [α, β]) :
    (front2q g k q a name slow).failsP pool ρ =
      if g.evalP pool ρ = true ∧ (k.evalP pool ρ).2.2.1 = 0#64 then false
      else if g.evalP pool ρ = false ∧ q.evalP pool ρ = true then false else slow.failsP pool ρ := by
  have e1 := Exp.failsP_of_hasFail pool _ hg ρ
  have e2 := Exp.failsP_of_hasFail pool _ hk ρ
  have e3 := Exp.failsP_of_hasFail pool _ hq ρ
  have e4 := Exp.failsP_of_hasFail pool _ ha ρ
  cases ρ with | cons a ρ =>
  cases ρ with | cons x ρ =>
  cases ρ
  simp only [front2q, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, e1, e2, e3, e4,
    Bool.false_or, Bool.or_false]
  split_ifs <;> first | rfl | (exfalso; simp_all)

end Mathri.Pow.F64
