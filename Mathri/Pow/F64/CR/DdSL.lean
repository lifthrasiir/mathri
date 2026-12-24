/-
The algebra of the ideals of a straight-line kernel (`Mathri.IR.SL.irun`): the rounded first values
of `Op.sum2` and `Op.prod2` enter it only as reals `p` with `(A ∘ B - p) + p = A ∘ B`, so an identity
between ideals holds for any reals in their place. `irunG` runs the ideals with the reals of a list
`ps`, and `irun_eq` gives such a list; then `simp only [irunG, …]` and `ring` prove the identity
without the binary64 values.

`chk` compares the bounds `absRun` gives for one value with rounder ones, and `chk_spec` is what a
certificate `chk … = true` (`by decide +kernel`) says of that value.
-/
module

public import Mathri.IR.SL.Bound
import Mathri.IR.SL.Sound

@[expose] public section

namespace Mathri.IR.SL

open FloatLib.Floats Mathri.F64

/-- `Op.ideal` with a given real as the first value of `sum2` and `prod2`. -/
noncomputable def Op.idealG : Op → ℝ → List ℝ → List ℝ
  | .mul a b, _, Xs => [a.ideal Xs * b.ideal Xs]
  | .add a b, _, Xs => [a.ideal Xs + b.ideal Xs]
  | .sub a b, _, Xs => [a.ideal Xs - b.ideal Xs]
  | .fma a b c, _, Xs => [a.ideal Xs * b.ideal Xs + c.ideal Xs]
  | .div a b, _, Xs => [a.ideal Xs / b.ideal Xs]
  | .sum2 a b, p, Xs => [a.ideal Xs + b.ideal Xs - p, p]
  | .prod2 a b, p, Xs => [a.ideal Xs * b.ideal Xs - p, p]

/-- `irun` with the first values of `sum2` and `prod2` from a list (one place for each operation). -/
noncomputable def irunG : List Op → List ℝ → List ℝ → List ℝ
  | [], _, Xs => Xs
  | o :: os, ps, Xs => irunG os ps.tail (o.idealG (ps.headD 0) Xs ++ Xs)

theorem irun_eq : ∀ (os : List Op) (xs : List Binary64) (Xs : List ℝ),
    ∃ ps, irun os xs Xs = irunG os ps Xs
  | [], _, _ => ⟨[], rfl⟩
  | o :: os, xs, Xs => by
    have h : ∃ p, o.ideal xs Xs = o.idealG p Xs := by
      cases o with
      | sum2 a b => exact ⟨val (a.get xs + b.get xs), rfl⟩
      | prod2 a b => exact ⟨val (a.get xs * b.get xs), rfl⟩
      | _ => exact ⟨0, rfl⟩
    obtain ⟨p, hp⟩ := h
    obtain ⟨ps, hps⟩ := irun_eq os (o.eval xs ++ xs) (o.idealG p Xs ++ Xs)
    exact ⟨p :: ps, by simp only [irun, irunG, hp, hps, List.tail_cons, List.headD_cons]⟩

theorem run_append : ∀ (os os' : List Op) (xs : List Binary64),
    run (os ++ os') xs = run os' (run os xs)
  | [], _, _ => rfl
  | _ :: os, os', _ => run_append os os' _

/-- A kernel with two of its values as a tuple. -/
def compile2 {Γ : List Ty} (os : List Op) (n i j : Nat) : Exp (Ctx Γ n) (.tup [.f64, .f64]) :=
  compile os n (.tcons (varIR (after os n) i) (.tcons (varIR (after os n) j) .tnil))

theorem compile2_eval {Γ : List Ty} (pool : Nat → Binary32) (os : List Op) (n i j : Nat)
    (ρ : Env (Ctx Γ n)) : (compile2 os n i j).evalP pool ρ =
      ((run os (vals n ρ)).getD i (word 0), (run os (vals n ρ)).getD j (word 0), ()) := by
  unfold compile2
  rw [compile_eval]
  simp only [Exp.evalP, varIR_run]

theorem goods_nth {ρ : ℝ} : ∀ {as : List AV} {xs : List Binary64} {Xs : List ℝ}, Goods ρ as xs Xs →
    ∀ {i : Nat} {a : AV}, as[i]? = some a → a.Good ρ (xs.getD i (word 0)) (Xs.getD i 0)
  | _ :: _, _ :: _, _ :: _, h, 0, _, hi => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
    subst hi; exact h.1
  | _ :: _, _ :: _, _ :: _, h, _ + 1, _, hi => by
    simp only [List.getElem?_cons_succ] at hi
    exact goods_nth h.2 hi
  | [], _, _, _, _, _, hi => by simp at hi

/-- The bounds of the value `i` after `os`: a power `p` of `ρ`, and `m`, `l`, `e` in units of `2^-256`. -/
def chk (c : Cfg) (os : List Op) (as : List AV) (i p m l e : Nat) : Bool :=
  match absRun c os as with
  | none => false
  | some rs => match rs[i]? with
    | none => false
    | some a => a.p == p && decide (a.m ≤ m) && decide (l ≤ a.l) && decide (a.e ≤ e)

theorem chk_spec {c : Cfg} {ρ : ℝ} (ok : c.Ok ρ) {os : List Op} {as : List AV} {xs : List Binary64}
    {Xs : List ℝ} (h : Goods ρ as xs Xs) {i p m l e : Nat} (hc : chk c os as i p m l e = true) :
    Fin64 ((run os xs).getD i (word 0)) ∧ |(irun os xs Xs).getD i 0| ≤ m / 2 ^ 256 * ρ ^ p ∧
      l / 2 ^ 256 * ρ ^ p ≤ |(irun os xs Xs).getD i 0| ∧
      |val ((run os xs).getD i (word 0)) - (irun os xs Xs).getD i 0| ≤ e / 2 ^ 256 * ρ ^ p := by
  unfold chk at hc
  split at hc
  · exact absurd hc (by simp)
  · rename_i rs hr
    split at hc
    · exact absurd hc (by simp)
    · rename_i a ha
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨hp, hm⟩, hl⟩, he⟩ := hc
      obtain ⟨f, H⟩ := goods_nth (absRun_good ok os h hr) ha
      subst hp
      have hS := S_pos
      have hr := pow_nonneg ok.nonneg a.p
      have m' : (a.m : ℝ) * ρ ^ a.p ≤ m * ρ ^ a.p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hr
      have l' : (l : ℝ) * ρ ^ a.p ≤ a.l * ρ ^ a.p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hl) hr
      have e' : (a.e : ℝ) * ρ ^ a.p ≤ e * ρ ^ a.p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast he) hr
      have q : ∀ n : Nat, (n : ℝ) / 2 ^ 256 * ρ ^ a.p = n * ρ ^ a.p / S := fun n => by
        rw [S_eq]; ring
      refine ⟨f, ?_, ?_, ?_⟩
      · rw [q, le_div_iff₀ hS]; exact H.m.trans m'
      · rw [q, div_le_iff₀ hS]; exact l'.trans H.l
      · rw [q, le_div_iff₀ hS]; exact H.e.trans e'

/-- The bounds of an exact input. -/
theorem good_exact {ρ : ℝ} {x : Binary64} (f : Fin64 x) {m l p g : Nat}
    (hm : |val x| ≤ m / 2 ^ 256 * ρ ^ p) (hl : l / 2 ^ 256 * ρ ^ p ≤ |val x|) (hr : 0 ≤ ρ)
    (hg : g < 1074 → ∃ k : ℤ, val x * 2 ^ g = k) : AV.Good ρ ⟨m, l, 0, p, g⟩ x (val x) := by
  have hS := S_pos
  have q : ∀ n : Nat, (n : ℝ) / 2 ^ 256 * ρ ^ p = n * ρ ^ p / S := fun n => by rw [S_eq]; ring
  rw [q, le_div_iff₀ hS] at hm
  rw [q, div_le_iff₀ hS] at hl
  exact ⟨f, hm, hl, by rw [sub_self, abs_zero, zero_mul]; exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr _), hg⟩

end Mathri.IR.SL
