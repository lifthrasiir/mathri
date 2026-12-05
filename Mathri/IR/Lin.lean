/-
Straight-line word programs, compiled to MathriIR let-chains.

Long integer code (the accurate path of the correctly rounded `sin`: thousands of 64-bit word
operations) is written as a list of instructions `Ins` whose operands are absolute indices into
the words computed so far, and run by a small interpreter (`run`). `compile` turns the list into
a chain of `let_`s, and `compile_spec` says, once for every program, that the chain means what
`run` computes. A concrete program is then never unfolded in a proof: generators build it and
carry their own `run` lemmas.

The chain grows its context by consing (`.u64 :: Γ`), so contexts share their tails at run time
(an `Exp` carries its context, which is not erased); variables are looked up with a type check
(`vIdx`). The base context `Γ₀` holds the inputs (`Ins.inp`).
-/
import Mathri.IR

namespace Mathri.IR.Lin

open Mathri.IR

variable {Γ₀ : List Ty}

/-- An instruction; operands are absolute indices into the words computed so far (an index out of
range reads `0`). -/
inductive Ins where
  | const (w : BitVec 64)
  | add (i j : ℕ)
  | sub (i j : ℕ)
  | mul (i j : ℕ)
  | and (i j : ℕ)
  | or (i j : ℕ)
  | xor (i j : ℕ)
  | shl (i s : ℕ)
  | shr (i s : ℕ)
  /-- `1` if `wᵢ < wⱼ`, else `0`. -/
  | ltu (i j : ℕ)
  /-- `wᵢ` if `w_c ≠ 0`, else `wⱼ`. -/
  | sel (c i j : ℕ)
  /-- `ws[(wᵢ mod 2^32) mod #ws]`. -/
  | tab (ws : List (BitVec 64)) (i : ℕ)
  /-- The input word `k` steps up from the top of the base context. -/
  | inp (k : ℕ)

/-- The variable `j` steps up from the top of `Γ`, if it is a word. Contexts are consed as the
chain grows, so their tails are shared at run time. -/
def vIdx : (Γ : List Ty) → ℕ → Option (Var Γ .u64)
  | [], _ => none
  | t :: _, 0 => if h : t = .u64 then some (h ▸ .zero) else none
  | _ :: Γ, j + 1 => (vIdx Γ j).map .succ

/-- The value of `wordAt` in an environment. -/
def _root_.Mathri.IR.Env.word {Γ : List Ty} (ρ : Env Γ) (j : ℕ) : BitVec 64 :=
  match vIdx Γ j with
  | some v => ρ.get v
  | none => 0

/-- What an instruction computes from the words so far. -/
def Ins.sem (ρ₀ : Env Γ₀) (vs : List (BitVec 64)) : Ins → BitVec 64
  | .const w => w
  | .add i j => vs.getD i 0 + vs.getD j 0
  | .sub i j => vs.getD i 0 - vs.getD j 0
  | .mul i j => vs.getD i 0 * vs.getD j 0
  | .and i j => vs.getD i 0 &&& vs.getD j 0
  | .or i j => vs.getD i 0 ||| vs.getD j 0
  | .xor i j => vs.getD i 0 ^^^ vs.getD j 0
  | .shl i s => vs.getD i 0 <<< s
  | .shr i s => vs.getD i 0 >>> s
  | .ltu i j => if (vs.getD i 0).toNat < (vs.getD j 0).toNat then 1 else 0
  | .sel c i j => if 0 < (vs.getD c 0).toNat then vs.getD i 0 else vs.getD j 0
  | .tab ws i => ws.getD (((vs.getD i 0).setWidth 32).toNat % ws.length) 0
  | .inp k => ρ₀.word k

/-- Run a program: each instruction appends its word. -/
def run (ρ₀ : Env Γ₀) : List Ins → List (BitVec 64) → List (BitVec 64)
  | [], vs => vs
  | i :: p, vs => run ρ₀ p (vs ++ [i.sem ρ₀ vs])

/-! ## Compiling to MathriIR -/

/-- The word `j` steps up, or `0`. -/
def wordAt (Γ : List Ty) (j : ℕ) : Exp Γ .u64 :=
  match vIdx Γ j with
  | some v => .var v
  | none => .word 0

/-- The word with absolute index `idx`, at depth `m`. -/
def ref (Γ : List Ty) (m idx : ℕ) : Exp Γ .u64 :=
  if idx < m then wordAt Γ (m - 1 - idx) else .word 0

/-- An instruction as an expression at depth `m`. -/
def Ins.exp (Γ : List Ty) (m : ℕ) : Ins → Exp Γ .u64
  | .const w => .word w
  | .add i j => .iadd (ref Γ m i) (ref Γ m j)
  | .sub i j => .isub (ref Γ m i) (ref Γ m j)
  | .mul i j => .imul (ref Γ m i) (ref Γ m j)
  | .and i j => .and (ref Γ m i) (ref Γ m j)
  | .or i j => .or (ref Γ m i) (ref Γ m j)
  | .xor i j => .xor (ref Γ m i) (ref Γ m j)
  | .shl i s => .shl (ref Γ m i) s
  | .shr i s => .shr (ref Γ m i) s
  | .ltu i j => .ite (.ult (ref Γ m i) (ref Γ m j)) (.word 1) (.word 0)
  | .sel c i j => .ite (.ult (.word 0) (ref Γ m c)) (ref Γ m i) (ref Γ m j)
  | .tab ws i => .table ws (.trunc (ref Γ m i))
  | .inp k => wordAt Γ (m + k)

/-- The let-chain of a program at depth `m` in `Γ`, continued by `k` at the final context and
depth. -/
def compile {t : Ty} (k : (Γ' : List Ty) → ℕ → Exp Γ' t) : (Γ : List Ty) → (m : ℕ) → List Ins → Exp Γ t
  | Γ, m, [] => k Γ m
  | Γ, m, i :: p => .let_ (i.exp Γ m) (compile k (.u64 :: Γ) (m + 1) p)

/-! ## The chain means the run -/

section Sem

variable (pool : Nat → FloatLib.Floats.Binary32)

theorem wordAt_eval {Γ : List Ty} (ρ : Env Γ) (j : ℕ) : (wordAt Γ j).evalP pool ρ = ρ.word j := by
  unfold wordAt Env.word; split <;> rfl

theorem word_cons_zero {Γ : List Ty} (ρ : Env Γ) (x : BitVec 64) :
    (Env.cons (t := .u64) x ρ).word 0 = x := by
  simp [Env.word, vIdx, Env.get]

theorem word_cons_succ {Γ : List Ty} {t : Ty} (ρ : Env Γ) (x : t.denote) (j : ℕ) :
    (Env.cons x ρ).word (j + 1) = ρ.word j := by
  unfold Env.word; simp only [vIdx]
  cases vIdx Γ j <;> rfl

/-- An environment at depth `m` holds the words `vs` and, above them, the inputs `ρ₀`. -/
def Rel (ρ₀ : Env Γ₀) (m : ℕ) {Γ : List Ty} (ρ : Env Γ) (vs : List (BitVec 64)) : Prop :=
  vs.length = m ∧ (∀ idx < m, ρ.word (m - 1 - idx) = vs.getD idx 0) ∧ ∀ k, ρ.word (m + k) = ρ₀.word k

theorem rel_nil (ρ₀ : Env Γ₀) : Rel ρ₀ 0 ρ₀ [] :=
  ⟨rfl, fun _ h => absurd h (Nat.not_lt_zero _), fun k => by simp⟩

theorem rel_cons {ρ₀ : Env Γ₀} {m : ℕ} {Γ : List Ty} {ρ : Env Γ} {vs : List (BitVec 64)}
    (h : Rel ρ₀ m ρ vs) (x : BitVec 64) :
    Rel ρ₀ (m + 1) (Env.cons (t := .u64) x ρ) (vs ++ [x]) := by
  obtain ⟨hl, hr, hi⟩ := h
  refine ⟨by simp [hl], fun idx hidx => ?_, fun k => ?_⟩
  · rcases Nat.lt_or_ge idx m with hlt | hge
    · rw [show m + 1 - 1 - idx = (m - 1 - idx) + 1 by omega, word_cons_succ, hr idx hlt,
        List.getD_append _ _ _ _ (by omega)]
    · have : idx = m := by omega
      subst this
      rw [show idx + 1 - 1 - idx = 0 by omega, word_cons_zero]
      simp [hl]
  · rw [show m + 1 + k = (m + k) + 1 by omega, word_cons_succ, hi]

theorem ref_eval {ρ₀ : Env Γ₀} {m : ℕ} {Γ : List Ty} {ρ : Env Γ} {vs : List (BitVec 64)}
    (h : Rel ρ₀ m ρ vs) (idx : ℕ) : (ref Γ m idx).evalP pool ρ = vs.getD idx 0 := by
  unfold ref
  split
  · rw [wordAt_eval, h.2.1 idx (by assumption)]
  · rw [List.getD_eq_default _ _ (by rw [h.1]; omega)]; rfl

theorem Ins.exp_eval {ρ₀ : Env Γ₀} {m : ℕ} {Γ : List Ty} {ρ : Env Γ} {vs : List (BitVec 64)}
    (h : Rel ρ₀ m ρ vs) (i : Ins) : (i.exp Γ m).evalP pool ρ = i.sem ρ₀ vs := by
  cases i <;> simp [Ins.exp, Ins.sem, Exp.evalP, ref_eval pool h, wordAt_eval, h.2.2]

/-- **The chain means the run**: whatever holds of the continuation at every environment that
holds the run's words holds of the chain. -/
theorem compile_spec {t : Ty} (ρ₀ : Env Γ₀) (k : (Γ' : List Ty) → ℕ → Exp Γ' t) (Q : t.denote → Prop) :
    ∀ (p : List Ins) (Γ : List Ty) (m : ℕ) (ρ : Env Γ) (vs : List (BitVec 64)), Rel ρ₀ m ρ vs →
      (∀ (Γ' : List Ty) m' (ρ' : Env Γ'), Rel ρ₀ m' ρ' (run ρ₀ p vs) → Q ((k Γ' m').evalP pool ρ')) →
      Q ((compile k Γ m p).evalP pool ρ)
  | [], _, m, ρ, vs, h, hk => hk _ m ρ h
  | i :: p, Γ, m, ρ, vs, h, hk => by
      simp only [compile, Exp.evalP]
      rw [Ins.exp_eval pool h i]
      exact compile_spec ρ₀ k Q p _ (m + 1) _ _ (rel_cons h _) hk

end Sem

/-! ## Facts about runs -/

theorem run_append (ρ₀ : Env Γ₀) (p q : List Ins) (vs : List (BitVec 64)) :
    run ρ₀ (p ++ q) vs = run ρ₀ q (run ρ₀ p vs) := by
  induction p generalizing vs with
  | nil => rfl
  | cons i p ih => exact ih _

theorem run_length (ρ₀ : Env Γ₀) (p : List Ins) (vs : List (BitVec 64)) :
    (run ρ₀ p vs).length = vs.length + p.length := by
  induction p generalizing vs with
  | nil => rfl
  | cons i p ih => simp only [run, ih, List.length_append, List.length_cons, List.length_nil]; omega

/-- A run keeps the words it started with. -/
theorem run_prefix (ρ₀ : Env Γ₀) (p : List Ins) (vs : List (BitVec 64)) :
    ∃ ws, run ρ₀ p vs = vs ++ ws := by
  induction p generalizing vs with
  | nil => exact ⟨[], by simp [run]⟩
  | cons i p ih =>
      obtain ⟨ws, h⟩ := ih (vs ++ [i.sem ρ₀ vs])
      exact ⟨[i.sem ρ₀ vs] ++ ws, by simp [run, h]⟩

theorem run_getD (ρ₀ : Env Γ₀) (p : List Ins) (vs : List (BitVec 64)) {idx : ℕ}
    (h : idx < vs.length) : (run ρ₀ p vs).getD idx 0 = vs.getD idx 0 := by
  obtain ⟨ws, e⟩ := run_prefix ρ₀ p vs
  rw [e, List.getD_append _ _ _ _ h]

end Mathri.IR.Lin
