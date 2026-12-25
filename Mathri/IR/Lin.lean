/-
Straight-line word programs, compiled to MathriIR let-chains.

Long integer code (the accurate path of the correctly rounded `sin`: thousands of 64-bit word
operations) is written as a list of instructions `Ins` whose operands are absolute indices into
the words computed so far, and run by a small interpreter (`run`). A step (`Step`) is an
instruction or a call of another program, printed as a C function. `compile` (`Mathri.IR.LinInline`)
turns the list into a chain of `let_`s, and `compile_spec` says, once for every program, that the
chain means what `run` computes. A concrete program is then never unfolded in a proof: generators
build it and carry their own `run` lemmas.

The chain grows its context by consing (`.u64 :: Γ`), so contexts share their tails at run time
(an `Exp` carries its context, which is not erased); variables are looked up with a type check
(`vIdx`). The base context `Γ₀` holds the inputs (`Ins.inp`).
-/
module

public import Mathri.IR
public import Mathlib.Data.List.GetD

@[expose] public section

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
  /-- The high word of the product `wᵢ·wⱼ`. -/
  | mulhi (i j : ℕ)
  | and (i j : ℕ)
  | or (i j : ℕ)
  | xor (i j : ℕ)
  | shl (i s : ℕ)
  | shr (i s : ℕ)
  /-- `wᵢ` shifted left by `wⱼ mod 64`. -/
  | shlv (i j : ℕ)
  /-- `wᵢ` shifted right by `wⱼ mod 64`. -/
  | shrv (i j : ℕ)
  /-- `1` if `wᵢ < wⱼ`, else `0`. -/
  | ltu (i j : ℕ)
  /-- `wᵢ` if `w_c ≠ 0`, else `wⱼ`. -/
  | sel (c i j : ℕ)
  /-- `ws[(wᵢ mod 2^32) mod #ws]`, the table called `name` (`Exp.table`). -/
  | tab (name : String) (ws : List (BitVec 64)) (i : ℕ)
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
  | .mulhi i j => BitVec.ofNat 64 ((vs.getD i 0).toNat * (vs.getD j 0).toNat / 2 ^ 64)
  | .and i j => vs.getD i 0 &&& vs.getD j 0
  | .or i j => vs.getD i 0 ||| vs.getD j 0
  | .xor i j => vs.getD i 0 ^^^ vs.getD j 0
  | .shl i s => vs.getD i 0 <<< s
  | .shr i s => vs.getD i 0 >>> s
  | .shlv i j => vs.getD i 0 <<< ((vs.getD j 0).toNat % 64)
  | .shrv i j => vs.getD i 0 >>> ((vs.getD j 0).toNat % 64)
  | .ltu i j => if (vs.getD i 0).toNat < (vs.getD j 0).toNat then 1 else 0
  | .sel c i j => if 0 < (vs.getD c 0).toNat then vs.getD i 0 else vs.getD j 0
  | .tab _ ws i => ws.getD (((vs.getD i 0).setWidth 32).toNat % ws.length) 0
  | .inp k => ρ₀.word k

/-- A step of a program: an instruction, or a call of the program `body` on the words `args`
(its words `0 .. #args - 1`), which appends the words `outs` of the callee's run. The printer
prints `body` once, as the C function `name`, whose parameters are called `params`. The words a step
appends are called `nm` (`nms`, in order) in the C. `note` appends nothing: it is a remark on the steps
after it (`Exp.note`). -/
inductive Step where
  | ins (i : Ins) (nm : String := "")
  | call (name : String) (hint : Inline) (body : List Step) (outs : List ℕ) (args : List ℕ)
      (params : List String := []) (nms : List String := [])
  | note (n : Note)

/-- The number of words a step appends. -/
def Step.width : Step → ℕ
  | .ins _ _ => 1
  | .call _ _ _ outs _ _ _ => outs.length
  | .note _ => 0

/-- The number of words a program appends. -/
def width (p : List Step) : ℕ := (p.map Step.width).sum

mutual
/-- The words a step appends. A callee sees no inputs (`inp` reads `0`) but its arguments. -/
def Step.out {Γ₀ : List Ty} (ρ₀ : Env Γ₀) : Step → List (BitVec 64) → List (BitVec 64)
  | .ins i _, vs => [i.sem ρ₀ vs]
  | .call _ _ body outs args _ _, vs =>
      let r := run (Γ₀ := []) .nil body (args.map (vs.getD · 0))
      outs.map (r.getD · 0)
  | .note _, _ => []

/-- Run a program: each step appends its words. -/
def run {Γ₀ : List Ty} (ρ₀ : Env Γ₀) : List Step → List (BitVec 64) → List (BitVec 64)
  | [], vs => vs
  | s :: p, vs => run ρ₀ p (vs ++ s.out ρ₀ vs)
end

private theorem Step.out_length (ρ₀ : Env Γ₀) (s : Step) (vs : List (BitVec 64)) :
    (s.out ρ₀ vs).length = s.width := by
  cases s <;> simp [Step.out, Step.width]

/-! ## Words in a let-chain -/

/-- The word `j` steps up, or `0`. -/
def wordAt (Γ : List Ty) (j : ℕ) : Exp Γ .u64 :=
  match vIdx Γ j with
  | some v => .var v
  | none => .word 0

/-- The word with absolute index `idx`, at depth `m`. -/
def ref (Γ : List Ty) (m idx : ℕ) : Exp Γ .u64 :=
  if idx < m then wordAt Γ (m - 1 - idx) else .word 0

/-- The context after binding `r` words. -/
abbrev wordsCtx (r : ℕ) (Γ : List Ty) : List Ty := (List.replicate r Ty.u64).reverseAux Γ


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

/-- The words `idxs` of `vs`, as a tuple. -/
def tupOf (vs : List (BitVec 64)) : (idxs : List ℕ) → Ty.denoteL (List.replicate idxs.length .u64)
  | [] => ()
  | i :: is => (vs.getD i 0, tupOf vs is)

/-- Binding the words `idxs` of `ws` extends the words by them. -/
theorem rel_pushT {ρ₀ : Env Γ₀} (ws : List (BitVec 64)) : ∀ (idxs : List ℕ) {m : ℕ} {Γ : List Ty}
    {ρ : Env Γ} {vs : List (BitVec 64)}, Rel ρ₀ m ρ vs →
    Rel ρ₀ (m + idxs.length) (Env.pushT (tupOf ws idxs) ρ) (vs ++ idxs.map (ws.getD · 0))
  | [], m, Γ, ρ, vs, h => by simpa [tupOf, Env.pushT] using h
  | i :: is, m, Γ, ρ, vs, h => by
      have := rel_pushT ws is (rel_cons h (ws.getD i 0))
      simp only [List.length_cons, List.map_cons, tupOf]
      rw [show m + (is.length + 1) = m + 1 + is.length by omega,
        show vs ++ ws.getD i 0 :: is.map (ws.getD · 0) = vs ++ [ws.getD i 0] ++ is.map (ws.getD · 0) by simp]
      exact this

end Sem

/-! ## Facts about runs -/

theorem run_append (ρ₀ : Env Γ₀) (p q : List Step) (vs : List (BitVec 64)) :
    run ρ₀ (p ++ q) vs = run ρ₀ q (run ρ₀ p vs) := by
  induction p generalizing vs with
  | nil => rfl
  | cons i p ih => simp only [List.cons_append, run]; exact ih _

private theorem width_append (p q : List Step) : width (p ++ q) = width p + width q := by
  simp [width]

theorem run_length (ρ₀ : Env Γ₀) (p : List Step) (vs : List (BitVec 64)) :
    (run ρ₀ p vs).length = vs.length + width p := by
  induction p generalizing vs with
  | nil => simp [run, width]
  | cons i p ih =>
      simp only [run, ih, List.length_append, Step.out_length, width, List.map_cons, List.sum_cons]
      omega

/-- A run keeps the words it started with. -/
private theorem run_prefix (ρ₀ : Env Γ₀) (p : List Step) (vs : List (BitVec 64)) :
    ∃ ws, run ρ₀ p vs = vs ++ ws := by
  induction p generalizing vs with
  | nil => exact ⟨[], by simp [run]⟩
  | cons i p ih =>
      obtain ⟨ws, h⟩ := ih (vs ++ i.out ρ₀ vs)
      exact ⟨i.out ρ₀ vs ++ ws, by simp [run, h]⟩

private theorem run_getD (ρ₀ : Env Γ₀) (p : List Step) (vs : List (BitVec 64)) {idx : ℕ}
    (h : idx < vs.length) : (run ρ₀ p vs).getD idx 0 = vs.getD idx 0 := by
  obtain ⟨ws, e⟩ := run_prefix ρ₀ p vs
  rw [e, List.getD_append _ _ _ _ h]

end Mathri.IR.Lin
