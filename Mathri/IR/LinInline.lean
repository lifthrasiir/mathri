/-
Compiling word programs to MathriIR let-chains.

`compileI` binds a word only when a policy says so; any other word becomes an expression over the
bound ones (`σ`, `Mathri.IR.LinExp`), substituted where it is read. Constants, copies and words
read once then print inline, and a program prints as expressions over its shared words. A call
becomes a `call` of the callee's chain (on its arguments as a tuple, returning the tuple of its
`outs`), whose components are bound by `unpack`.

The policy (`Pol`) is any: `compileI_spec` holds for every choice, so the choice (`stdPol`: from
how often each word is read) is no part of the proof.
-/
module

public import Mathri.IR.LinExp

@[expose] public section

namespace Mathri.IR.Lin

open Mathri.IR

variable {Γ₀ : List Ty}

/-! ## Expressions over the bound words -/

namespace WE

/-- Every word reference is below `m`. -/
def RefsLt (m : ℕ) : WE → Prop
  | .ref i => i < m
  | .inp _ | .const _ => True
  | .add a b | .sub a b | .mul a b | .mulhi a b | .and a b | .or a b | .xor a b | .shlv a b
  | .shrv a b | .ltu a b => a.RefsLt m ∧ b.RefsLt m
  | .shl a _ | .shr a _ | .tab _ _ a => a.RefsLt m
  | .sel c a b => c.RefsLt m ∧ a.RefsLt m ∧ b.RefsLt m

private theorem RefsLt.mono {m m' : ℕ} (hm : m ≤ m') {e : WE} (h : e.RefsLt m) : e.RefsLt m' := by
  induction e with
  | ref _ => exact Nat.lt_of_lt_of_le h hm
  | inp _ | const _ => trivial
  | sel _ _ _ ihc iha ihb => exact ⟨ihc h.1, iha h.2.1, ihb h.2.2⟩
  | shl _ _ ih | shr _ _ ih | tab _ _ _ ih => exact ih h
  | _ _ _ iha ihb => exact ⟨iha h.1, ihb h.2⟩

/-- Words appended after the ones an expression reads do not change it. -/
private theorem sem_append (ρ₀ : Env Γ₀) {bs : List (BitVec 64)} (ws : List (BitVec 64)) :
    ∀ {e : WE}, e.RefsLt bs.length → e.sem ρ₀ (bs ++ ws) = e.sem ρ₀ bs
  | .ref _, h => List.getD_append _ _ _ _ h
  | .inp _, _ | .const _, _ => rfl
  | .add a b, h | .sub a b, h | .mul a b, h | .mulhi a b, h | .and a b, h | .or a b, h
  | .xor a b, h
  | .shlv a b, h | .shrv a b, h => by
      simp only [sem, sem_append ρ₀ ws h.1, sem_append ρ₀ ws h.2]
  | .ltu a b, h => by simp only [sem, sem_append ρ₀ ws h.1, sem_append ρ₀ ws h.2]
  | .shl a _, h | .shr a _, h => by simp only [sem, sem_append ρ₀ ws (e := a) h]
  | .tab _ _ a, h => by simp only [sem, sem_append ρ₀ ws (e := a) h]
  | .sel c a b, h => by
      simp only [sem, sem_append ρ₀ ws h.1, sem_append ρ₀ ws h.2.1, sem_append ρ₀ ws h.2.2]

/-- Each word reference `ref i` replaced by `σ i`. -/
def subst (σ : ℕ → WE) : WE → WE
  | .ref i => σ i
  | .inp k => .inp k
  | .const w => .const w
  | .add a b => .add (a.subst σ) (b.subst σ)
  | .sub a b => .sub (a.subst σ) (b.subst σ)
  | .mul a b => .mul (a.subst σ) (b.subst σ)
  | .mulhi a b => .mulhi (a.subst σ) (b.subst σ)
  | .and a b => .and (a.subst σ) (b.subst σ)
  | .or a b => .or (a.subst σ) (b.subst σ)
  | .xor a b => .xor (a.subst σ) (b.subst σ)
  | .shl a s => .shl (a.subst σ) s
  | .shr a s => .shr (a.subst σ) s
  | .shlv a b => .shlv (a.subst σ) (b.subst σ)
  | .shrv a b => .shrv (a.subst σ) (b.subst σ)
  | .ltu a b => .ltu (a.subst σ) (b.subst σ)
  | .sel c a b => .sel (c.subst σ) (a.subst σ) (b.subst σ)
  | .tab nm ws i => .tab nm ws (i.subst σ)

private theorem subst_refsLt {σ : ℕ → WE} {m : ℕ} (hσ : ∀ i, (σ i).RefsLt m) : ∀ e : WE, (e.subst σ).RefsLt m
  | .ref i => hσ i
  | .inp _ | .const _ => trivial
  | .add a b | .sub a b | .mul a b | .mulhi a b | .and a b | .or a b | .xor a b | .shlv a b
  | .shrv a b | .ltu a b => ⟨subst_refsLt hσ a, subst_refsLt hσ b⟩
  | .shl a _ | .shr a _ | .tab _ _ a => subst_refsLt hσ a
  | .sel c a b => ⟨subst_refsLt hσ c, subst_refsLt hσ a, subst_refsLt hσ b⟩

private theorem subst_sem {ρ₀ : Env Γ₀} {σ : ℕ → WE} {bs vs : List (BitVec 64)}
    (hσ : ∀ i, (σ i).sem ρ₀ bs = vs.getD i 0) : ∀ e : WE, (e.subst σ).sem ρ₀ bs = e.sem ρ₀ vs
  | .ref i => hσ i
  | .inp _ | .const _ => rfl
  | .add a b | .sub a b | .mul a b | .mulhi a b | .and a b | .or a b | .xor a b | .shlv a b
  | .shrv a b | .ltu a b => by simp only [subst, sem, subst_sem hσ a, subst_sem hσ b]
  | .shl a _ | .shr a _ | .tab _ _ a => by simp only [subst, sem, subst_sem hσ a]
  | .sel c a b => by simp only [subst, sem, subst_sem hσ c, subst_sem hσ a, subst_sem hσ b]

/-- Leaves cost nothing to repeat: constants, inputs and bound words. -/
def leaf : WE → Bool
  | .ref _ | .inp _ | .const _ => true
  | _ => false

/-- The number of nodes. -/
def size : WE → ℕ
  | .ref _ | .inp _ | .const _ => 1
  | .add a b | .sub a b | .mul a b | .mulhi a b | .and a b | .or a b | .xor a b | .shlv a b
  | .shrv a b | .ltu a b => a.size + b.size + 1
  | .shl a _ | .shr a _ | .tab _ _ a => a.size + 1
  | .sel c a b => c.size + a.size + b.size + 1

/-- The word references, with repetitions. -/
def refs : WE → List ℕ
  | .ref i => [i]
  | .inp _ | .const _ => []
  | .add a b | .sub a b | .mul a b | .mulhi a b | .and a b | .or a b | .xor a b | .shlv a b
  | .shrv a b | .ltu a b => a.refs ++ b.refs
  | .shl a _ | .shr a _ | .tab _ _ a => a.refs
  | .sel c a b => c.refs ++ a.refs ++ b.refs

/-! ### Simplification

`norm` folds constants and drops the operations that leave a word as it is (`x + 0`, `x ^ 0`,
`x << 0`, a selection on a constant, …) or make it a constant (`x * 0`), as a human writes the
expression. -/

/-- The constant an expression is, if it is one. -/
def isC : WE → Option (BitVec 64)
  | .const w => some w
  | _ => none

private theorem isC_sem {e : WE} {w : BitVec 64} (h : e.isC = some w) (ρ₀ : Env Γ₀) (vs : List (BitVec 64)) :
    e.sem ρ₀ vs = w := by
  cases e <;> simp_all [isC, sem]

/-- `a + b`. -/
def addS (a b : WE) : WE :=
  match a.isC, b.isC with
  | some x, some y => .const (x + y)
  | some x, none => if x = 0 then b else .add a b
  | none, some y => if y = 0 then a else .add a b
  | none, none => .add a b

/-- `a - b`. -/
def subS (a b : WE) : WE :=
  match a.isC, b.isC with
  | some x, some y => .const (x - y)
  | _, some y => if y = 0 then a else .sub a b
  | _, none => .sub a b

/-- `a * b`. -/
def mulS (a b : WE) : WE :=
  match a.isC, b.isC with
  | some x, some y => .const (x * y)
  | some x, none => if x = 0 then a else if x = 1 then b else .mul a b
  | none, some y => if y = 0 then b else if y = 1 then a else .mul a b
  | none, none => .mul a b

/-- The high word of `a * b`. -/
def mulhiS (a b : WE) : WE :=
  match a.isC, b.isC with
  | some x, some y => .const (BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64))
  | some x, none => if x = 0 then a else .mulhi a b
  | none, some y => if y = 0 then b else .mulhi a b
  | none, none => .mulhi a b

/-- `a & b`. -/
def andS (a b : WE) : WE :=
  match a.isC, b.isC with
  | some x, some y => .const (x &&& y)
  | _, _ => .and a b

/-- `a | b`. -/
def orS (a b : WE) : WE :=
  match a.isC, b.isC with
  | some x, some y => .const (x ||| y)
  | some x, none => if x = 0 then b else .or a b
  | none, some y => if y = 0 then a else .or a b
  | none, none => .or a b

/-- `a ^ b`. -/
def xorS (a b : WE) : WE :=
  match a.isC, b.isC with
  | some x, some y => .const (x ^^^ y)
  | some x, none => if x = 0 then b else .xor a b
  | none, some y => if y = 0 then a else .xor a b
  | none, none => .xor a b

/-- `a << s`. -/
def shlS (a : WE) (s : ℕ) : WE :=
  match a.isC with
  | some x => .const (x <<< s)
  | none => if s = 0 then a else .shl a s

/-- `a >> s`. -/
def shrS (a : WE) (s : ℕ) : WE :=
  match a.isC with
  | some x => .const (x >>> s)
  | none => if s = 0 then a else .shr a s

/-- `a << b`: by a constant, a constant shift. -/
def shlvS (a b : WE) : WE :=
  match b.isC with
  | some y => shlS a (y.toNat % 64)
  | none => .shlv a b

/-- `a >> b`: by a constant, a constant shift. -/
def shrvS (a b : WE) : WE :=
  match b.isC with
  | some y => shrS a (y.toNat % 64)
  | none => .shrv a b

/-- `a < b`. -/
def ltuS (a b : WE) : WE :=
  match a.isC, b.isC with
  | some x, some y => .const (if x.toNat < y.toNat then 1 else 0)
  | _, _ => .ltu a b

/-- `c ? a : b`. -/
def selS (c a b : WE) : WE :=
  match c.isC with
  | some z => if 0 < z.toNat then a else b
  | none => .sel c a b

/-- `ws[i]`. -/
def tabS (nm : String) (ws : List (BitVec 64)) (i : WE) : WE :=
  match i.isC with
  | some x => .const (ws.getD ((x.setWidth 32).toNat % ws.length) 0)
  | none => .tab nm ws i

/-- The expression simplified, bottom up. -/
def norm : WE → WE
  | .ref i => .ref i
  | .inp k => .inp k
  | .const w => .const w
  | .add a b => addS a.norm b.norm
  | .sub a b => subS a.norm b.norm
  | .mul a b => mulS a.norm b.norm
  | .mulhi a b => mulhiS a.norm b.norm
  | .and a b => andS a.norm b.norm
  | .or a b => orS a.norm b.norm
  | .xor a b => xorS a.norm b.norm
  | .shl a s => shlS a.norm s
  | .shr a s => shrS a.norm s
  | .shlv a b => shlvS a.norm b.norm
  | .shrv a b => shrvS a.norm b.norm
  | .ltu a b => ltuS a.norm b.norm
  | .sel c a b => selS c.norm a.norm b.norm
  | .tab nm ws i => tabS nm ws i.norm

section NormSem

variable {ρ₀ : Env Γ₀} {vs : List (BitVec 64)}

/-- Close a goal about a simplifying constructor: each case of its `match` and `if`. -/
local macro "norm_cases" : tactic =>
  `(tactic| (repeat' split) <;> simp_all [isC_sem, sem])

private theorem addS_sem (a b : WE) : (addS a b).sem ρ₀ vs = a.sem ρ₀ vs + b.sem ρ₀ vs := by
  unfold addS; norm_cases
private theorem subS_sem (a b : WE) : (subS a b).sem ρ₀ vs = a.sem ρ₀ vs - b.sem ρ₀ vs := by
  unfold subS; norm_cases
private theorem mulS_sem (a b : WE) : (mulS a b).sem ρ₀ vs = a.sem ρ₀ vs * b.sem ρ₀ vs := by
  unfold mulS; norm_cases
private theorem mulhiS_sem (a b : WE) : (mulhiS a b).sem ρ₀ vs = (WE.mulhi a b).sem ρ₀ vs := by
  unfold mulhiS; norm_cases
private theorem andS_sem (a b : WE) : (andS a b).sem ρ₀ vs = a.sem ρ₀ vs &&& b.sem ρ₀ vs := by
  unfold andS; norm_cases
private theorem orS_sem (a b : WE) : (orS a b).sem ρ₀ vs = a.sem ρ₀ vs ||| b.sem ρ₀ vs := by
  unfold orS; norm_cases
private theorem xorS_sem (a b : WE) : (xorS a b).sem ρ₀ vs = a.sem ρ₀ vs ^^^ b.sem ρ₀ vs := by
  unfold xorS; norm_cases
private theorem shlS_sem (a : WE) (s : ℕ) : (shlS a s).sem ρ₀ vs = a.sem ρ₀ vs <<< s := by
  unfold shlS; norm_cases
private theorem shrS_sem (a : WE) (s : ℕ) : (shrS a s).sem ρ₀ vs = a.sem ρ₀ vs >>> s := by
  unfold shrS; norm_cases
private theorem shlvS_sem (a b : WE) : (shlvS a b).sem ρ₀ vs = (WE.shlv a b).sem ρ₀ vs := by
  unfold shlvS; split <;> simp_all [isC_sem, sem, shlS_sem]
private theorem shrvS_sem (a b : WE) : (shrvS a b).sem ρ₀ vs = (WE.shrv a b).sem ρ₀ vs := by
  unfold shrvS; split <;> simp_all [isC_sem, sem, shrS_sem]
private theorem ltuS_sem (a b : WE) : (ltuS a b).sem ρ₀ vs = (WE.ltu a b).sem ρ₀ vs := by
  unfold ltuS; norm_cases
private theorem selS_sem (c a b : WE) : (selS c a b).sem ρ₀ vs = (WE.sel c a b).sem ρ₀ vs := by
  unfold selS; norm_cases
private theorem tabS_sem (nm : String) (ws : List (BitVec 64)) (i : WE) :
    (tabS nm ws i).sem ρ₀ vs = (WE.tab nm ws i).sem ρ₀ vs := by
  unfold tabS; norm_cases

private theorem norm_sem : ∀ e : WE, e.norm.sem ρ₀ vs = e.sem ρ₀ vs
  | .ref _ | .inp _ | .const _ => rfl
  | .add a b => by rw [norm, addS_sem, norm_sem a, norm_sem b]; rfl
  | .sub a b => by rw [norm, subS_sem, norm_sem a, norm_sem b]; rfl
  | .mul a b => by rw [norm, mulS_sem, norm_sem a, norm_sem b]; rfl
  | .mulhi a b => by rw [norm, mulhiS_sem]; simp only [sem, norm_sem a, norm_sem b]
  | .and a b => by rw [norm, andS_sem, norm_sem a, norm_sem b]; rfl
  | .or a b => by rw [norm, orS_sem, norm_sem a, norm_sem b]; rfl
  | .xor a b => by rw [norm, xorS_sem, norm_sem a, norm_sem b]; rfl
  | .shl a s => by rw [norm, shlS_sem, norm_sem a]; rfl
  | .shr a s => by rw [norm, shrS_sem, norm_sem a]; rfl
  | .shlv a b => by rw [norm, shlvS_sem]; simp only [sem, norm_sem a, norm_sem b]
  | .shrv a b => by rw [norm, shrvS_sem]; simp only [sem, norm_sem a, norm_sem b]
  | .ltu a b => by rw [norm, ltuS_sem]; simp only [sem, norm_sem a, norm_sem b]
  | .sel c a b => by rw [norm, selS_sem]; simp only [sem, norm_sem c, norm_sem a, norm_sem b]
  | .tab _ ws i => by rw [norm, tabS_sem]; simp only [sem, norm_sem i]

end NormSem

/-- Close a goal about the references of a simplifying constructor. -/
local macro "refs_cases" : tactic =>
  `(tactic| (repeat' split) <;> first | trivial | assumption | exact ⟨‹_›, ‹_›⟩ | exact ⟨‹_›, ‹_›, ‹_›⟩)

private theorem norm_refsLt {m : ℕ} : ∀ {e : WE}, e.RefsLt m → e.norm.RefsLt m
  | .ref _, h | .inp _, h | .const _, h => h
  | .add a b, h => by
      have := norm_refsLt (e := a) h.1; have := norm_refsLt (e := b) h.2; rw [norm]; unfold addS; refs_cases
  | .sub a b, h => by
      have := norm_refsLt (e := a) h.1; have := norm_refsLt (e := b) h.2; rw [norm]; unfold subS; refs_cases
  | .mul a b, h => by
      have := norm_refsLt (e := a) h.1; have := norm_refsLt (e := b) h.2; rw [norm]; unfold mulS; refs_cases
  | .mulhi a b, h => by
      have := norm_refsLt (e := a) h.1; have := norm_refsLt (e := b) h.2; rw [norm]; unfold mulhiS; refs_cases
  | .and a b, h => by
      have := norm_refsLt (e := a) h.1; have := norm_refsLt (e := b) h.2; rw [norm]; unfold andS; refs_cases
  | .or a b, h => by
      have := norm_refsLt (e := a) h.1; have := norm_refsLt (e := b) h.2; rw [norm]; unfold orS; refs_cases
  | .xor a b, h => by
      have := norm_refsLt (e := a) h.1; have := norm_refsLt (e := b) h.2; rw [norm]; unfold xorS; refs_cases
  | .ltu a b, h => by
      have := norm_refsLt (e := a) h.1; have := norm_refsLt (e := b) h.2; rw [norm]; unfold ltuS; refs_cases
  | .shlv a b, h => by
      have := norm_refsLt (e := a) h.1; have := norm_refsLt (e := b) h.2; rw [norm]
      unfold shlvS shlS; refs_cases
  | .shrv a b, h => by
      have := norm_refsLt (e := a) h.1; have := norm_refsLt (e := b) h.2; rw [norm]
      unfold shrvS shrS; refs_cases
  | .shl a _, h => by have := norm_refsLt (e := a) h; rw [norm]; unfold shlS; refs_cases
  | .shr a _, h => by have := norm_refsLt (e := a) h; rw [norm]; unfold shrS; refs_cases
  | .tab _ _ i, h => by have := norm_refsLt (e := i) h; rw [norm]; unfold tabS; refs_cases
  | .sel c a b, h => by
      have := norm_refsLt (e := c) h.1; have := norm_refsLt (e := a) h.2.1
      have := norm_refsLt (e := b) h.2.2; rw [norm]; unfold selS; refs_cases

end WE

/-- An instruction as an expression. -/
def Ins.toWE : Ins → WE
  | .const w => .const w
  | .add i j => .add (.ref i) (.ref j)
  | .sub i j => .sub (.ref i) (.ref j)
  | .mul i j => .mul (.ref i) (.ref j)
  | .mulhi i j => .mulhi (.ref i) (.ref j)
  | .and i j => .and (.ref i) (.ref j)
  | .or i j => .or (.ref i) (.ref j)
  | .xor i j => .xor (.ref i) (.ref j)
  | .shl i s => .shl (.ref i) s
  | .shr i s => .shr (.ref i) s
  | .shlv i j => .shlv (.ref i) (.ref j)
  | .shrv i j => .shrv (.ref i) (.ref j)
  | .ltu i j => .ltu (.ref i) (.ref j)
  | .sel c i j => .sel (.ref c) (.ref i) (.ref j)
  | .tab nm ws i => .tab nm ws (.ref i)
  | .inp k => .inp k

private theorem Ins.toWE_sem (ρ₀ : Env Γ₀) (vs : List (BitVec 64)) (i : Ins) :
    i.toWE.sem ρ₀ vs = i.sem ρ₀ vs := by
  cases i <;> rfl

/-! ## The compiler -/

/-- `σ` with the word `n` set to `e`. -/
def upd (σ : ℕ → WE) (n : ℕ) (e : WE) : ℕ → WE := fun i => if i = n then e else σ i

/-- A callee's words: its arguments, bound at levels `0 … n - 1`. -/
def argσ (n : ℕ) : ℕ → WE := fun i => if i < n then .ref i else .const 0

/-- `σ` with the `len` words from `n` on bound at levels `m, m + 1, …`. -/
def outσ (σ : ℕ → WE) (n m len : ℕ) : ℕ → WE := fun i =>
  if n ≤ i ∧ i < n + len then .ref (m + (i - n)) else σ i

/-- The words `idxs` as a tuple. -/
def tupE (Γ : List Ty) (m : ℕ) (σ : ℕ → WE) :
    (idxs : List ℕ) → Exp Γ (.tup (List.replicate idxs.length .u64))
  | [] => .tnil
  | i :: is => .tcons ((σ i).exp Γ m) (tupE Γ m σ is)

/-- The decisions of a chain: whether to inline word `n`, of expression `e` (`dec n e`), else bind
it; `uses`, what they were computed from (`stdPol`: the reads of each word). A structure of two
fields, not a function: the compiler eta-expands a definition of function type (a structure of
one field is one) to its full arity, so that `stdPol p` would count the reads of `p` again at every
word, which made `mathri-emit` start in two minutes. -/
structure Pol where
  dec : ℕ → WE → Bool
  uses : Array ℕ := #[]

/-- The chain of a program in `Γ`, with `m` words bound and `n` computed, `σ` giving each word as
an expression over the bound ones, continued by `k`. A word is bound when `inl` says no; a callee
is compiled with its own decisions `pol body`. -/
def compileI {t : Ty} (pol : List Step → Pol) (inl : Pol)
    (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t) :
    (Γ : List Ty) → (m n : ℕ) → (σ : ℕ → WE) → List Step → Exp Γ t
  | Γ, m, _, σ, [] => k Γ m σ
  | Γ, m, n, σ, .ins i nm :: p =>
      if inl.dec n (i.toWE.subst σ).norm then compileI pol inl k Γ m (n + 1) (upd σ n (i.toWE.subst σ).norm) p
      else .let_ nm ((i.toWE.subst σ).norm.exp Γ m)
        (compileI pol inl k (.u64 :: Γ) (m + 1) (n + 1) (upd σ n (.ref m)) p)
  | Γ, m, n, σ, .call name hint body outs args ps nms :: p =>
      .unpack (.call name hint
          (compileI pol (pol body) (fun Γ' m' σ' => tupE Γ' m' σ' outs) _ args.length
            args.length (argσ args.length) body)
          (tupE Γ m σ args) ps)
        (compileI pol inl k (wordsCtx outs.length Γ) (m + outs.length) (n + outs.length)
          (outσ σ n m outs.length) p) nms
  | Γ, m, n, σ, .note r :: p => .note r (compileI pol inl k Γ m n σ p)
termination_by _ _ _ _ p => sizeOf p
decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)

/-! ## The chain means the run -/

/-- What `σ` says: `n` words computed, each the value of its expression over the `m` bound ones. -/
def Inv (ρ₀ : Env Γ₀) (m n : ℕ) (σ : ℕ → WE) (bs vs : List (BitVec 64)) : Prop :=
  vs.length = n ∧ (∀ i, (σ i).RefsLt m) ∧ ∀ i, (σ i).sem ρ₀ bs = vs.getD i 0

private theorem getD_snoc_ne {vs : List (BitVec 64)} {x : BitVec 64} {i : ℕ} (h : i ≠ vs.length) :
    (vs ++ [x]).getD i 0 = vs.getD i 0 := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact List.getD_append _ _ _ _ h
  · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by omega)]

private theorem inv_nil (ρ₀ : Env Γ₀) : Inv ρ₀ 0 0 (fun _ => .const 0) [] [] :=
  ⟨rfl, fun _ => trivial, fun _ => by simp [WE.sem]⟩

/-- A word inlined: its expression, simplified, joins `σ`. -/
private theorem inv_inl {ρ₀ : Env Γ₀} {m n : ℕ} {σ : ℕ → WE} {bs vs : List (BitVec 64)}
    (h : Inv ρ₀ m n σ bs vs) (e : WE) :
    Inv ρ₀ m (n + 1) (upd σ n (e.subst σ).norm) bs (vs ++ [e.sem ρ₀ vs]) := by
  obtain ⟨hl, hr, hs⟩ := h
  refine ⟨by simp [hl], fun i => ?_, fun i => ?_⟩
  · unfold upd; split
    · exact WE.norm_refsLt (WE.subst_refsLt hr e)
    · exact hr i
  · unfold upd; split
    · subst i; rw [WE.norm_sem, WE.subst_sem hs, ← hl]; simp
    · rw [hs i, getD_snoc_ne (by omega)]

/-- A word bound at level `m`. -/
private theorem inv_bind {ρ₀ : Env Γ₀} {m n : ℕ} {σ : ℕ → WE} {bs vs : List (BitVec 64)}
    (hb : bs.length = m) (h : Inv ρ₀ m n σ bs vs) (x : BitVec 64) :
    Inv ρ₀ (m + 1) (n + 1) (upd σ n (.ref m)) (bs ++ [x]) (vs ++ [x]) := by
  obtain ⟨hl, hr, hs⟩ := h
  refine ⟨by simp [hl], fun i => ?_, fun i => ?_⟩
  · unfold upd; split
    · show m < m + 1; omega
    · exact WE.RefsLt.mono (by omega) (hr i)
  · unfold upd; split
    · subst i; simp [WE.sem, ← hb, ← hl]
    · rw [WE.sem_append ρ₀ [x] (hb ▸ hr i), hs i, getD_snoc_ne (by omega)]

/-- The words `len` words bound by a call. -/
private theorem inv_out {ρ₀ : Env Γ₀} {m n : ℕ} {σ : ℕ → WE} {bs vs : List (BitVec 64)}
    (hb : bs.length = m) (h : Inv ρ₀ m n σ bs vs) (os : List (BitVec 64)) :
    Inv ρ₀ (m + os.length) (n + os.length) (outσ σ n m os.length) (bs ++ os) (vs ++ os) := by
  obtain ⟨hl, hr, hs⟩ := h
  refine ⟨by simp [hl], fun i => ?_, fun i => ?_⟩
  · unfold outσ; split
    · show m + (i - n) < m + os.length; omega
    · exact WE.RefsLt.mono (by omega) (hr i)
  · unfold outσ; split
    · rename_i hi
      simp only [WE.sem]
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by omega)]
      congr 1; omega
    · rename_i hi
      rw [WE.sem_append ρ₀ os (hb ▸ hr i), hs i]
      by_cases hin : i < n
      · rw [List.getD_append _ _ _ _ (by omega)]
      · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by simp; omega)]

/-- A callee's start: its arguments, bound. -/
private theorem inv_arg (ws : List (BitVec 64)) : Inv (Env.nil : Env []) ws.length ws.length (argσ ws.length) ws ws := by
  refine ⟨rfl, fun i => ?_, fun i => ?_⟩
  · unfold argσ; split
    · assumption
    · trivial
  · unfold argσ; split
    · rfl
    · rw [List.getD_eq_default _ _ (by omega)]; rfl

private theorem tupE_eval (pool : Nat → FloatLib.Floats.Binary32) {ρ₀ : Env Γ₀} {m n : ℕ} {σ : ℕ → WE}
    {Γ : List Ty} {ρ : Env Γ} {bs vs : List (BitVec 64)} (hr : Rel ρ₀ m ρ bs) (h : Inv ρ₀ m n σ bs vs) :
    ∀ idxs : List ℕ, (tupE Γ m σ idxs).evalP pool ρ = tupOf vs idxs
  | [] => rfl
  | i :: is => by
      simp only [tupE, Exp.evalP, tupOf, WE.exp_eval pool hr, h.2.2 i, tupE_eval pool hr h is]

/-- The word `i`, as the compiler left it. -/
private theorem σ_eval (pool : Nat → FloatLib.Floats.Binary32) {ρ₀ : Env Γ₀} {m n : ℕ} {σ : ℕ → WE}
    {Γ : List Ty} {ρ : Env Γ} {bs vs : List (BitVec 64)} (hr : Rel ρ₀ m ρ bs) (h : Inv ρ₀ m n σ bs vs)
    (i : ℕ) : ((σ i).exp Γ m).evalP pool ρ = vs.getD i 0 := by
  rw [WE.exp_eval pool hr, h.2.2 i]

/-- **The chain means the run**, whatever the decisions. -/
private theorem compileI_spec (pool : Nat → FloatLib.Floats.Binary32) (pol : List Step → Pol) :
    ∀ (p : List Step) {Γ₀ : List Ty} (ρ₀ : Env Γ₀) {t : Ty} (Q : t.denote → Prop)
      (inl : Pol) (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t)
      (Γ : List Ty) (m n : ℕ) (σ : ℕ → WE) (ρ : Env Γ) (bs vs : List (BitVec 64)),
      Rel ρ₀ m ρ bs → Inv ρ₀ m n σ bs vs →
      (∀ (Γ' : List Ty) (m' n' : ℕ) (σ' : ℕ → WE) (ρ' : Env Γ') (bs' : List (BitVec 64)),
        Rel ρ₀ m' ρ' bs' → Inv ρ₀ m' n' σ' bs' (run ρ₀ p vs) → Q ((k Γ' m' σ').evalP pool ρ')) →
      Q ((compileI pol inl k Γ m n σ p).evalP pool ρ)
  | [], _, _, _, _, _, _, Γ, m, n, σ, ρ, bs, vs, hr, hi, hk => by
      rw [compileI]; exact hk Γ m n σ ρ bs hr hi
  | .ins i _ :: p, _, ρ₀, _, Q, inl, k, Γ, m, n, σ, ρ, bs, vs, hr, hi, hk => by
      rw [compileI]
      split
      · have hi' := inv_inl hi i.toWE
        rw [Ins.toWE_sem] at hi'
        exact compileI_spec pool pol p ρ₀ Q inl k Γ m (n + 1) _ ρ bs _ hr hi' hk
      · simp only [Exp.evalP]
        rw [WE.exp_eval pool hr, WE.norm_sem, WE.subst_sem hi.2.2, Ins.toWE_sem]
        have hb : bs.length = m := hr.1
        exact compileI_spec pool pol p ρ₀ Q inl k _ (m + 1) (n + 1) _ _ _ _ (rel_cons hr _)
          (inv_bind hb hi _) hk
  | .call name hint body outs args _ _ :: p, _, ρ₀, _, Q, inl, k, Γ, m, n, σ, ρ, bs, vs, hr, hi,
      hk => by
      rw [compileI]
      simp only [Exp.evalP]
      rw [tupE_eval pool hr hi]
      -- the callee: from its arguments' words, the tuple of its run's words `outs`
      set ws := args.map (vs.getD · 0) with hws
      have hc := rel_pushT (ρ₀ := (Env.nil : Env [])) vs args (rel_nil .nil)
      simp only [Nat.zero_add, List.nil_append] at hc
      have hwl : ws.length = args.length := by simp [hws]
      have hib : Inv (Env.nil : Env []) args.length args.length (argσ args.length) ws ws :=
        hwl ▸ inv_arg ws
      have hcallee := compileI_spec pool pol body (Env.nil : Env [])
        (· = tupOf (run (Γ₀ := []) .nil body ws) outs) (pol body)
        (fun Γ' m' σ' => tupE Γ' m' σ' outs) _ args.length args.length (argσ args.length) _ ws ws
        hc hib (fun Γ' m' n' σ' ρ' bs' hr' hi' => tupE_eval pool hr' hi' outs)
      rw [hcallee]
      have hb : bs.length = m := hr.1
      have hrel := rel_pushT (run (Γ₀ := []) .nil body ws) outs hr
      have hinv := inv_out hb hi (outs.map ((run (Γ₀ := []) .nil body ws).getD · 0))
      simp only [List.length_map] at hinv
      refine compileI_spec pool pol p ρ₀ Q inl k _ (m + outs.length) (n + outs.length) _ _ _ _ hrel hinv
        (fun Γ' m' n' σ' ρ' bs' hr' hi' => hk Γ' m' n' σ' ρ' bs' hr' ?_)
      simpa [run, Step.out, hws] using hi'
  | .note _ :: p, _, ρ₀, _, Q, inl, k, Γ, m, n, σ, ρ, bs, vs, hr, hi, hk => by
      rw [compileI]
      simp only [Exp.evalP]
      exact compileI_spec pool pol p ρ₀ Q inl k Γ m n σ ρ bs vs hr hi
        (by simpa only [run, Step.out, List.append_nil] using hk)
termination_by p => sizeOf p
decreasing_by all_goals first | (simp_wf; done) | (simp_wf; omega)

/-! ## The program -/

/-- `compileT` as a constant that the kernel cannot unfold, known by its equation. A proof by `rfl`
about a program that calls a compiled one makes the kernel compare the call with its body; to see how
the body starts, it would count the uses of every word (`useCounts`), which takes gigabytes. -/
opaque compileO : {f : {t : Ty} → (List Step → Pol) → ((Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t) →
      (Γ : List Ty) → List Step → Exp Γ t //
    ∀ (t : Ty) pol (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t) Γ p,
      f pol k Γ p = compileI pol (pol p) k Γ 0 0 (fun _ => .const 0) p} :=
  ⟨fun pol k Γ p => compileI pol (pol p) k Γ 0 0 (fun _ => .const 0) p, fun _ _ _ _ _ => rfl⟩

/-- A program's chain in `Γ`, with the decisions `pol p`, continued by `k` (`compileT_eq`). -/
def compileT {t : Ty} (pol : List Step → Pol) (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t)
    (Γ : List Ty) (p : List Step) : Exp Γ t :=
  compileO.1 pol k Γ p

theorem compileT_eq {t : Ty} (pol : List Step → Pol)
    (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t) (Γ : List Ty) (p : List Step) :
    compileT pol k Γ p = compileI pol (pol p) k Γ 0 0 (fun _ => .const 0) p :=
  compileO.2 t pol k Γ p

private theorem compileT_spec (pool : Nat → FloatLib.Floats.Binary32) (pol : List Step → Pol)
    {Γ : List Ty} (ρ : Env Γ) {t : Ty} (Q : t.denote → Prop)
    (k : (Γ' : List Ty) → ℕ → (ℕ → WE) → Exp Γ' t) (p : List Step)
    (hk : ∀ (Γ' : List Ty) (m' n' : ℕ) (σ' : ℕ → WE) (ρ' : Env Γ') (bs' : List (BitVec 64)),
      Rel ρ m' ρ' bs' → Inv ρ m' n' σ' bs' (run ρ p []) → Q ((k Γ' m' σ').evalP pool ρ')) :
    Q ((compileT pol k Γ p).evalP pool ρ) := by
  rw [compileT_eq]
  exact compileI_spec pool pol p ρ Q (pol p) k Γ 0 0 _ ρ [] [] (rel_nil ρ) (inv_nil ρ) hk

/-! ## The decisions -/

/-- How often each word is read by the steps of `p`. -/
def useCounts (p : List Step) : Array ℕ := Id.run do
  let mut u : Array ℕ := Array.replicate (width p) 0
  for s in p do
    let rs := match s with
      | .ins i _ => i.toWE.refs
      | .call _ _ _ _ args _ _ => args
      | .note _ => []
    for r in rs do
      u := u.modify r (· + 1)
  return u

/-- The standard decisions: inline leaves, and expressions of at most `cap` nodes read at most once. -/
def stdPol (p : List Step) (cap : ℕ := 40) : Pol :=
  let u := useCounts p
  ⟨fun n e => e.leaf || (u.getD n 0 ≤ 1 && e.size ≤ cap), u⟩

/-! ## The compiler of every program -/

/-- A program compiled with the standard decisions, continued by `k` on its word `o`. -/
def compile {t : Ty} (k : (Γ' : List Ty) → Exp Γ' .u64 → Exp Γ' t) (Γ : List Ty)
    (p : List Step) (o : ℕ) : Exp Γ t :=
  compileT stdPol (fun Γ' m σ => k Γ' ((σ o).exp Γ' m)) Γ p

/-- **The chain means the run**: `k` sees an expression worth the run's word `o`. -/
theorem compile_spec (pool : Nat → FloatLib.Floats.Binary32) {Γ : List Ty} (ρ : Env Γ) {t : Ty}
    (k : (Γ' : List Ty) → Exp Γ' .u64 → Exp Γ' t) (p : List Step) (o : ℕ) (Q : t.denote → Prop)
    (hk : ∀ (Γ' : List Ty) (ρ' : Env Γ') (e : Exp Γ' .u64),
      e.evalP pool ρ' = (run ρ p []).getD o 0 → Q ((k Γ' e).evalP pool ρ')) :
    Q ((compile k Γ p o).evalP pool ρ) :=
  compileT_spec pool _ ρ Q _ _ fun Γ' _ _ _ ρ' _ hr hi => hk Γ' ρ' _ (σ_eval pool hr hi o)

end Mathri.IR.Lin
