/-
Straight-line word programs whose steps bind word *expressions* (prototype).

`Mathri.IR.Lin` binds one word per instruction, so its programs (and the C printed from them) read
as one operation per line, constants included. Here a step binds a word expression (`WE`): a tree
of operations over the words computed so far, the inputs and constants. A generator binds a word
only where it is shared or named (`word`); everything else stays an expression, printed inline.

The programs of `Mathri.IR.Lin` embed as steps (`Step.old`, `Gen.lift`), with their `Spec`s
(`Spec.lift`), so their generators are reused as they are.
-/
import Mathri.IR.LinLimb

namespace Mathri.IR.LinE

open Mathri.IR Mathri.IR.Lin

variable {Γ₀ : List Ty}

/-- A word expression over the words computed so far (`ref`, by absolute index, `0` out of range),
the input words (`inp`) and constants. -/
inductive WE where
  | ref (i : ℕ)
  | inp (k : ℕ)
  | const (w : BitVec 64)
  | add (a b : WE)
  | sub (a b : WE)
  | mul (a b : WE)
  | and (a b : WE)
  | or (a b : WE)
  | xor (a b : WE)
  | shl (a : WE) (s : ℕ)
  | shr (a : WE) (s : ℕ)
  /-- `1` if `a < b`, else `0`. -/
  | ltu (a b : WE)
  /-- `a` if `c ≠ 0`, else `b`. -/
  | sel (c a b : WE)
  /-- `ws[(i mod 2^32) mod #ws]`. -/
  | tab (ws : List (BitVec 64)) (i : WE)
  deriving Inhabited

namespace WE

instance {n : ℕ} : OfNat WE n := ⟨.const (BitVec.ofNat 64 n)⟩
instance : Add WE := ⟨.add⟩
instance : Sub WE := ⟨.sub⟩
instance : Mul WE := ⟨.mul⟩
instance : AndOp WE := ⟨.and⟩
instance : OrOp WE := ⟨.or⟩
instance : HXor WE WE WE := ⟨.xor⟩
instance : HShiftLeft WE ℕ WE := ⟨.shl⟩
instance : HShiftRight WE ℕ WE := ⟨.shr⟩

/-- The index of a bound word, for the generators of `Mathri.IR.Lin`, which take indices. -/
def ix : WE → ℕ
  | .ref i => i
  | _ => 0

@[simp] theorem ix_ref (i : ℕ) : (WE.ref i).ix = i := rfl

/-- The value of an expression. -/
def sem (ρ₀ : Env Γ₀) (vs : List (BitVec 64)) : WE → BitVec 64
  | .ref i => vs.getD i 0
  | .inp k => ρ₀.word k
  | .const w => w
  | .add a b => a.sem ρ₀ vs + b.sem ρ₀ vs
  | .sub a b => a.sem ρ₀ vs - b.sem ρ₀ vs
  | .mul a b => a.sem ρ₀ vs * b.sem ρ₀ vs
  | .and a b => a.sem ρ₀ vs &&& b.sem ρ₀ vs
  | .or a b => a.sem ρ₀ vs ||| b.sem ρ₀ vs
  | .xor a b => a.sem ρ₀ vs ^^^ b.sem ρ₀ vs
  | .shl a s => a.sem ρ₀ vs <<< s
  | .shr a s => a.sem ρ₀ vs >>> s
  | .ltu a b => if (a.sem ρ₀ vs).toNat < (b.sem ρ₀ vs).toNat then 1 else 0
  | .sel c a b => if 0 < (c.sem ρ₀ vs).toNat then a.sem ρ₀ vs else b.sem ρ₀ vs
  | .tab ws i => ws.getD (((i.sem ρ₀ vs).setWidth 32).toNat % ws.length) 0

section SemLemmas

variable {ρ₀ : Env Γ₀} {vs : List (BitVec 64)} {a b : WE}

@[simp] theorem sem_ofNat (n : ℕ) : (OfNat.ofNat n : WE).sem ρ₀ vs = BitVec.ofNat 64 n := rfl
@[simp] theorem sem_hadd : (a + b).sem ρ₀ vs = a.sem ρ₀ vs + b.sem ρ₀ vs := rfl
@[simp] theorem sem_hsub : (a - b).sem ρ₀ vs = a.sem ρ₀ vs - b.sem ρ₀ vs := rfl
@[simp] theorem sem_hmul : (a * b).sem ρ₀ vs = a.sem ρ₀ vs * b.sem ρ₀ vs := rfl
@[simp] theorem sem_hand : (a &&& b).sem ρ₀ vs = a.sem ρ₀ vs &&& b.sem ρ₀ vs := rfl
@[simp] theorem sem_hor : (a ||| b).sem ρ₀ vs = a.sem ρ₀ vs ||| b.sem ρ₀ vs := rfl
@[simp] theorem sem_hxor : (a ^^^ b).sem ρ₀ vs = a.sem ρ₀ vs ^^^ b.sem ρ₀ vs := rfl
@[simp] theorem sem_hshl (s : ℕ) : (a <<< s).sem ρ₀ vs = a.sem ρ₀ vs <<< s := rfl
@[simp] theorem sem_hshr (s : ℕ) : (a >>> s).sem ρ₀ vs = a.sem ρ₀ vs >>> s := rfl

end SemLemmas

/-- The expression at depth `m` of a chain in `Γ`. -/
def exp (Γ : List Ty) (m : ℕ) : WE → Exp Γ .u64
  | .ref i => Lin.ref Γ m i
  | .inp k => wordAt Γ (m + k)
  | .const w => .word w
  | .add a b => .iadd (a.exp Γ m) (b.exp Γ m)
  | .sub a b => .isub (a.exp Γ m) (b.exp Γ m)
  | .mul a b => .imul (a.exp Γ m) (b.exp Γ m)
  | .and a b => .and (a.exp Γ m) (b.exp Γ m)
  | .or a b => .or (a.exp Γ m) (b.exp Γ m)
  | .xor a b => .xor (a.exp Γ m) (b.exp Γ m)
  | .shl a s => .shl (a.exp Γ m) s
  | .shr a s => .shr (a.exp Γ m) s
  | .ltu a b => .ite (.ult (a.exp Γ m) (b.exp Γ m)) (.word 1) (.word 0)
  | .sel c a b => .ite (.ult (.word 0) (c.exp Γ m)) (a.exp Γ m) (b.exp Γ m)
  | .tab ws i => .table ws (.trunc (i.exp Γ m))

theorem exp_eval (pool : Nat → FloatLib.Floats.Binary32) {ρ₀ : Env Γ₀} {m : ℕ} {Γ : List Ty}
    {ρ : Env Γ} {vs : List (BitVec 64)} (h : Rel ρ₀ m ρ vs) (e : WE) :
    (e.exp Γ m).evalP pool ρ = e.sem ρ₀ vs := by
  induction e with
  | ref i => exact ref_eval pool h i
  | inp k => simp only [exp, sem, wordAt_eval, h.2.2]
  | const w => rfl
  | ltu a b iha ihb => simp [exp, sem, Exp.evalP, iha, ihb]
  | sel c a b ihc iha ihb => simp [exp, sem, Exp.evalP, ihc, iha, ihb]
  | tab ws i ih => simp only [exp, sem, Exp.evalP, ih]
  | _ => simp_all only [exp, sem, Exp.evalP]

end WE

/-! ## Programs -/

/-- A step: a program step of `Mathri.IR.Lin`, or one word bound to an expression. -/
inductive Step where
  | old (s : Lin.Step)
  | bind (e : WE)

/-- The number of words a step appends. -/
def Step.width : Step → ℕ
  | .old s => s.width
  | .bind _ => 1

/-- The number of words a program appends. -/
def width (p : List Step) : ℕ := (p.map Step.width).sum

/-- The words a step appends. -/
def Step.out (ρ₀ : Env Γ₀) : Step → List (BitVec 64) → List (BitVec 64)
  | .old s, vs => s.out ρ₀ vs
  | .bind e, vs => [e.sem ρ₀ vs]

/-- Run a program: each step appends its words. -/
def run (ρ₀ : Env Γ₀) : List Step → List (BitVec 64) → List (BitVec 64)
  | [], vs => vs
  | s :: p, vs => run ρ₀ p (vs ++ s.out ρ₀ vs)

theorem Step.out_length (ρ₀ : Env Γ₀) (s : Step) (vs : List (BitVec 64)) :
    (s.out ρ₀ vs).length = s.width := by
  cases s <;> simp [Step.out, Step.width, Lin.Step.out_length]

theorem run_append (ρ₀ : Env Γ₀) (p q : List Step) (vs : List (BitVec 64)) :
    run ρ₀ (p ++ q) vs = run ρ₀ q (run ρ₀ p vs) := by
  induction p generalizing vs with
  | nil => rfl
  | cons i p ih => simp only [List.cons_append, run]; exact ih _

theorem run_length (ρ₀ : Env Γ₀) (p : List Step) (vs : List (BitVec 64)) :
    (run ρ₀ p vs).length = vs.length + width p := by
  induction p generalizing vs with
  | nil => simp [run, width]
  | cons i p ih =>
      simp only [run, ih, List.length_append, Step.out_length, width, List.map_cons, List.sum_cons]
      omega

/-- The programs of `Mathri.IR.Lin` run the same here. -/
theorem run_old (ρ₀ : Env Γ₀) (p : List Lin.Step) (vs : List (BitVec 64)) :
    run ρ₀ (p.map .old) vs = Lin.run ρ₀ p vs := by
  induction p generalizing vs with
  | nil => rfl
  | cons s p ih => simp only [List.map_cons, run, Lin.run, Step.out]; exact ih _

theorem width_old (p : List Lin.Step) : width (p.map .old) = Lin.width p := by
  simp [width, Lin.width, Function.comp_def, Step.width]

/-! ## Compiling to MathriIR -/

/-- The let-chain of a program at depth `m` in `Γ`, continued by `k`: a bound expression is one
`let_`; a step of `Mathri.IR.Lin` compiles as there. -/
def compile {t : Ty} (k : (Γ' : List Ty) → ℕ → Exp Γ' t) :
    (Γ : List Ty) → (m : ℕ) → List Step → Exp Γ t
  | Γ, m, [] => k Γ m
  | Γ, m, .bind e :: p => .let_ (e.exp Γ m) (compile k (.u64 :: Γ) (m + 1) p)
  | Γ, m, .old s :: p => Lin.compile (fun Γ' m' => compile k Γ' m' p) Γ m [s]

/-- **The chain means the run.** -/
theorem compile_spec (pool : Nat → FloatLib.Floats.Binary32) {t : Ty} (ρ₀ : Env Γ₀)
    (k : (Γ' : List Ty) → ℕ → Exp Γ' t) (Q : t.denote → Prop) :
    (p : List Step) → ∀ (Γ : List Ty) (m : ℕ) (ρ : Env Γ) (vs : List (BitVec 64)), Rel ρ₀ m ρ vs →
      (∀ (Γ' : List Ty) m' (ρ' : Env Γ'), Rel ρ₀ m' ρ' (run ρ₀ p vs) → Q ((k Γ' m').evalP pool ρ')) →
      Q ((compile k Γ m p).evalP pool ρ)
  | [], _, m, ρ, _, h, hk => hk _ m ρ h
  | .bind e :: p, Γ, m, ρ, vs, h, hk => by
      simp only [compile, Exp.evalP]
      rw [WE.exp_eval pool h e]
      exact compile_spec pool ρ₀ k Q p _ (m + 1) _ _ (rel_cons h _) hk
  | .old s :: p, Γ, m, ρ, vs, h, hk => by
      simp only [compile]
      refine Lin.compile_spec pool ρ₀ _ Q [s] Γ m ρ vs h fun Γ' m' ρ' h' => ?_
      exact compile_spec pool ρ₀ k Q p Γ' m' ρ' _ (by simpa [Lin.run, Step.out] using h') hk

/-! ## Generators -/

/-- A generator: from the current number of words, steps and a result. -/
def Gen (α : Type) : Type := ℕ → List Step × α

namespace Gen

def pure {α : Type} (a : α) : Gen α := fun _ => ([], a)

def bind {α β : Type} (g : Gen α) (f : α → Gen β) : Gen β := fun n =>
  let r := g n
  let s := f r.2 (n + width r.1)
  (r.1 ++ s.1, s.2)

instance : Monad Gen where
  pure := Gen.pure
  bind := Gen.bind

/-- Bind one word to `e`: the word, as an expression. -/
def word (e : WE) : Gen WE := fun n => ([.bind e], .ref n)

/-- A generator of `Mathri.IR.Lin`, as it is. -/
def lift {α : Type} (g : Lin.Gen α) : Gen α := fun n => ((g n).1.map .old, (g n).2)

end Gen

export Gen (word lift)

/-! ## Triples -/

/-- From words satisfying `P`, the steps only append, and the result satisfies `Q`. -/
def Spec (ρ₀ : Env Γ₀) {α : Type} (g : Gen α) (P : List (BitVec 64) → Prop)
    (Q : α → List (BitVec 64) → Prop) : Prop :=
  ∀ vs, P vs → ∃ ws, run ρ₀ (g vs.length).1 vs = vs ++ ws ∧ Q (g vs.length).2 (vs ++ ws)

/-- `e` is worth `w` on the words `vs` and on every extension of them. -/
def Val (ρ₀ : Env Γ₀) (vs : List (BitVec 64)) (e : WE) (w : BitVec 64) : Prop :=
  ∀ vs', Ext vs vs' → e.sem ρ₀ vs' = w

namespace Val

variable {ρ₀ : Env Γ₀} {vs : List (BitVec 64)} {a b c : WE} {x y z : BitVec 64}

theorem mono {vs' : List (BitVec 64)} (h : Val ρ₀ vs a x) (e : Ext vs vs') : Val ρ₀ vs' a x :=
  fun _ e' => h _ (e.trans e')

theorem ofHas {i : ℕ} (h : Has vs i x) : Val ρ₀ vs (.ref i) x :=
  fun _ e => (h.mono e).2

theorem inp (k : ℕ) : Val ρ₀ vs (.inp k) (ρ₀.word k) := fun _ _ => rfl
theorem const (n : ℕ) : Val ρ₀ vs (OfNat.ofNat n : WE) (BitVec.ofNat 64 n) := fun _ _ => rfl
theorem add (ha : Val ρ₀ vs a x) (hb : Val ρ₀ vs b y) : Val ρ₀ vs (a + b) (x + y) :=
  fun v e => by simp only [WE.sem_hadd, ha v e, hb v e]
theorem sub (ha : Val ρ₀ vs a x) (hb : Val ρ₀ vs b y) : Val ρ₀ vs (a - b) (x - y) :=
  fun v e => by simp only [WE.sem_hsub, ha v e, hb v e]
theorem mul (ha : Val ρ₀ vs a x) (hb : Val ρ₀ vs b y) : Val ρ₀ vs (a * b) (x * y) :=
  fun v e => by simp only [WE.sem_hmul, ha v e, hb v e]
theorem and (ha : Val ρ₀ vs a x) (hb : Val ρ₀ vs b y) : Val ρ₀ vs (a &&& b) (x &&& y) :=
  fun v e => by simp only [WE.sem_hand, ha v e, hb v e]
theorem or (ha : Val ρ₀ vs a x) (hb : Val ρ₀ vs b y) : Val ρ₀ vs (a ||| b) (x ||| y) :=
  fun v e => by simp only [WE.sem_hor, ha v e, hb v e]
theorem xor (ha : Val ρ₀ vs a x) (hb : Val ρ₀ vs b y) : Val ρ₀ vs (a ^^^ b) (x ^^^ y) :=
  fun v e => by simp only [WE.sem_hxor, ha v e, hb v e]
theorem shl (ha : Val ρ₀ vs a x) (s : ℕ) : Val ρ₀ vs (a <<< s) (x <<< s) :=
  fun v e => by simp only [WE.sem_hshl, ha v e]
theorem shr (ha : Val ρ₀ vs a x) (s : ℕ) : Val ρ₀ vs (a >>> s) (x >>> s) :=
  fun v e => by simp only [WE.sem_hshr, ha v e]
theorem ltu (ha : Val ρ₀ vs a x) (hb : Val ρ₀ vs b y) :
    Val ρ₀ vs (.ltu a b) (if x.toNat < y.toNat then 1 else 0) :=
  fun v e => by simp only [WE.sem, ha v e, hb v e]
theorem sel (hc : Val ρ₀ vs c z) (ha : Val ρ₀ vs a x) (hb : Val ρ₀ vs b y) :
    Val ρ₀ vs (.sel c a b) (if 0 < z.toNat then x else y) :=
  fun v e => by simp only [WE.sem, hc v e, ha v e, hb v e]

end Val

namespace Spec

variable {ρ₀ : Env Γ₀}

theorem pure {α : Type} {P : List (BitVec 64) → Prop} {Q : α → List (BitVec 64) → Prop} {a : α}
    (h : ∀ vs, P vs → Q a vs) : Spec ρ₀ (Pure.pure a : Gen α) P Q :=
  fun vs hp => ⟨[], by simp [Pure.pure, Gen.pure, run], by rw [List.append_nil]; exact h vs hp⟩

theorem bind {α β : Type} {g : Gen α} {f : α → Gen β} {P : List (BitVec 64) → Prop}
    {Q : α → List (BitVec 64) → Prop} {R : β → List (BitVec 64) → Prop}
    (hg : Spec ρ₀ g P Q) (hf : ∀ a, Spec ρ₀ (f a) (Q a) R) : Spec ρ₀ (g >>= f) P R := by
  intro vs hp
  obtain ⟨ws, hrun, hq⟩ := hg vs hp
  have hlen : (vs ++ ws).length = vs.length + width (g vs.length).1 := by
    rw [← hrun, run_length]
  obtain ⟨ws', hrun', hr⟩ := hf _ (vs ++ ws) hq
  rw [hlen] at hrun' hr
  refine ⟨ws ++ ws', ?_, ?_⟩
  · change run ρ₀ ((g vs.length).1 ++ _) vs = _
    rw [run_append, hrun, hrun', List.append_assoc]
  · rw [← List.append_assoc]; exact hr

/-- A generator of `Mathri.IR.Lin` keeps its `Spec`. -/
theorem lift {α : Type} {g : Lin.Gen α} {P : List (BitVec 64) → Prop}
    {Q : α → List (BitVec 64) → Prop} (h : Lin.Spec ρ₀ g P Q) : Spec ρ₀ (Gen.lift g) P Q := by
  intro vs hp
  obtain ⟨ws, h1, h2⟩ := h vs hp
  exact ⟨ws, by simp only [Gen.lift]; rw [run_old, h1], h2⟩

/-- Run a generator from the words `vsₖ`, then continue from where it stopped. -/
theorem gen_step {α β : Type} {g : Gen α} {f : α → Gen β} {vsk : List (BitVec 64)}
    {P : List (BitVec 64) → Prop} {Q : α → List (BitVec 64) → Prop} {R : β → List (BitVec 64) → Prop}
    (hg : Spec ρ₀ g P Q) (hP : ∀ vs, Ext vsk vs → P vs)
    (h : ∀ a vs1, Ext vsk vs1 → Q a vs1 → Spec ρ₀ (f a) (Ext vs1) R) :
    Spec ρ₀ (g >>= f) (Ext vsk) R := by
  refine bind (Q := fun a vs => Ext vsk vs ∧ Q a vs) ?_ fun a => ?_
  · intro vs hv
    obtain ⟨ws, h1, h2⟩ := hg vs (hP vs hv)
    exact ⟨ws, h1, hv.trans (Ext.app _ ws), h2⟩
  · intro vs ⟨he, hq⟩
    exact h a vs he hq vs (Ext.refl vs)

/-- A generator of `Mathri.IR.Lin`, then the rest. -/
theorem lift_step {α β : Type} {g : Lin.Gen α} {f : α → Gen β} {vsk : List (BitVec 64)}
    {P : List (BitVec 64) → Prop} {Q : α → List (BitVec 64) → Prop} {R : β → List (BitVec 64) → Prop}
    (hg : Lin.Spec ρ₀ g P Q) (hP : ∀ vs, Ext vsk vs → P vs)
    (h : ∀ a vs1, Ext vsk vs1 → Q a vs1 → Spec ρ₀ (f a) (Ext vs1) R) :
    Spec ρ₀ (Gen.lift g >>= f) (Ext vsk) R :=
  gen_step (lift hg) hP h

/-- One word bound to `e`, worth `w`, then the rest, which sees the word as `.ref n`. -/
theorem word_step {β : Type} {e : WE} {w : BitVec 64} {f : WE → Gen β} {vsk : List (BitVec 64)}
    {R : β → List (BitVec 64) → Prop} (hw : Val ρ₀ vsk e w)
    (h : ∀ n vs1, Ext vsk vs1 → Has vs1 n w → Spec ρ₀ (f (.ref n)) (Ext vs1) R) :
    Spec ρ₀ (word e >>= f) (Ext vsk) R := by
  refine bind (Q := fun r vs => ∃ n, r = .ref n ∧ Ext vsk vs ∧ Has vs n w) ?_ fun r => ?_
  · intro vs hv
    refine ⟨[e.sem ρ₀ vs], rfl, vs.length, rfl, hv.trans (Ext.app _ _), by simp, ?_⟩
    simp [hw vs hv]
  · intro vs ⟨n, hr, he, hn⟩
    subst hr
    exact h n vs he hn vs (Ext.refl vs)

/-- A generator ending a program. -/
theorem last {α : Type} {g : Gen α} {vsk : List (BitVec 64)} {P : List (BitVec 64) → Prop}
    {Q R : α → List (BitVec 64) → Prop} (hg : Spec ρ₀ g P Q) (hP : ∀ vs, Ext vsk vs → P vs)
    (h : ∀ a vs, Ext vsk vs → Q a vs → R a vs) : Spec ρ₀ g (Ext vsk) R := by
  intro vs hv
  obtain ⟨ws, h1, h2⟩ := hg vs (hP vs hv)
  exact ⟨ws, h1, h _ _ (hv.trans (Ext.app _ ws)) h2⟩

/-- Start a program proof at the words it is run on. -/
theorem start {α : Type} {g : Gen α} {P : List (BitVec 64) → Prop} {Q : α → List (BitVec 64) → Prop}
    (h : ∀ vs0, P vs0 → Spec ρ₀ g (Ext vs0) Q) : Spec ρ₀ g P Q :=
  fun vs hp => h vs hp vs (Ext.refl vs)

end Spec

end Mathri.IR.LinE
