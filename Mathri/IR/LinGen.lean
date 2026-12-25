/-
Generators of straight-line word programs (`Mathri.IR.Lin`), with Hoare triples over `run`.

A generator (`Gen α`) takes the number of words computed so far and returns instructions and a
result (typically indices of words). `Spec ρ₀ g P Q` says: from any words satisfying `P`, running
the instructions only appends words, and the extended list satisfies `Q` of the result. Facts
about words already computed survive (`Has`, `Limbs` and `lval` are stable under appending).

Long integers are lists of word indices, little-endian, each word a 32-bit limb (`Limbs`), worth
`lval` (Horner form, base `2^32`).
-/
module

public import Mathri.IR.Lin

@[expose] public section

namespace Mathri.IR.Lin

open Mathri.IR

variable {Γ₀ : List Ty}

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

/-- Emit one instruction; its word's index. -/
def emit (i : Ins) : Gen ℕ := fun n => ([.ins i], n)

/-- The words a result refers to, which `named` names. -/
class Idx (α : Type) where
  idx : α → List ℕ

instance (priority := low) {α : Type} : Idx α := ⟨fun _ => []⟩
instance : Idx ℕ := ⟨fun i => [i]⟩
instance : Idx (List ℕ) := ⟨id⟩

/-- The name of the word `i` among the words `ids` called `nm`: `nm` for one word, `nm0`, `nm1`, …
for several, `""` if it is none of them. -/
def nameIn (nm : String) (ids : List ℕ) (i : ℕ) : String :=
  match ids with
  | [j] => if i = j then nm else ""
  | _ => match ids.idxOf? i with
    | some k => nm ++ toString k
    | none => ""

/-- The steps `p`, whose first word is the word `n`, with the name `f i` for the word `i` where that
is not `""`. -/
def rename (f : ℕ → String) : ℕ → List Step → List Step
  | _, [] => []
  | n, .ins i s :: p => .ins i (if (f n).isEmpty then s else f n) :: rename f (n + 1) p
  | n, .call name hint body outs args ps nms :: p =>
      .call name hint body outs args ps ((List.range outs.length).map fun k =>
        if (f (n + k)).isEmpty then nms.getD k "" else f (n + k)) :: rename f (n + outs.length) p
  | n, .note r :: p => .note r :: rename f n p

/-- `g`, with the comment `s` above it in the C. -/
def noted {α : Type} (s : String) (g : Gen α) : Gen α := fun n =>
  (.note (.rem s) :: (g n).1, (g n).2)

/-- `g`, its result's words called `nm` in the C. In a `do` block, `let x ⇐ g` is
`let x ← named "x" g`. -/
def named {α : Type} [Idx α] (nm : String) (g : Gen α) : Gen α := fun n =>
  let r := g n
  (rename (nameIn nm (Idx.idx r.2)) n r.1, r.2)

/-- Call the program of `g`, run from its `n` arguments `args`: the indices of the words it
returns (its result `outs`), appended in order. The C function is `name`, its parameters are called
`params`. -/
def call (name : String) (hint : Inline) (n : ℕ) (g : Gen (List ℕ)) (args : List ℕ)
    (params : List String := []) : Gen (List ℕ) := fun m =>
  ([.call name hint (g n).1 (g n).2 args params], List.range' m (g n).2.length)

end Gen

/-- `let x ⇐ g`: `let x ← g`, the words of `x` called `x` in the C. -/
syntax "let " ident " ⇐ " term : doElem
macro_rules
  | `(doElem| let $x:ident ⇐ $g:term) => do
    let nm := Lean.Syntax.mkStrLit (x.getId.eraseMacroScopes.toString.map fun c => if c = '\'' then 'p' else c)
    `(doElem| let $x:ident ← Gen.named $nm $g)

/-- Names do not change a run. -/
theorem run_rename (ρ₀ : Env Γ₀) (f : ℕ → String) : ∀ (p : List Step) (n : ℕ) (vs : List (BitVec 64)),
    run ρ₀ (Gen.rename f n p) vs = run ρ₀ p vs
  | [], _, _ => rfl
  | .ins _ _ :: p, n, vs => by simp only [Gen.rename, run, Step.out, run_rename ρ₀ f p]
  | .call _ _ _ _ _ _ _ :: p, n, vs => by simp only [Gen.rename, run, Step.out, run_rename ρ₀ f p]
  | .note _ :: p, n, vs => by simp only [Gen.rename, run, Step.out, run_rename ρ₀ f p]

/-! ## Facts about words -/

/-- Word `i` exists and is `w`. -/
def Has (vs : List (BitVec 64)) (i : ℕ) (w : BitVec 64) : Prop := i < vs.length ∧ vs.getD i 0 = w

/-- The words of `a` exist and are 32-bit limbs. -/
def Limbs (vs : List (BitVec 64)) (a : List ℕ) : Prop :=
  ∀ ix ∈ a, ix < vs.length ∧ (vs.getD ix 0).toNat < 2 ^ 32

/-- The value of the limbs `a`, little-endian in base `2^32`. -/
def lval (vs : List (BitVec 64)) : List ℕ → ℕ
  | [] => 0
  | ix :: a => (vs.getD ix 0).toNat + 2 ^ 32 * lval vs a

theorem Has.ext {vs : List (BitVec 64)} {i : ℕ} {w : BitVec 64} (h : Has vs i w) (ws : List (BitVec 64)) :
    Has (vs ++ ws) i w :=
  ⟨by rw [List.length_append]; exact Nat.lt_add_right _ h.1, by rw [List.getD_append _ _ _ _ h.1, h.2]⟩

theorem Limbs.ext {vs : List (BitVec 64)} {a : List ℕ} (h : Limbs vs a) (ws : List (BitVec 64)) :
    Limbs (vs ++ ws) a := fun ix hix => by
  obtain ⟨h1, h2⟩ := h ix hix
  exact ⟨by rw [List.length_append]; exact Nat.lt_add_right _ h1, by rwa [List.getD_append _ _ _ _ h1]⟩

theorem lval_ext {vs : List (BitVec 64)} : ∀ {a : List ℕ}, (∀ ix ∈ a, ix < vs.length) →
    ∀ ws, lval (vs ++ ws) a = lval vs a
  | [], _, _ => rfl
  | ix :: a, h, ws => by
      simp only [lval]
      rw [List.getD_append _ _ _ _ (h ix (by simp)), lval_ext (fun j hj => h j (by simp [hj])) ws]

theorem Limbs.cons {vs : List (BitVec 64)} {ix : ℕ} {a : List ℕ} :
    Limbs vs (ix :: a) ↔ (ix < vs.length ∧ (vs.getD ix 0).toNat < 2 ^ 32) ∧ Limbs vs a := by
  simp [Limbs]

theorem lval_lt {vs : List (BitVec 64)} : ∀ {a : List ℕ}, Limbs vs a → lval vs a < 2 ^ (32 * a.length)
  | [], _ => by simp [lval]
  | ix :: a, h => by
      obtain ⟨⟨-, h1⟩, h2⟩ := Limbs.cons.1 h
      have h3 := lval_lt h2
      rw [lval, List.length_cons, Nat.mul_succ, Nat.pow_add]
      calc (vs.getD ix 0).toNat + 2 ^ 32 * lval vs a < 2 ^ 32 + 2 ^ 32 * lval vs a := by omega
        _ = 2 ^ 32 * (lval vs a + 1) := by ring
        _ ≤ 2 ^ 32 * 2 ^ (32 * a.length) := Nat.mul_le_mul_left _ h3
        _ = _ := Nat.mul_comm _ _

/-! ## Triples -/

/-- From words satisfying `P`, the instructions only append, and the result satisfies `Q`. -/
def Spec (ρ₀ : Env Γ₀) {α : Type} (g : Gen α) (P : List (BitVec 64) → Prop)
    (Q : α → List (BitVec 64) → Prop) : Prop :=
  ∀ vs, P vs → ∃ ws, run ρ₀ (g vs.length).1 vs = vs ++ ws ∧ Q (g vs.length).2 (vs ++ ws)

namespace Spec

variable {ρ₀ : Env Γ₀}

private theorem pure' {α : Type} {P : List (BitVec 64) → Prop} {Q : α → List (BitVec 64) → Prop} {a : α}
    (h : ∀ vs, P vs → Q a vs) : Spec ρ₀ (Gen.pure a) P Q :=
  fun vs hp => ⟨[], by simp [Gen.pure, run], by rw [List.append_nil]; exact h vs hp⟩

theorem pure {α : Type} {P : List (BitVec 64) → Prop} {Q : α → List (BitVec 64) → Prop} {a : α}
    (h : ∀ vs, P vs → Q a vs) : Spec ρ₀ (Pure.pure a : Gen α) P Q := pure' h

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

theorem conseq {α : Type} {g : Gen α} {P P' : List (BitVec 64) → Prop}
    {Q Q' : α → List (BitVec 64) → Prop} (h : Spec ρ₀ g P Q) (hP : ∀ vs, P' vs → P vs)
    (hQ : ∀ a vs, Q a vs → Q' a vs) : Spec ρ₀ g P' Q' := fun vs hp => by
  obtain ⟨ws, h1, h2⟩ := h vs (hP vs hp)
  exact ⟨ws, h1, hQ _ _ h2⟩

/-- Facts that survive appending survive a generator. -/
theorem frame {α : Type} {g : Gen α} {P : List (BitVec 64) → Prop} {Q : α → List (BitVec 64) → Prop}
    {F : List (BitVec 64) → Prop} (hF : ∀ vs ws, F vs → F (vs ++ ws)) (h : Spec ρ₀ g P Q) :
    Spec ρ₀ g (fun vs => P vs ∧ F vs) (fun a vs => Q a vs ∧ F vs) := fun vs hp => by
  obtain ⟨ws, h1, h2⟩ := h vs hp.1
  exact ⟨ws, h1, h2, hF _ _ hp.2⟩

/-- One instruction: its word is what it computes from the words before. -/
theorem emit {i : Ins} {w : BitVec 64} {F : List (BitVec 64) → Prop}
    (hF : ∀ vs ws, F vs → F (vs ++ ws)) :
    Spec ρ₀ (Gen.emit i) (fun vs => i.sem ρ₀ vs = w ∧ F vs) (fun n vs => Has vs n w ∧ F vs) := by
  intro vs ⟨hw, hf⟩
  refine ⟨[i.sem ρ₀ vs], rfl, ⟨by simp [Gen.emit], ?_⟩, hF _ _ hf⟩
  simp [Gen.emit, hw]

/-- One instruction, then the rest from exactly the words with its word appended. -/
private theorem emit_bind {i : Ins} {β : Type} {f : ℕ → Gen β} {P : List (BitVec 64) → Prop}
    {R : β → List (BitVec 64) → Prop}
    (h : ∀ vs, P vs → Spec ρ₀ (f vs.length) (fun vs' => vs' = vs ++ [i.sem ρ₀ vs]) R) :
    Spec ρ₀ (Gen.emit i >>= f) P R := by
  refine bind (Q := fun n vs' => ∃ vs0, P vs0 ∧ n = vs0.length ∧ vs' = vs0 ++ [i.sem ρ₀ vs0]) ?_ ?_
  · intro vs hp
    exact ⟨[i.sem ρ₀ vs], rfl, vs, hp, rfl, rfl⟩
  · intro a vs' ⟨vs0, hp, ha, hv⟩
    subst ha
    exact h vs0 hp vs' hv

/-- **A call**: if the callee meets `P ⇒ Q` from its arguments' words, the caller gets the words
`outs` of a run of the callee from them, at the indices returned. -/
theorem call {name : String} {hint : Inline} {n : ℕ} {g : Gen (List ℕ)} {args : List ℕ}
    {params : List String} {P : List (BitVec 64) → Prop} {Q : List ℕ → List (BitVec 64) → Prop}
    (hg : Spec (Γ₀ := []) .nil g P Q) (hn : args.length = n) :
    Spec ρ₀ (Gen.call name hint n g args params)
      (fun vs => (∀ a ∈ args, a < vs.length) ∧ P (args.map (vs.getD · 0)))
      (fun r vs => ∃ cw, (∃ us, cw = args.map (vs.getD · 0) ++ us) ∧ Q (g n).2 cw ∧
        r.length = (g n).2.length ∧
        ∀ k < r.length, Has vs (r.getD k 0) (cw.getD ((g n).2.getD k 0) 0)) := by
  intro vs ⟨ha, hp⟩
  have hl : (args.map (vs.getD · 0)).length = n := by simp [hn]
  obtain ⟨us, hrun, hq⟩ := hg _ hp
  rw [hl] at hrun hq
  refine ⟨((g n).2.map ((args.map (vs.getD · 0) ++ us).getD · 0)), ?_, ?_⟩
  · simp only [Gen.call, run, Step.out]
    rw [hrun]
  · have hargs : ∀ ws : List (BitVec 64), args.map ((vs ++ ws).getD · 0) = args.map (vs.getD · 0) :=
      fun ws => List.map_congr_left fun a h => List.getD_append _ _ _ _ (ha a h)
    refine ⟨_, ⟨us, by rw [hargs]⟩, hq, by simp [Gen.call], fun k hk => ?_⟩
    simp only [Gen.call, List.length_range'] at hk ⊢
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_range']
    refine ⟨by simp; omega, ?_⟩
    rw [List.getD_append_right _ _ _ _ (by omega), List.getD_eq_getElem _ _ (by simp; omega)]
    simp only [List.getElem_map, Nat.add_sub_cancel_left, Nat.one_mul]
    rw [List.getD_eq_getElem _ _ hk]

/-- A generator with its result named does what it does. -/
theorem named {α : Type} [Gen.Idx α] {nm : String} {g : Gen α} {P : List (BitVec 64) → Prop}
    {Q : α → List (BitVec 64) → Prop} (h : Spec ρ₀ g P Q) : Spec ρ₀ (Gen.named nm g) P Q :=
  fun vs hp => by
    obtain ⟨ws, h1, h2⟩ := h vs hp
    exact ⟨ws, by rw [← h1]; exact run_rename ρ₀ _ _ _ _, h2⟩

/-- A generator with a comment does what it does. -/
theorem noted {α : Type} {s : String} {g : Gen α} {P : List (BitVec 64) → Prop}
    {Q : α → List (BitVec 64) → Prop} (h : Spec ρ₀ g P Q) : Spec ρ₀ (Gen.noted s g) P Q :=
  fun vs hp => by
    obtain ⟨ws, h1, h2⟩ := h vs hp
    exact ⟨ws, by rw [← h1]; simp only [Gen.noted, run, Step.out, List.append_nil], h2⟩

/-- `g'` is `g`, possibly with names and comments (`Gen.named`, `Gen.noted`): what a proof about `g` says of `g'`. -/
class NamedOf {α : Type} (g' : Gen α) (g : outParam (Gen α)) : Prop where
  spec : ∀ {Γ₀ : List Ty} {ρ₀ : Env Γ₀} {P : List (BitVec 64) → Prop}
    {Q : α → List (BitVec 64) → Prop}, Spec ρ₀ g P Q → Spec ρ₀ g' P Q

instance (priority := low) {α : Type} (g : Gen α) : NamedOf g g := ⟨id⟩
instance {α : Type} [Gen.Idx α] (nm : String) (g' g : Gen α) [NamedOf g' g] :
    NamedOf (Gen.named nm g') g := ⟨fun h => named (NamedOf.spec h)⟩
instance {α : Type} (s : String) (g' g : Gen α) [NamedOf g' g] :
    NamedOf (Gen.noted s g') g := ⟨fun h => noted (NamedOf.spec h)⟩

/-- Fix the starting words. -/
theorem intro {α : Type} {g : Gen α} {P : List (BitVec 64) → Prop} {Q : α → List (BitVec 64) → Prop}
    (h : ∀ vs0, P vs0 → Spec ρ₀ g (fun vs => vs = vs0) Q) : Spec ρ₀ g P Q :=
  fun vs hp => h vs hp vs rfl

/-- One instruction computing `w` under a stable `P`, then the rest, knowing where `w` is. -/
theorem emit_bind_has {i : Ins} {w : BitVec 64} {β : Type} {f : ℕ → Gen β}
    {P : List (BitVec 64) → Prop} {R : β → List (BitVec 64) → Prop}
    (hP : ∀ vs ws, P vs → P (vs ++ ws)) (hw : ∀ vs, P vs → i.sem ρ₀ vs = w)
    (h : ∀ n, Spec ρ₀ (f n) (fun vs => P vs ∧ Has vs n w) R) :
    Spec ρ₀ (Gen.emit i >>= f) P R :=
  bind ((emit (F := P) hP).conseq (fun vs hp => ⟨hw vs hp, hp⟩) (fun _ _ h => ⟨h.2, h.1⟩)) h

end Spec

/-- Extensions of `vs0` are stable. -/
theorem ext_stable (vs0 : List (BitVec 64)) :
    ∀ vs ws, (∃ us, vs = vs0 ++ us) → ∃ us, vs ++ ws = vs0 ++ us := fun _ ws ⟨us, h⟩ =>
  ⟨us ++ ws, by rw [h, List.append_assoc]⟩

theorem has_stable {P : List (BitVec 64) → Prop} (hP : ∀ vs ws, P vs → P (vs ++ ws)) (n : ℕ) (w : BitVec 64) :
    ∀ vs ws, (P vs ∧ Has vs n w) → (P (vs ++ ws) ∧ Has (vs ++ ws) n w) := fun vs ws h =>
  ⟨hP vs ws h.1, h.2.ext ws⟩

/-- A word of `vs0` keeps its value in every extension. -/
theorem Has.of_ext {vs0 vs : List (BitVec 64)} {i : ℕ} (h : i < vs0.length) (he : ∃ us, vs = vs0 ++ us) :
    Has vs i (vs0.getD i 0) := by
  obtain ⟨us, rfl⟩ := he
  exact (show Has vs0 i (vs0.getD i 0) from ⟨h, rfl⟩).ext us

/-! ## Words as numbers -/

/-- The word as a number, by index. -/
abbrev wv (vs : List (BitVec 64)) (i : ℕ) : ℕ := (vs.getD i 0).toNat

theorem wv_append_left {vs : List (BitVec 64)} {i : ℕ} (h : i < vs.length) (ws : List (BitVec 64)) :
    wv (vs ++ ws) i = wv vs i := by
  simp only [wv]; rw [List.getD_append _ _ _ _ h]

private theorem wv_append_last (vs : List (BitVec 64)) (w : BitVec 64) : wv (vs ++ [w]) vs.length = w.toNat := by
  simp [wv]

/-! ## What instructions compute, from facts -/

section Sem

variable {ρ₀ : Env Γ₀} {vs : List (BitVec 64)} {i j : ℕ} {x y : BitVec 64}

theorem sem_add (hx : Has vs i x) (hy : Has vs j y) : (Ins.add i j).sem ρ₀ vs = x + y := by
  simp only [Ins.sem]; rw [hx.2, hy.2]
theorem sem_sub (hx : Has vs i x) (hy : Has vs j y) : (Ins.sub i j).sem ρ₀ vs = x - y := by
  simp only [Ins.sem]; rw [hx.2, hy.2]
theorem sem_mul (hx : Has vs i x) (hy : Has vs j y) : (Ins.mul i j).sem ρ₀ vs = x * y := by
  simp only [Ins.sem]; rw [hx.2, hy.2]
theorem sem_mulhi (hx : Has vs i x) (hy : Has vs j y) :
    (Ins.mulhi i j).sem ρ₀ vs = BitVec.ofNat 64 (x.toNat * y.toNat / 2 ^ 64) := by
  simp only [Ins.sem]; rw [hx.2, hy.2]
theorem sem_and (hx : Has vs i x) (hy : Has vs j y) : (Ins.and i j).sem ρ₀ vs = x &&& y := by
  simp only [Ins.sem]; rw [hx.2, hy.2]
theorem sem_or (hx : Has vs i x) (hy : Has vs j y) : (Ins.or i j).sem ρ₀ vs = x ||| y := by
  simp only [Ins.sem]; rw [hx.2, hy.2]
theorem sem_shr (hx : Has vs i x) (s : ℕ) : (Ins.shr i s).sem ρ₀ vs = x >>> s := by
  simp only [Ins.sem]; rw [hx.2]
theorem sem_shl (hx : Has vs i x) (s : ℕ) : (Ins.shl i s).sem ρ₀ vs = x <<< s := by
  simp only [Ins.sem]; rw [hx.2]
theorem sem_shrv (hx : Has vs i x) (hy : Has vs j y) :
    (Ins.shrv i j).sem ρ₀ vs = x >>> (y.toNat % 64) := by
  simp only [Ins.sem]; rw [hx.2, hy.2]
theorem sem_shlv (hx : Has vs i x) (hy : Has vs j y) :
    (Ins.shlv i j).sem ρ₀ vs = x <<< (y.toNat % 64) := by
  simp only [Ins.sem]; rw [hx.2, hy.2]
theorem sem_xor (hx : Has vs i x) (hy : Has vs j y) : (Ins.xor i j).sem ρ₀ vs = x ^^^ y := by
  simp only [Ins.sem]; rw [hx.2, hy.2]
theorem sem_ltu (hx : Has vs i x) (hy : Has vs j y) :
    (Ins.ltu i j).sem ρ₀ vs = if x.toNat < y.toNat then 1 else 0 := by
  simp only [Ins.sem]; rw [hx.2, hy.2]
theorem sem_sel {c : ℕ} {w : BitVec 64} (hc : Has vs c w) (hx : Has vs i x) (hy : Has vs j y) :
    (Ins.sel c i j).sem ρ₀ vs = if 0 < w.toNat then x else y := by
  simp only [Ins.sem]; rw [hc.2, hx.2, hy.2]
private theorem sem_const (w : BitVec 64) : (Ins.const w).sem ρ₀ vs = w := rfl

end Sem

end Mathri.IR.Lin
