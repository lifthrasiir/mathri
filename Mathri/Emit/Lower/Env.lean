/-
The walk under the rewritings of `Mathri.Emit.Lower` that need to know what a program's variables hold.
`Defs` keeps, for each variable, an expression it equals (where that is worth knowing) and the ranges
the choices around a node leave for a word (`Fact`). `walk K` rewrites every node by `K.node`, the
innermost first, and keeps the meaning if `K` is `Sound`: a rewriting is proved on its own node.
-/
module

public import Mathri.IR.RenameMode
public import Mathri.IR.Same

@[expose] public section

namespace Mathri.Emit.Lower

open Mathri.IR FloatLib.Floats

/-! ## Equality of expressions, where it is cheap to tell -/

/-- A proof that two variables are the same, if they are. -/
def varSame? : {Γ : List Ty} → {t : Ty} → (i j : Var Γ t) → Option (PLift (i = j))
  | _, _, .zero, .zero => some ⟨rfl⟩
  | _, _, .succ i, .succ j => (varSame? i j).map fun h => ⟨by rw [h.down]⟩
  | _, _, _, _ => none

/-- A proof that two expressions are the same; `none` also where it does not look (tuples, calls,
choices). -/
def same? {Γ : List Ty} {t : Ty} : (a b : Exp Γ t) → Option (PLift (a = b))
  | .neg a, b => match b with
    | .neg b => (same? a b).map fun h => ⟨by rw [h.down]⟩
    | _ => none
  | .abs a, b => match b with
    | .abs b => (same? a b).map fun h => ⟨by rw [h.down]⟩
    | _ => none
  | .neg64 a, b => match b with
    | .neg64 b => (same? a b).map fun h => ⟨by rw [h.down]⟩
    | _ => none
  | .bits64 a, b => match b with
    | .bits64 b => (same? a b).map fun h => ⟨by rw [h.down]⟩
    | _ => none
  | .ofBits64 a, b => match b with
    | .ofBits64 b => (same? a b).map fun h => ⟨by rw [h.down]⟩
    | _ => none
  | .bits a, b => match b with
    | .bits b => (same? a b).map fun h => ⟨by rw [h.down]⟩
    | _ => none
  | .ofBits a, b => match b with
    | .ofBits b => (same? a b).map fun h => ⟨by rw [h.down]⟩
    | _ => none
  | .zext a, b => match b with
    | .zext b => (same? a b).map fun h => ⟨by rw [h.down]⟩
    | _ => none
  | .trunc a, b => match b with
    | .trunc b => (same? a b).map fun h => ⟨by rw [h.down]⟩
    | _ => none
  | .ext a, b => match b with
    | .ext b => (same? a b).map fun h => ⟨by rw [h.down]⟩
    | _ => none
  | .rnd a, b => match b with
    | .rnd b => (same? a b).map fun h => ⟨by rw [h.down]⟩
    | _ => none
  | .xor a c, b => match b with
    | .xor a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .and a c, b => match b with
    | .and a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .or a c, b => match b with
    | .or a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .iadd a c, b => match b with
    | .iadd a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .isub a c, b => match b with
    | .isub a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .imul a c, b => match b with
    | .imul a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | @Exp.ult _ n a c, b => match b with
    | @Exp.ult _ n' a' c' =>
      if h : n = n' then by
        subst h
        exact match same? a a', same? c c' with
        | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
        | _, _ => none
      else none
    | _ => none
  | @Exp.eq _ n a c, b => match b with
    | @Exp.eq _ n' a' c' =>
      if h : n = n' then by
        subst h
        exact match same? a a', same? c c' with
        | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
        | _, _ => none
      else none
    | _ => none
  | .add64 a c, b => match b with
    | .add64 a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .sub64 a c, b => match b with
    | .sub64 a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .mul64 a c, b => match b with
    | .mul64 a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .add a c, b => match b with
    | .add a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .sub a c, b => match b with
    | .sub a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .mul a c, b => match b with
    | .mul a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .lt a c, b => match b with
    | .lt a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .lt64 a c, b => match b with
    | .lt64 a' c' => match same? a a', same? c c' with
      | some ⟨h1⟩, some ⟨h2⟩ => some ⟨by rw [h1, h2]⟩
      | _, _ => none
    | _ => none
  | .shl a k, b => match b with
    | .shl a' k' => match same? a a' with
      | some ⟨h1⟩ => if h : k = k' then some ⟨by rw [h1, h]⟩ else none
      | none => none
    | _ => none
  | .shr a k, b => match b with
    | .shr a' k' => match same? a a' with
      | some ⟨h1⟩ => if h : k = k' then some ⟨by rw [h1, h]⟩ else none
      | none => none
    | _ => none
  | .var i, b => match b with
    | .var j => (varSame? i j).map fun h => ⟨by rw [h.down]⟩
    | _ => none
  | .f32 w, b => match b with
    | .f32 w' => if h : w = w' then some ⟨by rw [h]⟩ else none
    | _ => none
  | .f64 w, b => match b with
    | .f64 w' => if h : w = w' then some ⟨by rw [h]⟩ else none
    | _ => none
  | .word w, b => match b with
    | .word w' => if h : w = w' then some ⟨by rw [h]⟩ else none
    | _ => none
  | _, _ => none

/-- Whether two expressions are the same, as far as `same?` tells. -/
def same {Γ : List Ty} {t : Ty} (a b : Exp Γ t) : Bool := (same? a b).isSome

theorem eq_of_same {Γ : List Ty} {t : Ty} (a b : Exp Γ t) (h : same a b = true) : a = b :=
  ((same? a b).get h).down

/-! ## What is known of the variables -/

/-- The word `root` lies in `[lo, hi]`. -/
structure Fact (Γ : List Ty) where
  n : Nat
  root : Exp Γ (.bv n)
  lo : Nat
  hi : Nat

/-- What is known in the context `Γ`: an expression that a variable equals, ranges of words, and the
largest value of each word (`maxE`; only heuristics read it). -/
structure Defs (Γ : List Ty) where
  look : {t : Ty} → Var Γ t → Option (Exp Γ t)
  facts : List (Fact Γ)
  max : List Nat

namespace Defs

def empty {Γ : List Ty} : Defs Γ := ⟨fun _ => none, [], []⟩

/-- One more variable, equal to `d` if given. -/
def push {Γ : List Ty} {s : Ty} (D : Defs Γ) (d : Option (Exp (s :: Γ) s)) (m : Nat) : Defs (s :: Γ) where
  look := fun v => match v with
    | .zero => d
    | .succ v => (D.look v).map Exp.lift
  facts := D.facts.map fun f => ⟨f.n, f.root.lift, f.lo, f.hi⟩
  max := m :: D.max

/-- The components of a tuple, of which nothing is known. -/
def pushL {Γ : List Ty} (D : Defs Γ) : (ts : List Ty) → Defs (ts.reverseAux Γ)
  | [] => D
  | t :: ts => (D.push (s := t) none (match t with | .bv n => 2 ^ n - 1 | _ => 0)).pushL ts

/-- What is known holds in the environment `ρ`. -/
structure Ok {Γ : List Ty} (D : Defs Γ) (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) : Prop where
  look : ∀ {t : Ty} (v : Var Γ t) e, D.look v = some e → e.evalM m pool ρ = ρ.get v ∧ e.hasFail = false
  facts : ∀ f ∈ D.facts, f.lo ≤ (f.root.evalM m pool ρ).toNat ∧ (f.root.evalM m pool ρ).toNat ≤ f.hi

theorem Ok.empty {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) : Defs.empty.Ok m pool ρ :=
  ⟨fun _ _ h => by simp [Defs.empty] at h, fun _ h => by simp [Defs.empty] at h⟩

theorem Ok.push {Γ : List Ty} {s : Ty} {D : Defs Γ} {m : Mode} {pool : Nat → Binary32} {ρ : Env Γ}
    (h : D.Ok m pool ρ) {d : Option (Exp (s :: Γ) s)} {x : s.denote} (k : Nat)
    (hd : ∀ e, d = some e → e.evalM m pool (.cons x ρ) = x ∧ e.hasFail = false) :
    (D.push d k).Ok m pool (.cons x ρ) where
  look := fun v e he => by
    cases v with
    | zero => exact hd e he
    | succ v =>
      obtain ⟨e', h1, rfl⟩ := Option.map_eq_some_iff.1 he
      rw [Exp.lift_evalM, Exp.lift_hasFail]
      exact h.look v e' h1
  facts := fun f hf => by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.1 hf
    dsimp only
    rw [Exp.lift_evalM]
    exact h.facts g hg

theorem Ok.pushL {m : Mode} {pool : Nat → Binary32} : ∀ (ts : List Ty) {Γ : List Ty} {D : Defs Γ}
    {ρ : Env Γ} (_ : D.Ok m pool ρ) (xs : Ty.denoteL ts), (D.pushL ts).Ok m pool (Env.pushT xs ρ)
  | [], _, _, _, h, _ => h
  | _ :: ts, _, _, _, h, (_, xs) => Ok.pushL ts (h.push _ fun _ he => by simp at he) xs

/-- The range that `f` leaves for the word `r`. -/
def Fact.on {Γ : List Ty} {n : Nat} (f : Fact Γ) (r : Exp Γ (.bv n)) : Bool :=
  if h : f.n = n then same (h ▸ f.root) r else false

/-- The range known for the word `r`. -/
def range {Γ : List Ty} {n : Nat} (r : Exp Γ (.bv n)) : List (Fact Γ) → Nat × Nat
  | [] => (0, 2 ^ n - 1)
  | f :: fs => let q := range r fs; if Fact.on f r then (Nat.max q.1 f.lo, Nat.min q.2 f.hi) else q

theorem range_spec {Γ : List Ty} {n : Nat} {m : Mode} {pool : Nat → Binary32} {ρ : Env Γ}
    (r : Exp Γ (.bv n)) : ∀ (fs : List (Fact Γ))
    (_ : ∀ f ∈ fs, f.lo ≤ (f.root.evalM m pool ρ).toNat ∧ (f.root.evalM m pool ρ).toNat ≤ f.hi),
    (range r fs).1 ≤ (r.evalM m pool ρ).toNat ∧ (r.evalM m pool ρ).toNat ≤ (range r fs).2
  | [], _ => ⟨Nat.zero_le _, Nat.le_sub_one_of_lt (BitVec.isLt _)⟩
  | ⟨k, r', lo, hi⟩ :: fs, h => by
    have ih := range_spec r fs fun f hf => h f (List.mem_cons_of_mem _ hf)
    have h0 := h _ List.mem_cons_self
    dsimp only at h0
    unfold range
    dsimp only
    split
    · rename_i ho
      unfold Fact.on at ho
      split at ho
      · rename_i hk
        dsimp only at hk
        subst hk
        have e : r' = r := eq_of_same _ _ ho
        rw [e] at h0
        exact ⟨Nat.max_le.2 ⟨ih.1, h0.1⟩, Nat.le_min.2 ⟨ih.2, h0.2⟩⟩
      · cases ho
    · exact ih

/-- Whether an expression is a first name (`root`): a variable, or the word of a float variable. -/
def isRoot {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .var _ | .bits (.var _) | .bits64 (.var _) => true
  | _ => false

/-- The first name of a word: the variable, or the float's word, that it is known to be. -/
def root {Γ : List Ty} {t : Ty} (D : Defs Γ) (r : Exp Γ t) : Exp Γ t :=
  match r with
  | .var i => match D.look i with
    | some e => if isRoot e then e else .var i
    | none => .var i
  | r => r

theorem root_evalM {Γ : List Ty} {t : Ty} {D : Defs Γ} {m : Mode} {pool : Nat → Binary32} {ρ : Env Γ}
    (h : D.Ok m pool ρ) (r : Exp Γ t) : (D.root r).evalM m pool ρ = r.evalM m pool ρ := by
  unfold root
  split
  · rename_i i
    split
    · rename_i e he
      split
      · exact (h.look i e he).1
      · rfl
    · rfl
  · rfl

/-- What a comparison of a word with a constant says of the word where it is `v`. -/
def tells {Γ : List Ty} (D : Defs Γ) (v : Bool) : Exp Γ .bool → List (Fact Γ)
  | @Exp.ult _ n a (.word k) =>
    [if v then ⟨n, D.root a, 0, k.toNat - 1⟩ else ⟨n, D.root a, k.toNat, 2 ^ n - 1⟩]
  | @Exp.ult _ n (.word k) a =>
    [if v then ⟨n, D.root a, k.toNat + 1, 2 ^ n - 1⟩ else ⟨n, D.root a, 0, k.toNat⟩]
  | _ => []

/-- What is known in the arm of a choice on `c` taken where `c` is `v`. -/
def assume {Γ : List Ty} (D : Defs Γ) (c : Exp Γ .bool) (v : Bool) : Defs Γ :=
  { D with facts := D.tells v c ++ D.facts }

theorem Ok.assume {Γ : List Ty} {D : Defs Γ} {m : Mode} {pool : Nat → Binary32} {ρ : Env Γ}
    (h : D.Ok m pool ρ) {c : Exp Γ .bool} {v : Bool} (hc : c.evalM m pool ρ = v) :
    (D.assume c v).Ok m pool ρ where
  look := h.look
  facts := fun f hf => by
    rcases List.mem_append.1 hf with hf | hf
    · unfold tells at hf
      split at hf
      · rename_i n a k _
        simp only [Exp.evalM] at hc
        have hl := (a.evalM m pool ρ).isLt
        cases v <;> simp only [List.mem_singleton, ite_true, ite_false, Bool.false_eq_true] at hf <;> subst hf <;>
          dsimp only <;> rw [root_evalM h] <;>
          first
          | (have := of_decide_eq_true hc; omega)
          | (have := of_decide_eq_false hc; omega)
      · rename_i n k a _ _
        simp only [Exp.evalM] at hc
        have hl := (a.evalM m pool ρ).isLt
        cases v <;> simp only [List.mem_singleton, ite_true, ite_false, Bool.false_eq_true] at hf <;> subst hf <;>
          dsimp only <;> rw [root_evalM h] <;>
          first
          | (have := of_decide_eq_true hc; omega)
          | (have := of_decide_eq_false hc; omega)
      · cases hf
    · exact h.facts f hf

/-- The value of a comparison, if what is known decides it. -/
def decided {Γ : List Ty} (D : Defs Γ) : Exp Γ .bool → Option Bool
  | .ult a (.word k) =>
    let q := range (D.root a) D.facts
    if q.2 < k.toNat then some true else if k.toNat ≤ q.1 then some false else none
  | .ult (.word k) a =>
    let q := range (D.root a) D.facts
    if k.toNat < q.1 then some true else if q.2 ≤ k.toNat then some false else none
  | _ => none

theorem decided_spec {Γ : List Ty} {D : Defs Γ} {m : Mode} {pool : Nat → Binary32} {ρ : Env Γ}
    (h : D.Ok m pool ρ) {c : Exp Γ .bool} {v : Bool} (hd : D.decided c = some v) :
    c.evalM m pool ρ = v := by
  unfold decided at hd
  split at hd
  · rename_i n a k
    have hr := range_spec (D.root a) D.facts h.facts
    rw [root_evalM h] at hr
    simp only [Exp.evalM]
    dsimp only at hd
    split at hd
    · cases hd; exact decide_eq_true (by omega)
    · split at hd
      · cases hd; exact decide_eq_false (by omega)
      · cases hd
  · rename_i n k a _
    have hr := range_spec (D.root a) D.facts h.facts
    rw [root_evalM h] at hr
    simp only [Exp.evalM]
    dsimp only at hd
    split at hd
    · cases hd; exact decide_eq_true (by omega)
    · split at hd
      · cases hd; exact decide_eq_false (by omega)
      · cases hd
  · cases hd

end Defs

/-- An upper bound of a word, given those of the variables. Only heuristics read it. -/
def maxE {Γ : List Ty} {t : Ty} : Exp Γ t → List Nat → Nat
  | .var i, ns => ns.getD (go i) (top t)
  | .word w, _ => w.toNat
  | .and a b, ns => min (maxE a ns) (maxE b ns)
  | .or a b, ns | .xor a b, ns => 2 ^ len (max (maxE a ns) (maxE b ns)) - 1
  | @Exp.iadd _ n a b, ns => min (2 ^ n - 1) (maxE a ns + maxE b ns)
  | @Exp.imul _ n a b, ns => min (2 ^ n - 1) (maxE a ns * maxE b ns)
  | @Exp.umulhi _ n a b, ns => maxE a ns * maxE b ns / 2 ^ n
  | @Exp.shl _ n a k, ns => min (2 ^ n - 1) (maxE a ns * 2 ^ k)
  | .shr a k, ns => maxE a ns / 2 ^ k
  | .shrv a _, ns => maxE a ns
  | .zext a, ns => maxE a ns
  | .trunc a, ns => min (2 ^ 32 - 1) (maxE a ns)
  | .table _ ws _, _ => ws.foldl (fun m w => max m w.toNat) 0
  | .ite _ a b, ns => max (maxE a ns) (maxE b ns)
  | .note _ a, ns => maxE a ns
  | _, _ => top t
where
  go {Γ : List Ty} {t : Ty} : Var Γ t → Nat
    | .zero => 0
    | .succ i => go i + 1
  top : Ty → Nat
    | .bv n => 2 ^ n - 1
    | _ => 0
  len (n : Nat) : Nat := if n = 0 then 0 else Nat.log2 n + 1

/-! ## The walk -/

/-- A rewriting: of a node whose parts are rewritten already, and what to remember of a variable bound
to an expression. -/
structure Hook where
  node : {Γ : List Ty} → {t : Ty} → Defs Γ → Exp Γ t → Exp Γ t
  keep : {Γ : List Ty} → {s : Ty} → Defs Γ → Exp Γ s → Option (Exp (s :: Γ) s)

/-- The hook keeps the meaning, and remembers what is true. -/
structure Hook.Sound (K : Hook) : Prop where
  eval : ∀ {Γ : List Ty} {t : Ty} (D : Defs Γ) (e : Exp Γ t) {m : Mode} {pool : Nat → Binary32} (ρ : Env Γ),
    D.Ok m pool ρ → (K.node D e).evalM m pool ρ = e.evalM m pool ρ
  fails : ∀ {Γ : List Ty} {t : Ty} (D : Defs Γ) (e : Exp Γ t) {pool : Nat → Binary32} (ρ : Env Γ),
    D.Ok .nearest pool ρ → (K.node D e).failsP pool ρ = e.failsP pool ρ
  keep : ∀ {Γ : List Ty} {s : Ty} (D : Defs Γ) (e : Exp Γ s) (d : Exp (s :: Γ) s) {m : Mode}
    {pool : Nat → Binary32} (ρ : Env Γ), D.Ok m pool ρ → K.keep D e = some d →
      d.evalM m pool (.cons (e.evalM m pool ρ) ρ) = e.evalM m pool ρ ∧ d.hasFail = false

/-- Every node rewritten by the hook, the innermost first, with what is known there. -/
def walk (K : Hook) : {Γ : List Ty} → {t : Ty} → Defs Γ → Exp Γ t → Exp Γ t
  | _, _, D, .f32 w => K.node D (.f32 w)
  | _, _, D, .word w => K.node D (.word w)
  | _, _, D, .f64 w => K.node D (.f64 w)
  | _, _, D, .bconst b => K.node D (.bconst b)
  | _, _, D, .isRn => K.node D (.isRn)
  | _, _, D, .tnil => K.node D (.tnil)
  | _, _, D, .var i => K.node D (.var i)
  | _, _, D, .fail a => K.node D (.fail (walk K D a))
  | _, _, D, .neg a => K.node D (.neg (walk K D a))
  | _, _, D, .abs a => K.node D (.abs (walk K D a))
  | _, _, D, .bits a => K.node D (.bits (walk K D a))
  | _, _, D, .ofBits a => K.node D (.ofBits (walk K D a))
  | _, _, D, .zext a => K.node D (.zext (walk K D a))
  | _, _, D, .trunc a => K.node D (.trunc (walk K D a))
  | _, _, D, .cvt a => K.node D (.cvt (walk K D a))
  | _, _, D, .ext a => K.node D (.ext (walk K D a))
  | _, _, D, .rnd a => K.node D (.rnd (walk K D a))
  | _, _, D, .bits64 a => K.node D (.bits64 (walk K D a))
  | _, _, D, .ofBits64 a => K.node D (.ofBits64 (walk K D a))
  | _, _, D, .cvt64 a => K.node D (.cvt64 (walk K D a))
  | _, _, D, .neg64 a => K.node D (.neg64 (walk K D a))
  | _, _, D, .sqrt a => K.node D (.sqrt (walk K D a))
  | _, _, D, .sqrt64 a => K.node D (.sqrt64 (walk K D a))
  | _, _, D, .opq64 a => K.node D (.opq64 (walk K D a))
  | _, _, D, .add a b => K.node D (.add (walk K D a) (walk K D b))
  | _, _, D, .sub a b => K.node D (.sub (walk K D a) (walk K D b))
  | _, _, D, .mul a b => K.node D (.mul (walk K D a) (walk K D b))
  | _, _, D, .div a b => K.node D (.div (walk K D a) (walk K D b))
  | _, _, D, .xor a b => K.node D (.xor (walk K D a) (walk K D b))
  | _, _, D, .and a b => K.node D (.and (walk K D a) (walk K D b))
  | _, _, D, .or a b => K.node D (.or (walk K D a) (walk K D b))
  | _, _, D, .iadd a b => K.node D (.iadd (walk K D a) (walk K D b))
  | _, _, D, .isub a b => K.node D (.isub (walk K D a) (walk K D b))
  | _, _, D, .imul a b => K.node D (.imul (walk K D a) (walk K D b))
  | _, _, D, .umulhi a b => K.node D (.umulhi (walk K D a) (walk K D b))
  | _, _, D, .shlv a b => K.node D (.shlv (walk K D a) (walk K D b))
  | _, _, D, .shrv a b => K.node D (.shrv (walk K D a) (walk K D b))
  | _, _, D, .ult a b => K.node D (.ult (walk K D a) (walk K D b))
  | _, _, D, .eq a b => K.node D (.eq (walk K D a) (walk K D b))
  | _, _, D, .lt a b => K.node D (.lt (walk K D a) (walk K D b))
  | _, _, D, .lt64 a b => K.node D (.lt64 (walk K D a) (walk K D b))
  | _, _, D, .add64 a b => K.node D (.add64 (walk K D a) (walk K D b))
  | _, _, D, .sub64 a b => K.node D (.sub64 (walk K D a) (walk K D b))
  | _, _, D, .mul64 a b => K.node D (.mul64 (walk K D a) (walk K D b))
  | _, _, D, .div64 a b => K.node D (.div64 (walk K D a) (walk K D b))
  | _, _, D, .tcons a b => K.node D (.tcons (walk K D a) (walk K D b))
  | _, _, D, .shl a s => K.node D (.shl (walk K D a) s)
  | _, _, D, .shr a s => K.node D (.shr (walk K D a) s)
  | _, _, D, .expect a s => K.node D (.expect (walk K D a) s)
  | _, _, D, .fma a b c => K.node D (.fma (walk K D a) (walk K D b) (walk K D c))
  | _, _, D, .fma64 a b c => K.node D (.fma64 (walk K D a) (walk K D b) (walk K D c))
  | _, _, D, .ite c a b =>
    let c' := walk K D c
    K.node D (.ite c' (walk K (D.assume c' true) a) (walk K (D.assume c' false) b))
  | _, _, D, .table nm ws i => K.node D (.table nm ws (walk K D i))
  | _, _, D, .let_ nm e b =>
    let e' := walk K D e
    K.node D (.let_ nm e' (walk K (D.push (K.keep D e') (maxE e' D.max)) b))
  | _, _, D, @Exp.unpack _ ts _ e b nms => K.node D (.unpack (walk K D e) (walk K (D.pushL ts) b) nms)
  | _, _, D, .call nm h b as ps => K.node D (.call nm h (walk K .empty b) (walk K D as) ps)
  | _, _, D, .prim p a => K.node D (.prim p (walk K D a))
  | _, _, D, .note n a => K.node D (.note n (walk K D a))
  | _, _, D, .flag k a e => K.node D (.flag k (walk K D a) (walk K D e))

theorem walk_evalM {K : Hook} (hK : K.Sound) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (e : Exp Γ t) : ∀ (D : Defs Γ) (ρ : Env Γ), D.Ok m pool ρ →
      (walk K D e).evalM m pool ρ = e.evalM m pool ρ := by
  induction e with
  | fail => intro D ρ h; exact hK.eval D _ ρ h
  | f32 | word | f64 | bconst | isRn | tnil | var => intro D ρ h; exact (hK.eval D _ ρ h)
  | neg a iha | abs a iha | bits a iha | ofBits a iha | zext a iha | trunc a iha | cvt a iha
  | ext a iha | rnd a iha | bits64 a iha | ofBits64 a iha | cvt64 a iha | neg64 a iha
  | sqrt a iha | sqrt64 a iha | opq64 a iha | shl a _ iha | shr a _ iha | expect a _ iha
  | table _ _ a iha | prim _ a iha | note _ a iha =>
    intro D ρ h
    refine (hK.eval D _ ρ h).trans ?_
    simp only [Exp.evalM, iha D ρ h]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | xor a b iha ihb
  | and a b iha ihb | or a b iha ihb | iadd a b iha ihb | isub a b iha ihb | imul a b iha ihb
  | umulhi a b iha ihb | shlv a b iha ihb | shrv a b iha ihb | ult a b iha ihb | eq a b iha ihb
  | lt a b iha ihb | lt64 a b iha ihb | add64 a b iha ihb | sub64 a b iha ihb
  | mul64 a b iha ihb | div64 a b iha ihb | tcons a b iha ihb | flag _ a b iha ihb =>
    intro D ρ h
    refine (hK.eval D _ ρ h).trans ?_
    simp only [Exp.evalM, iha D ρ h, ihb D ρ h]
  | fma a b c iha ihb ihc | fma64 a b c iha ihb ihc =>
    intro D ρ h
    refine (hK.eval D _ ρ h).trans ?_
    simp only [Exp.evalM, iha D ρ h, ihb D ρ h, ihc D ρ h]
  | ite c a b ihc iha ihb =>
    intro D ρ h
    refine (hK.eval D _ ρ h).trans ?_
    simp only [Exp.evalM, ihc D ρ h]
    have hc := ihc D ρ h
    split
    · rename_i hv; exact iha _ ρ (h.assume (hc.trans hv))
    · rename_i hv; exact ihb _ ρ (h.assume (hc.trans (Bool.eq_false_iff.2 hv)))
  | let_ _ e b ihe ihb =>
    intro D ρ h
    refine (hK.eval D _ ρ h).trans ?_
    simp only [Exp.evalM]
    rw [ihb _ _ (h.push _ fun d hd => hK.keep D _ d ρ h hd), ihe D ρ h]
  | unpack e b _ ihe ihb =>
    intro D ρ h
    refine (hK.eval D _ ρ h).trans ?_
    simp only [Exp.evalM]
    rw [ihb _ _ (h.pushL _ _), ihe D ρ h]
  | call _ _ b as _ ihb iha =>
    intro D ρ h
    refine (hK.eval D _ ρ h).trans ?_
    simp only [Exp.evalM]
    rw [ihb _ _ (.empty _ _ _), iha D ρ h]

private theorem walk_evalP {K : Hook} (hK : K.Sound) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (e : Exp Γ t) (D : Defs Γ) (ρ : Env Γ) (h : D.Ok .nearest pool ρ) :
    (walk K D e).evalP pool ρ = e.evalP pool ρ := by
  rw [← Exp.evalM_nearest, ← Exp.evalM_nearest]; exact walk_evalM hK _ pool e D ρ h

theorem walk_failsP {K : Hook} (hK : K.Sound) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty}
    (e : Exp Γ t) : ∀ (D : Defs Γ) (ρ : Env Γ), D.Ok .nearest pool ρ →
      (walk K D e).failsP pool ρ = e.failsP pool ρ := by
  induction e with
  | fail => intro D ρ h; exact hK.fails D _ ρ h
  | f32 | word | f64 | bconst | isRn | tnil | var => intro D ρ h; exact (hK.fails D _ ρ h)
  | neg a iha | abs a iha | bits a iha | ofBits a iha | zext a iha | trunc a iha | cvt a iha
  | ext a iha | rnd a iha | bits64 a iha | ofBits64 a iha | cvt64 a iha | neg64 a iha
  | sqrt a iha | sqrt64 a iha | opq64 a iha | shl a _ iha | shr a _ iha | expect a _ iha
  | table _ _ a iha | prim _ a iha | note _ a iha =>
    intro D ρ h
    refine (hK.fails D _ ρ h).trans ?_
    simp only [Exp.failsP, iha D ρ h]
  | add a b iha ihb | sub a b iha ihb | mul a b iha ihb | div a b iha ihb | xor a b iha ihb
  | and a b iha ihb | or a b iha ihb | iadd a b iha ihb | isub a b iha ihb | imul a b iha ihb
  | umulhi a b iha ihb | shlv a b iha ihb | shrv a b iha ihb | ult a b iha ihb | eq a b iha ihb
  | lt a b iha ihb | lt64 a b iha ihb | add64 a b iha ihb | sub64 a b iha ihb
  | mul64 a b iha ihb | div64 a b iha ihb | tcons a b iha ihb | flag _ a b iha ihb =>
    intro D ρ h
    refine (hK.fails D _ ρ h).trans ?_
    simp only [Exp.failsP, iha D ρ h, ihb D ρ h]
  | fma a b c iha ihb ihc | fma64 a b c iha ihb ihc =>
    intro D ρ h
    refine (hK.fails D _ ρ h).trans ?_
    simp only [Exp.failsP, iha D ρ h, ihb D ρ h, ihc D ρ h]
  | ite c a b ihc iha ihb =>
    intro D ρ h
    refine (hK.fails D _ ρ h).trans ?_
    have hc := walk_evalP hK pool c D ρ h
    have hm := hc
    rw [← Exp.evalM_nearest] at hm
    simp only [Exp.failsP, ihc D ρ h, hc]
    congr 1
    split
    · rename_i hv; exact iha _ ρ (h.assume (hm.trans hv))
    · rename_i hv; exact ihb _ ρ (h.assume (hm.trans (Bool.eq_false_iff.2 hv)))
  | let_ _ e b ihe ihb =>
    intro D ρ h
    refine (hK.fails D _ ρ h).trans ?_
    simp only [Exp.failsP]
    rw [ihe D ρ h, ← Exp.evalM_nearest, ihb _ _ (h.push _ fun d hd => hK.keep D _ d ρ h hd),
      Exp.evalM_nearest, walk_evalP hK pool e D ρ h]
  | unpack e b _ ihe ihb =>
    intro D ρ h
    refine (hK.fails D _ ρ h).trans ?_
    simp only [Exp.failsP]
    rw [ihe D ρ h, ihb _ _ (h.pushL _ _), walk_evalP hK pool e D ρ h]
  | call _ _ b as _ ihb iha =>
    intro D ρ h
    refine (hK.fails D _ ρ h).trans ?_
    simp only [Exp.failsP]
    rw [iha D ρ h, ihb _ _ (.empty _ _ _), walk_evalP hK pool as D ρ h]

/-- **The walk keeps the meaning.** -/
theorem walk_same {K : Hook} (hK : K.Sound) {Γ : List Ty} {t : Ty} (e : Exp Γ t) :
    (walk K .empty e).Same e :=
  ⟨fun m p ρ => walk_evalM hK m p e _ ρ (.empty _ _ _), fun p ρ => walk_failsP hK p e _ ρ (.empty _ _ _)⟩

end Mathri.Emit.Lower
