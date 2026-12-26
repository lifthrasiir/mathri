/-
The rules of `Mathri.Emit.Lower` for choices: which are selects and which stay branches, conditions
written where they are used, choices decided by the branches around them, two selects where three would
stand, and in a slow path one branch for neighbouring choices on the same condition. Which way a
choice goes is a matter of speed only, and decided by heuristics (`flat`).
-/
module

public import Mathri.Emit.Lower.Rules

@[expose] public section

namespace Mathri.Emit.Lower

open Mathri.IR FloatLib.Floats

variable {Γ : List Ty}

/-! ## What the heuristics ask -/

/-- Whether a constant is a NaN (a tuple: one in it). -/
def isNaNK {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .f32 w => decide (0x7f800000 < w % 2 ^ 31)
  | .f64 w => decide (0x7ff0000000000000 < w % 2 ^ 63)
  | .ofBits a => match a with
    | .word w => decide (0x7f800000 < w.toNat % 2 ^ 31)
    | _ => false
  | .ofBits64 a => match a with
    | .word w => decide (0x7ff0000000000000 < w.toNat % 2 ^ 63)
    | _ => false
  | .tcons a b => isNaNK a || isNaNK b
  | .note _ a => isNaNK a
  | _ => false

/-- Whether an expression is a constant. -/
def isConstK {Γ : List Ty} {t : Ty} : Exp Γ t → Bool
  | .f32 _ | .f64 _ | .word _ | .tnil => true
  | .ofBits a | .ofBits64 a => match a with | .word _ => true | _ => false
  | .tcons a b => isConstK a && isConstK b
  | .note _ a => isConstK a
  | _ => false

/-- The number of operations of an expression that may be computed where its value is not used, `none`
for any other: no call, table, multiplication, or floating-point arithmetic or comparison (they
raise flags), only words, bit casts, signs and choices among such. -/
def cheap {Γ : List Ty} {t : Ty} : Exp Γ t → Option Nat
  | .var _ | .f32 _ | .word _ | .f64 _ | .tnil | .bconst _ => some 0
  | .xor a b | .and a b | .or a b | .iadd a b | .isub a b | .ult a b | .eq a b =>
    return (← cheap a) + (← cheap b) + 1
  | .tcons a b => return (← cheap a) + (← cheap b)
  | .let_ _ a b => return (← cheap a) + (← cheap b)
  | .note _ a => cheap a
  | .neg a | .abs a | .neg64 a | .bits a | .ofBits a | .bits64 a | .ofBits64 a | .shl a _ | .shr a _
  | .zext a | .trunc a => return (← cheap a) + 1
  | .prim p a => if p.cheap then return (← cheap a) + 2 else none
  | .ite c a b => if isNaNK a || isNaNK b then none else
    return (← cheap c) + (← cheap a) + (← cheap b) + 1
  | _ => none

/-- The most operations the two arms of a choice made a select may have together. -/
def cheapMax : Nat := 8

/-- Whether both arms are cheap enough to compute. -/
def bothCheap {t : Ty} (a b : Exp Γ t) : Bool :=
  match cheap a, cheap b with
  | some x, some y => x + y ≤ cheapMax
  | _, _ => false

/-- Whether an expression is one operation on a value at hand that raises no flag but inexact: a sign, a
bit cast, a conversion from an integer, a widening, a table entry. Not a rounding to binary32 or a square root: computed where it is not chosen,
it would raise an overflow or an underflow that the function must not. The proofs are about values only;
`tests/exhaustive32.c` checks the flags. -/
def simple {Γ : List Ty} {t : Ty} : Exp Γ t → List Nat → Bool
  | .var _, _ | .f32 _, _ | .f64 _, _ | .word _, _ => true
  | .neg a, ns | .abs a, ns | .neg64 a, ns | .bits a, ns | .ofBits a, ns | .bits64 a, ns
  | .ofBits64 a, ns | .zext a, ns | .trunc a, ns | .ext a, ns | .cvt a, ns
  | .cvt64 a, ns => simple a ns
  | .table _ ws i, ns => simple i ns && maxE i ns < ws.length
  | _, _ => false

/-- Whether every component of a type has selects. -/
def hasSel (t : Ty) : Bool := t.leaves.all fun
  | .f32 | .f64 | .bv 32 | .bv 64 => true
  | _ => false

/-- The remark on a condition whose choice is to be a branch. -/
def branch : Note := { key := "branch" }

/-- What the program says of a condition: that it usually is `v` (`expect`), or, by a remark, that it
is for a branch. -/
def usualOf {t : Ty} (D : Defs Γ) : Exp Γ t → Option (Option Bool)
  | .expect _ v => some (some v)
  | .note n c => if n = branch then some none else usualOf D c
  | .var i => match D.look i with
    | some (.expect _ v) => some (some v)
    | _ => none
  | _ => none

/-- Whether a comparison asks if a word is below the smallest normal number of its format: a test for a
subnormal operand, predictable as `expect` is. -/
def isTiny : Exp Γ .bool → Bool
  | @Exp.ult _ n _ y => (n == 64 && isW (2 ^ 52) y) || (n == 32 && isW (2 ^ 23) y)
  | _ => false

/-- A condition that is rarely true or rarely false though the program does not say so: a subnormal
operand, and a NaN in place of a value at hand. Said to the C compiler too, which would make a select
of the branch. -/
def rare {t : Ty} (D : Defs Γ) (c : Exp Γ .bool) (a b : Exp Γ t) : Option Bool :=
  if (usualOf D c).isSome then none
  else if isTiny c then some false
  else if isNaNK a && !isConstK b && (cheap b).isSome then some false
  else if isNaNK b && !isConstK a && (cheap a).isSome then some true
  else none

/-- Whether a choice is a select: both arms cheap, or a tuple's neither, and the condition not one the
program calls predictable nor one that gives a NaN. -/
def flat {t : Ty} (D : Defs Γ) (c : Exp Γ .bool) (a b : Exp Γ t) : Bool :=
  (usualOf D c).isNone && !isTiny c && !isNaNK a && !isNaNK b && hasSel t &&
    (bothCheap a b || (t.leaves.length == 1 && simple a D.max && simple b D.max))

/-! ## The value of a choice, for the proofs -/

/-- `e` is the choice `c ? a : b` in every mode, and fails as it does. -/
theorem same_ite {t : Ty} {c : Exp Γ .bool} {a b e : Exp Γ t}
    (hv : ∀ m pool ρ, e.evalM m pool ρ = if c.evalM m pool ρ then a.evalM m pool ρ else b.evalM m pool ρ)
    (he : e.hasFail = false) (hc : c.hasFail = false) (ha : a.hasFail = false) (hb : b.hasFail = false) :
    e.Same (.ite c a b) :=
  ⟨hv, fun pool ρ => by
    rw [Exp.failsP_of_hasFail _ _ he, Exp.failsP_of_hasFail _ (.ite c a b) (by simp [Exp.hasFail, hc, ha, hb])]⟩

/-- A rewriting that needs nothing of what is known, as a hook that remembers nothing. -/
theorem Hook.sound_of {K : Hook}
    (hn : ∀ {Γ : List Ty} {t : Ty} (D : Defs Γ) (e : Exp Γ t), (K.node D e).Same e)
    (hk : ∀ {Γ : List Ty} {s : Ty} (D : Defs Γ) (e : Exp Γ s) (d : Exp (s :: Γ) s) {m : Mode}
      {pool : Nat → Binary32} (ρ : Env Γ), D.Ok m pool ρ → K.keep D e = some d →
        d.evalM m pool (.cons (e.evalM m pool ρ) ρ) = e.evalM m pool ρ ∧ d.hasFail = false) : K.Sound where
  eval := fun D e _ _ ρ _ => (hn D e).1 _ _ ρ
  fails := fun D e _ ρ _ => (hn D e).2 _ ρ
  keep := hk

/-! ## Conditions and negations, written where they are used -/

/-- A comparison of variables and constants, or the negation of a variable. -/
def inlines {t : Ty} : Exp Γ t → Bool
  | .lt x y => isAtomE x && isAtomE y
  | .lt64 x y => isAtomE x && isAtomE y
  | .ult x y => isAtomE x && isAtomE y
  | .eq x y => isAtomE x && isAtomE y
  | .neg x => isVar x
  | .neg64 x => isVar x
  | _ => false

theorem inlines_hasFail {t : Ty} {e : Exp Γ t} (h : inlines e = true) : e.hasFail = false := by
  have hv : ∀ {s : Ty} {x : Exp Γ s}, isVar x = true → x.hasFail = false := by
    intro s x h; unfold isVar at h; split at h <;> first | rfl | cases h
  unfold inlines at h
  split at h
  all_goals first
    | (simp only [Bool.and_eq_true] at h
       simp [Exp.hasFail, isAtomE_hasFail h.1, isAtomE_hasFail h.2])
    | (simp [Exp.hasFail, hv h])
    | cases h

def inlineHook : Hook where
  node := fun D e => match e with
    | .var i => (D.look i).getD (.var i)
    | e => e
  keep := fun _ e => if inlines e then some e.lift else none

theorem inlineHook_sound : inlineHook.Sound where
  eval := fun D e m pool ρ h => by
    unfold inlineHook; dsimp only; split
    · rename_i i
      cases hd : D.look i with
      | none => rfl
      | some d => exact (h.look i d hd).1
    · rfl
  fails := fun D e pool ρ h => by
    unfold inlineHook; dsimp only; split
    · rename_i i
      cases hd : D.look i with
      | none => rfl
      | some d => exact Exp.failsP_of_hasFail _ _ (h.look i d hd).2 _
    · rfl
  keep := fun D e d m pool ρ h hd => by
    unfold inlineHook at hd; dsimp only at hd
    split at hd
    · rename_i hi
      cases hd
      exact ⟨Exp.lift_evalM .., by rw [Exp.lift_hasFail]; exact inlines_hasFail hi⟩
    · cases hd

/-! ## Two selects for three -/

/-- The negation of a float. -/
def negE {t : Ty} : Exp Γ t → Exp Γ t :=
  match t with
  | .f32 => .neg
  | .f64 => .neg64
  | _ => id

theorem negE_spec : (s : ST) → (a : Exp Γ s.ty) → (m : Mode) → (pool : Nat → Binary32) → (ρ : Env Γ) →
    (negE a).evalM m pool ρ = s.neg (a.evalM m pool ρ)
  | .f, _, _, _, _ => rfl
  | .d, _, _, _, _ => rfl
  | .w32, _, _, _, _ => rfl
  | .w64, _, _, _, _ => rfl

theorem negE_hasFail {t : Ty} (a : Exp Γ t) : (negE a).hasFail = a.hasFail := by
  unfold negE; split <;> rfl

/-- Whether a condition asks for a word's sign. -/
def isPos (k : Exp Γ .bool) : Bool :=
  match view k with
  | .pos _ _ => true
  | _ => false

/-- The choice `c ? (k ? p : q) : (k ? p' : q')` with two selects: `k ? p : (c ? q : q')` when `p` is
`p'`, and likewise for `q`; `k ? v : -v` with `v = c ? p : p'` when each pair is a value and its
negation. -/
def pick {t : Ty} (c k : Exp Γ .bool) (p q p' q' : Exp Γ t) : Option (Exp Γ t) :=
  if same p p' then some (.ite k p (.ite c q q'))
  else if same q q' then some (.ite k (.ite c p p') q)
  else if (isNeg p q || isNeg q p) && (isNeg p' q' || isNeg q' p') &&
      ((same p q' && same q p') || isPos k) then
    some (.let_ "" (.ite c p p') (.ite k.lift (.var .zero) (negE (.var .zero))))
  else none

theorem pick_spec (s : ST) (c k : Exp Γ .bool) (p q p' q' e : Exp Γ s.ty) (h : pick c k p q p' q' = some e) :
    (∀ m pool ρ, e.evalM m pool ρ = if c.evalM m pool ρ
      then (if k.evalM m pool ρ then p.evalM m pool ρ else q.evalM m pool ρ)
      else (if k.evalM m pool ρ then p'.evalM m pool ρ else q'.evalM m pool ρ)) ∧
    (c.hasFail = false → k.hasFail = false → p.hasFail = false → q.hasFail = false →
      p'.hasFail = false → q'.hasFail = false → e.hasFail = false) := by
  unfold pick at h
  split at h
  · rename_i hs
    cases h; rw [← eq_of_same _ _ hs]
    refine ⟨fun m pool ρ => ?_, fun hc hk hp hq hp' hq' => by simp [Exp.hasFail, hc, hk, hp, hq, hq']⟩
    simp only [Exp.evalM]; split <;> split <;> rfl
  · split at h
    · rename_i hs
      cases h; rw [← eq_of_same _ _ hs]
      refine ⟨fun m pool ρ => ?_, fun hc hk hp hq hp' hq' => by simp [Exp.hasFail, hc, hk, hp, hq, hp']⟩
      simp only [Exp.evalM]; split <;> split <;> rfl
    · split at h
      · rename_i hs
        simp only [Bool.and_eq_true] at hs
        cases h
        refine ⟨fun m pool ρ => ?_, fun hc hk hp hq hp' hq' => ?_⟩
        · have h1 := (neg_pair s hs.1.1 m pool ρ).2
          have h2 := (neg_pair s hs.1.2 m pool ρ).2
          simp only [Exp.evalM, negE_spec, Exp.lift_evalM]
          rw [h1, h2]
          split <;> split <;> rfl
        · simp only [Exp.hasFail, negE_hasFail, Exp.lift_hasFail, hc, hk, hp, hp', Bool.or_false]
      · cases h

/-- `pick` where the type is a float's. -/
def pickT {t : Ty} (c k : Exp Γ .bool) (p q p' q' : Exp Γ t) : Option (Exp Γ t) :=
  match t, p, q, p', q' with
  | .f32, p, q, p', q' => pick c k p q p' q'
  | .f64, p, q, p', q' => pick c k p q p' q'
  | _, _, _, _, _ => none

theorem pickT_spec {t : Ty} (c k : Exp Γ .bool) (p q p' q' e : Exp Γ t) (h : pickT c k p q p' q' = some e) :
    (∀ m pool ρ, e.evalM m pool ρ = if c.evalM m pool ρ
      then (if k.evalM m pool ρ then p.evalM m pool ρ else q.evalM m pool ρ)
      else (if k.evalM m pool ρ then p'.evalM m pool ρ else q'.evalM m pool ρ)) ∧
    (c.hasFail = false → k.hasFail = false → p.hasFail = false → q.hasFail = false →
      p'.hasFail = false → q'.hasFail = false → e.hasFail = false) := by
  unfold pickT at h
  split at h
  · exact pick_spec .f _ _ _ _ _ _ _ h
  · exact pick_spec .d _ _ _ _ _ _ _ h
  · cases h

/-- The condition and the arms of a choice. -/
def iteOf {t : Ty} : Exp Γ t → Option (Exp Γ .bool × Exp Γ t × Exp Γ t)
  | .ite k p q => some (k, p, q)
  | _ => none

theorem iteOf_spec {t : Ty} {e : Exp Γ t} {k : Exp Γ .bool} {p q : Exp Γ t} (h : iteOf e = some (k, p, q)) :
    e = .ite k p q := by
  unfold iteOf at h; split at h
  · cases h; rfl
  · cases h

/-- The choice `c ? a : b` between two choices on one condition, if `pickT` has a form for it. -/
def pickIte {t : Ty} (D : Defs Γ) (c : Exp Γ .bool) (a b : Exp Γ t) : Option (Exp Γ t) :=
  match iteOf a, iteOf b with
  | some (k, p, q), some (k', p', q') =>
    if same k k' && flat D c a b && flat D k p q && flat D k p' q' &&
        !(c.hasFail || a.hasFail || b.hasFail) then pickT c k p q p' q' else none
  | _, _ => none

theorem pickIte_spec {t : Ty} (D : Defs Γ) (c : Exp Γ .bool) (a b e : Exp Γ t) (h : pickIte D c a b = some e) :
    e.Same (.ite c a b) := by
  unfold pickIte at h
  split at h
  · rename_i k p q k' p' q' ha hb
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at hs
      obtain ⟨⟨⟨⟨hk, -⟩, -⟩, -⟩, ⟨hc, haf⟩, hbf⟩ := hs
      rw [iteOf_spec ha] at haf ⊢
      rw [iteOf_spec hb, ← eq_of_same _ _ hk] at hbf ⊢
      have hs := pickT_spec _ _ _ _ _ _ _ h
      have ha' := haf; have hb' := hbf
      simp only [Exp.hasFail, Bool.or_eq_false_iff] at ha' hb'
      exact same_ite hs.1 (hs.2 hc ha'.1.1 ha'.1.2 ha'.2 hb'.1.2 hb'.2) hc haf hbf
    · cases h
  · cases h

/-- What `usualOf` reads of a variable. -/
def keepUsual {s : Ty} (e : Exp Γ s) : Option (Exp (s :: Γ) s) :=
  match e with
  | .expect _ v => some (.expect (.var .zero) v)
  | _ => none

theorem keepUsual_spec {s : Ty} {e : Exp Γ s} {d : Exp (s :: Γ) s} (h : keepUsual e = some d) (m : Mode)
    (pool : Nat → Binary32) (ρ : Env Γ) :
    d.evalM m pool (.cons (e.evalM m pool ρ) ρ) = e.evalM m pool ρ ∧ d.hasFail = false := by
  unfold keepUsual at h; split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h

def pickHook : Hook where
  node := fun D e => match e with
    | .ite c a b => (pickIte D c a b).getD (.ite c a b)
    | e => e
  keep := fun _ e => keepUsual e

theorem pickHook_sound : pickHook.Sound := by
  refine Hook.sound_of (fun D e => ?_) fun D e d m pool ρ _ h => keepUsual_spec h m pool ρ
  unfold pickHook; dsimp only
  split
  · rename_i c a b
    cases h : pickIte D c a b with
    | none => exact .refl _
    | some e => exact pickIte_spec D c a b e h
  · exact .refl _

/-! ## In a slow path, one branch for neighbouring choices on a condition -/

/-- The expression one binding out, for variables and constants and tuples of them. -/
def unlift {s : Ty} : {t : Ty} → Exp (s :: Γ) t → Option (Exp Γ t)
  | _, .var v => match v with
    | .zero => none
    | .succ v => some (.var v)
  | _, .f32 w => some (.f32 w)
  | _, .f64 w => some (.f64 w)
  | _, .word w => some (.word w)
  | _, .tnil => some .tnil
  | _, .tcons a b => match unlift a, unlift b with
    | some a, some b => some (.tcons a b)
    | _, _ => none
  | _, _ => none

theorem unlift_spec {s : Ty} : ∀ {Δ : List Ty} {t : Ty} (e : Exp Δ t) (hΔ : Δ = s :: Γ) (e' : Exp Γ t),
    unlift (hΔ ▸ e) = some e' → (hΔ ▸ e : Exp (s :: Γ) t) = e'.lift ∧ e'.hasFail = false := by
  intro Δ t e
  induction e with
  | var v =>
    intro hΔ e' h
    subst hΔ
    cases v with
    | zero => simp [unlift] at h
    | succ v => simp only [unlift, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | tcons a b iha ihb =>
    intro hΔ e' h
    subst hΔ
    simp only [unlift] at h
    split at h
    · rename_i a' b' ha hb
      cases h
      obtain ⟨h1, h2⟩ := iha rfl _ ha
      obtain ⟨h3, h4⟩ := ihb rfl _ hb
      dsimp only at h1 h3
      exact ⟨by rw [h1, h3]; rfl, by simp [Exp.hasFail, h2, h4]⟩
    · cases h
  | f32 | f64 | word | tnil =>
    intro hΔ e' h
    subst hΔ
    simp only [unlift, Option.some.injEq] at h; subst h; exact ⟨rfl, rfl⟩
  | _ => intro hΔ e' h; subst hΔ; simp [unlift] at h

/-- Binding the components of a choice is a choice for each. -/
private theorem push_ite {Δ : Type} {s : Ty} {ts : List Ty} (f : Env (ts.reverseAux (s :: Γ)) → Δ) (b : Bool)
    (x y : s.denote) (xs ys : Ty.denoteL ts) (ρ : Env Γ) :
    f (Env.pushT (ts := s :: ts) (if b = true then (x, xs) else (y, ys)) ρ) =
      f (Env.pushT (ts := ts) (if b = true then xs else ys) (.cons (if b = true then x else y) ρ)) := by
  cases b <;> rfl

/-- Whether a choice between two values at hand is worth a branch: not one with a form without a select. -/
def mergeable {t : Ty} (c : Exp Γ .bool) (x y : Exp Γ t) : Bool :=
  hasSel t && isAtomE x && isAtomE y && !same x y && !c.hasFail && !(usualOf .empty c).isSome &&
    match t, x, y with
    | .bv 32, x, y => (constSel .w32 c x y).isNone
    | .bv 64, x, y => (constSel .w64 c x y).isNone
    | _, _, _ => true

/-- A choice bound just before others on the same condition, none of which reads it: one branch that
binds them all. -/
def mergeLet {s t : Ty} (nm : String) (c : Exp Γ .bool) (x y : Exp Γ s) (body : Exp (s :: Γ) t) :
    Option (Exp Γ t) :=
  match body with
  | .let_ nm2 e2 body2 => match iteOf e2 with
    | some (c2, x2, y2) =>
      if mergeable c x y && same c.lift c2 && mergeable c2 x2 y2 then
        match unlift x2, unlift y2 with
        | some x2, some y2 =>
          some (.unpack (.ite (.note branch c) (args2 x x2) (args2 y y2)) body2 [nm, nm2])
        | _, _ => none
      else none
    | none => none
  | .unpack e2 body2 nms => match iteOf e2 with
    | some (c2, a, b) =>
      if mergeable c x y && same (.note branch c.lift) c2 then
        match unlift a, unlift b with
        | some a, some b =>
          some (.unpack (.ite (.note branch c) (.tcons x a) (.tcons y b)) body2 (nm :: nms))
        | _, _ => none
      else none
    | none => none
  | _ => none

theorem mergeLet_spec {s t : Ty} (nm : String) (c : Exp Γ .bool) (x y : Exp Γ s) (body : Exp (s :: Γ) t)
    (e : Exp Γ t) (h : mergeLet nm c x y body = some e) : e.Same (.let_ nm (.ite c x y) body) := by
  have hm : mergeable c x y = true → c.hasFail = false ∧ x.hasFail = false ∧ y.hasFail = false := by
    intro h
    simp only [mergeable, Bool.and_eq_true, Bool.not_eq_true'] at h
    exact ⟨h.1.1.2, isAtomE_hasFail h.1.1.1.1.1.2, isAtomE_hasFail h.1.1.1.1.2⟩
  unfold mergeLet at h
  split at h
  · split at h
    · rename_i e1 e2 _ c2 x2 y2 h2
      split at h
      · rename_i hs
        simp only [Bool.and_eq_true] at hs
        obtain ⟨hc, hx, hy⟩ := hm hs.1.1
        split at h
        · rename_i x2' y2' hx2 hy2
          cases h
          obtain ⟨rfl, fx⟩ := unlift_spec _ rfl _ hx2
          obtain ⟨rfl, fy⟩ := unlift_spec _ rfl _ hy2
          rw [iteOf_spec h2, ← eq_of_same _ _ hs.1.2]
          refine ⟨fun m pool ρ => ?_, fun pool ρ => ?_⟩
          · simp only [Exp.evalM, Exp.lift_evalM]
            refine (push_ite (ts := [_]) (e2.evalM m pool) (c.evalM m pool ρ) _ _ _ _ ρ).trans ?_
            exact push_ite (ts := []) (e2.evalM m pool) (c.evalM m pool ρ) _ _ () () _
          · simp only [Exp.failsP, Exp.lift_failsP, Exp.evalP, Exp.lift_evalP,
              Exp.failsP_of_hasFail _ _ hc, Exp.failsP_of_hasFail _ _ hx, Exp.failsP_of_hasFail _ _ hy,
              Exp.failsP_of_hasFail _ _ fx, Exp.failsP_of_hasFail _ _ fy, Bool.or_false, Bool.false_or,
              ite_self]
            refine (push_ite (ts := [_]) (e2.failsP pool) (c.evalP pool ρ) _ _ _ _ ρ).trans ?_
            exact push_ite (ts := []) (e2.failsP pool) (c.evalP pool ρ) _ _ () () _
        · cases h
      · cases h
    · cases h
  · split at h
    · rename_i e1 e2 nms _ c2 a b h2
      split at h
      · rename_i hs
        simp only [Bool.and_eq_true] at hs
        obtain ⟨hc, hx, hy⟩ := hm hs.1
        split at h
        · rename_i a' b' ha hb
          cases h
          obtain ⟨rfl, fa⟩ := unlift_spec _ rfl _ ha
          obtain ⟨rfl, fb⟩ := unlift_spec _ rfl _ hb
          rw [iteOf_spec h2, ← eq_of_same _ _ hs.2]
          refine ⟨fun m pool ρ => ?_, fun pool ρ => ?_⟩
          · simp only [Exp.evalM, Exp.lift_evalM]
            exact push_ite (e2.evalM m pool) (c.evalM m pool ρ) _ _ _ _ ρ
          · simp only [Exp.failsP, Exp.lift_failsP, Exp.evalP, Exp.lift_evalP,
              Exp.failsP_of_hasFail _ _ hc, Exp.failsP_of_hasFail _ _ hx, Exp.failsP_of_hasFail _ _ hy,
              Exp.failsP_of_hasFail _ _ fa, Exp.failsP_of_hasFail _ _ fb, Bool.or_false, Bool.false_or,
              ite_self]
            exact push_ite (e2.failsP pool) (c.evalP pool ρ) _ _ _ _ ρ
        · cases h
      · cases h
    · cases h
  · cases h

/-- In the word programs of a slow path a choice between two numbers is one per limb, and as many selects
cost more than the branch, which a slow path seldom mispredicts often enough to matter. -/
def mergeRule : Rule := fun cold _ _ e =>
  match e with
  | .let_ nm d body => match (if cold then iteOf d else none) with
    | some (c, x, y) => (mergeLet nm c x y body).getD (.let_ nm d body)
    | none => .let_ nm d body
  | e => e

theorem mergeRule_good : Good mergeRule := by
  intro cold Γ t e
  unfold mergeRule
  split
  · split
    · rename_i nm d body _ c x y h
      cases hm : mergeLet nm c x y body with
      | none => exact .refl _
      | some e =>
        split at h
        · rw [iteOf_spec h]; exact mergeLet_spec nm c x y body e hm
        · cases h
    · exact .refl _
  · exact .refl _

/-! ## Selects, branches, and choices already decided -/

/-- The value of a constant condition. -/
def constOf : Exp Γ .bool → Option Bool
  | .bconst b => some b
  | _ => none

theorem constOf_spec {c : Exp Γ .bool} {b : Bool} (h : constOf c = some b) : c = .bconst b := by
  unfold constOf at h; split at h
  · cases h; rfl
  · cases h

/-- Between truth values, the condition's own. -/
def truth {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) : Option (Exp Γ t) :=
  match t, a, b with
  | .bool, a, b => match constOf a, constOf b with
    | some true, some false => some c
    | some false, some true => some (.prim Prim.not (args1 c))
    | _, _ => none
  | _, _, _ => none

theorem truth_spec {t : Ty} (c : Exp Γ .bool) (a b e : Exp Γ t) (h : truth c a b = some e)
    (hc : c.hasFail = false) : e.Same (.ite c a b) := by
  unfold truth at h
  split at h
  · split at h
    · rename_i ha hb
      cases h
      rw [constOf_spec ha, constOf_spec hb]
      exact same_ite (fun m pool ρ => by simp [Exp.evalM]) hc hc rfl rfl
    · rename_i ha hb
      cases h
      rw [constOf_spec ha, constOf_spec hb]
      exact same_ite (fun m pool ρ => by
        simp only [Exp.evalM, Prim.not]; cases c.evalM m pool ρ <;> rfl) (by simp [Exp.hasFail, hc]) hc rfl rfl
    · cases h
  · cases h

/-- Whether a select takes the operands of the condition. -/
def isCmpE (c : Exp Γ .bool) : Bool :=
  match view c with
  | .other _ => false
  | _ => true

/-- The choice as selects; a condition used more than once is named. -/
def selects {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) : Exp Γ t :=
  if t.leaves.length ≤ 1 || isVar c || isCmpE c then selectT 100 c a b
  else .let_ "" c (selectT 100 (.var .zero) a.lift b.lift)

theorem selects_spec {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) (hc : c.hasFail = false)
    (ha : a.hasFail = false) (hb : b.hasFail = false) : (selects c a b).Same (.ite c a b) := by
  unfold selects
  split
  · have h := selectT_spec 100 c a b
    exact same_ite h.1 (h.2 hc ha hb) hc ha hb
  · have h := selectT_spec 100 (.var .zero : Exp (.bool :: Γ) .bool) a.lift b.lift
    refine same_ite (fun m pool ρ => ?_) ?_ hc ha hb
    · simp only [Exp.evalM, h.1, Exp.lift_evalM]; rfl
    · simp only [Exp.hasFail, hc, Bool.false_or]
      exact h.2 rfl (by rwa [Exp.lift_hasFail]) (by rwa [Exp.lift_hasFail])

/-- A choice whose condition nothing decides. -/
def choose {t : Ty} (D : Defs Γ) (c : Exp Γ .bool) (a b : Exp Γ t) : Exp Γ t :=
  if (usualOf D c).isNone && (truth c a b).isSome then (truth c a b).getD (.ite c a b)
  else if flat D c a b && !(a.hasFail || b.hasFail) then selects c a b
  else match rare D c a b with
    | some v => .ite (.expect c v) a b
    | none => .ite c a b

theorem choose_same {t : Ty} (D : Defs Γ) (c : Exp Γ .bool) (a b : Exp Γ t) (hc : c.hasFail = false) :
    (choose D c a b).Same (.ite c a b) := by
  unfold choose
  split
  · cases h : truth c a b with
    | none => exact .refl _
    | some e => exact truth_spec c a b e h hc
  · split
    · rename_i h
      simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_false_iff] at h
      exact selects_spec c a b hc h.2.1 h.2.2
    · split
      · exact ⟨fun _ _ _ => rfl, fun _ _ => rfl⟩
      · exact .refl _

/-- The value of a condition, a constant or decided by what is known. -/
def valueOf (D : Defs Γ) (c : Exp Γ .bool) : Option Bool :=
  match c with
  | .bconst b => some b
  | c => D.decided c

theorem valueOf_spec {D : Defs Γ} {c : Exp Γ .bool} {v : Bool} (h : valueOf D c = some v) {m : Mode}
    {pool : Nat → Binary32} {ρ : Env Γ} (hD : D.Ok m pool ρ) : c.evalM m pool ρ = v := by
  unfold valueOf at h
  split at h
  · cases h; rfl
  · exact Defs.decided_spec hD h

/-- A choice: its arm, where the condition is decided. -/
def chooseIte {t : Ty} (D : Defs Γ) (c : Exp Γ .bool) (a b : Exp Γ t) : Exp Γ t :=
  if c.hasFail then .ite c a b else
  match valueOf D c with
  | some v => if v then a else b
  | none => choose D c a b

/-- Whether `e` is `x >> k`, or a variable known to be. -/
def isShr {n : Nat} (D : Defs Γ) (e x : Exp Γ (.bv n)) (k : Nat) : Bool :=
  same e (.shr x k) || match e with
    | .var i => match D.look i with
      | some d => same d (.shr x k)
      | none => false
    | _ => false

theorem isShr_spec {n : Nat} {D : Defs Γ} {e x : Exp Γ (.bv n)} {k : Nat} (h : isShr D e x k = true)
    {m : Mode} {pool : Nat → Binary32} {ρ : Env Γ} (hD : D.Ok m pool ρ) :
    e.evalM m pool ρ = x.evalM m pool ρ >>> k := by
  unfold isShr at h
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rw [eq_of_same _ _ h]; rfl
  · split at h
    · rename_i i _
      split at h
      · rename_i d hd
        have hl := (hD.look i d hd).1
        rw [eq_of_same _ _ h] at hl
        exact hl.symm
      · cases h
    · cases h

private theorem low_eq (x : BitVec 64) (k : Nat) (hk : k < 64) :
    x &&& BitVec.ofNat 64 (2 ^ k - 1) = x - (x >>> k) <<< k := by
  have h2 : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by omega) hk
  have hx := x.isLt
  have hle : x.toNat / 2 ^ k * 2 ^ k ≤ x.toNat := Nat.div_mul_le_self _ _
  have h1 : ((x >>> k) <<< k).toNat = x.toNat / 2 ^ k * 2 ^ k := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow,
      Nat.mod_eq_of_lt (by omega)]
  refine BitVec.eq_of_toNat_eq ?_
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, h1]; exact hle), h1, BitVec.toNat_and,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.and_two_pow_sub_one_eq_mod]
  have := Nat.div_add_mod x.toNat (2 ^ k)
  rw [Nat.mul_comm] at this
  omega

/-- `x - ((x >> k) << k)`, the shift possibly named before: the low `k` bits of `x`, for which compilers
would see an `&` with a wide constant. -/
def lowSub {n : Nat} (D : Defs Γ) (x b : Exp Γ (.bv n)) : Exp Γ (.bv n) :=
  match shlOf b with
  | some (e, k) =>
    if h : n = 64 then
      if 32 < k && decide (k < 64) && isVar x && isShr D e x k then by
        subst h; exact .prim (Prim.low64 k) (args1 x)
      else .isub x b
    else .isub x b
  | none => .isub x b
where
  /-- The parts of a shift to the left. -/
  shlOf {n : Nat} : Exp Γ (.bv n) → Option (Exp Γ (.bv n) × Nat)
    | .shl e k => some (e, k)
    | _ => none

private theorem shlOf_spec {n k : Nat} {b e : Exp Γ (.bv n)} (h : lowSub.shlOf b = some (e, k)) :
    b = .shl e k := by
  unfold lowSub.shlOf at h; split at h
  · cases h; rfl
  · cases h

theorem lowSub_eval {n : Nat} {D : Defs Γ} (x b : Exp Γ (.bv n)) {m : Mode} {pool : Nat → Binary32}
    {ρ : Env Γ} (hD : D.Ok m pool ρ) :
    (lowSub D x b).evalM m pool ρ = (Exp.isub x b).evalM m pool ρ := by
  unfold lowSub
  split
  · rename_i e k hb
    split
    · rename_i h
      split
      · rename_i hs
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        rw [shlOf_spec hb]
        simp only [Exp.evalM]
        rw [isShr_spec hs.2 hD]
        exact low_eq _ _ hs.1.1.2
      · rfl
    · rfl
  · rfl

theorem lowSub_fails {n : Nat} {D : Defs Γ} (x b : Exp Γ (.bv n)) {pool : Nat → Binary32} {ρ : Env Γ} :
    (lowSub D x b).failsP pool ρ = (Exp.isub x b).failsP pool ρ := by
  unfold lowSub
  split
  · rename_i e k hb
    split
    · rename_i h
      split
      · rename_i hs
        subst h
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
        rw [shlOf_spec hb]
        have he : e.failsP pool ρ = false := by
          have h' := hs.2
          have hx : x.failsP pool ρ = false := by
            have := hs.1.2
            unfold isVar at this; split at this <;> first | rfl | cases this
          unfold isShr at h'
          rcases Bool.or_eq_true_iff.1 h' with h' | h'
          · rw [eq_of_same _ _ h']; exact hx
          · split at h'
            · rfl
            · cases h'
        simp [Exp.failsP, he]
      · rfl
    · rfl
  · rfl

/-- What to remember of a binding: the variable or the float's word it repeats, a shift of a variable,
and what `usualOf` reads. -/
def keepWord {s : Ty} (D : Defs Γ) (e : Exp Γ s) : Option (Exp (s :: Γ) s) :=
  match e with
  | .var i => some (D.root (.var i)).lift
  | .bits x => if isVar x then some (Exp.bits (D.root x)).lift else none
  | .bits64 x => if isVar x then some (Exp.bits64 (D.root x)).lift else none
  | .shr x k => if isVar x then some (Exp.shr x k).lift else none
  | e => keepUsual e

private theorem root_hasFail {t : Ty} {D : Defs Γ} {m : Mode} {pool : Nat → Binary32} {ρ : Env Γ}
    (h : D.Ok m pool ρ) {x : Exp Γ t} (hx : x.hasFail = false) : (D.root x).hasFail = false := by
  unfold Defs.root
  split
  · split
    · rename_i e he
      split
      · exact (h.look _ e he).2
      · rfl
    · rfl
  · exact hx

private theorem isVar_hasFail {t : Ty} {x : Exp Γ t} (h : isVar x = true) : x.hasFail = false := by
  unfold isVar at h; split at h <;> first | rfl | cases h

def selectHook : Hook where
  node := fun D e => match e with
    | .ite c a b => chooseIte D c a b
    | .isub x b => lowSub D x b
    | e => e
  keep := fun D e => keepWord D e

theorem selectHook_sound : selectHook.Sound where
  eval := fun D e m pool ρ hD => by
    unfold selectHook; dsimp only; split
    · rename_i c a b
      unfold chooseIte
      split
      · rfl
      · rename_i hc
        split
        · rename_i v hv
          simp only [Exp.evalM, valueOf_spec hv hD]
          cases v <;> rfl
        · exact (choose_same D c a b (Bool.eq_false_iff.2 hc)).1 m pool ρ
    · exact lowSub_eval _ _ hD
    · rfl
  fails := fun D e pool ρ hD => by
    unfold selectHook; dsimp only; split
    · rename_i c a b
      unfold chooseIte
      split
      · rfl
      · rename_i hc
        have hc := Bool.eq_false_iff.2 hc
        split
        · rename_i v hv
          have hv := valueOf_spec hv hD
          rw [Exp.evalM_nearest] at hv
          simp only [Exp.failsP, Exp.failsP_of_hasFail _ _ hc, hv]
          cases v <;> rfl
        · exact (choose_same D c a b hc).2 pool ρ
    · exact lowSub_fails _ _
    · rfl
  keep := fun D e d m pool ρ hD h => by
    unfold selectHook at h; dsimp only at h
    unfold keepWord at h
    split at h
    · cases h
      rw [Exp.lift_evalM, Exp.lift_hasFail]
      exact ⟨Defs.root_evalM hD _, root_hasFail hD rfl⟩
    · split at h
      · rename_i hx
        cases h
        rw [Exp.lift_evalM, Exp.lift_hasFail]
        exact ⟨by simp only [Exp.evalM, Defs.root_evalM hD], root_hasFail hD (isVar_hasFail hx)⟩
      · cases h
    · split at h
      · rename_i hx
        cases h
        rw [Exp.lift_evalM, Exp.lift_hasFail]
        exact ⟨by simp only [Exp.evalM, Defs.root_evalM hD], root_hasFail hD (isVar_hasFail hx)⟩
      · cases h
    · split at h
      · rename_i hx
        cases h
        rw [Exp.lift_evalM, Exp.lift_hasFail]
        exact ⟨rfl, by simp only [Exp.hasFail]; exact isVar_hasFail hx⟩
      · cases h
    · exact keepUsual_spec h m pool ρ

end Mathri.Emit.Lower
