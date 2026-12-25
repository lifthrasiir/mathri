/-
Choices as selects: `select c a b` is the operation of `c/prelude.h` (`Mathri.IR.Prims`) that chooses
between `a` and `b`, both computed. A select on a comparison takes its operands; the larger or the
smaller of two numbers, a value or its negation, a choice on a word's parity, and a choice between
0 and 1 or all ones have forms of their own, shorter on x86.
-/
module

public import Mathri.Emit.Lower.Env
public import Mathri.IR.Prims
import Mathri.F32.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Emit.Lower

open Mathri.IR FloatLib.Floats

variable {Γ : List Ty}

/-- The argument tuples of an operation. -/
abbrev args1 {s : Ty} (x : Exp Γ s) : Exp Γ (.tup [s]) := .tcons x .tnil
abbrev args2 {s t : Ty} (x : Exp Γ s) (y : Exp Γ t) : Exp Γ (.tup [s, t]) := .tcons x (args1 y)
abbrev args3 {s t u : Ty} (x : Exp Γ s) (y : Exp Γ t) (z : Exp Γ u) : Exp Γ (.tup [s, t, u]) :=
  .tcons x (args2 y z)
abbrev args4 {s t u v : Ty} (x : Exp Γ s) (y : Exp Γ t) (z : Exp Γ u) (w : Exp Γ v) :
    Exp Γ (.tup [s, t, u, v]) := .tcons x (args3 y z w)

theorem neg_neg_f (x : Binary32) : - -x = x := by
  rw [← ExecFloat.Binary.toModel_inj, ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_neg,
    Formats.BinaryInterchange.Model.neg_neg]

theorem neg_neg_d (x : Binary64) : - -x = x := by
  rw [← ExecFloat.Binary.toModel_inj, ExecFloat.Binary.toModel_neg, ExecFloat.Binary.toModel_neg,
    Formats.BinaryInterchange.Model.neg_neg]

theorem ST.neg_neg : (s : ST) → (x : s.ty.denote) → s.neg (s.neg x) = x
  | .f, x => neg_neg_f x
  | .d, x => neg_neg_d x
  | .w32, _ => rfl
  | .w64, _ => rfl

/-- Whether an expression is a variable. -/
def isVar {t : Ty} : Exp Γ t → Bool
  | .var _ => true
  | _ => false

/-- Whether an expression is a variable or a constant: repeating it costs nothing. -/
def isAtomE {t : Ty} : Exp Γ t → Bool
  | .var _ | .word _ | .f32 _ | .f64 _ | .ofBits (.word _) | .ofBits64 (.word _) => true
  | _ => false

/-- Whether `a` is `-b`, `b` a variable. -/
def isNeg {t : Ty} (a b : Exp Γ t) : Bool :=
  match a with
  | .neg x => isVar x && same x b
  | .neg64 x => isVar x && same x b
  | _ => false

theorem isNeg_spec (s : ST) {a b : Exp Γ s.ty} (h : isNeg a b = true) (m : Mode)
    (pool : Nat → Binary32) (ρ : Env Γ) : a.evalM m pool ρ = s.neg (b.evalM m pool ρ) := by
  cases s <;> cases a <;> simp only [isNeg, Bool.and_eq_true, Bool.false_eq_true] at h <;>
    rw [← eq_of_same _ _ h.2] <;> rfl

/-- Whether a word is the constant `k`. -/
def isW {n : Nat} (k : Nat) (a : Exp Γ (.bv n)) : Bool :=
  match a with
  | .word w => w.toNat == k
  | _ => false

theorem isW_spec {n k : Nat} {a : Exp Γ (.bv n)} (h : isW k a = true) (m : Mode)
    (pool : Nat → Binary32) (ρ : Env Γ) : a.evalM m pool ρ = BitVec.ofNat n k := by
  cases a <;> simp only [isW, beq_iff_eq, Bool.false_eq_true] at h
  subst h
  exact (BitVec.ofNat_toNat ..).symm ▸ (by simp [Exp.evalM])

/-! ## Conditions -/

/-- A condition as the selects see it. -/
inductive View (Γ : List Ty) where
  | cmp (k : CmpK) (x y : Exp Γ k.ty)
  /-- The sign bit of the word is clear. -/
  | pos (k : WK) (x : Exp Γ (.bv k.bits))
  | even (k : WK) (x : Exp Γ (.bv k.bits))
  | other (c : Exp Γ .bool)

/-- The truth of a condition. -/
def View.sem (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) : View Γ → Bool
  | .cmp k x y => k.sem (x.evalM m pool ρ) (y.evalM m pool ρ)
  | .pos k x => posW k (x.evalM m pool ρ)
  | .even k x => evenW k (x.evalM m pool ρ)
  | .other c => c.evalM m pool ρ

def View.hasFail : View Γ → Bool
  | .cmp _ x y => x.hasFail || y.hasFail
  | .pos _ x | .even _ x => x.hasFail
  | .other c => c.hasFail

/-- `x < y` on words of a width with selects. -/
def ultV (k : WK) (x y : Exp Γ (.bv k.bits)) : View Γ :=
  if isW (2 ^ (k.bits - 1)) y then .pos k x else
    match k, x, y with
    | .w32, x, y => .cmp .lt32 x y
    | .w64, x, y => .cmp .lt64 x y

theorem ultV_sem (k : WK) (x y : Exp Γ (.bv k.bits)) (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (ultV k x y).sem m pool ρ = decide ((x.evalM m pool ρ).toNat < (y.evalM m pool ρ).toNat) := by
  unfold ultV
  split
  · rename_i h
    rw [isW_spec h]
    cases k <;> rfl
  · cases k <;> rfl

theorem ultV_hasFail (k : WK) (x y : Exp Γ (.bv k.bits)) (hx : x.hasFail = false)
    (hy : y.hasFail = false) : (ultV k x y).hasFail = false := by
  unfold ultV; split
  · exact hx
  · cases k <;> simp [View.hasFail, hx, hy]

/-- `x` in `x & 1`, `x` a variable. -/
def evenOf {n : Nat} (e : Exp Γ (.bv n)) : Option (Exp Γ (.bv n)) :=
  match e with
  | .and x y => match y with
    | .word w => if w = 1#n && isVar x then some x else none
    | _ => none
  | _ => none

/-- `x = y` on words of a width with selects. -/
def eqV (k : WK) (x y : Exp Γ (.bv k.bits)) : View Γ :=
  match if isW 0 y then evenOf x else none with
  | some x => .even k x
  | none =>
    match k, x, y with
    | .w32, x, y => .cmp .eq32 x y
    | .w64, x, y => .cmp .eq64 x y

theorem evenOf_spec {n : Nat} {x x' : Exp Γ (.bv n)} (h : evenOf x = some x') :
    x = .and x' (.word 1#n) := by
  cases x with
  | and a b => cases b with
    | word w =>
      simp only [evenOf] at h
      split at h
      · rename_i hw
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hw
        cases h; rw [hw.1]
      · cases h
    | _ => simp [evenOf] at h
  | _ => simp [evenOf] at h

theorem eqV_sem (k : WK) (x y : Exp Γ (.bv k.bits)) (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (eqV k x y).sem m pool ρ = decide (x.evalM m pool ρ = y.evalM m pool ρ) := by
  unfold eqV
  split
  · rename_i x' h
    split at h
    · rename_i hy
      rw [isW_spec hy, evenOf_spec h]
      rfl
    · cases h
  · cases k <;> rfl

theorem eqV_hasFail (k : WK) (x y : Exp Γ (.bv k.bits)) (hx : x.hasFail = false)
    (hy : y.hasFail = false) : (eqV k x y).hasFail = false := by
  unfold eqV
  split
  · rename_i x' h
    split at h
    · rw [evenOf_spec h] at hx
      simpa [Exp.hasFail, View.hasFail] using hx
    · cases h
  · cases k <;> simp [View.hasFail, hx, hy]

/-- The words of width `n`, if they have selects. -/
def _root_.Mathri.IR.WK.of? (n : Nat) : Option { k : WK // k.bits = n } :=
  if h : n = 32 then some ⟨.w32, h.symm⟩ else if h : n = 64 then some ⟨.w64, h.symm⟩ else none

/-- A condition as a comparison, if it is one. -/
def view (c : Exp Γ .bool) : View Γ :=
  match c with
  | .lt x y => .cmp .ltf x y
  | .lt64 x y => .cmp .ltd x y
  | @Exp.ult _ n x y => match WK.of? n with
    | some ⟨k, h⟩ => by subst h; exact ultV k x y
    | none => .other (.ult x y)
  | @Exp.eq _ n x y => match WK.of? n with
    | some ⟨k, h⟩ => by subst h; exact eqV k x y
    | none => .other (.eq x y)
  | c => .other c

theorem view_sem (c : Exp Γ .bool) (m : Mode) (pool : Nat → Binary32) (ρ : Env Γ) :
    (view c).sem m pool ρ = c.evalM m pool ρ := by
  unfold view
  split
  · rfl
  · rfl
  · split
    · rename_i k h _; subst h; exact ultV_sem k _ _ m pool ρ
    · rfl
  · split
    · rename_i k h _; subst h; exact eqV_sem k _ _ m pool ρ
    · rfl
  · rfl

theorem view_hasFail (c : Exp Γ .bool) (hc : c.hasFail = false) : (view c).hasFail = false := by
  unfold view
  split
  · exact hc
  · exact hc
  · split
    · rename_i k h _; subst h
      simp only [Exp.hasFail, Bool.or_eq_false_iff] at hc
      exact ultV_hasFail k _ _ hc.1 hc.2
    · exact hc
  · split
    · rename_i k h _; subst h
      simp only [Exp.hasFail, Bool.or_eq_false_iff] at hc
      exact eqV_hasFail k _ _ hc.1 hc.2
    · exact hc
  · exact hc

/-! ## The select of two values -/

/-- `e` chooses between `a` and `b` on what `v` means, and does not fail. -/
def Picks {t : Ty} (v : View Γ) (a b e : Exp Γ t) : Prop :=
  (∀ m pool ρ, e.evalM m pool ρ = if v.sem m pool ρ then a.evalM m pool ρ else b.evalM m pool ρ) ∧
    (v.hasFail = false → a.hasFail = false → b.hasFail = false → e.hasFail = false)

/-- The larger or the smaller of two numbers. -/
def minMax : (s : ST) → (k : CmpK) → (x y : Exp Γ k.ty) → (a b : Exp Γ s.ty) → Option (Exp Γ s.ty)
  | .f, .ltf, x, y, a, b =>
    if same a y && same b x then some (.prim Prim.maxf (args2 x y))
    else if same a x && same b y then some (.prim Prim.minf (args2 x y)) else none
  | .d, .ltd, x, y, a, b =>
    if same a y && same b x then some (.prim Prim.maxd (args2 x y))
    else if same a x && same b y then some (.prim Prim.mind (args2 x y)) else none
  | _, _, _, _, _, _ => none

theorem minMax_spec (s : ST) (k : CmpK) (x y : Exp Γ k.ty) (a b e : Exp Γ s.ty)
    (h : minMax s k x y a b = some e) : Picks (.cmp k x y) a b e := by
  unfold minMax at h
  split at h <;> try cases h
  all_goals
    split at h
    · rename_i hs
      simp only [Bool.and_eq_true] at hs
      cases h
      rw [eq_of_same _ _ hs.1, eq_of_same _ _ hs.2]
      refine ⟨fun m pool ρ => ?_, fun _ ha hb => by simp [Exp.hasFail, ha, hb]⟩
      simp only [Exp.evalM, View.sem, CmpK.sem, decide_eq_true_eq, Prim.maxf, Prim.maxd]
    · split at h
      · rename_i hs
        simp only [Bool.and_eq_true] at hs
        cases h
        rw [eq_of_same _ _ hs.1, eq_of_same _ _ hs.2]
        refine ⟨fun m pool ρ => ?_, fun _ ha hb => by simp [Exp.hasFail, ha, hb]⟩
        simp only [Exp.evalM, View.sem, CmpK.sem, decide_eq_true_eq, Prim.minf, Prim.mind]
      · cases h

/-- The choice on the condition `v`, as a select. -/
def selV (s : ST) (v : View Γ) (a b : Exp Γ s.ty) : Exp Γ s.ty :=
  match v with
  | .cmp k x y => match minMax s k x y a b with
    | some e => e
    | none =>
      if isNeg a b || isNeg b a then .prim (Prim.negIf s k) (args3 x y b)
      else .prim (Prim.selCmp s k) (args4 x y a b)
  | .pos k x =>
      if isNeg a b || isNeg b a then .prim (Prim.xsgn s k) (args2 a x)
      else .prim (Prim.selPos s k) (args3 x a b)
  | .even k x => .prim (Prim.selEven s k) (args3 x a b)
  | .other c => .prim (Prim.sel s) (args3 c a b)

/-- Two values that `isNeg` relates are each the negation of the other. -/
theorem neg_pair (s : ST) {a b : Exp Γ s.ty} (h : (isNeg a b || isNeg b a) = true) (m : Mode)
    (pool : Nat → Binary32) (ρ : Env Γ) :
    a.evalM m pool ρ = s.neg (b.evalM m pool ρ) ∧ b.evalM m pool ρ = s.neg (a.evalM m pool ρ) := by
  rcases Bool.or_eq_true_iff.1 h with h | h
  · rw [isNeg_spec s h, ST.neg_neg]; exact ⟨rfl, rfl⟩
  · rw [isNeg_spec s h, ST.neg_neg]; exact ⟨rfl, rfl⟩

theorem selV_spec (s : ST) (v : View Γ) (a b : Exp Γ s.ty) : Picks v a b (selV s v a b) := by
  unfold selV
  split
  · split
    · rename_i h; exact minMax_spec _ _ _ _ _ _ _ h
    · split
      · rename_i h
        refine ⟨fun m pool ρ => ?_, fun hv ha hb => ?_⟩
        · rw [(neg_pair s h m pool ρ).1]; rfl
        · simp only [View.hasFail, Bool.or_eq_false_iff] at hv; simp [Exp.hasFail, hv, hb]
      · refine ⟨fun m pool ρ => rfl, fun hv ha hb => ?_⟩
        simp only [View.hasFail, Bool.or_eq_false_iff] at hv; simp [Exp.hasFail, hv, ha, hb]
  · split
    · rename_i h
      refine ⟨fun m pool ρ => ?_, fun hv ha hb => ?_⟩
      · rw [(neg_pair s h m pool ρ).2]; rfl
      · simp only [View.hasFail] at hv; simp [Exp.hasFail, hv, ha]
    · refine ⟨fun m pool ρ => rfl, fun hv ha hb => ?_⟩
      simp only [View.hasFail] at hv; simp [Exp.hasFail, hv, ha, hb]
  · refine ⟨fun m pool ρ => rfl, fun hv ha hb => ?_⟩
    simp only [View.hasFail] at hv; simp [Exp.hasFail, hv, ha, hb]
  · refine ⟨fun m pool ρ => rfl, fun hv ha hb => ?_⟩
    simp only [View.hasFail] at hv; simp [Exp.hasFail, hv, ha, hb]

/-- Between 0 and 1 the condition's own value, between 0 and all ones a mask by one subtraction. -/
def constSel (k : WK) (c : Exp Γ .bool) (a b : Exp Γ (.bv k.bits)) : Option (Exp Γ (.bv k.bits)) :=
  if isW 1 a && isW 0 b then some (.prim (Prim.bit k) (args1 c))
  else if isW 0 a && isW 1 b then some (.prim (Prim.nbit k) (args1 c))
  else match k, a, b with
    | .w32, a, b =>
      if isW 0xffffffff a && isW 0 b then some (.prim Prim.mask (args1 c))
      else if isW 0 a && isW 0xffffffff b then some (.prim Prim.nmask (args1 c)) else none
    | .w64, _, _ => none

theorem constSel_spec (k : WK) (c : Exp Γ .bool) (a b e : Exp Γ (.bv k.bits))
    (h : constSel k c a b = some e) :
    (∀ m pool ρ, e.evalM m pool ρ =
      if c.evalM m pool ρ then a.evalM m pool ρ else b.evalM m pool ρ) ∧
      (c.hasFail = false → e.hasFail = false) := by
  unfold constSel at h
  split at h
  · rename_i hs
    simp only [Bool.and_eq_true] at hs
    cases h
    exact ⟨fun m pool ρ => by rw [isW_spec hs.1, isW_spec hs.2]; rfl, fun hc => by simp [Exp.hasFail, hc]⟩
  · split at h
    · rename_i hs
      simp only [Bool.and_eq_true] at hs
      cases h
      exact ⟨fun m pool ρ => by rw [isW_spec hs.1, isW_spec hs.2]; rfl, fun hc => by simp [Exp.hasFail, hc]⟩
    · split at h
      · split at h
        · rename_i hs
          simp only [Bool.and_eq_true] at hs
          cases h
          exact ⟨fun m pool ρ => by rw [isW_spec hs.1, isW_spec hs.2]; rfl, fun hc => by simp [Exp.hasFail, hc]⟩
        · split at h
          · rename_i hs
            simp only [Bool.and_eq_true] at hs
            cases h
            exact ⟨fun m pool ρ => by rw [isW_spec hs.1, isW_spec hs.2]; rfl, fun hc => by simp [Exp.hasFail, hc]⟩
          · cases h
      · cases h

/-- The choice `c ? a : b` as a select, where the type has one. -/
def select {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) : Exp Γ t :=
  if same a b then a else
  match t, a, b with
  | .f32, a, b => selV .f (view c) a b
  | .f64, a, b => selV .d (view c) a b
  | .bv 32, a, b => (constSel .w32 c a b).getD (selV .w32 (view c) a b)
  | .bv 64, a, b => (constSel .w64 c a b).getD (selV .w64 (view c) a b)
  | _, a, b => .ite c a b

/-- **A select chooses as `ite` does**, and does not fail if nothing in it does. -/
theorem select_spec {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) :
    (∀ m pool ρ, (select c a b).evalM m pool ρ =
      if c.evalM m pool ρ then a.evalM m pool ρ else b.evalM m pool ρ) ∧
      (c.hasFail = false → a.hasFail = false → b.hasFail = false → (select c a b).hasFail = false) := by
  have key (s : ST) (a b : Exp Γ s.ty) :
      (∀ m pool ρ, (selV s (view c) a b).evalM m pool ρ =
        if c.evalM m pool ρ then a.evalM m pool ρ else b.evalM m pool ρ) ∧
      (c.hasFail = false → a.hasFail = false → b.hasFail = false →
        (selV s (view c) a b).hasFail = false) := by
    have h := selV_spec s (view c) a b
    exact ⟨fun m pool ρ => by rw [h.1, view_sem], fun hc => h.2 (view_hasFail c hc)⟩
  unfold select
  split
  · rename_i h
    rw [eq_of_same _ _ h]
    exact ⟨fun _ _ _ => by simp, fun _ _ h => h⟩
  · split
    · exact key .f _ _
    · exact key .d _ _
    · cases h : constSel .w32 c _ _ with
      | none => exact key .w32 _ _
      | some e => have := constSel_spec .w32 c _ _ e h; exact ⟨this.1, fun hc _ _ => this.2 hc⟩
    · cases h : constSel .w64 c _ _ with
      | none => exact key .w64 _ _
      | some e => have := constSel_spec .w64 c _ _ e h; exact ⟨this.1, fun hc _ _ => this.2 hc⟩
    · exact ⟨fun _ _ _ => rfl, fun hc ha hb => by simp [Exp.hasFail, hc, ha, hb]⟩

/-- The choice between two values, tuples component by component, their bindings and remarks taken out
of it (`fuel` bounds the depth). -/
def selectT : (fuel : Nat) → {Γ : List Ty} → {t : Ty} → Exp Γ .bool → Exp Γ t → Exp Γ t → Exp Γ t
  | 0, _, _, c, a, b => .ite c a b
  | n + 1, _, _, c, a, b =>
    match a with
    | .let_ nm e a => .let_ nm e (selectT n c.lift a b.lift)
    | .note nt a => .note nt (selectT n c a b)
    | .tnil => .tnil
    | a => match b with
      | .let_ nm e b => .let_ nm e (selectT n c.lift a.lift b)
      | .note nt b => .note nt (selectT n c a b)
      | b => match a with
        | .tcons x a => match b with
          | .tcons y b => .tcons (selectT n c x y) (selectT n c a b)
          | b => .ite c (.tcons x a) b
        | a => select c a b

theorem selectT_spec : ∀ (n : Nat) {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t),
    (∀ m pool ρ, (selectT n c a b).evalM m pool ρ =
      if c.evalM m pool ρ then a.evalM m pool ρ else b.evalM m pool ρ) ∧
      (c.hasFail = false → a.hasFail = false → b.hasFail = false →
        (selectT n c a b).hasFail = false) := by
  intro n
  induction n with
  | zero => intro Γ t c a b; exact ⟨fun _ _ _ => rfl, fun hc ha hb => by simp [selectT, Exp.hasFail, hc, ha, hb]⟩
  | succ n ih =>
    intro Γ t c a b
    unfold selectT
    split
    · rename_i nm e a
      refine ⟨fun m pool ρ => ?_, fun hc ha hb => ?_⟩
      · simp only [Exp.evalM, (ih _ _ _).1, Exp.lift_evalM]
      · simp only [Exp.hasFail, Bool.or_eq_false_iff] at ha ⊢
        exact ⟨ha.1, (ih _ _ _).2 (by rwa [Exp.lift_hasFail]) ha.2 (by rwa [Exp.lift_hasFail])⟩
    · refine ⟨fun m pool ρ => ?_, fun hc ha hb => ?_⟩
      · simp only [Exp.evalM, (ih _ _ _).1]
      · simp only [Exp.hasFail] at ha ⊢; exact (ih _ _ _).2 hc ha hb
    · refine ⟨fun m pool ρ => ?_, fun _ _ _ => rfl⟩
      exact Subsingleton.elim (α := Unit) _ _
    · split
      · refine ⟨fun m pool ρ => ?_, fun hc ha hb => ?_⟩
        · simp only [Exp.evalM, (ih _ _ _).1, Exp.lift_evalM]
        · simp only [Exp.hasFail, Bool.or_eq_false_iff] at hb ⊢
          exact ⟨hb.1, (ih _ _ _).2 (by rwa [Exp.lift_hasFail]) (by rwa [Exp.lift_hasFail]) hb.2⟩
      · refine ⟨fun m pool ρ => ?_, fun hc ha hb => ?_⟩
        · simp only [Exp.evalM, (ih _ _ _).1]
        · simp only [Exp.hasFail] at hb ⊢; exact (ih _ _ _).2 hc ha hb
      · split
        · split
          · refine ⟨fun m pool ρ => ?_, fun hc ha hb => ?_⟩
            · simp only [Exp.evalM, (ih _ _ _).1]; split <;> rfl
            · simp only [Exp.hasFail, Bool.or_eq_false_iff] at ha hb ⊢
              exact ⟨(ih _ _ _).2 hc ha.1 hb.1, (ih _ _ _).2 hc ha.2 hb.2⟩
          · exact ⟨fun _ _ _ => rfl, fun hc ha hb => by
              rw [Exp.hasFail, hc, ha, hb]; rfl⟩
        · exact select_spec c _ _

end Mathri.Emit.Lower
