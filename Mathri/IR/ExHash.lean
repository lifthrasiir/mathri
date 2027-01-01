/-
Exceptions by a perfect hash. A correctly rounded binary32 function returns listed results at its
hard cases: a list `ex` of `(key, value)` words, read first match first (`exLook`). Testing the
keys one after another costs a comparison per key; instead the program reads one slot of a table,
`(key * mul) >>> (32 - bits)`, and compares the key stored there.

The multiplier and the width (`ExHash`) are found outside Lean (`tools/gen/common/exhash.py`) for the known
keys; Lean builds the tables from the list (`ExHash.keys`, `ExHash.vals`) and checks them
(`ExHash.ok`, by `decide`): every key sits in its own slot, and a slot's stored key either hashes
elsewhere or is listed with the stored value. Then the table lookup is the list lookup
(`ExHash.look_eq`), whatever the input. A slot no key hashes to holds the first key, which hashes
to its own slot, so an input never matches it.
-/
module

public import Mathri.IR.Rename

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats

/-- The listed value of `a`: the first pair whose key is `a`. -/
def exLook : List (BitVec 32 × BitVec 32) → BitVec 32 → Option (BitVec 32)
  | [], _ => none
  | (w, y) :: l, a => if a = w then some y else exLook l a

private theorem exLook_some_mem {l : List (BitVec 32 × BitVec 32)} {a y : BitVec 32}
    (h : exLook l a = some y) : ∃ p ∈ l, p.1 = a := by
  induction l with
  | nil => simp [exLook] at h
  | cons p l ih =>
    obtain ⟨w, z⟩ := p
    by_cases hw : a = w
    · exact ⟨(w, z), List.mem_cons_self .., hw.symm⟩
    · simp only [exLook, hw, ↓reduceIte] at h
      obtain ⟨q, hq, e⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem exLook_none {l : List (BitVec 32 × BitVec 32)} {a : BitVec 32} (h : ∀ p ∈ l, p.1 ≠ a) :
    exLook l a = none := by
  cases hl : exLook l a with
  | none => rfl
  | some y =>
    obtain ⟨p, hp, e⟩ := exLook_some_mem hl
    exact absurd e (h p hp)

/-- A perfect hash of 32-bit keys: the slot of `a` is the top `bits` bits of `a * mul`. -/
structure ExHash where
  mul : BitVec 32
  bits : Nat
  deriving Repr

/-- The hash of an empty list (never used). -/
def ExHash.empty : ExHash := ⟨1#32, 1⟩

/-- The number of slots. -/
def ExHash.size (H : ExHash) : Nat := 2 ^ H.bits

/-- The slot of a key. -/
def ExHash.slot (H : ExHash) (a : BitVec 32) : BitVec 32 := (a * H.mul) >>> (32 - H.bits)

/-- The table built from the pairs `ex`: `f p` at the slot of each key (the first pair of a slot
last, so that it stays), `d` elsewhere. -/
def ExHash.fill (H : ExHash) (ex : List (BitVec 32 × BitVec 32)) (f : BitVec 32 × BitVec 32 → BitVec 32)
    (d : BitVec 32) : List (BitVec 32) :=
  ex.foldr (fun p K => K.set (H.slot p.1).toNat (f p)) (List.replicate H.size d)

/-- The keys by slot; a slot no key hashes to holds the first key. -/
def ExHash.keys (H : ExHash) (ex : List (BitVec 32 × BitVec 32)) : List (BitVec 32) :=
  H.fill ex (·.1) (ex.headD (0, 0)).1

/-- The values by slot. -/
def ExHash.vals (H : ExHash) (ex : List (BitVec 32 × BitVec 32)) : List (BitVec 32) :=
  H.fill ex (·.2) 0

/-- **The check**: every key sits in its slot, and a slot's key hashes elsewhere or is listed with
the slot's value. An empty list needs no table. -/
def ExHash.ok (H : ExHash) (ex : List (BitVec 32 × BitVec 32)) : Bool :=
  ex.isEmpty ||
    (decide (0 < H.bits ∧ H.bits ≤ 32) &&
      ex.all (fun p => decide ((H.keys ex).getD (H.slot p.1).toNat 0 = p.1)) &&
      (List.range H.size).all fun i =>
        decide ((H.slot ((H.keys ex).getD i 0)).toNat ≠ i ∨
          exLook ex ((H.keys ex).getD i 0) = some ((H.vals ex).getD i 0)))

theorem ExHash.fill_length (H : ExHash) (ex : List (BitVec 32 × BitVec 32))
    (f : BitVec 32 × BitVec 32 → BitVec 32) (d : BitVec 32) : (H.fill ex f d).length = H.size := by
  unfold ExHash.fill
  induction ex with
  | nil => simp
  | cons p l ih => simp [ih]

theorem ExHash.slot_lt (H : ExHash) (hb : H.bits ≤ 32) (a : BitVec 32) :
    (H.slot a).toNat < H.size := by
  unfold ExHash.slot ExHash.size
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
    ← Nat.pow_add, show H.bits + (32 - H.bits) = 32 by omega]
  exact (a * H.mul).isLt

/-- **The table lookup is the list lookup.** -/
private theorem ExHash.look_eq {H : ExHash} {ex : List (BitVec 32 × BitVec 32)} (hok : H.ok ex = true)
    (hne : ex ≠ []) (a : BitVec 32) :
    (if (H.keys ex).getD (H.slot a).toNat 0 = a then some ((H.vals ex).getD (H.slot a).toNat 0)
      else none) = exLook ex a := by
  have hE : ex.isEmpty = false := by cases ex <;> simp_all
  simp only [ExHash.ok, hE, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hok
  obtain ⟨⟨⟨_, hb⟩, hA⟩, hB⟩ := hok
  split
  · rename_i hk
    have := hB _ (H.slot_lt hb a)
    rw [hk] at this
    exact (this.resolve_left (not_not.2 rfl)).symm
  · rename_i hk
    cases hl : exLook ex a with
    | none => rfl
    | some y =>
      obtain ⟨p, hp, e⟩ := exLook_some_mem hl
      subst e
      exact absurd (hA p hp) hk

/-- Whether the list goes by the hash: eight keys or more (a shorter list is tested key by key),
and a table that checks. -/
def ExHash.use (H : ExHash) (ex : List (BitVec 32 × BitVec 32)) : Bool := 8 ≤ ex.length && H.ok ex

theorem ExHash.use_ok {H : ExHash} {ex : List (BitVec 32 × BitVec 32)} (h : H.use ex = true) :
    H.ok ex = true :=
  by simp only [ExHash.use, Bool.and_eq_true] at h; exact h.2

/-- `hit` on the value listed for the key at `key` (bound at variable 0), or `miss`: the slot, the
key stored there, and the value. -/
def exHashIR {Γ : List Ty} {t : Ty} (H : ExHash) (ex : List (BitVec 32 × BitVec 32))
    (key : Var Γ .u32) (hit : Exp (.u32 :: Γ) t) (miss : Exp Γ t) : Exp Γ t :=
  match ex with
  | [] => miss
  | _ :: _ =>
    .let_ "" (.shr (.imul (.var key) (.word H.mul)) (32 - H.bits))
      (.ite (.eq (.table "" (H.keys ex) (v# 0)) (.var key.succ))
        (.let_ "" (.table "" (H.vals ex) (v# 0)) (hit.rename (Ren.ext Var.succ)))
        miss.lift)

theorem exHashIR_evalP (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} {H : ExHash}
    {ex : List (BitVec 32 × BitVec 32)} (hok : H.ok ex = true) (key : Var Γ .u32)
    (hit : Exp (.u32 :: Γ) t) (miss : Exp Γ t) (ρ : Env Γ) :
    (exHashIR H ex key hit miss).evalP pool ρ =
      match exLook ex (ρ.get key) with
      | some y => hit.evalP pool (.cons y ρ)
      | none => miss.evalP pool ρ := by
  cases ex with
  | nil => rfl
  | cons p l =>
    have hb : H.bits ≤ 32 := by
      simp only [ExHash.ok, List.isEmpty_cons, Bool.false_or, Bool.and_eq_true,
        decide_eq_true_eq] at hok
      exact hok.1.1.2
    have hlt := H.slot_lt hb (ρ.get key)
    have hK := H.fill_length (p :: l) (·.1) ((p :: l).headD (0, 0)).1
    have hV := H.fill_length (p :: l) (·.2) 0
    have hs : (ρ.get key * H.mul) >>> (32 - H.bits) = H.slot (ρ.get key) := rfl
    rw [← H.look_eq hok (List.cons_ne_nil _ _)]
    simp only [exHashIR, Exp.evalP, Env.get, hs, ExHash.keys, ExHash.vals, hK, hV,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
    by_cases hk : (H.fill (p :: l) (·.1) ((p :: l).headD (0, 0)).1).getD (H.slot (ρ.get key)).toNat 0 =
        ρ.get key
    · simp only [hk, ↓reduceIte]
      refine hit.rename_evalP pool (Ren.ext Var.succ) (.cons _ ρ) _ ?_
      intro _ v
      cases v <;> rfl
    · simp only [hk, ↓reduceIte]
      exact miss.lift_evalP pool _ ρ

end Mathri.IR
