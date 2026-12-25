/-
A cheaper check of the exceptions' tables (`Mathri.CellPoly.cpHashOK`), for lists of a hundred pairs and
more: no two keys in one slot (`cpHashNodup`). `cpHashOK` builds the tables once for each of their slots, which
took the kernel over 8 GB for 160 pairs in 1024 slots. As `Mathri.IR.ExHash.okNodup` for `ExHash.ok`.
-/
module

public import Mathri.F32.CellPoly

@[expose] public section

namespace Mathri.CellPoly

open Mathri.IR

/-- The slot of a listed pair. -/
def cpSlot (H : ExHash) (p : Nat × Nat) : ℕ := (H.slot (BitVec.ofNat 32 p.1)).toNat

/-- The check: a valid width, the words fit, and no two keys in one slot. -/
def cpHashNodup (H : ExHash) (E : List (Nat × Nat)) : Bool :=
  decide (0 < H.bits ∧ H.bits ≤ 32) && E.all (fun p => decide (p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 64)) &&
    !E.isEmpty && decide (E.map (cpSlot H)).Nodup

private theorem cpLook_find (l : List (Nat × Nat)) (a : BitVec 32) :
    cpLook l a = (l.find? fun p => decide (a = BitVec.ofNat 32 p.1)).map (·.2) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    by_cases h : a = BitVec.ofNat 32 p.1
    · simp [cpLook, h]
    · simp [cpLook, h, ih]

private theorem fill_getD {n : ℕ} (H : ExHash) (E : List (Nat × Nat)) (f : Nat × Nat → BitVec n)
    (d : BitVec n) {i : ℕ} (hi : i < H.size) :
    (E.foldr (fun p K => K.set (cpSlot H p) (f p)) (List.replicate H.size d)).length = H.size ∧
    (E.foldr (fun p K => K.set (cpSlot H p) (f p)) (List.replicate H.size d)).getD i 0 =
      ((E.find? fun p => decide (cpSlot H p = i)).map f).getD d := by
  induction E with
  | nil => simp [hi]
  | cons p l ih =>
    obtain ⟨hl, ih⟩ := ih
    rw [List.foldr_cons, List.find?_cons]
    refine ⟨by rw [List.length_set, hl], ?_⟩
    by_cases h : cpSlot H p = i
    · subst h
      simp [List.getD_eq_getElem?_getD, hl, hi]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_set, h, ↓reduceIte] at ih ⊢
      simpa using ih

/-- **No two keys in one slot** makes the tables right. -/
theorem cpHashOK_of_nodup {H : ExHash} {E : List (Nat × Nat)} (h : cpHashNodup H E = true) :
    cpHashOK H E = true := by
  simp only [cpHashNodup, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb, hfit⟩, hE⟩, hn⟩ := h
  have inj : ∀ p ∈ E, ∀ q ∈ E, cpSlot H p = cpSlot H q → p = q := List.inj_on_of_nodup_map hn
  cases E with
  | nil => simp at hE
  | cons p0 l =>
  set E := p0 :: l with hEd
  have hfind : ∀ i, ∀ q, (E.find? fun p => decide (cpSlot H p = i)) = some q →
      q ∈ E ∧ cpSlot H q = i := fun i q hq =>
    ⟨List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq⟩
  have hK : ∀ i < H.size, (cpKeys H E).getD i 0 =
      ((E.find? fun p => decide (cpSlot H p = i)).map fun p => BitVec.ofNat 32 p.1).getD
        (BitVec.ofNat 32 p0.1) := fun i hi => (fill_getD H E _ _ hi).2
  have hV : ∀ i < H.size, (cpVals H E).getD i 0 =
      ((E.find? fun p => decide (cpSlot H p = i)).map fun p => BitVec.ofNat 64 p.2).getD 0 :=
    fun i hi => (fill_getD H E _ _ hi).2
  unfold cpHashOK
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hb, fun p hp => ?_⟩, fun p hp => ?_⟩, fun i hi => ?_⟩
  · have := List.all_eq_true.1 hfit p hp; simpa using this
  · rw [hK _ (H.slot_lt hb.2 _)]
    cases hq : E.find? fun q => decide (cpSlot H q = (H.slot (BitVec.ofNat 32 p.1)).toNat) with
    | none =>
      have := List.find?_eq_none.1 hq p hp
      simp [cpSlot] at this
    | some q =>
      obtain ⟨hq1, hq2⟩ := hfind _ q hq
      simp [inj q hq1 p hp hq2]
  · rw [hK i hi, hV i hi]
    cases hq : E.find? fun q => decide (cpSlot H q = i) with
    | none =>
      refine .inl fun e => ?_
      have := List.find?_eq_none.1 hq p0 (List.mem_cons_self ..)
      simp only [Option.map_none, Option.getD_none] at e
      simp [cpSlot, e] at this
    | some q =>
      obtain ⟨hq1, hq2⟩ := hfind _ q hq
      refine .inr ?_
      simp only [Option.map_some, Option.getD_some, cpLook_find]
      cases hr : E.find? fun r => decide (BitVec.ofNat 32 q.1 = BitVec.ofNat 32 r.1) with
      | none =>
        have := List.find?_eq_none.1 hr q hq1
        simp at this
      | some r =>
        have hr1 := List.mem_of_find?_eq_some hr
        have hr2 : BitVec.ofNat 32 q.1 = BitVec.ofNat 32 r.1 := by simpa using List.find?_some hr
        rw [inj r hr1 q hq1 (by unfold cpSlot; rw [hr2])]
        rfl

end Mathri.CellPoly
