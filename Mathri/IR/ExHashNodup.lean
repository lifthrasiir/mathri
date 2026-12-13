/-
A cheaper check of a perfect hash (`Mathri.IR.ExHash`): when the keys' slots are pairwise distinct,
the tables check (`ExHash.ok_of_nodup`). Deciding `ExHash.ok` builds the tables in the kernel, which
costs minutes and gigabytes at 1024 slots; the slots of the keys cost one product each.
-/
module

public import Mathri.IR.ExHash

@[expose] public section

namespace Mathri.IR

/-- The slots of the keys, in order. -/
def ExHash.slots (H : ExHash) (ex : List (BitVec 32 × BitVec 32)) : List ℕ :=
  ex.map fun p => (H.slot p.1).toNat

/-- The check: a valid width, and no two keys in one slot. -/
def ExHash.okNodup (H : ExHash) (ex : List (BitVec 32 × BitVec 32)) : Bool :=
  decide (0 < H.bits ∧ H.bits ≤ 32) && decide (H.slots ex).Nodup

private theorem exLook_find (l : List (BitVec 32 × BitVec 32)) (a : BitVec 32) :
    exLook l a = (l.find? fun p => decide (p.1 = a)).map (·.2) := by
  induction l with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨w, y⟩ := p
    by_cases h : a = w
    · subst h; simp [exLook]
    · simp [exLook, h, ih, Ne.symm h]

private theorem ExHash.fill_getD (H : ExHash) (ex : List (BitVec 32 × BitVec 32))
    (f : BitVec 32 × BitVec 32 → BitVec 32) (d : BitVec 32) {i : ℕ} (hi : i < H.size) :
    (H.fill ex f d).getD i 0 =
      ((ex.find? fun p => decide ((H.slot p.1).toNat = i)).map f).getD d := by
  induction ex with
  | nil => simp [ExHash.fill, hi]
  | cons p l ih =>
    have hl : (H.fill l f d).length = H.size := H.fill_length l f d
    change ((H.fill l f d).set (H.slot p.1).toNat (f p)).getD i 0 = _
    rw [List.find?_cons]
    by_cases h : (H.slot p.1).toNat = i
    · subst h
      simp [List.getD_eq_getElem?_getD, hl, hi]
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_set, h, ↓reduceIte] at ih ⊢
      exact ih

private theorem ExHash.ok_of_nodup {H : ExHash} {ex : List (BitVec 32 × BitVec 32)}
    (h : H.okNodup ex = true) : H.ok ex = true := by
  simp only [ExHash.okNodup, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hb0, hb⟩, hn⟩ := h
  have inj : ∀ p ∈ ex, ∀ q ∈ ex, (H.slot p.1).toNat = (H.slot q.1).toNat → p = q :=
    List.inj_on_of_nodup_map hn
  cases ex with
  | nil => rfl
  | cons p0 l =>
  set ex := p0 :: l with hex
  -- the first pair of a slot
  have hfind : ∀ i, ∀ q, (ex.find? fun p => decide ((H.slot p.1).toNat = i)) = some q →
      q ∈ ex ∧ (H.slot q.1).toNat = i := fun i q hq =>
    ⟨List.mem_of_find?_eq_some hq, by simpa using List.find?_some hq⟩
  have hK : ∀ i < H.size, (H.keys ex).getD i 0 =
      ((ex.find? fun p => decide ((H.slot p.1).toNat = i)).map (·.1)).getD p0.1 :=
    fun i hi => H.fill_getD ex _ _ hi
  have hV : ∀ i < H.size, (H.vals ex).getD i 0 =
      ((ex.find? fun p => decide ((H.slot p.1).toNat = i)).map (·.2)).getD 0 :=
    fun i hi => H.fill_getD ex _ _ hi
  have hE : ex.isEmpty = false := rfl
  unfold ExHash.ok
  rw [hE, Bool.false_or]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨⟨hb0, hb⟩, fun p hp => ?_⟩, fun i hi => ?_⟩
  · rw [hK _ (H.slot_lt hb p.1)]
    cases hq : ex.find? fun q => decide ((H.slot q.1).toNat = (H.slot p.1).toNat) with
    | none =>
      exact absurd hq (by simpa using (⟨p, hp, rfl⟩ : ∃ q ∈ ex, (H.slot q.1).toNat = (H.slot p.1).toNat))
    | some q =>
      obtain ⟨hq1, hq2⟩ := hfind _ q hq
      simp [inj q hq1 p hp hq2]
  · rw [hK i hi, hV i hi]
    cases hq : ex.find? fun q => decide ((H.slot q.1).toNat = i) with
    | none =>
      refine .inl fun e => ?_
      have := List.find?_eq_none.1 hq p0 (List.mem_cons_self ..)
      simp only [Option.map_none, Option.getD_none] at e
      simp [e] at this
    | some q =>
      obtain ⟨hq1, hq2⟩ := hfind _ q hq
      refine .inr ?_
      simp only [Option.map_some, Option.getD_some, exLook_find]
      cases hr : ex.find? fun r => decide (r.1 = q.1) with
      | none =>
        have := List.find?_eq_none.1 hr q hq1
        simp at this
      | some r =>
        have hr1 := List.mem_of_find?_eq_some hr
        have hr2 : r.1 = q.1 := by simpa using List.find?_some hr
        rw [inj r hr1 q hq1 (by rw [hr2])]
        rfl

theorem ExHash.use_of_nodup {H : ExHash} {ex : List (BitVec 32 × BitVec 32)} (h8 : 8 ≤ ex.length)
    (h : H.okNodup ex = true) : H.use ex = true := by
  simp only [ExHash.use, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨h8, ExHash.ok_of_nodup h⟩

end Mathri.IR
