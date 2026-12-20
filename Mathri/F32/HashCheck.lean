/-
A linear check of a property of every slot of two tables: `allIdx f k K V` walks `K` and `V` in
lockstep with the index, where `(List.range n).all (fun i => f i (K.getD i a) (V.getD i b))`
looks every entry up from the head (quadratic in the kernel). `range_all_of_allIdx` turns the one
into the other, e.g. for the slots of `Mathri.CellPoly.cpHashOK`; `allIdx_append` splits a walk.
-/
module

@[expose] public section

namespace Mathri

/-- `f i (K i) (V i)` for every index `i` from `k` on; `K` and `V` of one length. -/
def allIdx {α β : Type} (f : Nat → α → β → Bool) : Nat → List α → List β → Bool
  | _, [], [] => true
  | k, a :: K, b :: V => f k a b && allIdx f (k + 1) K V
  | _, _, _ => false

theorem allIdx_get {α β : Type} {f : Nat → α → β → Bool} {a : α} {b : β} :
    ∀ (k : Nat) (K : List α) (V : List β), allIdx f k K V = true →
      ∀ i < K.length, f (k + i) (K.getD i a) (V.getD i b) = true
  | _, [], [], _, i, hi => absurd hi (Nat.not_lt_zero i)
  | k, x :: K, y :: V, h, i, hi => by
    simp only [allIdx, Bool.and_eq_true] at h
    cases i with
    | zero => simpa using h.1
    | succ i =>
      have := allIdx_get (a := a) (b := b) (k + 1) K V h.2 i (by simpa using hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using this
  | _, [], _ :: _, h, _, _ => by simp [allIdx] at h
  | _, _ :: _, [], h, _, _ => by simp [allIdx] at h

/-- A walk over two concatenations is the walks over the parts, so that a long one can be split
into modules. -/
theorem allIdx_append {α β : Type} {f : Nat → α → β → Bool} :
    ∀ (k : Nat) (K1 K2 : List α) (V1 V2 : List β), K1.length = V1.length →
      allIdx f k (K1 ++ K2) (V1 ++ V2) = (allIdx f k K1 V1 && allIdx f (k + K1.length) K2 V2)
  | k, [], K2, [], V2, _ => by simp [allIdx]
  | k, a :: K1, K2, b :: V1, V2, h => by
    simp only [List.cons_append, allIdx, List.length_cons, Bool.and_assoc]
    rw [allIdx_append (k + 1) K1 K2 V1 V2 (by simpa using h), Nat.add_assoc, Nat.add_comm 1]
  | _, [], _, _ :: _, _, h => by simp at h
  | _, _ :: _, _, [], _, h => by simp at h

/-- The indexed check from the linear one. -/
theorem range_all_of_allIdx {α β : Type} {f : Nat → α → β → Bool} {a : α} {b : β} {n : Nat}
    {K : List α} {V : List β} (hK : K.length = n) (h : allIdx f 0 K V = true) :
    (List.range n).all (fun i => f i (K.getD i a) (V.getD i b)) = true := by
  rw [List.all_eq_true]
  intro i hi
  rw [List.mem_range] at hi
  simpa using allIdx_get 0 K V h i (hK ▸ hi)

end Mathri
