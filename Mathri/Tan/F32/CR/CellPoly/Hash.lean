/-
The check of a perfect hash's tables (`Mathri.CellPoly.cpHashOK`) in linear time, for tables
given as literals `K`, `V` (with `cpKeys H E = K`, `cpVals H E = V` proved apart): the kernel
walks `K` and `V` once (`cpHashLin`, `cpSubWalk`) instead of indexing them at every slot, which
with 2048 slots exceeds the memory cap.
-/
module

public import Mathri.F32.CellPoly

@[expose] public section

namespace Mathri.CellPoly

open Mathri.IR

/-- Whether the list `P` is a sublist of `L` (`P` in the order of `L`), by one walk. -/
def cpSubWalk {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: P, q :: L => if p = q then cpSubWalk P L else cpSubWalk (p :: P) L

theorem cpSubWalk_mem {α : Type} [DecidableEq α] :
    ∀ {P L : List α}, cpSubWalk P L = true → ∀ x ∈ P, x ∈ L
  | [], _, _, x, hx => absurd hx List.not_mem_nil
  | _ :: _, [], h, _, _ => by simp [cpSubWalk] at h
  | p :: P, q :: L, h, x, hx => by
    unfold cpSubWalk at h
    by_cases e : p = q
    · simp only [e, ↓reduceIte] at h
      rcases List.mem_cons.1 hx with hx | hx
      · rw [hx, e]; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (cpSubWalk_mem h x hx)
    · simp only [e, ↓reduceIte] at h
      exact List.mem_cons_of_mem _ (cpSubWalk_mem h x hx)

/-- `cpHashOK` on the literal tables `K`, `V`, by one pass over each; `P` lists every key with
its slot, in the order of the slots. -/
def cpHashLin (H : ExHash) (E : List (Nat × Nat)) (K : List (BitVec 32)) (V : List (BitVec 64))
    (P : List (BitVec 32 × Nat)) : Bool :=
  decide (0 < H.bits ∧ H.bits ≤ 32) && E.all (fun p => decide (p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 64)) &&
    decide (K.length = H.size) && decide (V.length = H.size) &&
    E.all (fun p => P.elem (BitVec.ofNat 32 p.1, (H.slot (BitVec.ofNat 32 p.1)).toNat)) &&
    cpSubWalk P K.zipIdx &&
    (K.zip V).zipIdx.all fun q =>
      decide ((H.slot q.1.1).toNat ≠ q.2 ∨ (cpLook E q.1.1).map (BitVec.ofNat 64) = some q.1.2)

theorem cpHashOK_of_lin {H : ExHash} {E : List (Nat × Nat)} {K : List (BitVec 32)}
    {V : List (BitVec 64)} {P : List (BitVec 32 × Nat)} (hK : cpKeys H E = K)
    (hV : cpVals H E = V) (h : cpHashLin H E K V P = true) : cpHashOK H E = true := by
  unfold cpHashLin at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.elem_eq_mem] at h
  obtain ⟨⟨⟨⟨⟨⟨h0, h1⟩, hKl⟩, hVl⟩, hC⟩, hW⟩, hD⟩ := h
  unfold cpHashOK
  rw [hK, hV]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨h0, h1⟩, fun p hp => ?_⟩, fun i hi => ?_⟩
  · have hm := List.mem_zipIdx_iff_getElem?.1 (cpSubWalk_mem hW _ (hC p hp))
    rw [List.getD_eq_getElem?_getD, hm]
    rfl
  · rw [List.mem_range] at hi
    have hiK : i < K.length := by rw [hKl]; exact hi
    have hiV : i < V.length := by rw [hVl]; exact hi
    have hz : (K.zip V)[i]? = some (K[i], V[i]) :=
      List.getElem?_zip_eq_some.2 ⟨List.getElem?_eq_getElem hiK, List.getElem?_eq_getElem hiV⟩
    have hq := hD ((K[i], V[i]), i) (List.mem_zipIdx_iff_getElem?.2 hz)
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiK,
      List.getElem?_eq_getElem hiV]
    exact hq

end Mathri.CellPoly
