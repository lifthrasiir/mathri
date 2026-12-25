/-
What every CellPoly program shares (docs/cellpoly.md): a binary32 function whose binary64 result
lies in the cell of `f(x)` on the 25-bit grid (`Mathri.F32.g25`) rounds like `f(x)` in every mode.

* The exceptions: inputs whose result is `rnd(z)` for a listed binary64 `z`, read through a perfect
  hash (`cpHashOK`, `cpHash_look`), as MathriIR (`cpExcIR`) and as a model (`cpExc`).
* The rational checks of a generated instance: `cpInCell` (an exception's `z` strictly inside a
  cell), `cpInCellM` (a hard input's result, possibly on the end of the cell that rounds like the
  interior in the mode), `cpExcOK`, `cpHardOK`, `cpNonInt`; and what they mean (`…_spec`).
* `isRound_of_cell`: a positive binary64 in the cell of a positive `v` rounds like `v`.
-/
module

public import Mathri.F32.Cell
public import Mathri.F64.Mode
public import Mathri.F64.ModeRound
public import Mathri.IR.ExHash

@[expose] public section

namespace Mathri.CellPoly

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The exceptions, by a perfect hash -/

/-- The exceptions in the mode `m`: `rnd(z)` for the first pair `(w, z)` of `E` with `w = ux`,
`k` when there is none. -/
def cpExc (m : Mode) (E : List (Nat × Nat)) (ux : BitVec 32) (k : Binary32) : Binary32 :=
  E.foldr (fun p acc => if ux = BitVec.ofNat 32 p.1 then rndM m (f64w p.2) else acc) k

/-! ## The exceptions by a perfect hash

The program reads the exceptions from two tables indexed by the slot of the input's word under a
perfect hash `H` (`Mathri.IR.ExHash`, found by `tools/exhash.py`): the key stored there, and the
word of its binary64 `z`. `cpHashOK` checks the tables against the list, as `ExHash.ok` does for
binary32 values: then the lookup is the list's (`cpHash_look`). -/

/-- The `z` listed for the word `a`: that of the first pair whose key is `a`. -/
def cpLook : List (Nat × Nat) → BitVec 32 → Option Nat
  | [], _ => none
  | p :: l, a => if a = BitVec.ofNat 32 p.1 then some p.2 else cpLook l a

/-- The keys by slot; a slot no key hashes to holds the first key, which hashes to its own. -/
def cpKeys (H : ExHash) (E : List (Nat × Nat)) : List (BitVec 32) :=
  E.foldr (fun p K => K.set (H.slot (BitVec.ofNat 32 p.1)).toNat (BitVec.ofNat 32 p.1))
    (List.replicate H.size (BitVec.ofNat 32 (E.headD (0, 0)).1))

/-- The words of the `z` by slot (the first pair of a slot last, so that it stays). -/
def cpVals (H : ExHash) (E : List (Nat × Nat)) : List (BitVec 64) :=
  E.foldr (fun p V => V.set (H.slot (BitVec.ofNat 32 p.1)).toNat (BitVec.ofNat 64 p.2))
    (List.replicate H.size 0)

/-- **The check of the tables**: every key sits in its slot, and a slot's key hashes elsewhere or
is listed with the slot's value; the words fit. -/
def cpHashOK (H : ExHash) (E : List (Nat × Nat)) : Bool :=
  decide (0 < H.bits ∧ H.bits ≤ 32) && E.all (fun p => decide (p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 64)) &&
    E.all (fun p => decide ((cpKeys H E).getD (H.slot (BitVec.ofNat 32 p.1)).toNat 0 =
      BitVec.ofNat 32 p.1)) &&
    (List.range H.size).all fun i =>
      decide ((H.slot ((cpKeys H E).getD i 0)).toNat ≠ i ∨
        (cpLook E ((cpKeys H E).getD i 0)).map (BitVec.ofNat 64) = some ((cpVals H E).getD i 0))

private theorem cpLook_some_mem {E : List (Nat × Nat)} {a : BitVec 32} {z : Nat}
    (h : cpLook E a = some z) : ∃ p ∈ E, BitVec.ofNat 32 p.1 = a ∧ p.2 = z := by
  induction E with
  | nil => simp [cpLook] at h
  | cons p l ih =>
    by_cases hw : a = BitVec.ofNat 32 p.1
    · simp only [cpLook, hw, ↓reduceIte, Option.some_inj] at h
      exact ⟨p, List.mem_cons_self .., hw.symm, h⟩
    · simp only [cpLook, hw, ↓reduceIte] at h
      obtain ⟨q, hq, e⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

private theorem length_foldr_set {α : Type} (E : List (Nat × Nat)) (f : Nat × Nat → Nat)
    (g : Nat × Nat → α) (d : List α) :
    (E.foldr (fun p K => K.set (f p) (g p)) d).length = d.length := by
  induction E with
  | nil => rfl
  | cons p l ih => simp [ih]

theorem cpKeys_length (H : ExHash) (E : List (Nat × Nat)) : (cpKeys H E).length = H.size := by
  unfold cpKeys; rw [length_foldr_set, List.length_replicate]

theorem cpVals_length (H : ExHash) (E : List (Nat × Nat)) : (cpVals H E).length = H.size := by
  unfold cpVals; rw [length_foldr_set, List.length_replicate]

/-- **The table lookup is the list lookup.** -/
theorem cpHash_look {H : ExHash} {E : List (Nat × Nat)} (hok : cpHashOK H E = true)
    (a : BitVec 32) :
    (if (cpKeys H E).getD (H.slot a).toNat 0 = a then some ((cpVals H E).getD (H.slot a).toNat 0)
      else none) = (cpLook E a).map (BitVec.ofNat 64) := by
  simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hok
  obtain ⟨⟨⟨⟨_, hb⟩, _⟩, hA⟩, hB⟩ := hok
  split
  · rename_i hk
    have := hB _ (H.slot_lt hb a)
    rw [hk] at this
    exact (this.resolve_left (not_not.2 rfl)).symm
  · rename_i hk
    cases hl : cpLook E a with
    | none => rfl
    | some y =>
      obtain ⟨p, hp, e, -⟩ := cpLook_some_mem hl
      subst e
      exact absurd (hA p hp) hk

/-- The exceptions in the mode `m` are `rnd(z)` for the listed `z`. -/
theorem cpExc_look (m : Mode) (E : List (Nat × Nat)) (ux : BitVec 32) (k : Binary32) :
    cpExc m E ux k = match cpLook E ux with
      | some z => rndM m (f64w z)
      | none => k := by
  induction E with
  | nil => rfl
  | cons p l ih =>
    simp only [cpExc, List.foldr_cons] at ih ⊢
    by_cases h : ux = BitVec.ofNat 32 p.1
    · simp [h, cpLook]
    · simp only [h, ↓reduceIte, cpLook]; exact ih

/-- The slot of the input's word (in `v# 0`). -/
def cpSlotIR {Γ : List Ty} (H : ExHash) : Exp (.u32 :: Γ) .u32 :=
  .shr (.imul (v# 0) (.word H.mul)) (32 - H.bits)

/-- The MathriIR of the exceptions, with the input's word in `v# 0`: the key at its slot, and if
it is the input's word, `rnd(z)` for the `z` at that slot. The `let_` keeps the read of `z` out
of the SPMD versions' common path: they run it only when some lane is an exception. -/
def cpExcIR {Γ : List Ty} (H : ExHash) (E : List (Nat × Nat)) (k : Exp (.u32 :: Γ) .f32) :
    Exp (.u32 :: Γ) .f32 :=
  match E with
  | [] => k
  | _ :: _ =>
    .note (.rem "Exceptions (perfect hash): a listed input gives its double, rounded.") <|
    .ite (.eq (.table "" (cpKeys H E) (cpSlotIR H)) (v# 0))
      (.let_ "z" (.table "" (cpVals H E) (cpSlotIR H)) (.rnd (.ofBits64 (v# 0)))) k

theorem cpExcIR_evalM (m : Mode) {H : ExHash} {E : List (Nat × Nat)}
    (hok : cpHashOK H E = true) (k : Exp [.u32, .f32] .f32) (ux : BitVec 32) (x : Binary32) :
    (cpExcIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      cpExc m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  rw [cpExc_look]
  have hfit : ∀ p ∈ E, p.2 < 2 ^ 64 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p hp => (hok.1.1.2 p hp).2
  have hb : H.bits ≤ 32 := by
    simp only [cpHashOK, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1.1.2
  have hL := cpHash_look hok ux
  cases E with
  | nil => rfl
  | cons p l =>
    have hlt := H.slot_lt hb ux
    have hs : (ux * H.mul) >>> (32 - H.bits) = H.slot ux := rfl
    simp only [cpExcIR, cpSlotIR, Exp.evalM, Env.get, hs, cpKeys_length, cpVals_length,
      Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
    by_cases hk : (cpKeys H (p :: l)).getD (H.slot ux).toNat 0 = ux
    · rw [ite_eq_left hk] at hL
      cases hz : cpLook (p :: l) ux with
      | none => rw [hz] at hL; simp at hL
      | some z =>
        rw [hz, Option.map_some, Option.some_inj] at hL
        obtain ⟨q, hq, -, e⟩ := cpLook_some_mem hz
        have hzq : z < 2 ^ 64 := e ▸ hfit q hq
        simp only [hk, ↓reduceIte, hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
        rfl
    · rw [ite_eq_right hk] at hL
      cases hz : cpLook (p :: l) ux with
      | none => exact ite_eq_right hk
      | some z => rw [hz] at hL; simp at hL

/-! ## The checks -/

/-- `Mathri.F32.g25` in `ℚ`. -/
def g25Q (n : ℕ) : ℚ :=
  if n < 2 ^ 24 then (n : ℚ) * 2 ^ (-150 : ℤ)
  else ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℚ) * 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151)

theorem g25Q_eq (n : ℕ) : ((g25Q n : ℚ) : ℝ) = F32.g25 n := by
  unfold g25Q F32.g25
  split_ifs <;> push_cast <;> rfl

/-- A binary64 strictly inside the cell `n` of the 25-bit grid, at most the largest binary32. -/
def cpInCell (n : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q => decide (g25Q n < q) && decide (q < g25Q (n + 1)) && decide (q ≤ 16777215 * 2 ^ 104)
  | none => false

/-- The binary32 of the word `w` is finite and no integer. -/
def cpNonInt (w : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) with
  | some q => q.den != 1
  | none => false

/-- Every exception `(w, z)` is a binary32 word, no integer, listed in `near` with a cell `n` that
holds the binary64 `z`. -/
def cpExcOK (E near : List (ℕ × ℕ)) : Bool :=
  E.all fun p => decide (p.1 < 2 ^ 32) && cpNonInt p.1 &&
    match near.lookup p.1 with
    | some n => cpInCell n (f64w p.2)
    | none => false

/-- The position of the mode `m` in the lists of `cpHardOK`. -/
def modeIx : Mode → ℕ
  | .nearest => 0
  | .nearestAway => 1
  | .down => 2
  | .up => 3
  | .towardZero => 4
  | .away => 5

theorem modeIx_lt (m : Mode) : modeIx m < 6 := by cases m <;> decide

/-- The six modes, in the order of `modeIx`. -/
def allModes : List Mode := [.nearest, .nearestAway, .down, .up, .towardZero, .away]

theorem mem_allModes (m : Mode) : m ∈ allModes := by cases m <;> decide

/-- A positive binary64 in the cell `n`, at most the largest binary32; at the lower end of the
cell for `down` and `towardZero`, at its upper end for `up` and `away`, where it rounds as the
interior (`F32.roundAt_cell_closed`). -/
def cpInCellM (m : Mode) (n : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q =>
    decide (0 < q) &&
    (decide (g25Q n < q) || decide (g25Q n = q ∧ (m = .down ∨ m = .towardZero))) &&
    (decide (q < g25Q (n + 1)) || decide (q = g25Q (n + 1) ∧ (m = .up ∨ m = .away))) &&
    decide (q ≤ 16777215 * 2 ^ 104)
  | none => false

/-- Every hard input `(w, ys)`: `w` is no integer, and listed in `near` with a cell `n` that holds
the binary64 word of `ys` at `modeIx m` in each mode `m` (`cpInCellM`): the kernel's results
(`cpHardEval`). -/
def cpHardOK (near : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  (hard.all fun p => cpNonInt p.1) &&
    hard.all fun p => match near.lookup p.1 with
      | some n => allModes.all fun m => cpInCellM m n (f64w (p.2.getD (modeIx m) 0))
      | none => false

/-! ## Their meaning -/

theorem g25_nonneg (n : ℕ) : 0 ≤ F32.g25 n := by
  unfold F32.g25; split_ifs <;> positivity

theorem cpInCell_spec {n : ℕ} {z : Binary64} (h : cpInCell n z = true) :
    Fin64 z ∧ F32.g25 n < val z ∧ val z < F32.g25 (n + 1) ∧ val z ≤ F32.maxR := by
  unfold cpInCell at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    refine ⟨hf, ?_, ?_, ?_⟩
    · rw [hv, ← g25Q_eq]; exact_mod_cast h1
    · rw [hv, ← g25Q_eq]; exact_mod_cast h2
    · rw [hv, F32.maxR, F32.posMax_eq]
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact this

theorem cpInCellM_spec {m : Mode} {n : ℕ} {z : Binary64} (h : cpInCellM m n z = true) :
    Fin64 z ∧ 0 < val z ∧ F32.g25 n ≤ val z ∧ val z ≤ F32.g25 (n + 1) ∧
      (F32.g25 n = val z → m = .down ∨ m = .towardZero) ∧
      (val z = F32.g25 (n + 1) → m = .up ∨ m = .away) ∧ val z ≤ F32.maxR := by
  unfold cpInCellM at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    have c1 : ∀ a b : ℚ, ((a : ℝ) < b ↔ a < b) := fun a b => Rat.cast_lt
    have c2 : ∀ a b : ℚ, ((a : ℝ) = b ↔ a = b) := fun a b => Rat.cast_inj
    rw [hv, ← g25Q_eq, ← g25Q_eq]
    refine ⟨hf, by exact_mod_cast h0, ?_, ?_, ?_, ?_, ?_⟩
    · rcases h1 with h1 | h1
      · exact ((c1 _ _).2 h1).le
      · exact ((c2 _ _).2 h1.1).le
    · rcases h2 with h2 | h2
      · exact ((c1 _ _).2 h2).le
      · exact ((c2 _ _).2 h2.1).le
    · intro he
      rcases h1 with h1 | h1
      · exact absurd ((c2 _ _).1 he) (ne_of_lt h1)
      · exact h1.2
    · intro he
      rcases h2 with h2 | h2
      · exact absurd ((c2 _ _).1 he) (ne_of_lt h2)
      · exact h2.2
    · rw [F32.maxR, F32.posMax_eq]
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact this

theorem cpNonInt_spec {x : Binary32} (h : cpNonInt (ExecFloat.Binary.toNatBits x) = true) :
    ∀ k : ℤ, F32.val x ≠ k := by
  unfold cpNonInt at h
  rw [ExecFloat.Binary.ofNatBits_toNatBits] at h
  generalize hq : ExecFloat.Binary.toRat? x = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    have hv : F32.val x = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    intro k hk
    rw [hv] at hk
    have : q = k := by exact_mod_cast hk
    subst this
    simp at h

theorem mem_of_lookup {l : List (ℕ × ℕ)} {a b : ℕ} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨p1, p2⟩ := p
    by_cases hp : a = p1
    · subst hp
      simp only [List.lookup, BEq.rfl, Option.some.injEq] at h
      subst h; exact List.mem_cons_self
    · have : (a == p1) = false := by simpa using hp
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- The exceptions leave `k` unless the word is listed, and then give that entry's `rnd(z)`. -/
theorem cpExc_cases (m : Mode) (E : List (ℕ × ℕ)) (ux : BitVec 32) (k : Binary32) :
    (cpExc m E ux k = k ∧ ∀ p ∈ E, ux ≠ BitVec.ofNat 32 p.1) ∨
      ∃ p ∈ E, ux = BitVec.ofNat 32 p.1 ∧ cpExc m E ux k = rndM m (f64w p.2) := by
  induction E with
  | nil => exact Or.inl ⟨rfl, by simp⟩
  | cons p E ih =>
    by_cases h : ux = BitVec.ofNat 32 p.1
    · exact Or.inr ⟨p, List.mem_cons_self, h, by simp only [cpExc, List.foldr_cons, h, ite_true]⟩
    · rcases ih with ⟨h1, h2⟩ | ⟨q, hq, hq1, hq2⟩
      · refine Or.inl ⟨?_, fun q hq => ?_⟩
        · simp only [cpExc, List.foldr_cons, h, ite_false]; exact h1
        · rcases List.mem_cons.1 hq with rfl | hq
          · exact h
          · exact h2 q hq
      · refine Or.inr ⟨q, List.mem_cons_of_mem _ hq, hq1, ?_⟩
        simp only [cpExc, List.foldr_cons, h, ite_false]; exact hq2

/-- A binary64 in the cell of `v` rounds like `v`, with the sign and range of `F32.IsRound`. -/
theorem isRound_of_cell (m : Mode) {a : Binary64} (ha : Fin64 a) (hmax : val a ≤ F32.maxR)
    {v : ℝ} {n : ℕ} (ha1 : F32.g25 n < val a) (ha2 : val a < F32.g25 (n + 1))
    (hv1 : F32.g25 n < v) (hv2 : v < F32.g25 (n + 1)) : F32.IsRound m v (rndM m a) :=
  rndM_isRound m ha ((g25_nonneg n).trans_lt ha1) hmax ((g25_nonneg n).trans_lt hv1)
    (F32.roundAt_eq_of_cell m n ha1 ha2 hv1 hv2)

end Mathri.CellPoly
