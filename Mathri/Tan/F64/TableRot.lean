/-
The table of the binary64 `sin` family turned by a quarter: entry `i + 64` is `ch, cl, -sh, -sl`
of entry `i`, bit for bit (`tabRot`, decided on `Mathri.Sin.F64.TableData.T`), so that `tan`
reads the sine and the cosine of `iπ/128` from one row instead of two.
-/
module

public import Mathri.Sin.F64.TableData

@[expose] public section

namespace Mathri.Tan

/-- The rows `sh, sl, ch, cl` of a table turned by a quarter: `ch, cl, -sh, -sl`, the negations
on the words. -/
def rotW : List (BitVec 64) → List (BitVec 64)
  | a :: b :: c :: d :: t =>
    c :: d :: (a ^^^ 0x8000000000000000#64) :: (b ^^^ 0x8000000000000000#64) :: rotW t
  | _ => []

/-- Entry `i + 64` of a table of 256 rows `sh, sl, ch, cl` is `ch, cl, -sh, -sl` of entry `i`,
bit for bit, the signs of the zeros included (`tabRot_get`). -/
def tabRot (ws : List (BitVec 64)) : Bool :=
  ws.length == 1024 && ws.drop 256 ++ ws.take 256 == rotW ws

set_option maxRecDepth 100000 in
theorem T_rot : tabRot Mathri.Sin.F64.TableData.T.ws = true := by decide +kernel

private theorem rotW_get : ∀ (r : ℕ) (ws : List (BitVec 64)), 4 * r + 4 ≤ ws.length →
    (rotW ws).getD (4 * r) 0 = ws.getD (4 * r + 2) 0 ∧
    (rotW ws).getD (4 * r + 1) 0 = ws.getD (4 * r + 3) 0 ∧
    (rotW ws).getD (4 * r + 2) 0 = ws.getD (4 * r) 0 ^^^ 0x8000000000000000#64 ∧
    (rotW ws).getD (4 * r + 3) 0 = ws.getD (4 * r + 1) 0 ^^^ 0x8000000000000000#64
  | 0, _ :: _ :: _ :: _ :: _, _ => by simp [rotW]
  | r + 1, _ :: _ :: _ :: _ :: t, h => by
    have ih := rotW_get r t (by simp only [List.length_cons] at h; omega)
    simp only [rotW, show 4 * (r + 1) = 4 * r + 1 + 1 + 1 + 1 by ring,
      show ∀ k, 4 * r + 1 + 1 + 1 + 1 + k = 4 * r + k + 1 + 1 + 1 + 1 from fun k => by ring,
      List.getD_cons_succ]
    exact ih
  | _, [], h | _, [_], h | _, [_, _], h | _, [_, _, _], h => by simp at h

private theorem turn_get {ws : List (BitVec 64)} (hl : ws.length = 1024) {j : ℕ} (hj : j < 1024) :
    (ws.drop 256 ++ ws.take 256).getD j 0 = ws.getD ((j + 256) % 1024) 0 := by
  simp only [List.getD_eq_getElem?_getD]
  rcases Nat.lt_or_ge j 768 with h | h
  · rw [List.getElem?_append_left (by simp [hl]; omega), List.getElem?_drop,
      show (j + 256) % 1024 = 256 + j by omega]
  · rw [List.getElem?_append_right (by simp [hl]; omega), List.length_drop, hl,
      List.getElem?_take_of_lt (by omega), show (j + 256) % 1024 = j - (1024 - 256) by omega]

private theorem idx0 (i : BitVec 32) : (i <<< 2).toNat % 1024 = 4 * (i.toNat % 256) := by
  simp only [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]; omega

private theorem idxk (i : BitVec 32) (k : ℕ) (hk : k < 4) :
    ((i <<< 2) + BitVec.ofNat 32 k).toNat % 1024 = 4 * (i.toNat % 256) + k := by
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
  omega

private theorem idx64 (i : BitVec 32) (k : ℕ) (hk : k < 4) :
    4 * ((i + 64#32).toNat % 256) + k = (4 * (i.toNat % 256) + k + 256) % 1024 := by
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

/-- **The quarter turn of a table with `tabRot`**: the words of entry `i + 64` from those of
entry `i`. -/
theorem tabRot_get {ws : List (BitVec 64)} (hw : tabRot ws = true) (i : BitVec 32) :
    ws.getD (((i + 64#32) <<< 2).toNat % ws.length) 0 =
      ws.getD (((i <<< 2) + 2#32).toNat % ws.length) 0 ∧
    ws.getD ((((i + 64#32) <<< 2) + 1#32).toNat % ws.length) 0 =
      ws.getD (((i <<< 2) + 3#32).toNat % ws.length) 0 ∧
    ws.getD ((((i + 64#32) <<< 2) + 2#32).toNat % ws.length) 0 =
      ws.getD ((i <<< 2).toNat % ws.length) 0 ^^^ 0x8000000000000000#64 ∧
    ws.getD ((((i + 64#32) <<< 2) + 3#32).toNat % ws.length) 0 =
      ws.getD (((i <<< 2) + 1#32).toNat % ws.length) 0 ^^^ 0x8000000000000000#64 := by
  simp only [tabRot, Bool.and_eq_true, beq_iff_eq] at hw
  obtain ⟨hl, hw⟩ := hw
  have hr : i.toNat % 256 < 256 := Nat.mod_lt _ (by norm_num)
  have h := rotW_get (i.toNat % 256) ws (by omega)
  rw [← hw, turn_get hl (by omega), turn_get hl (by omega), turn_get hl (by omega),
    turn_get hl (by omega)] at h
  rw [hl, idx0 i, idxk i 1 (by norm_num), idxk i 2 (by norm_num), idxk i 3 (by norm_num),
    idx0 (i + 64#32), idxk (i + 64#32) 1 (by norm_num), idxk (i + 64#32) 2 (by norm_num),
    idxk (i + 64#32) 3 (by norm_num), idx64 i 1 (by norm_num), idx64 i 2 (by norm_num),
    idx64 i 3 (by norm_num), ← Nat.add_zero (4 * ((i + 64#32).toNat % 256)), idx64 i 0 (by norm_num)]
  simpa using h

end Mathri.Tan
