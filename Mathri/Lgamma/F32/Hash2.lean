/-
The exceptions of `mathri_lgammaf_cr` by a two-level perfect hash (hash and displace): a
single multiplicative perfect hash (`Mathri.IR.ExHash`) of its 991 keys needs `2^15` slots, this
one `2^10` and `2^8` displacements. The bucket of a word `a` is `(a·mul1 mod 2^32) >> (32 - b1)`,
its slot `((a·mul2 mod 2^32) >> (32 - b2)) xor D[bucket]`. The tables of keys and values by slot
are data, checked against the list as in `Mathri.CellPoly.cpHashOK` (`ExHash2.ok`), and the
program (`exc2IR`) is the model `Mathri.CellPoly.cpExc` (`exc2IR_evalM`), as
`Mathri.CellPoly.cpExcIR`.
-/
module

public import Mathri.F32.CellPoly

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-- A two-level hash: the bucket's multiplier and bits, the slot's, and the displacements. -/
structure ExHash2 where
  mul1 : BitVec 32
  b1 : Nat
  mul2 : BitVec 32
  b2 : Nat
  D : List (BitVec 32)

namespace ExHash2

/-- The number of slots. -/
def size (H : ExHash2) : Nat := 2 ^ H.b2

/-- The bucket of a key. -/
def bucket (H : ExHash2) (a : BitVec 32) : BitVec 32 := (a * H.mul1) >>> (32 - H.b1)

/-- The slot of a key. -/
def slot (H : ExHash2) (a : BitVec 32) : BitVec 32 :=
  ((a * H.mul2) >>> (32 - H.b2)) ^^^ H.D.getD (H.bucket a).toNat 0

/-- The shape: `2^b1` displacements, each below `2^b2`. -/
def shapeOK (H : ExHash2) : Bool :=
  decide (0 < H.b2 ∧ H.b2 ≤ 32 ∧ H.b1 ≤ 32 ∧ H.D.length = 2 ^ H.b1) &&
    H.D.all fun d => decide (d.toNat < 2 ^ H.b2)

/-- **The check of the tables** `K` (keys by slot) and `V` (values by slot) against the list, as
`Mathri.CellPoly.cpHashOK` but on tables given as data (building them by `List.set` in the kernel
costs more than 6 GB for 991 keys): every key sits in its slot, and a slot's key hashes elsewhere
or is listed with the slot's value. -/
def ok (H : ExHash2) (E : List (Nat × Nat)) (K : List (BitVec 32)) (V : List (BitVec 64)) : Bool :=
  H.shapeOK && decide (K.length = H.size ∧ V.length = H.size) &&
    E.all (fun p => decide (p.1 < 2 ^ 32 ∧ p.2 < 2 ^ 64)) &&
    E.all (fun p => decide (K.getD (H.slot (BitVec.ofNat 32 p.1)).toNat 0 = BitVec.ofNat 32 p.1)) &&
    (List.range H.size).all fun i =>
      decide ((H.slot (K.getD i 0)).toNat ≠ i ∨
        (cpLook E (K.getD i 0)).map (BitVec.ofNat 64) = some (V.getD i 0))

theorem bucket_lt (H : ExHash2) (hb : H.b1 ≤ 32) (a : BitVec 32) :
    (H.bucket a).toNat < 2 ^ H.b1 := by
  unfold bucket
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
    ← Nat.pow_add, show H.b1 + (32 - H.b1) = 32 by omega]
  exact (a * H.mul1).isLt

private theorem hi_lt (H : ExHash2) (hb : H.b2 ≤ 32) (a : BitVec 32) :
    ((a * H.mul2) >>> (32 - H.b2)).toNat < 2 ^ H.b2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _),
    ← Nat.pow_add, show H.b2 + (32 - H.b2) = 32 by omega]
  exact (a * H.mul2).isLt

theorem slot_lt (H : ExHash2) (hs : H.shapeOK = true) (a : BitVec 32) :
    (H.slot a).toNat < H.size := by
  simp only [shapeOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨-, hb2, hb1, hlen⟩, hD⟩ := hs
  have hd : (H.D.getD (H.bucket a).toNat 0).toNat < 2 ^ H.b2 := by
    have hi := H.bucket_lt hb1 a
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
    exact hD _ (List.getElem_mem _)
  unfold slot size
  rw [BitVec.toNat_xor]
  exact Nat.xor_lt_two_pow (hi_lt H hb2 a) hd

theorem cpLook_some_mem' {E : List (Nat × Nat)} {a : BitVec 32} {z : Nat}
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

/-- **The table lookup is the list lookup.** -/
theorem look {H : ExHash2} {E : List (Nat × Nat)} {K : List (BitVec 32)} {V : List (BitVec 64)}
    (hok : H.ok E K V = true) (a : BitVec 32) :
    (if K.getD (H.slot a).toNat 0 = a then some (V.getD (H.slot a).toNat 0)
      else none) = (cpLook E a).map (BitVec.ofNat 64) := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok
  obtain ⟨⟨⟨⟨hs, _⟩, _⟩, hA⟩, hB⟩ := hok
  split
  · rename_i hk
    have := hB _ (H.slot_lt hs a)
    rw [hk] at this
    exact (this.resolve_left (not_not.2 rfl)).symm
  · rename_i hk
    cases hl : cpLook E a with
    | none => rfl
    | some y =>
      obtain ⟨p, hp, e, -⟩ := cpLook_some_mem' hl
      subst e
      exact absurd (hA p hp) hk

end ExHash2

/-- The slot of the input's word (in `v# 0`). -/
def slot2IR {Γ : List Ty} (H : ExHash2) : Exp (.u32 :: Γ) .u32 :=
  .note (.rem
    "Two-level perfect hash: a multiplicative slot, xored with its bucket's displacement.") <|
  .xor (.shr (.imul (v# 0) (.word H.mul2)) (32 - H.b2))
    (.table "" H.D (.shr (.imul (v# 0) (.word H.mul1)) (32 - H.b1)))

/-- The MathriIR of the exceptions, with the input's word in `v# 0`, as `Mathri.CellPoly.cpExcIR`. -/
def exc2IR {Γ : List Ty} (H : ExHash2) (K : List (BitVec 32)) (V : List (BitVec 64))
    (k : Exp (.u32 :: Γ) .f32) : Exp (.u32 :: Γ) .f32 :=
  .note (.rem
    "Exception table: the key at the slot of the input's word is that word only for listed x.") <|
  .ite (.eq (.table "" K (slot2IR H)) (v# 0))
    (.let_ "z" (.table "" V (slot2IR H)) (.rnd (.ofBits64 (v# 0)))) k

theorem slot2IR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {H : ExHash2}
    (hs : H.shapeOK = true) (ux : BitVec 32) (ρ : Env Γ) :
    (slot2IR (Γ := Γ) H).evalM m pool (.cons ux ρ) = H.slot ux := by
  have hb1 : H.b1 ≤ 32 ∧ H.D.length = 2 ^ H.b1 := by
    simp only [ExHash2.shapeOK, Bool.and_eq_true, decide_eq_true_eq] at hs
    exact ⟨hs.1.2.2.1, hs.1.2.2.2⟩
  have hlt := H.bucket_lt hb1.1 ux
  have e : (ux * H.mul1) >>> (32 - H.b1) = H.bucket ux := rfl
  simp only [slot2IR, Exp.evalM, Env.get, e, hb1.2, Nat.mod_eq_of_lt hlt]
  rfl

theorem exc2IR_evalM (m : Mode) {H : ExHash2} {E : List (Nat × Nat)} {K : List (BitVec 32)}
    {V : List (BitVec 64)} (hok : H.ok E K V = true) (k : Exp [.u32, .f32] .f32) (ux : BitVec 32)
    (x : Binary32) :
    (exc2IR H K V k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      cpExc m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
  rw [cpExc_look]
  have hfit : ∀ p ∈ E, p.2 < 2 ^ 64 := by
    simp only [ExHash2.ok, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hok
    exact fun p hp => (hok.1.1.2 p hp).2
  have hs : H.shapeOK = true ∧ K.length = H.size ∧ V.length = H.size := by
    simp only [ExHash2.ok, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact ⟨hok.1.1.1.1, hok.1.1.1.2⟩
  have hL := ExHash2.look hok ux
  have hlt := H.slot_lt hs.1 ux
  simp only [exc2IR, Exp.evalM, Env.get, slot2IR_evalM m _ hs.1, hs.2.1, hs.2.2,
    Nat.mod_eq_of_lt hlt, decide_eq_true_eq]
  by_cases hk : K.getD (H.slot ux).toNat 0 = ux
  · rw [ite_eq_left hk] at hL
    cases hz : cpLook E ux with
    | none => rw [hz] at hL; simp at hL
    | some z =>
      rw [hz, Option.map_some, Option.some_inj] at hL
      obtain ⟨q, hq, -, e⟩ := ExHash2.cpLook_some_mem' hz
      have hzq : z < 2 ^ 64 := e ▸ hfit q hq
      simp only [hk, ↓reduceIte, hL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hzq]
      rfl
  · rw [ite_eq_right hk] at hL
    cases hz : cpLook E ux with
    | none => exact ite_eq_right hk
    | some z => rw [hz] at hL; simp at hL

end Mathri.Lgamma
