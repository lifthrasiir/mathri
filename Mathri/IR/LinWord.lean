/-
Words of straight-line word programs (`Mathri.IR.Lin`) as natural numbers: `ow n`, the word of
`n`, and how the operations act on it (`ow_add`, `ow_shr`, `ow_and` and the like, `bv_shr` and
`bv_and_mask` on any word); a limb of a long integer from its value (`lval_limb`); and tables of
limbs (`limbTab`).
-/
module

public import Mathri.IR.LinLimb

@[expose] public section

namespace Mathri.IR.Lin

theorem bv_shr (x : BitVec 64) (n : ℕ) : (x >>> n).toNat = x.toNat / 2 ^ n := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem bv_and_mask (x : BitVec 64) (k : ℕ) (hk : k < 64) :
    (x &&& BitVec.ofNat 64 (2 ^ k - 1)).toNat = x.toNat % 2 ^ k := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
    have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hk.le
    omega), Nat.and_two_pow_sub_one_eq_mod]

theorem bv_shl {x : BitVec 64} {n : ℕ} (h : x.toNat * 2 ^ n < 2 ^ 64) :
    (x <<< n).toNat = x.toNat * 2 ^ n := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h]

theorem bv_add {x y : BitVec 64} (h : x.toNat + y.toNat < 2 ^ 64) : (x + y).toNat = x.toNat + y.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]

/-- A limb of a long integer, by position. -/
theorem lval_limb {vs : List (BitVec 64)} : ∀ {l : List ℕ} {k : ℕ}, Limbs vs l → k < l.length →
    (vs.getD (l.getD k 0) 0).toNat = lval vs l / 2 ^ (32 * k) % 2 ^ 32
  | ix :: l, 0, h, _ => by
      obtain ⟨⟨-, h1⟩, -⟩ := Limbs.cons.1 h
      simp only [List.getD_cons_zero, lval, Nat.mul_zero, Nat.pow_zero, Nat.div_one]
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
  | ix :: l, k + 1, h, hk => by
      obtain ⟨⟨-, h1⟩, h2⟩ := Limbs.cons.1 h
      simp only [List.getD_cons_succ, lval]
      rw [lval_limb h2 (by simpa using hk), Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (32 * k)),
        ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt h1,
        Nat.zero_add]

theorem limbs_has {vs : List (BitVec 64)} {l : List ℕ} {k : ℕ} (h : Limbs vs l) (hk : k < l.length) :
    Has vs (l.getD k 0) (vs.getD (l.getD k 0) 0) :=
  ⟨(h _ (by rw [List.getD_eq_getElem _ _ hk]; exact List.getElem_mem _)).1, rfl⟩

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : c) : ite c a b = a := by simp [h]

theorem ite_f {α : Sort _} {c : Prop} [Decidable c] {a b : α} (h : ¬c) : ite c a b = b := by simp [h]

theorem lval_single (vs : List (BitVec 64)) (i : ℕ) : lval vs [i] = (vs.getD i 0).toNat := by
  simp [lval]

/-- The word of a natural number, modulo `2^64`. -/
abbrev ow (n : ℕ) : BitVec 64 := BitVec.ofNat 64 n

theorem ow_toNat {n : ℕ} (h : n < 2 ^ 64) : (ow n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

theorem ow_add (a b : ℕ) : ow a + ow b = ow (a + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.add_mod]

theorem ow_mul (a b : ℕ) : ow a * ow b = ow (a * b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.mul_mod]

theorem ow_sub {a b : ℕ} (hb : b ≤ a) (ha : a < 2 ^ 64) : ow a - ow b = ow (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ow_toNat ha, ow_toNat (by omega)]; exact hb),
    ow_toNat ha, ow_toNat (by omega), ow_toNat (by omega)]

theorem ow_shr {a : ℕ} (ha : a < 2 ^ 64) (s : ℕ) : ow a >>> s = ow (a / 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, ow_toNat ha,
    ow_toNat (lt_of_le_of_lt (Nat.div_le_self _ _) ha)]

theorem ow_shl (a s : ℕ) : ow a <<< s = ow (a * 2 ^ s) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mul_mod,
    Nat.mod_mod, ← Nat.mul_mod]

theorem ow_and {a : ℕ} (ha : a < 2 ^ 64) {k : ℕ} (hk : k < 64) : ow a &&& ow (2 ^ k - 1) = ow (a % 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  have : 2 ^ k ≤ 2 ^ 64 := Nat.pow_le_pow_right (by norm_num) hk.le
  rw [BitVec.toNat_and, ow_toNat ha, ow_toNat (by omega), Nat.and_two_pow_sub_one_eq_mod,
    ow_toNat (lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) this)]

theorem ow_and32 {a : ℕ} (ha : a < 2 ^ 64) : ow a &&& 0xffffffff = ow (a % 2 ^ 32) :=
  ow_and ha (k := 32) (by norm_num)

theorem ow_sel {c : ℕ} (hc : c < 2 ^ 64) {α : Type} (x y : α) :
    (if 0 < (ow c).toNat then x else y) = if 0 < c then x else y := by
  rw [ow_toNat hc]

theorem ow_ltu {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (ow a).toNat < (ow b).toNat then (1 : BitVec 64) else 0) = ow (if a < b then 1 else 0) := by
  rw [ow_toNat ha, ow_toNat hb]; split_ifs <;> rfl

theorem lval_cons (vs : List (BitVec 64)) (i : ℕ) (l : List ℕ) :
    lval vs (i :: l) = (vs.getD i 0).toNat + 2 ^ 32 * lval vs l := rfl

/-- The table `A` in limbs, `k` an entry, `N` words (zeros past the end of `A`): the printer wants
a power of two. -/
def limbTab (A : List ℕ) (k N : ℕ) : List (BitVec 64) :=
  (List.range N).map fun i => ow (A.getD (i / k) 0 / 2 ^ (32 * (i % k)) % 2 ^ 32)

theorem limbTab_length (A : List ℕ) (k N : ℕ) : (limbTab A k N).length = N := by simp [limbTab]

theorem limbTab_lt (A : List ℕ) (k N : ℕ) : ∀ w ∈ limbTab A k N, w.toNat < 2 ^ 32 := by
  intro w hw
  simp only [limbTab, List.mem_map, List.mem_range] at hw
  obtain ⟨i, -, rfl⟩ := hw
  rw [BitVec.toNat_ofNat]; omega

theorem limbTab_val (A : List ℕ) {n k N i : ℕ} (hi : i < n) (hN : n * k ≤ N) :
    wsVal (limbTab A k N) (k * i) k = A.getD i 0 % 2 ^ (32 * k) :=
  wsVal_digits fun l hl => by
    have hk : 0 < k := by omega
    have hlt : k * i + l < N := by
      have : k * i + k ≤ k * n := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
      rw [Nat.mul_comm n] at hN; omega
    rw [limbTab, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_range,
      show (k * i + l) / k = i by
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hl, Nat.zero_add],
      show (k * i + l) % k = l by rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl]]

theorem ite_pos01 {α : Type} (c : Prop) [Decidable c] (a b : α) :
    (if 0 < (if c then 1 else 0 : ℕ) then a else b) = if c then a else b := by
  split_ifs <;> simp_all

end Mathri.IR.Lin
