/-
The checks behind the obligations of the binary64 `atan`/`asin`/`acos` fast path's words
(`Mathri.Atan.A64CRInst`): each slot `k < 512` of the double-double table `Th + Tl` against
FloatLib's rational enclosure of `arctan (a64T2 k)`, which the kernel evaluates over windows of
slots (`a64Win2`, walking both lists once instead of indexing them), and the coefficients
against the rationals they decode to.
-/
module

public import Mathri.Atan.F64.CR.FastInst
public import Mathri.Atan.F64.Table

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Slot `k` (words `h`, `l`) against the enclosure of `arctan (a64T2 k)` of degree `d`: both
words decode, to `th` and `tl`; `th + tl` is within `2^-100·lo` of both ends of the enclosure,
`lo > 0` the lower one; `0 < th`; `|tl| ≤ 2^-52·th`. -/
def a64SlotOK2 (d k : ℕ) (h l : BitVec 64) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits h.toNat : Binary64),
    ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits l.toNat : Binary64) with
  | some th, some tl =>
    let E := FloatLib.Numerics.Enclosure.atan (a64T2 k) d
    decide (0 < E.lo) && decide (|th + tl - E.lo| ≤ E.lo / 2 ^ 100) &&
      decide (|th + tl - E.hi| ≤ E.lo / 2 ^ 100) && decide (0 < th) &&
      decide (|tl| ≤ th / 2 ^ 52)
  | _, _ => false

/-- The slots of two lists side by side, from index `s`. -/
def a64AllL2 (d : ℕ) : List (BitVec 64) → List (BitVec 64) → ℕ → Bool
  | h :: H, l :: L, s => a64SlotOK2 d s h l && a64AllL2 d H L (s + 1)
  | _, _, _ => true

private theorem a64AllL2_of {d : ℕ} :
    ∀ {H L : List (BitVec 64)} {s : ℕ}, a64AllL2 d H L s = true → H.length = L.length →
      ∀ k, k < H.length → a64SlotOK2 d (s + k) (H.getD k 0) (L.getD k 0) = true
  | [], _, _, _, _, k, hk => absurd hk (by simp)
  | _ :: _, [], _, _, hl, _, _ => absurd hl (by simp)
  | h :: H, l :: L, s, hA, hl, k, hk => by
    simp only [a64AllL2, Bool.and_eq_true] at hA
    cases k with
    | zero => simpa using hA.1
    | succ k =>
      have := a64AllL2_of hA.2 (by simpa using hl) k (by simpa using hk)
      rw [show s + 1 + k = s + (k + 1) by omega] at this
      simpa using this

/-- The window of slots `s, …, s + n - 1` lies in both tables and passes `a64SlotOK2`. -/
def a64Win2 (d : ℕ) (Th Tl : List (BitVec 64)) (s n : ℕ) : Bool :=
  decide (s + n ≤ Th.length) && decide (s + n ≤ Tl.length) &&
    a64AllL2 d ((Th.drop s).take n) ((Tl.drop s).take n) s

/-- The slots `k ∈ [s, s + n)` pass. -/
def a64Holds2 (d : ℕ) (Th Tl : List (BitVec 64)) (s n : ℕ) : Prop :=
  ∀ k, s ≤ k → k < s + n → a64SlotOK2 d k (Th.getD k 0) (Tl.getD k 0) = true

private theorem a64_getD_window {L : List (BitVec 64)} {s n k : ℕ} (h0 : s ≤ k) (h1 : k < s + n) :
    ((L.drop s).take n).getD (k - s) 0 = L.getD k 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega), List.getElem?_drop,
    show s + (k - s) = k by omega, ← List.getD_eq_getElem?_getD]

theorem a64Win2_holds {d : ℕ} {Th Tl : List (BitVec 64)} {s n : ℕ}
    (h : a64Win2 d Th Tl s n = true) : a64Holds2 d Th Tl s n := by
  intro k h0 h1
  simp only [a64Win2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hH, hL⟩, hA⟩ := h
  have := a64AllL2_of hA (by simp; omega) (k - s) (by simp; omega)
  rwa [show s + (k - s) = k by omega, a64_getD_window h0 h1, a64_getD_window h0 h1] at this

/-- Two adjacent ranges make one. -/
theorem a64Holds2_append {d : ℕ} {Th Tl : List (BitVec 64)} {s m t n k : ℕ}
    (h1 : a64Holds2 d Th Tl s m) (h2 : a64Holds2 d Th Tl t n) (ht : s + m = t := by decide)
    (hk : m + n = k := by decide) : a64Holds2 d Th Tl s k := by
  intro i h0 h3
  by_cases c : i < s + m
  · exact h1 i h0 c
  · exact h2 i (by omega) (by omega)

/-- **A slot**: the double-double is within `2^-100·arctan t` of `arctan t`, `t = a64T2 k`. -/
private theorem a64SlotOK2_spec {d k : ℕ} {h l : BitVec 64} (hS : a64SlotOK2 d k h l = true) :
    Fin64 (d64 h.toNat) ∧ Fin64 (d64 l.toNat) ∧ 0 < val (d64 h.toNat) ∧
      |val (d64 l.toNat)| ≤ val (d64 h.toNat) / 2 ^ 52 ∧
      |val (d64 h.toNat) + val (d64 l.toNat) - Real.arctan (a64T2 k)| ≤
        Real.arctan (a64T2 k) / 2 ^ 100 := by
  unfold a64SlotOK2 at hS
  cases hh : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits h.toNat : Binary64) with
  | none => rw [hh] at hS; exact absurd hS (by simp)
  | some th =>
  cases hl : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits l.toNat : Binary64) with
  | none => rw [hh, hl] at hS; exact absurd hS (by simp)
  | some tl =>
  rw [hh, hl] at hS
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hS
  obtain ⟨⟨⟨⟨-, h1⟩, h2⟩, hth⟩, htl⟩ := hS
  obtain ⟨fh, vh⟩ := of_toRat? hh
  obtain ⟨fl, vl⟩ := of_toRat? hl
  refine ⟨fh, fl, ?_, ?_, ?_⟩
  · rw [vh]; exact_mod_cast hth
  · rw [vh, vl]; exact_mod_cast htl
  · rw [vh, vl]
    obtain ⟨c1, c2⟩ := FloatLib.Numerics.Enclosure.contains_atan (a64T2 k) d
    have h1' : |((th + tl : ℚ) : ℝ) - (FloatLib.Numerics.Enclosure.atan (a64T2 k) d).lo| ≤
        ((FloatLib.Numerics.Enclosure.atan (a64T2 k) d).lo : ℝ) / 2 ^ 100 := by
      exact_mod_cast h1
    have h2' : |((th + tl : ℚ) : ℝ) - (FloatLib.Numerics.Enclosure.atan (a64T2 k) d).hi| ≤
        ((FloatLib.Numerics.Enclosure.atan (a64T2 k) d).lo : ℝ) / 2 ^ 100 := by
      exact_mod_cast h2
    push_cast at h1' h2'
    exact a64_close_of_encl c1 c2 h1' h2'

/-- A coefficient word from the rational it decodes to. -/
theorem A64Coef.of_dec {w : ℕ} {q : ℚ} {c : ℝ} (h : decodes w q = true)
    (hb : |(q : ℝ) - c| ≤ 1 / 2 ^ 55) : A64Coef w c := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, by rw [v]; exact hb⟩

/-- **The obligations** from the kernel's checks of all 512 slots. -/
theorem A64CRInst.of_checks {W : A64CRWords} {d : ℕ} (c3 : A64Coef W.wC3 (-1 / 3))
    (c5 : A64Coef W.wC5 (1 / 5)) (c7 : A64Coef W.wC7 (-1 / 7)) (c9 : A64Coef W.wC9 (1 / 9))
    (c11 : A64Coef W.wC11 (-1 / 11)) (lenH : W.Th.length = 512) (lenL : W.Tl.length = 512)
    (ht : a64Holds2 d W.Th W.Tl 0 512) : A64CRInst W :=
  ⟨c3, c5, c7, c9, c11, lenH, lenL, fun k hk => a64SlotOK2_spec (ht k (Nat.zero_le k) hk)⟩

end Mathri.Atan
