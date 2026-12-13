/-
The obligations of an instance of the binary64 `atan` core (`A64Inst`): the Taylor coefficients
decode to rationals close to `-1/3, 1/5, …, 1/13`, and each table slot `k < 256` holds a
double-double `Th[k] + Tl[k]` within `2^-100·arctan t` of `arctan t`, `t = a64T k`, with
`|Tl[k]| ≤ 2^-52·Th[k]`, against FloatLib's rational enclosure of the arctangent, which the kernel
evaluates (`a64TabOK`, in eight ranges of slots).
-/
module

public import Mathri.Atan.F64.Kernel
public import Mathri.Atan.F32.Table

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The point `t` of table index `j ∈ [1, 256]`: the binary64 value of the word
`0x3fb0000000000000 + j·2^46`, i.e. `2^(j/64 - 4)·(1 + (j mod 64)/64)`. -/
def a64TJ (j : ℕ) : ℚ := 2 ^ (j / 64) * ((64 + j % 64 : ℕ) : ℚ) / 1024

/-- The point of table slot `k < 256`: index `k`, except slot `0`, which holds index `256`
(`t = 1`). -/
def a64T (k : ℕ) : ℚ := if k = 0 then 1 else a64TJ k

set_option exponentiation.threshold 2000

/-- The enclosure of `arctan (a64T k)` by the series of degree `d`. -/
def a64E (d k : ℕ) : FloatLib.Numerics.RationalInterval :=
  FloatLib.Numerics.Enclosure.atan (a64T k) d

/-- Slot `k` against the enclosure: both words decode, to `th` and `tl`; `th + tl` is within
`2^-100·lo` of both ends of the enclosure, `lo > 0` the lower one; `0 < th`; `|tl| ≤ 2^-52·th`. -/
def a64SlotOK (d : ℕ) (Th Tl : List (BitVec 64)) (k : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Th.getD k 0).toNat : Binary64),
    ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (Tl.getD k 0).toNat : Binary64) with
  | some th, some tl =>
    let E := a64E d k
    decide (0 < E.lo) && decide (|th + tl - E.lo| ≤ E.lo / 2 ^ 100) &&
      decide (|th + tl - E.hi| ≤ E.lo / 2 ^ 100) && decide (0 < th) &&
      decide (|tl| ≤ th / 2 ^ 52)
  | _, _ => false

/-- The slots `s, …, s + n - 1` pass `a64SlotOK`. -/
def a64TabRange (d : ℕ) (Th Tl : List (BitVec 64)) (s n : ℕ) : Bool :=
  (List.range' s n).all (a64SlotOK d Th Tl)

/-- Every slot `k < 256` of the tables passes `a64SlotOK` against the enclosure of degree `d`, in
eight ranges of 32 slots (which the kernel can check as separate theorems, in parallel). -/
def a64TabOK (d : ℕ) (Th Tl : List (BitVec 64)) : Bool :=
  a64TabRange d Th Tl 0 32 && a64TabRange d Th Tl 32 32 && a64TabRange d Th Tl 64 32 &&
    a64TabRange d Th Tl 96 32 && a64TabRange d Th Tl 128 32 && a64TabRange d Th Tl 160 32 &&
    a64TabRange d Th Tl 192 32 && a64TabRange d Th Tl 224 32

private theorem a64TabRange_slot {d : ℕ} {Th Tl : List (BitVec 64)} {s n k : ℕ}
    (h : a64TabRange d Th Tl s n = true) (h0 : s ≤ k) (h1 : k < s + n) :
    a64SlotOK d Th Tl k = true :=
  List.all_eq_true.1 h k (List.mem_range'_1.2 ⟨h0, h1⟩)

private theorem a64TabOK_slot {d : ℕ} {Th Tl : List (BitVec 64)} (h : a64TabOK d Th Tl = true) {k : ℕ}
    (hk : k < 256) : a64SlotOK d Th Tl k = true := by
  simp only [a64TabOK, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  by_cases c1 : k < 32; · exact a64TabRange_slot h0 (by omega) (by omega)
  by_cases c2 : k < 64; · exact a64TabRange_slot h1 (by omega) (by omega)
  by_cases c3 : k < 96; · exact a64TabRange_slot h2 (by omega) (by omega)
  by_cases c4 : k < 128; · exact a64TabRange_slot h3 (by omega) (by omega)
  by_cases c5 : k < 160; · exact a64TabRange_slot h4 (by omega) (by omega)
  by_cases c6 : k < 192; · exact a64TabRange_slot h5 (by omega) (by omega)
  by_cases c7 : k < 224; · exact a64TabRange_slot h6 (by omega) (by omega)
  exact a64TabRange_slot h7 (by omega) (by omega)

/-- The bound of `tab_spec` from the slot's check against an enclosure `[lo, hi]` of `a`. -/
theorem a64_close_of_encl {v lo hi a : ℝ} (hl : lo ≤ a) (hh : a ≤ hi)
    (h1 : |v - lo| ≤ lo / 2 ^ 100) (h2 : |v - hi| ≤ lo / 2 ^ 100) : |v - a| ≤ a / 2 ^ 100 := by
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith only [hl, hh, h1.1, h1.2, h2.1, h2.2]

/-- The obligations of an instance. -/
structure A64Inst (W : A64Words) (c3 c5 c7 c9 c11 c13 : ℚ) (d : ℕ) : Prop where
  dec : (decodes W.wC3 c3 && decodes W.wC5 c5 && decodes W.wC7 c7 && decodes W.wC9 c9 &&
    decodes W.wC11 c11 && decodes W.wC13 c13) = true
  bnd : |c3 + 1 / 3| ≤ 1 / 2 ^ 55 ∧ |c5 - 1 / 5| ≤ 1 / 2 ^ 55 ∧ |c7 + 1 / 7| ≤ 1 / 2 ^ 55 ∧
    |c9 - 1 / 9| ≤ 1 / 2 ^ 56 ∧ |c11 + 1 / 11| ≤ 1 / 2 ^ 56 ∧ |c13 - 1 / 13| ≤ 1 / 2 ^ 56
  lenH : W.Th.length = 256
  lenL : W.Tl.length = 256
  tab : a64TabOK d W.Th W.Tl = true

/-- **The table**: slot `k < 256` holds `Th + Tl` within `2^-100·arctan t` of `arctan t`,
`t = a64T k`, with `|Tl| ≤ 2^-52·Th`. -/
theorem A64Inst.tab_spec {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) {k : ℕ} (hk : k < 256) :
    Fin64 (ExecFloat.Binary.ofNatBits (W.Th.getD k 0).toNat : Binary64) ∧
      Fin64 (ExecFloat.Binary.ofNatBits (W.Tl.getD k 0).toNat : Binary64) ∧
      0 < val (ExecFloat.Binary.ofNatBits (W.Th.getD k 0).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (W.Tl.getD k 0).toNat : Binary64)| ≤
        val (ExecFloat.Binary.ofNatBits (W.Th.getD k 0).toNat : Binary64) / 2 ^ 52 ∧
      |val (ExecFloat.Binary.ofNatBits (W.Th.getD k 0).toNat : Binary64) +
          val (ExecFloat.Binary.ofNatBits (W.Tl.getD k 0).toNat : Binary64) -
          Real.arctan (a64T k)| ≤ Real.arctan (a64T k) / 2 ^ 100 := by
  have h := a64TabOK_slot hI.tab hk
  unfold a64SlotOK at h
  cases hh : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (W.Th.getD k 0).toNat : Binary64)
    with
  | none => rw [hh] at h; exact absurd h (by simp)
  | some th =>
  cases hl : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (W.Tl.getD k 0).toNat : Binary64)
    with
  | none => rw [hh, hl] at h; exact absurd h (by simp)
  | some tl =>
  rw [hh, hl] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hlo, h1⟩, h2⟩, hth⟩, htl⟩ := h
  obtain ⟨fh, vh⟩ := of_toRat? hh
  obtain ⟨fl, vl⟩ := of_toRat? hl
  refine ⟨fh, fl, ?_, ?_, ?_⟩
  · rw [vh]; exact_mod_cast hth
  · rw [vh, vl]; exact_mod_cast htl
  · rw [vh, vl]
    obtain ⟨c1, c2⟩ := FloatLib.Numerics.Enclosure.contains_atan (a64T k) d
    have h1' : |((th + tl : ℚ) : ℝ) - (a64E d k).lo| ≤ ((a64E d k).lo : ℝ) / 2 ^ 100 := by
      exact_mod_cast h1
    have h2' : |((th + tl : ℚ) : ℝ) - (a64E d k).hi| ≤ ((a64E d k).lo : ℝ) / 2 ^ 100 := by
      exact_mod_cast h2
    push_cast at h1' h2'
    exact a64_close_of_encl c1 c2 h1' h2'

/-- The coefficients' values. -/
theorem A64Inst.coef {W : A64Words} {c3 c5 c7 c9 c11 c13 : ℚ} {d : ℕ}
    (hI : A64Inst W c3 c5 c7 c9 c11 c13 d) :
    (Fin64 (d64 W.wC3) ∧ val (d64 W.wC3) = c3) ∧ (Fin64 (d64 W.wC5) ∧ val (d64 W.wC5) = c5) ∧
    (Fin64 (d64 W.wC7) ∧ val (d64 W.wC7) = c7) ∧ (Fin64 (d64 W.wC9) ∧ val (d64 W.wC9) = c9) ∧
    (Fin64 (d64 W.wC11) ∧ val (d64 W.wC11) = c11) ∧
    (Fin64 (d64 W.wC13) ∧ val (d64 W.wC13) = c13) := by
  have h := hI.dec
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h3, h5⟩, h7⟩, h9⟩, h11⟩, h13⟩ := h
  exact ⟨of_decodes h3, of_decodes h5, of_decodes h7, of_decodes h9, of_decodes h11,
    of_decodes h13⟩

end Mathri.Atan
