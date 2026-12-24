/-
The tables of the logarithm of the fast paths (`Mathri.Lgamma.lnDD`), checked by the kernel: for
`i < 256`, `R_i ∈ [1/2, 1]` with `|m·R_i - 1| ≤ 2^-9` for `m ∈ [1 + i/256, 1 + (i+1)/256]`, and
`lnTh[i] + lnTl[i]` within `2^-100` of `-log R_i` (`lnTab_spec`); the split `ln2h + ln2l` of
`log 2` and the coefficients of `Q` (`lnConsts_spec`).
-/
module

public import Mathri.Lgamma.F64.CR.FastData
public import Mathri.Lgamma.F64.CR.FastLnTabA
public import Mathri.F64.Ops
public import Mathri.Lgamma.F64.CR.FastDD
public import Mathri.Real.Log2
public import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.Lgamma.F64.CR.FastData

private theorem val_of_toRat {x : Binary64} {q : ℚ} (h : ExecFloat.Binary.toRat? x = some q) :
    Fin64 x ∧ val x = q :=
  ⟨FloatLib.Floats.Formats.BinaryInterchange.Model.Algebraic.isFinite_of_toRat?_eq_some
    (value := ExecFloat.Binary.toModel x) h, ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩

private theorem lnChunk_ok4 : lnChunk 4 = true := by decide +kernel
private theorem lnChunk_ok5 : lnChunk 5 = true := by decide +kernel
private theorem lnChunk_ok6 : lnChunk 6 = true := by decide +kernel
private theorem lnChunk_ok7 : lnChunk 7 = true := by decide +kernel

private theorem lnEnt_ok (i : ℕ) (hi : i < 256) : lnEntOK i = true := by
  have key : ∀ k, lnChunk k = true → i / 32 = k → lnEntOK i = true := by
    intro k h hk
    unfold lnChunk at h
    rw [List.all_eq_true] at h
    have := h (i % 32) (List.mem_range.2 (Nat.mod_lt _ (by norm_num)))
    rwa [show 32 * k + i % 32 = i by omega] at this
  have hd : i / 32 < 8 := by omega
  have h8 : i / 32 = 0 ∨ i / 32 = 1 ∨ i / 32 = 2 ∨ i / 32 = 3 ∨ i / 32 = 4 ∨ i / 32 = 5 ∨
      i / 32 = 6 ∨ i / 32 = 7 := by omega
  rcases h8 with h | h | h | h | h | h | h | h
  · exact key 0 lnChunk_ok0 h
  · exact key 1 lnChunk_ok1 h
  · exact key 2 lnChunk_ok2 h
  · exact key 3 lnChunk_ok3 h
  · exact key 4 lnChunk_ok4 h
  · exact key 5 lnChunk_ok5 h
  · exact key 6 lnChunk_ok6 h
  · exact key 7 lnChunk_ok7 h

/-- **The logarithm's table.** -/
theorem lnTab_spec {i : ℕ} (hi : i < 256) :
    let R := fw (lnR.getD i 0)
    let h := fw (lnTh.getD i 0)
    let l := fw (lnTl.getD i 0)
    Fin64 R ∧ Fin64 h ∧ Fin64 l ∧ 1 / 2 ≤ val R ∧ val R ≤ 1 ∧
      511 / 512 ≤ val R * (1 + i / 256) ∧ val R * (1 + (i + 1) / 256) ≤ 513 / 512 ∧
      |val h| ≤ 1 ∧ |val l| ≤ 1 / 2 ^ 53 ∧
      |val h + val l - -Real.log (val R)| ≤ 1 / 2 ^ 100 := by
  intro R h l
  have ok := lnEnt_ok i hi
  unfold lnEntOK at ok
  generalize hr : ExecFloat.Binary.toRat? (fw (lnR.getD i 0)) = o1 at ok
  generalize hh : ExecFloat.Binary.toRat? (fw (lnTh.getD i 0)) = o2 at ok
  generalize hl : ExecFloat.Binary.toRat? (fw (lnTl.getD i 0)) = o3 at ok
  cases o1 with
  | none => simp at ok
  | some r =>
  cases o2 with
  | none => simp at ok
  | some a =>
  cases o3 with
  | none => simp at ok
  | some b =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩, k7⟩, k8⟩, k9⟩ := ok
  obtain ⟨fR, vR⟩ := val_of_toRat hr
  obtain ⟨fh, vh⟩ := val_of_toRat hh
  obtain ⟨fl, vl⟩ := val_of_toRat hl
  have c := fun {p q : ℚ} (h : p ≤ q) => (Rat.cast_le (K := ℝ)).2 h
  have c1 := c k1
  have c2 := c k2
  have c3 := c k3
  have c4 := c k4
  have c5 := c k5
  have c6 := c k6
  have c7 := c k7
  have c8 := c k8
  have c9 := c k9
  push_cast at c1 c2 c3 c4 c5 c6 c7 c8 c9
  have r0 : (0 : ℚ) < r⁻¹ := inv_pos.2 (lt_of_lt_of_le (by norm_num) k1)
  have hs := Mathri.Real.log_mem_logSeries r⁻¹ r0 68
  rw [Rat.cast_inv, Real.log_inv] at hs
  change Fin64 R ∧ Fin64 h ∧ Fin64 l ∧ _
  change val R = r at vR
  change val h = a at vh
  change val l = b at vl
  rw [vR, vh, vl]
  refine ⟨fR, fh, fl, c1, c2, c3, c4, c5, c6, ?_⟩
  rw [abs_le]
  constructor <;> linarith only [hs.1, hs.2, c7, c8, c9]

/-- **The constants** of the logarithm: `log 2` split at 42 bits, `Q`'s coefficients
`(-1)^(k+1)/k`, `k = 3 … 11`. -/
def lnConstOK : Bool :=
  (match ExecFloat.Binary.toRat? (fw (fc.getD 0 0)), ExecFloat.Binary.toRat? (fw (fc.getD 1 0)) with
    | some h, some l => decide ((h * 2 ^ 42).den = 1) && decide (0 ≤ h) && decide (h ≤ 7 / 10) &&
        decide (|l| ≤ 1 / 2 ^ 43) &&
        decide (|h + l - Mathri.Real.ln2Lo| ≤ 1 / 2 ^ 97) &&
        decide (Mathri.Real.ln2Hi - Mathri.Real.ln2Lo ≤ 1 / 2 ^ 120)
    | _, _ => false) &&
  (List.range 9).all fun k =>
    match ExecFloat.Binary.toRat? (fw (fc.getD (26 + k) 0)) with
    | some c => decide (|c - (-1) ^ k / (k + 3)| ≤ 1 / 2 ^ 55) && decide (|c| ≤ 334 / 1000)
    | none => false

private theorem lnConst_ok : lnConstOK = true := by decide +kernel

theorem lnConsts_spec :
    let h := fw (fc.getD 0 0)
    let l := fw (fc.getD 1 0)
    Fin64 h ∧ Fin64 l ∧ (∃ n : ℤ, val h = n * 2 ^ (-42 : ℤ)) ∧ 0 ≤ val h ∧ val h ≤ 7 / 10 ∧
      |val l| ≤ 1 / 2 ^ 43 ∧ |val h + val l - Real.log 2| ≤ 1 / 2 ^ 96 ∧
      ∀ k < 9, Fin64 (fw (fc.getD (26 + k) 0)) ∧
        |val (fw (fc.getD (26 + k) 0)) - (-1) ^ k / (k + 3)| ≤ 1 / 2 ^ 55 ∧
        |val (fw (fc.getD (26 + k) 0))| ≤ 334 / 1000 := by
  intro h l
  have ok := lnConst_ok
  unfold lnConstOK at ok
  rw [Bool.and_eq_true] at ok
  obtain ⟨o1, o2⟩ := ok
  generalize hh : ExecFloat.Binary.toRat? (fw (fc.getD 0 0)) = a at o1
  generalize hl : ExecFloat.Binary.toRat? (fw (fc.getD 1 0)) = b at o1
  cases a with
  | none => simp at o1
  | some a =>
  cases b with
  | none => simp at o1
  | some b =>
  simp only [Bool.and_eq_true, decide_eq_true_eq] at o1
  obtain ⟨⟨⟨⟨⟨k1, k2⟩, k3⟩, k4⟩, k5⟩, k6⟩ := o1
  obtain ⟨fh, vh⟩ := val_of_toRat hh
  obtain ⟨fl, vl⟩ := val_of_toRat hl
  have c := fun {p q : ℚ} (h : p ≤ q) => (Rat.cast_le (K := ℝ)).2 h
  have c2 := c k2
  have c3 := c k3
  have c4 := c k4
  have c5 := c k5
  have c6 := c k6
  push_cast at c2 c3 c4 c5 c6
  change Fin64 h ∧ Fin64 l ∧ _
  change val h = a at vh
  change val l = b at vl
  rw [vh, vl]
  refine ⟨fh, fl, ⟨(a * 2 ^ 42).num, ?_⟩, c2, c3, c4, ?_, ?_⟩
  · have e : ((a * 2 ^ 42).num : ℚ) = a * 2 ^ 42 := (Rat.den_eq_one_iff _).1 k1
    have e' : (((a * 2 ^ 42).num : ℤ) : ℝ) = (a : ℝ) * 2 ^ 42 := by
      have := congrArg (fun q : ℚ => (q : ℝ)) e
      push_cast at this ⊢; exact this
    rw [e', show (-42 : ℤ) = -((42 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
      mul_inv_cancel_right₀ (by positivity)]
  · have l2 := Mathri.Real.ln2_mem
    have h5 := abs_le.1 c5
    rw [abs_le]
    constructor <;> linarith only [l2.1, l2.2, h5.1, h5.2, c6]
  · intro k hk
    rw [List.all_eq_true] at o2
    have := o2 k (List.mem_range.2 hk)
    generalize hq : ExecFloat.Binary.toRat? (fw (fc.getD (26 + k) 0)) = q at this
    cases q with
    | none => simp at this
    | some q =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨f, v⟩ := val_of_toRat hq
      have d1 := c this.1
      have d2 := c this.2
      push_cast at d1 d2
      rw [v]; exact ⟨f, d1, d2⟩

end Mathri.Lgamma
