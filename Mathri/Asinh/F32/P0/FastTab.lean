/-
Table checker for the interleaved 128-entry `(IT, LH)` table of binary32
`asinhf_p0`, `acoshf_p0`, `atanhf_p0`:
- `j = 0`: `IT[0] = 1`, `LH[0] = 0`;
- `j = 1 … 127`, `t_j = 1 + (2·j + 1)/256`: `1/2 ≤ IT[j] ≤ 1`, `|t_j·IT[j] - 1| ≤ 2^-52`,
  `0 ≤ LH[j] ≤ 1`, `|LH[j] - log t_j| ≤ 2^-50`.
-/
module

public import Mathri.F64.Ops
public import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Series degree for enclosing `log t_j` (`t_j ∈ (1, 2)`): `(1/3)^36 < 2^-57`. -/
def fastLogDeg : ℕ := 36

/-- Check one entry `(it, lh)` at index `j`. -/
def fastEntryOK (j : ℕ) (it lh : ℚ) : Bool :=
  if j == 0 then
    it == 1 && lh == 0
  else
    let tj : ℚ := 1 + (2 * j + 1 : ℚ) / 256
    let I := FloatLib.Numerics.Enclosure.logSeries tj fastLogDeg
    decide (1 / 2 ≤ it) && decide (it ≤ 1) &&
    decide (|tj * it - 1| ≤ 1 / 2 ^ 52) &&
    decide (0 ≤ lh) && decide (lh ≤ 1) &&
    decide (|lh - I.lo| ≤ 1 / 2 ^ 50) && decide (|lh - I.hi| ≤ 1 / 2 ^ 50)

/-- Check the 256-word interleaved table `T`. -/
def fastTabOK (T : List (BitVec 64)) : Bool :=
  T.length == 256 &&
  (List.range 128).all fun j =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD (2 * j) 0).toNat : Binary64),
          ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD (2 * j + 1) 0).toNat : Binary64) with
    | some it, some lh => fastEntryOK j it lh
    | _, _ => false

/-- Meaning of `fastTabOK T = true` on `ℝ`. -/
structure FastTabEntry (it lh : ℝ) (j : ℕ) : Prop where
  it_lo : 1 / 2 ≤ it
  it_hi : it ≤ 1
  lh_lo : 0 ≤ lh
  lh_hi : lh ≤ 1
  zero : j = 0 → it = 1 ∧ lh = 0
  pos : j ≠ 0 →
    |(1 + (2 * (j : ℝ) + 1) / 256) * it - 1| ≤ 1 / 2 ^ 52 ∧
    |lh - Real.log (1 + (2 * (j : ℝ) + 1) / 256)| ≤ 1 / 2 ^ 50

theorem fastTabOK_spec {T : List (BitVec 64)} (h : fastTabOK T = true) :
    T.length = 256 ∧ ∀ j < 128,
      Fin64 (ExecFloat.Binary.ofNatBits (T.getD (2 * j) 0).toNat : Binary64) ∧
      Fin64 (ExecFloat.Binary.ofNatBits (T.getD (2 * j + 1) 0).toNat : Binary64) ∧
      FastTabEntry
        (val (ExecFloat.Binary.ofNatBits (T.getD (2 * j) 0).toNat : Binary64))
        (val (ExecFloat.Binary.ofNatBits (T.getD (2 * j + 1) 0).toNat : Binary64)) j := by
  unfold fastTabOK at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨hlen, hall⟩ := h
  refine ⟨hlen, fun j hj => ?_⟩
  have h1 := hall j hj
  generalize ha : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD (2 * j) 0).toNat : Binary64) = oa at h1
  generalize hb : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD (2 * j + 1) 0).toNat : Binary64) = ob at h1
  cases oa with
  | none => simp at h1
  | some it =>
  cases ob with
  | none => simp at h1
  | some lh =>
    have fit : Fin64 (ExecFloat.Binary.ofNatBits (T.getD (2 * j) 0).toNat : Binary64) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel _) ha
    have flh : Fin64 (ExecFloat.Binary.ofNatBits (T.getD (2 * j + 1) 0).toNat : Binary64) :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel _) hb
    have vit : val (ExecFloat.Binary.ofNatBits (T.getD (2 * j) 0).toNat : Binary64) = it :=
      ExecFloat.Binary.toReal_of_toRat?_eq_some ha
    have vlh : val (ExecFloat.Binary.ofNatBits (T.getD (2 * j + 1) 0).toNat : Binary64) = lh :=
      ExecFloat.Binary.toReal_of_toRat?_eq_some hb
    refine ⟨fit, flh, ?_⟩
    rw [vit, vlh]
    unfold fastEntryOK at h1
    by_cases hj0 : j = 0
    · simp only [hj0, beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h1
      have hit1 : (it : ℝ) = 1 := by exact_mod_cast h1.1
      have hlh0 : (lh : ℝ) = 0 := by exact_mod_cast h1.2
      exact ⟨by linarith only [hit1], by linarith only [hit1], by linarith only [hlh0],
        by linarith only [hlh0], fun _ => ⟨hit1, hlh0⟩, fun hne => absurd hj0 hne⟩
    · have hbeq : (j == 0) = false := beq_false_of_ne hj0
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h1
      obtain ⟨⟨⟨⟨⟨⟨hi1, hi2⟩, hinv⟩, hl1⟩, hl2⟩, hlo⟩, hhi⟩ := h1
      have hq : (0 : ℚ) < 1 + (2 * j + 1 : ℚ) / 256 := by positivity
      obtain ⟨l1, l2⟩ := Mathri.Real.log_mem_logSeries (1 + (2 * j + 1 : ℚ) / 256) hq fastLogDeg
      have hi1' : (1 / 2 : ℝ) ≤ it := by have := (Rat.cast_le (K := ℝ)).2 hi1; push_cast at this; exact this
      have hi2' : (it : ℝ) ≤ 1 := by exact_mod_cast hi2
      have hl1' : (0 : ℝ) ≤ lh := by exact_mod_cast hl1
      have hl2' : (lh : ℝ) ≤ 1 := by exact_mod_cast hl2
      have hinv' : |(1 + (2 * (j : ℝ) + 1) / 256) * it - 1| ≤ 1 / 2 ^ 52 := by
        have := (Rat.cast_le (K := ℝ)).2 hinv; push_cast at this; exact this
      have hlo' : |(lh : ℝ) - (FloatLib.Numerics.Enclosure.logSeries (1 + (2 * j + 1 : ℚ) / 256) fastLogDeg).lo| ≤ 1 / 2 ^ 50 := by
        have := (Rat.cast_le (K := ℝ)).2 hlo; push_cast at this; exact this
      have hhi' : |(lh : ℝ) - (FloatLib.Numerics.Enclosure.logSeries (1 + (2 * j + 1 : ℚ) / 256) fastLogDeg).hi| ≤ 1 / 2 ^ 50 := by
        have := (Rat.cast_le (K := ℝ)).2 hhi; push_cast at this; exact this
      have hlog : |(lh : ℝ) - Real.log (1 + (2 * (j : ℝ) + 1) / 256)| ≤ 1 / 2 ^ 50 := by
        have a := abs_le.1 hlo'
        have b := abs_le.1 hhi'
        push_cast at l1 l2
        rw [abs_le]; constructor <;> linarith only [a.1, a.2, b.1, b.2, l1, l2]
      exact ⟨hi1', hi2', hl1', hl2', fun h0 => absurd h0 hj0, fun _ => ⟨hinv', hlog⟩⟩

end Mathri.Asinh
