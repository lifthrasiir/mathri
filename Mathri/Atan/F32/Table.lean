/-
The obligations of an instance of the binary32 `atan` core (`AtInst`): the coefficients decode to
rationals close to `-1/3`, `1/5`, `-1/7`, and each table entry `T[i]`, `i ≤ 64`, is within
`(1 + 1/64)·2^-53` of `arctan(i/64)` relatively, against FloatLib's rational enclosure of the
arctangent (`FloatLib.Numerics.Enclosure.atan`, the series of degree `d`), which the kernel
evaluates (`atTabOK`).
-/
module

public import Mathri.Atan.F32.Kernel
public import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The enclosure of `arctan(i/64)` by the series of degree `d`. -/
def atE (d i : ℕ) : FloatLib.Numerics.RationalInterval :=
  FloatLib.Numerics.Enclosure.atan ((i : ℚ) / 64) d

/-- The entry `v` of index `i` against the enclosure: `0` at `i = 0`, otherwise within
`(1 + 1/64)·2^-53·lo` of both ends, `lo > 0` the lower one. -/
def atEntryOK (d i : ℕ) (v : ℚ) : Bool :=
  if i = 0 then v == 0 else
    let E := atE d i
    decide (0 < E.lo) && decide (|v - E.lo| ≤ 65 / 64 / 2 ^ 53 * E.lo) &&
      decide (|v - E.hi| ≤ 65 / 64 / 2 ^ 53 * E.lo)

/-- Every entry `i ≤ 64` of the table decodes and passes `atEntryOK`. -/
def atTabOK (d : ℕ) (T : List (BitVec 64)) : Bool :=
  (List.range 65).all fun i =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) with
    | some v => atEntryOK d i v
    | none => false

/-- The obligations of an instance. -/
structure AtInst (W : AtWords) (c1 c2 c3 : ℚ) (d : ℕ) : Prop where
  dec : (decodes W.wC1 c1 && decodes W.wC2 c2 && decodes W.wC3 c3) = true
  bnd : |c1 + 1 / 3| ≤ 1 / 2 ^ 54 ∧ |c2 - 1 / 5| ≤ 1 / 2 ^ 55 ∧ |c3 + 1 / 7| ≤ 1 / 2 ^ 55
  len : W.T.length = 128
  tab : atTabOK d W.T = true

theorem of_toRat? {v : Binary64} {q : ℚ} (h : ExecFloat.Binary.toRat? v = some q) :
    Fin64 v ∧ val v = q :=
  ⟨Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel v) h,
    ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩

/-- **The table**: the entry `i ≤ 64` is within `(1 + 1/64)·u·arctan(i/64)` of `arctan(i/64)`. -/
theorem AtInst.tab_spec {W : AtWords} {c1 c2 c3 : ℚ} {d : ℕ} (hI : AtInst W c1 c2 c3 d) {i : ℕ}
    (hi : i ≤ 64) :
    Fin64 (ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat : Binary64) - Real.arctan (i / 64)| ≤
        (1 + 1 / 64) * u * Real.arctan (i / 64) := by
  have h := List.all_eq_true.1 hI.tab i (List.mem_range.2 (by omega))
  cases hv : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (W.T.getD i 0).toNat : Binary64) with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some v =>
    rw [hv] at h
    obtain ⟨hf, hval⟩ := of_toRat? hv
    refine ⟨hf, ?_⟩
    rw [hval]
    unfold atEntryOK at h
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, beq_iff_eq] at h
      subst h; simp
    · simp only [hi0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hlo, h1⟩, h2⟩ := h
      have hc := FloatLib.Numerics.Enclosure.contains_atan ((i : ℚ) / 64) d
      have e : (((i : ℚ) / 64 : ℚ) : ℝ) = (i : ℝ) / 64 := by push_cast; ring
      rw [e] at hc
      obtain ⟨c1', c2'⟩ := hc
      have hlo' : (0 : ℝ) < (atE d i).lo := by exact_mod_cast hlo
      have h1' : |(v : ℝ) - (atE d i).lo| ≤ 65 / 64 / 2 ^ 53 * (atE d i).lo := by
        have := h1
        rw [← Rat.cast_le (K := ℝ)] at this; push_cast at this; exact this
      have h2' : |(v : ℝ) - (atE d i).hi| ≤ 65 / 64 / 2 ^ 53 * (atE d i).lo := by
        have := h2
        rw [← Rat.cast_le (K := ℝ)] at this; push_cast at this; exact this
      have hl : ((atE d i).lo : ℝ) ≤ Real.arctan (i / 64) := c1'
      have hh : Real.arctan (i / 64) ≤ (atE d i).hi := c2'
      have hu : (1 + 1 / 64) * u = 65 / 64 / 2 ^ 53 := by
        rw [show u = (2 : ℝ) ^ (-53 : ℤ) from rfl]; norm_num
      rw [hu]
      rw [abs_le] at h1' h2' ⊢
      constructor <;> nlinarith [h1'.1, h1'.2, h2'.1, h2'.2]

end Mathri.Atan
