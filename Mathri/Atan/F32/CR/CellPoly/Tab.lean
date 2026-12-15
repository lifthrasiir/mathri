/-
The table `T` of `mathri_atanf_cr` (`Mathri.Atan.F32.CR.CellPoly.Fn`): `T[0] = 0`, each entry
`1 ≤ i ≤ 192` within `(1 + 1/64)·2^-53` of `arctan C[i]` relatively, and `T[193]` likewise of
`π/2`, against FloatLib's rational enclosure of the arctangent (`Enclosure.atan`, `π/2` as
`2·arctan 1`), which the kernel evaluates (`acpTOK`).
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Red

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats _root_.Real

set_option exponentiation.threshold 2000

/-- The enclosure of the angle of the entry `i`: `arctan C[i]`, or `π/2` at `193`. -/
def acpTE (d i : ℕ) : FloatLib.Numerics.RationalInterval :=
  if i = 193 then
    let E := FloatLib.Numerics.Enclosure.atan 1 d
    ⟨2 * E.lo, 2 * E.hi⟩
  else FloatLib.Numerics.Enclosure.atan (acpCQ i) d

/-- The entry `v` of index `i` against the enclosure: `0` at `i = 0`, otherwise within
`(1 + 1/64)·2^-53·lo` of both ends, `lo > 0` the lower one. -/
def acpTEntryOK (d i : ℕ) (v : ℚ) : Bool :=
  if i = 0 then v == 0 else
    let E := acpTE d i
    decide (0 < E.lo) && decide (|v - E.lo| ≤ 65 / 64 / 2 ^ 53 * E.lo) &&
      decide (|v - E.hi| ≤ 65 / 64 / 2 ^ 53 * E.lo)

/-- The table has 256 entries, and every entry `i ≤ 193` decodes and passes `acpTEntryOK`. -/
def acpTOK (d : ℕ) (T : List (BitVec 64)) : Bool :=
  T.length == 256 && (List.range 194).all fun i =>
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) with
    | some v => acpTEntryOK d i v
    | none => false

/-- The angle of the entry `i`. -/
noncomputable def acpTarget (i : ℕ) : ℝ := if i = 193 then π / 2 else arctan (acpCQ i)

theorem acpTarget_nonneg (i : ℕ) : 0 ≤ acpTarget i := by
  unfold acpTarget
  split_ifs
  · positivity
  · apply arctan_nonneg.2
    unfold acpCQ
    split_ifs
    · simp
    · push_cast; positivity

private theorem acpTE_contains (d i : ℕ) : (acpTE d i).Contains (acpTarget i) := by
  unfold acpTE acpTarget
  split_ifs
  · have h := FloatLib.Numerics.Enclosure.contains_atan 1 d
    rw [Rat.cast_one, arctan_one] at h
    obtain ⟨h1, h2⟩ := h
    constructor
    · change ((2 * (FloatLib.Numerics.Enclosure.atan 1 d).lo : ℚ) : ℝ) ≤ π / 2
      push_cast; linarith only [h1]
    · change π / 2 ≤ ((2 * (FloatLib.Numerics.Enclosure.atan 1 d).hi : ℚ) : ℝ)
      push_cast; linarith only [h2]
  · exact FloatLib.Numerics.Enclosure.contains_atan _ d

/-- **The table**: the entry `i ≤ 193` is within `(1 + 1/64)·2^-53` of its angle relatively. -/
theorem acpT_spec {d : ℕ} {T : List (BitVec 64)} (hT : acpTOK d T = true) {i : ℕ} (hi : i ≤ 193) :
    Fin64 (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) ∧
      |val (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) - acpTarget i| ≤
        65 / 64 / 2 ^ 53 * acpTarget i := by
  simp only [acpTOK, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hT
  have h := hT.2 i (by omega)
  cases hv : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) with
  | none => rw [hv] at h; exact absurd h (by simp)
  | some v =>
    rw [hv] at h
    have hf : Fin64 (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) :=
      Formats.BinaryInterchange.Model.Algebraic.isFinite_of_toRat?_eq_some
        (value := ExecFloat.Binary.toModel (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat)) hv
    have hval : val (ExecFloat.Binary.ofNatBits (T.getD i 0).toNat : Binary64) = v :=
      ExecFloat.Binary.toReal_of_toRat?_eq_some hv
    refine ⟨hf, ?_⟩
    rw [hval]
    unfold acpTEntryOK at h
    by_cases hi0 : i = 0
    · subst hi0
      simp only [↓reduceIte, beq_iff_eq] at h
      subst h
      simp [acpTarget, acpCQ]
    · simp only [hi0, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨hlo, h1⟩, h2⟩ := h
      obtain ⟨c1, c2⟩ := acpTE_contains d i
      have hlo' : (0 : ℝ) < (acpTE d i).lo := by exact_mod_cast hlo
      have h1' : |(v : ℝ) - (acpTE d i).lo| ≤ 65 / 64 / 2 ^ 53 * (acpTE d i).lo := by
        have := h1
        rw [← Rat.cast_le (K := ℝ)] at this; push_cast at this; exact this
      have h2' : |(v : ℝ) - (acpTE d i).hi| ≤ 65 / 64 / 2 ^ 53 * (acpTE d i).lo := by
        have := h2
        rw [← Rat.cast_le (K := ℝ)] at this; push_cast at this; exact this
      have hl : ((acpTE d i).lo : ℝ) ≤ acpTarget i := c1
      have hh : acpTarget i ≤ (acpTE d i).hi := c2
      rw [abs_le] at h1' h2' ⊢
      constructor <;> nlinarith only [h1'.1, h1'.2, h2'.1, h2'.2, hl, hh, hlo']

end Mathri.Atan
