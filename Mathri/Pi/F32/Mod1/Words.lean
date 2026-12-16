/-
The IEEE words of `Mathri.Pi.F32.Mod1.Fn` at the zeros and poles. At an integer `a`, `a1 = a - 4M`
is one of `±0, ±1, ±2`; at a half-integer, one of `±1/2, ±3/2`. On these few words the whole
program after `a1` is a closed term: `spOK` lists what it must give, and an instance checks it by
evaluation (`decide +kernel`).
-/
module

public import Mathri.Pi.F32.Mod1.Fn
public import Mathri.Pi.F32.Spec
import FloatLib.Floats.Formats.BinaryInterchange.DirectedSemantics.Rational.RoundingSemantics.Value

@[expose] public section

namespace Mathri.Pi.Mod1

open Mathri.F32 Mathri.Pi FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The words of the integers `-2 … 2`, with their value. -/
def intW : List (Nat × ℤ) :=
  [(0, 0), (0x80000000, 0), (0x3f800000, 1), (0xbf800000, -1), (0x40000000, 2), (0xc0000000, -2)]

/-- The words of `j + 1/2` for `j = -2 … 1`, with `j`. -/
def halfW : List (Nat × ℤ) := [(0x3f000000, 0), (0xbf000000, -1), (0x3fc00000, 1), (0xbfc00000, -2)]

/-- What the program after `a1` must give at the special points: `sinpi` and `cospi` `+0`,
`tanpi` `±0` and `±∞` by the parity. -/
def spOK (nf : Bool) (c : Binary32) (cs : List Binary32) : Bool :=
  intW.all (fun e =>
    ExecFloat.Binary.toNatBits (mMain nf c cs .sin (ExecFloat.Binary.ofNatBits e.1)) == 0 &&
    ExecFloat.Binary.toNatBits (mMain nf c cs .tan (ExecFloat.Binary.ofNatBits e.1)) ==
      (e.2 % 2).toNat * 2 ^ 31) &&
  halfW.all (fun e =>
    ExecFloat.Binary.toNatBits (mMain nf c cs .cos (ExecFloat.Binary.ofNatBits e.1)) == 0 &&
    ExecFloat.Binary.toNatBits (mMain nf c cs .tan (ExecFloat.Binary.ofNatBits e.1)) ==
      0x7f800000 + (e.2 % 2).toNat * 2 ^ 31)

theorem spOK_int {nf : Bool} {c : Binary32} {cs : List Binary32} (h : spOK nf c cs = true) {e : Nat × ℤ}
    (he : e ∈ intW) :
    ExecFloat.Binary.toNatBits (mMain nf c cs .sin (ExecFloat.Binary.ofNatBits e.1)) = 0 ∧
    ExecFloat.Binary.toNatBits (mMain nf c cs .tan (ExecFloat.Binary.ofNatBits e.1)) =
      (e.2 % 2).toNat * 2 ^ 31 := by
  unfold spOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.1 e he

theorem spOK_half {nf : Bool} {c : Binary32} {cs : List Binary32} (h : spOK nf c cs = true) {e : Nat × ℤ}
    (he : e ∈ halfW) :
    ExecFloat.Binary.toNatBits (mMain nf c cs .cos (ExecFloat.Binary.ofNatBits e.1)) = 0 ∧
    ExecFloat.Binary.toNatBits (mMain nf c cs .tan (ExecFloat.Binary.ofNatBits e.1)) =
      0x7f800000 + (e.2 % 2).toNat * 2 ^ 31 := by
  unfold spOK at h
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at h
  exact h.2 e he

/-! ## Words from values -/

/-- A nonzero binary32 is the word of its value. -/
theorem eq_word {x : Binary32} {w : Nat} {q : ℚ} (hd : decodes w q = true)
    (hv : val x = q) (hq : q ≠ 0) : x = ExecFloat.Binary.ofNatBits w := by
  obtain ⟨wf, wv⟩ := F32.of_decodes hd
  apply Configured.Family.toModel_injective
  exact Model.eq_of_toReal_eq_of_nonzero (hv.trans wv.symm) (fun h => hq (by
    have : ((q : ℚ) : ℝ) = 0 := hv ▸ h
    exact_mod_cast this))

theorem eq_zero_word {t : Binary32} (ht : Fin32 t) (h0 : val t = 0) :
    t = ExecFloat.Binary.ofNatBits 0 ∨ t = ExecFloat.Binary.ofNatBits 0x80000000 := by
  obtain ⟨zf, zv⟩ := F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  obtain ⟨nf, nv⟩ := F32.of_decodes (w := 0x80000000) (q := 0) (by decide +kernel)
  push_cast at zv nv
  cases hs : (Configured.Family.toModel t).signBit
  · left
    apply Configured.Family.toModel_injective
    exact Model.eq_of_toReal_eq ht zf (h0.trans zv.symm) (fun _ => hs.trans (by decide +kernel))
  · right
    apply Configured.Family.toModel_injective
    exact Model.eq_of_toReal_eq ht nf (h0.trans nv.symm) (fun _ => hs.trans (by decide +kernel))

/-- A binary32 integer of magnitude at most `2` is one of the words of `intW`. -/
theorem int_word {x : Binary32} (hx : Fin32 x) {j : ℤ} (hv : val x = j) (h2 : |val x| ≤ 2) :
    ∃ e ∈ intW, x = ExecFloat.Binary.ofNatBits e.1 ∧ e.2 = j := by
  have h2' := abs_le.mp h2
  rw [hv] at h2'
  have hlo : -2 ≤ j := by exact_mod_cast h2'.1
  have hhi : j ≤ 2 := by exact_mod_cast h2'.2
  interval_cases j
  · exact ⟨(0xc0000000, -2), by decide, eq_word (q := -2) (by decide +kernel) (by rw [hv]; norm_num)
      (by norm_num), rfl⟩
  · exact ⟨(0xbf800000, -1), by decide, eq_word (q := -1) (by decide +kernel) (by rw [hv]; norm_num)
      (by norm_num), rfl⟩
  · rcases eq_zero_word hx (by rw [hv]; norm_num) with e | e
    · exact ⟨(0, 0), by decide, e, rfl⟩
    · exact ⟨(0x80000000, 0), by decide, e, rfl⟩
  · exact ⟨(0x3f800000, 1), by decide, eq_word (q := 1) (by decide +kernel) (by rw [hv]; norm_num)
      (by norm_num), rfl⟩
  · exact ⟨(0x40000000, 2), by decide, eq_word (q := 2) (by decide +kernel) (by rw [hv]; norm_num)
      (by norm_num), rfl⟩

/-- A binary32 `j + 1/2` of magnitude at most `2` is one of the words of `halfW`. -/
theorem half_word {x : Binary32} {j : ℤ} (hv : val x = j + 1 / 2)
    (h2 : |val x| ≤ 2) : ∃ e ∈ halfW, x = ExecFloat.Binary.ofNatBits e.1 ∧ e.2 = j := by
  have h2' := abs_le.mp h2
  rw [hv] at h2'
  have hlo : -2 ≤ j := by
    have : (-3 : ℝ) < j := by linarith only [h2'.1]
    have : (-3 : ℤ) < j := by exact_mod_cast this
    omega
  have hhi : j ≤ 1 := by
    have : (j : ℝ) < 2 := by linarith only [h2'.2]
    have : j < 2 := by exact_mod_cast this
    omega
  interval_cases j
  · exact ⟨(0xbfc00000, -2), by decide, eq_word (q := -3 / 2) (by decide +kernel)
      (by rw [hv]; norm_num) (by norm_num), rfl⟩
  · exact ⟨(0xbf000000, -1), by decide, eq_word (q := -1 / 2) (by decide +kernel)
      (by rw [hv]; norm_num) (by norm_num), rfl⟩
  · exact ⟨(0x3f000000, 0), by decide, eq_word (q := 1 / 2) (by decide +kernel)
      (by rw [hv]; norm_num) (by norm_num), rfl⟩
  · exact ⟨(0x3fc00000, 1), by decide, eq_word (q := 3 / 2) (by decide +kernel)
      (by rw [hv]; norm_num) (by norm_num), rfl⟩

/-! ## The positive path at the special points -/

variable {nf : Bool} {c : Binary32} {cs : List Binary32}

/-- `a1` at an integer `a = m`: a word of `intW` with `m ≡ j (mod 2)`. -/
theorem a1_int {a : Binary32} (ha : Fin32 a) {m : ℕ} (hm : val a = m) (h24 : val a < 2 ^ 24) :
    ∃ e ∈ intW, mA a = ExecFloat.Binary.ofNatBits e.1 ∧ (e.2 % 2).toNat = m % 2 := by
  obtain ⟨M, hA⟩ := mA_A1 ha (by rw [hm]; positivity) h24
  have hv : val (mA a) = ((m - 4 * M : ℤ) : ℝ) := by rw [hA.val_eq, hm]; push_cast; ring
  obtain ⟨e, he, hx, hj⟩ := int_word hA.fin hv hA.le2
  exact ⟨e, he, hx, by rw [hj]; omega⟩

/-- `a1` at `a = m + 1/2`: a word of `halfW` with `m ≡ j (mod 2)`. -/
theorem a1_half {a : Binary32} (ha : Fin32 a) {m : ℕ} (hm : val a = m + 1 / 2) :
    ∃ e ∈ halfW, mA a = ExecFloat.Binary.ofNatBits e.1 ∧ (e.2 % 2).toNat = m % 2 := by
  have h0 : 0 ≤ val a := by rw [hm]; positivity
  have h24 : val a < 2 ^ 24 := by
    have := half_small ha (n := m) (by rw [hm]; push_cast; ring)
    rwa [abs_of_nonneg h0] at this
  obtain ⟨M, hA⟩ := mA_A1 ha h0 h24
  have hv : val (mA a) = ((m - 4 * M : ℤ) : ℝ) + 1 / 2 := by rw [hA.val_eq, hm]; push_cast; ring
  obtain ⟨e, he, hx, hj⟩ := half_word hv hA.le2
  exact ⟨e, he, hx, by rw [hj]; omega⟩

theorem pos_sin_int (h : spOK nf c cs = true) {a : Binary32} (ha : Fin32 a) {m : ℕ} (hm : val a = m)
    (h24 : val a < 2 ^ 24) : ExecFloat.Binary.toNatBits (mPos nf c cs .sin a) = 0 := by
  obtain ⟨e, he, hx, -⟩ := a1_int ha hm h24
  unfold mPos; rw [hx]; exact (spOK_int h he).1

theorem pos_tan_int (h : spOK nf c cs = true) {a : Binary32} (ha : Fin32 a) {m : ℕ} (hm : val a = m)
    (h24 : val a < 2 ^ 24) :
    ExecFloat.Binary.toNatBits (mPos nf c cs .tan a) = m % 2 * 2 ^ 31 := by
  obtain ⟨e, he, hx, hp⟩ := a1_int ha hm h24
  unfold mPos; rw [hx, (spOK_int h he).2, hp]

theorem pos_cos_half (h : spOK nf c cs = true) {a : Binary32} (ha : Fin32 a) {m : ℕ}
    (hm : val a = m + 1 / 2) : ExecFloat.Binary.toNatBits (mPos nf c cs .cos a) = 0 := by
  obtain ⟨e, he, hx, -⟩ := a1_half ha hm
  unfold mPos; rw [hx]; exact (spOK_half h he).1

theorem pos_tan_half (h : spOK nf c cs = true) {a : Binary32} (ha : Fin32 a) {m : ℕ}
    (hm : val a = m + 1 / 2) :
    ExecFloat.Binary.toNatBits (mPos nf c cs .tan a) = 0x7f800000 + m % 2 * 2 ^ 31 := by
  obtain ⟨e, he, hx, hp⟩ := a1_half ha hm
  unfold mPos; rw [hx, (spOK_half h he).2, hp]

end Mathri.Pi.Mod1
