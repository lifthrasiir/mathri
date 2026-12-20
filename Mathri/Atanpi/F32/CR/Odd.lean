/-
The kernel path of the binary32 `atanpif` and `asinpif` (`Mathri.Atanpi.F32.CR.Spec`,
`AsinSpec`): an odd function `f` whose program runs a binary64 kernel `r` on the word `w` of `|x|`,
within `c·f|x|` of `f|x|`, puts the sign of `x` back (`Mathri.Atan.acpSgn`) and rounds once, with
the exceptions `X` around it (`Mathri.CellPoly.cpExc`). Under a cell axiom with the margin `b ≥ c`
(the cell of `f|x|`, given for the listed `w`), the result is the rounding of `f x` in every mode
(`odd_main`), given the checks:

* `oddExcOK`: every exception is an exact value (`exact`, proved apart) or a listed word whose
  binary64, with the sign of the exception, rounds as the cell in every mode (`cpInCellMS`);
* `oddSkipCover`: the word the axiom leaves out (an exact value) is an exception for both signs;
* `oddCover`, `oddHardOK`, `oddHardEval`: every listed word is a hard input, whose kernel results,
  evaluated in each mode, round as the cell for each sign, or the signed word is an exception.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.Fn
public import Mathri.Log2.F32.CR.CellPoly.Near
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.CellPoly Mathri.Log2 FloatLib.Floats
open Mathri.IR (Mode)

/-! ## The checks -/

/-- Every exception `(u, z)`: one of `exact`, or a word whose magnitude, not `skip`, is listed in
`near` with a cell `n` such that `z` rounds, with the sign of `u`, as the cell does in every mode
(`cpInCellMS`). -/
def oddExcOK (exact X near : List (ℕ × ℕ)) (skip : ℕ) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) &&
    (exact.contains p ||
      (decide (p.1 % 2 ^ 31 ≠ skip) &&
        match near.lookup (p.1 % 2 ^ 31) with
        | some n => allModes.all fun m => cpInCellMS m n (decide (2 ^ 31 ≤ p.1)) (f64w p.2)
        | none => false))

/-- The word `skip` is past the kernel's words (below `hi`), or an exception for both signs. -/
def oddSkipCover (X : List (ℕ × ℕ)) (hi skip : ℕ) : Bool :=
  decide (hi ≤ skip) ||
    ((X.map Prod.fst).contains skip && (X.map Prod.fst).contains (skip + 2 ^ 31))

/-- Every listed input is a hard input. -/
def oddCover (near : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  near.all fun p => (hard.map Prod.fst).contains p.1

/-- Every hard input `(w, ys)`: a positive word listed in `near` with a cell `n`; for each sign, an
exception, or the binary64 words of `ys` at `modeIx m` with that sign round as the cell in each
mode `m` (`cpInCellMS`). -/
def oddHardOK (near X : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p => decide (p.1 < 2 ^ 31) &&
    match near.lookup p.1 with
    | some n =>
      ((X.map Prod.fst).contains p.1 ||
        allModes.all fun m => cpInCellMS m n false (f64w (p.2.getD (modeIx m) 0))) &&
      ((X.map Prod.fst).contains (p.1 + 2 ^ 31) ||
        allModes.all fun m => cpInCellMS m n true (-f64w (p.2.getD (modeIx m) 0)))
    | none => false

/-- At every hard input `(w, ys)` the kernel `K` of the mode `m` is the word of `ys` at
`modeIx m`: a check by evaluation. -/
def oddHardEval (m : Mode) (K : BitVec 32 → Binary64) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p => decide (K (BitVec.ofNat 32 p.1) = f64w (p.2.getD (modeIx m) 0))

theorem oddHardEval_append {m : Mode} {K : BitVec 32 → Binary64} {a b : List (ℕ × List ℕ)}
    (ha : oddHardEval m K a = true) (hb : oddHardEval m K b = true) :
    oddHardEval m K (a ++ b) = true := by
  unfold oddHardEval at *; rw [List.all_append, ha, hb]; rfl

/-! ## The sign -/

/-- The signed binary64 `acpSgn u y` of a positive `y`. -/
theorem sgn_spec {u : ℕ} (hu32 : u < 2 ^ 32) {y : Binary64} (fy : Fin64 y) (hy0 : 0 < val y) :
    Fin64 (acpSgn (BitVec.ofNat 32 u) y) ∧ |val (acpSgn (BitVec.ofNat 32 u) y)| = val y ∧
      (val (acpSgn (BitVec.ofNat 32 u) y) < 0 ↔ 2 ^ 31 ≤ u) ∧
      (u < 2 ^ 31 → acpSgn (BitVec.ofNat 32 u) y = y) ∧
      (2 ^ 31 ≤ u → acpSgn (BitVec.ofNat 32 u) y = -y) := by
  have c31 : (0x80000000#32).toNat = 2 ^ 31 := rfl
  have hu' : (BitVec.ofNat 32 u).toNat = u := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32]
  unfold acpSgn
  rw [hu', c31]
  by_cases hn : u < 2 ^ 31
  · rw [ite_eq_left hn]
    exact ⟨fy, abs_of_pos hy0, ⟨fun hl => absurd hl (not_lt.2 hy0.le), fun hc => by omega⟩,
      fun _ => rfl, fun hc => by omega⟩
  · rw [ite_eq_right hn, val_neg fy]
    exact ⟨neg_fin fy, by rw [abs_neg, abs_of_pos hy0],
      ⟨fun _ => by omega, fun _ => by linarith only [hy0]⟩, fun hc => by omega, fun _ => rfl⟩

/-- The word of `|x|`, as the mask of the word of `x`. -/
theorem odd_mask {u : ℕ} (hu32 : u < 2 ^ 32) :
    (BitVec.ofNat 32 u &&& 0x7fffffff#32) = BitVec.ofNat 32 (u % 2 ^ 31) := by
  apply BitVec.eq_of_toNat_eq
  rw [F32.word_abs_toNat u hu32, BitVec.toNat_ofNat]; omega

/-! ## The kernel path -/

/-- **The kernel path**: at an input word `u` (`w = u mod 2^31`, the word of `|x|`) where the
exact value `F` has the sign of `u` and the magnitude `V`, a kernel result `r` within `c·V` of `V`,
signed and rounded, with the exceptions `X` around it, rounds as `F` in `m`. -/
theorem odd_main (m : Mode) {exact X near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    {hi skip u : ℕ} (hu32 : u < 2 ^ 32) (hw1 : u % 2 ^ 31 < hi)
    {F V b c : ℝ} (hneg : F < 0 ↔ 2 ^ 31 ≤ u) (hvabs : |F| = V) (hV0 : 0 < V) (hV1 : V ≤ 1 / 2)
    (hcb : c ≤ b) (hc : c ≤ 1 / 2) {r : Binary64} (fr : Fin64 r) (er : |val r - V| ≤ c * V)
    (hax : u % 2 ^ 31 ≠ skip →
      match near.lookup (u % 2 ^ 31) with
      | some n => F32.g25 n < V ∧ V < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < V - b * V ∧ V + b * V < F32.g25 (n + 1))
    (hexc : oddExcOK exact X near skip = true) (hsk : oddSkipCover X hi skip = true)
    (hcov : oddCover near hard = true) (hok : oddHardOK near X hard = true)
    (hev : ∀ ys, (u % 2 ^ 31, ys) ∈ hard → r = f64w (ys.getD (modeIx m) 0))
    (hexact : ∀ p ∈ exact, p.1 = u → F32.IsRound m F (rndM m (f64w p.2))) :
    F32.IsRound m F
      (cpExc m X (BitVec.ofNat 32 u) (rndM m (acpSgn (BitVec.ofNat 32 u) r))) := by
  obtain ⟨w, hwd⟩ : ∃ w, u % 2 ^ 31 = w := ⟨_, rfl⟩
  rw [hwd] at hax hev hw1
  -- the kernel `r`, positive and below `1`
  have er' := abs_le.1 er
  have hr0 : 0 < val r := by
    have : c * V ≤ 1 / 2 * V := mul_le_mul_of_nonneg_right hc hV0.le
    linarith only [er'.1, this, hV0]
  have hrmax : val r ≤ F32.maxR := by
    have hM : (1 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    have : c * V ≤ 1 / 2 * V := mul_le_mul_of_nonneg_right hc hV0.le
    linarith only [er'.2, this, hV1, hM]
  obtain ⟨sf, sabs, ssg, spos, sneg⟩ := sgn_spec hu32 fr hr0
  have hs0 : val (acpSgn (BitVec.ofNat 32 u) r) ≠ 0 := by
    intro e; rw [e, abs_zero] at sabs; linarith only [sabs, hr0]
  have fin : ∀ n : ℕ, F32.g25 n < val r → val r < F32.g25 (n + 1) → F32.g25 n < V →
      V < F32.g25 (n + 1) → F32.IsRound m F (rndM m (acpSgn (BitVec.ofNat 32 u) r)) :=
    fun n a1 a2 v1 v2 => F32.isRound_of_cell_signed m n sf hs0 (ssg.trans hneg.symm)
      (by rw [sabs]; exact hrmax) (by rw [sabs]; exact a1) (by rw [sabs]; exact a2)
      (by rw [hvabs]; exact v1) (by rw [hvabs]; exact v2)
  have hX : ∀ v, (X.map Prod.fst).contains v = true → ∃ b, (v, b) ∈ X := by
    intro v hv; simpa using hv
  rcases cpExc_cases m X (BitVec.ofNat 32 u) (rndM m (acpSgn (BitVec.ofNat 32 u) r))
    with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    have hnot : ∀ v, v < 2 ^ 32 → (X.map Prod.fst).contains v = true → u ≠ v := by
      intro v hv hc e
      obtain ⟨b, hb⟩ := hX v hc
      exact hnone _ hb (by rw [e])
    -- the word the axiom leaves out is an exception
    have hw1' : w ≠ skip := by
      intro e
      simp only [oddSkipCover, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hsk
      rcases hsk with hs | hs
      · omega
      · rcases (by omega : u = skip ∨ u = skip + 2 ^ 31) with e' | e'
        · exact hnot _ (by omega) hs.1 e'
        · exact hnot _ (by omega) hs.2 e'
    have hc := hax hw1'
    cases hl : near.lookup w with
    | none =>
      rw [hl] at hc
      obtain ⟨n, h1, h2⟩ := hc
      have hb : c * V ≤ b * V := mul_le_mul_of_nonneg_right hcb hV0.le
      have hcV : 0 ≤ c * V := (abs_nonneg _).trans er
      exact fin n (by linarith only [h1, er'.1, hb]) (by linarith only [h2, er'.2, hb])
        (by linarith only [h1, hb, hcV]) (by linarith only [h2, hb, hcV])
    | some n =>
      rw [hl] at hc
      obtain ⟨hv1, hv2⟩ := hc
      -- a hard input: its kernel results, evaluated in each mode, round as the cell
      have hcov := List.all_eq_true.1 hcov _ (mem_of_lookup hl)
      obtain ⟨ys, hp⟩ : ∃ ys, (w, ys) ∈ hard := by simpa using hcov
      have hys := List.all_eq_true.1 hok _ hp
      simp only [hl, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hys
      have hr := hev ys hp
      have hvx1 : F32.g25 n < |F| := by rw [hvabs]; exact hv1
      have hvx2 : |F| < F32.g25 (n + 1) := by rw [hvabs]; exact hv2
      by_cases hpos : u < 2 ^ 31
      · have huw : u = w := by omega
        rcases hys.2.1 with hc | hc
        · exact absurd huw (hnot w (by omega) hc)
        · have hc := List.all_eq_true.1 hc m (mem_allModes m)
          rw [spos hpos, hr]
          exact cpInCellMS_spec hc (by rw [hneg]; simp only [Bool.false_eq_true, iff_false]; omega)
            hvx1 hvx2
      · have huw : u = w + 2 ^ 31 := by omega
        rcases hys.2.2 with hc | hc
        · exact absurd huw (hnot (w + 2 ^ 31) (by omega) hc)
        · have hc := List.all_eq_true.1 hc m (mem_allModes m)
          rw [sneg (by omega), hr]
          exact cpInCellMS_spec hc (by rw [hneg]; simp only [iff_true]; omega) hvx1 hvx2
  · -- an exception: an exact value, or a binary64 that rounds as the cell
    rw [hres]
    have hp := List.all_eq_true.1 hexc p hpE
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : u = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32,
        Nat.mod_eq_of_lt hp32] at this
    rcases hpc with he | ⟨hp1, hpc⟩
    · exact hexact p (by simpa using he) hpx.symm
    · rw [← hpx, hwd] at hp1 hpc
      cases hl : near.lookup w with
      | none => rw [hl] at hpc; exact absurd hpc (by simp)
      | some n =>
        rw [hl] at hpc
        simp only at hpc
        have hc := List.all_eq_true.1 hpc m (mem_allModes m)
        have hc' := hax hp1
        rw [hl] at hc'
        obtain ⟨hv1, hv2⟩ := hc'
        refine cpInCellMS_spec hc ?_ (by rw [hvabs]; exact hv1) (by rw [hvabs]; exact hv2)
        rw [hneg, decide_eq_true_eq]

end Mathri.Atanpi
