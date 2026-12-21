/-
The kernel path of `acospif_in` (`Mathri.Atanpi.F32.IN.AcosSpec`), in every mode (`pos_main_in`):
the interval form of `Mathri.Atanpi.pos_main`. A positive function `F` whose program runs a binary64
kernel `r` on the word `u` of `x`, within `c·F x` of `F x`, takes the binary32 ends of the result
(`Mathri.F32.cpTail2FM`), with the exceptions `X` around it. Under a cell axiom with the margin
`b ≥ c`, the ends enclose `F x` strictly.

As for `Mathri.Atanpi.odd_main_in`, the binary64 the ends are taken of lies strictly inside the cell
of `F x`: the checks `posExcOKS` and `posHardOKS` are those of `posExcOK` and `posHardOK` with the
open cell (`Mathri.Atan.acpInCellS`).
-/
module

public import Mathri.Atanpi.F32.CR.Pos
public import Mathri.Atan.F32.CR.CellPoly.Near
public import Mathri.F32.EndsSel
import Mathri.Atan.F32.CR.CellPoly.Spec
import Mathri.F32.CellInSigned
import Mathri.Atanpi.F32.IN.Odd

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.CellPoly FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.F32 (cpLook_some' cpLook_none')

/-- `posExcOK` with the open cell. -/
def posExcOKS (X near : List (ℕ × ℕ)) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => acpInCellS false n (f64w p.2)
    | none => false

/-- `posHardOK` with the open cell. -/
def posHardOKS (near X : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n =>
      (X.map Prod.fst).contains p.1 ||
        allModes.all fun m => acpInCellS false n (f64w (p.2.getD (modeIx m) 0))
    | none => false

/-- **The kernel path, interval form**: at an input word `u` where the exact value `V ≥ 2^-149` is
positive, a kernel result `r` within `c·V` of `V`, with the exceptions `X` around it, has the ends
of `V` in `m`. -/
theorem pos_main_in (m : Mode) {X near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)} {u : ℕ}
    (hu32 : u < 2 ^ 32) {V b c : ℝ} (hV0 : 0 < V) (hV1 : V ≤ 1)
    (hF : (2 : ℝ) ^ (-149 : ℤ) ≤ V) (hcb : c ≤ b) (hc : c ≤ 1 / 2) {r : Binary64} (fr : Fin64 r)
    (er : |val r - V| ≤ c * V)
    (hax : match near.lookup u with
      | some n => F32.g25 n < V ∧ V < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < V - b * V ∧ V + b * V < F32.g25 (n + 1))
    (hexc : posExcOKS X near = true)
    (hcov : oddCover near hard = true) (hok : posHardOKS near X hard = true)
    (hev : ∀ ys, (u, ys) ∈ hard → r = f64w (ys.getD (modeIx m) 0)) :
    F32.EnclX (F32.cpTail2FM m X (BitVec.ofNat 32 u) r).1
      (F32.cpTail2FM m X (BitVec.ofNat 32 u) r).2.1 V := by
  have er' := abs_le.1 er
  have hcV : c * V ≤ 1 / 2 * V := mul_le_mul_of_nonneg_right hc hV0.le
  have hr0 : 0 < val r := by linarith only [er'.1, hcV, hV0]
  have hrmax : val r ≤ F32.maxR := by
    have hM : (2 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    linarith only [er'.2, hcV, hV1, hM]
  have fin : ∀ n : ℕ, F32.g25 n < val r → val r < F32.g25 (n + 1) → F32.g25 n < V →
      V < F32.g25 (n + 1) →
      F32.EnclX (F32.tail2FM m r).1 (F32.tail2FM m r).2.1 V :=
    fun n a1 a2 v1 v2 => odd_ends_cell m fr (n := n) (by rw [abs_of_pos hr0]; exact hrmax)
      (by rw [abs_of_pos hV0]; exact hF) ⟨fun h => absurd h (not_lt.2 hr0.le), fun h => absurd h
        (not_lt.2 hV0.le)⟩ (by rw [abs_of_pos hr0]; exact a1) (by rw [abs_of_pos hr0]; exact a2)
      (by rw [abs_of_pos hV0]; exact v1) (by rw [abs_of_pos hV0]; exact v2)
  unfold F32.cpTail2FM
  cases hL : cpLook X (BitVec.ofNat 32 u) with
  | some z =>
    obtain ⟨p, hpE, hpu, hpz⟩ := cpLook_some' hL
    rw [← hpz]
    have hp := List.all_eq_true.1 hexc p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : u = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32,
        Nat.mod_eq_of_lt hp32, eq_comm] at this
    rw [← hpx] at hpc
    cases hl : near.lookup u with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc
      simp only at hpc
      obtain ⟨zf, -, -, z1, z2, zmax⟩ := acpInCellS_spec hpc
      rw [hl] at hax
      obtain ⟨hv1, hv2⟩ := hax
      refine odd_ends_cell m zf zmax (by rw [abs_of_pos hV0]; exact hF) ?_ z1 z2
        (by rw [abs_of_pos hV0]; exact hv1) (by rw [abs_of_pos hV0]; exact hv2)
      constructor
      · intro h; exact absurd h (by
          have := (acpInCellS_spec hpc).2.1
          simp only [Bool.false_eq_true, iff_false] at this; exact this)
      · intro h; exact absurd h (not_lt.2 hV0.le)
  | none =>
    have hnone := cpLook_none' hL
    cases hl : near.lookup u with
    | none =>
      rw [hl] at hax
      obtain ⟨n, h1, h2⟩ := hax
      have hb : c * V ≤ b * V := mul_le_mul_of_nonneg_right hcb hV0.le
      have hcV0 : 0 ≤ c * V := (abs_nonneg _).trans er
      exact fin n (by linarith only [h1, er'.1, hb]) (by linarith only [h2, er'.2, hb])
        (by linarith only [h1, hb, hcV0]) (by linarith only [h2, hb, hcV0])
    | some n =>
      rw [hl] at hax
      obtain ⟨hv1, hv2⟩ := hax
      have hcov := List.all_eq_true.1 hcov _ (mem_of_lookup hl)
      obtain ⟨ys, hp⟩ : ∃ ys, (u, ys) ∈ hard := by simpa using hcov
      have hys := List.all_eq_true.1 hok _ hp
      simp only [hl, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hys
      rcases hys.2 with hc | hc
      · obtain ⟨b', hb⟩ : ∃ b, (u, b) ∈ X := by simpa using hc
        exact absurd (by rfl) (hnone _ hb)
      · have hc := List.all_eq_true.1 hc m (mem_allModes m)
        obtain ⟨-, -, -, c1, c2, -⟩ := acpInCellS_spec hc
        have e : val r = val (f64w (ys.getD (modeIx m) 0)) := by rw [hev ys hp]
        rw [← e, abs_of_pos hr0] at c1 c2
        exact fin n c1 c2 hv1 hv2

end Mathri.Atanpi
