/-
The inputs of the CellPoly `sinpif` and `cospif` whose result lies near a point of the 25-bit grid
(the lists of `Mathri.TMD.sinpif_cell` and `cospif_cell`): the kernel's real result
`Q = r·P(r²)`, widened by its relative error `ε`, lies in the cell of `|f(x)|`. Decided in rational
arithmetic by `pcNearOK` (`pcNearOK_spec`); `r` comes from the fractional part of `|x|`, the same
for both `K` that a mode may take (`pc_rS_floor`, `pc_rC_floor`).
-/
module

public import Mathri.Pi.F32.CR.CellPoly.Red
public import Mathri.F32.CellPoly

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.Kernel Mathri.CellPoly FloatLib.Floats

/-- The polynomial in `ℚ`, by Horner's rule as `hornerR`. -/
def pcHornerQ (S : ℚ) : ℚ → List ℚ → ℚ
  | c, [] => c
  | c, d :: ds => S * pcHornerQ S d ds + c

theorem pcHornerQ_cast (S : ℚ) : ∀ (c : ℚ) (cs : List ℚ),
    ((pcHornerQ S c cs : ℚ) : ℝ) = hornerR (S : ℝ) (c : ℝ) (cs.map (fun q : ℚ => (q : ℝ)))
  | c, [] => rfl
  | c, d :: ds => by
    simp only [pcHornerQ, hornerR, List.map_cons]
    push_cast
    rw [pcHornerQ_cast S d ds]

/-- The reduced argument from the fractional part `f` of `|x|`: `sinpi`'s `1/2 - |1/2 - f|`,
`cospi`'s `|1/2 - f|`. -/
def pcRQ (cos : Bool) (f : ℚ) : ℚ := if cos then |1 / 2 - f| else 1 / 2 - |1 / 2 - f|

/-- `Q(1 ± ε)` strictly inside the cell `n`. -/
def pcCellOK (ε : ℚ) (n : ℕ) (Q : ℚ) : Bool :=
  decide (g25Q n < Q * (1 - ε)) && decide (Q * (1 + ε) < g25Q (n + 1))

/-- The check of one listed input: the word `w` of `|x|`, the cell `n` of `|f(x)|`. -/
def pcNearOK1 (cos : Bool) (c : ℚ) (cs : List ℚ) (ε : ℚ) (w n : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) with
  | none => false
  | some a =>
    let r := pcRQ cos (a - ⌊a⌋)
    pcCellOK ε n (r * pcHornerQ (r * r) c cs)

/-- Every listed input not in `skip` passes. -/
def pcNearOK (cos : Bool) (c : ℚ) (cs : List ℚ) (ε : ℚ) (near : List (ℕ × ℕ)) (skip : List ℕ) :
    Bool :=
  near.all fun p => skip.contains p.1 || pcNearOK1 cos c cs ε p.1 p.2

/-- The real reduced argument from `t = A - K`. -/
noncomputable def pcRR (cos : Bool) (t : ℝ) : ℝ :=
  if cos then abs (1 / 2 - |t|) else 1 / 2 - abs (1 / 2 - |t|)

theorem pcRR_floor (cos : Bool) {A : ℝ} {K : ℤ} (h : |A - K| ≤ 1) :
    pcRR cos (A - K) =
      if cos then |1 / 2 - (A - ⌊A⌋)| else 1 / 2 - |1 / 2 - (A - ⌊A⌋)| := by
  cases cos
  · simp only [pcRR, Bool.false_eq_true, ite_false]; exact pc_rS_floor h
  · simp only [pcRR, ite_true]; exact pc_rC_floor h

theorem pcRQ_cast (cos : Bool) (f : ℚ) :
    ((pcRQ cos f : ℚ) : ℝ) = if cos then |1 / 2 - (f : ℝ)| else 1 / 2 - |1 / 2 - (f : ℝ)| := by
  cases cos <;> simp [pcRQ]

/-- **A listed input that passes**: for every `K` within 1 of `|x|`, a real within `ε·Q` of the
kernel's `Q` lies in the cell `n`. -/
theorem pcNearOK_spec {cos : Bool} {c : ℚ} {cs : List ℚ} {ε : ℚ} {near : List (ℕ × ℕ)}
    {skip : List ℕ} (hok : pcNearOK cos c cs ε near skip = true) {x : Binary32} {n : ℕ}
    (hl : (ExecFloat.Binary.toNatBits x, n) ∈ near)
    (hs : skip.contains (ExecFloat.Binary.toNatBits x) = false)
    {K : ℤ} (hK : |F32.val x - K| ≤ 1) {y : ℝ}
    (hy : |y - pcRR cos (F32.val x - K) *
        hornerR (pcRR cos (F32.val x - K) ^ 2) (c : ℝ) (cs.map (fun q : ℚ => (q : ℝ)))| ≤
      (ε : ℝ) * (pcRR cos (F32.val x - K) *
        hornerR (pcRR cos (F32.val x - K) ^ 2) (c : ℝ) (cs.map (fun q : ℚ => (q : ℝ))))) :
    F32.g25 n < y ∧ y < F32.g25 (n + 1) := by
  simp only [pcNearOK, List.all_eq_true] at hok
  have h1 := hok _ hl
  simp only [hs, Bool.false_or] at h1
  unfold pcNearOK1 at h1
  rw [ExecFloat.Binary.ofNatBits_toNatBits x] at h1
  split at h1
  · exact absurd h1 (by simp)
  rename_i a ha
  have hxa : F32.val x = a := ExecFloat.Binary.toReal_of_toRat?_eq_some ha
  have hfl : ⌊F32.val x⌋ = ⌊a⌋ := by rw [hxa]; exact_mod_cast Rat.floor_cast a
  have hr : pcRR cos (F32.val x - K) = ((pcRQ cos (a - ⌊a⌋) : ℚ) : ℝ) := by
    rw [pcRR_floor cos hK, pcRQ_cast, hfl, hxa]; push_cast; rfl
  have hQ : pcRR cos (F32.val x - K) *
      hornerR (pcRR cos (F32.val x - K) ^ 2) (c : ℝ) (cs.map (fun q : ℚ => (q : ℝ))) =
      (((pcRQ cos (a - ⌊a⌋)) * pcHornerQ (pcRQ cos (a - ⌊a⌋) * pcRQ cos (a - ⌊a⌋)) c cs : ℚ)
        : ℝ) := by
    rw [hr, Rat.cast_mul, pcHornerQ_cast, Rat.cast_mul, sq]
  rw [hQ] at hy
  simp only [pcCellOK, Bool.and_eq_true, decide_eq_true_eq] at h1
  generalize pcRQ cos (a - ⌊a⌋) * pcHornerQ (pcRQ cos (a - ⌊a⌋) * pcRQ cos (a - ⌊a⌋)) c cs = Q
    at hy h1
  obtain ⟨c1, c2⟩ := h1
  have r1 := (Rat.cast_lt (K := ℝ)).2 c1
  have r2 := (Rat.cast_lt (K := ℝ)).2 c2
  push_cast at r1 r2
  rw [g25Q_eq] at r1 r2
  obtain ⟨a1, a2⟩ := abs_le.1 hy
  constructor <;> linarith

end Mathri.Pi
