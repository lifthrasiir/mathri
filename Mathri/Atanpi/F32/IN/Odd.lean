/-
The kernel path of `atanpif_in` and `asinpif_in` (`Mathri.Atanpi.F32.IN.Fn`, `AsinFn`), in every
mode (`odd_main_in`): the interval form of `Mathri.Atanpi.odd_main`. An odd function `F` whose
program runs a binary64 kernel `r` on the word of `|x|`, within `c·F|x|` of `F|x|`, puts the sign of
`x` back and takes the binary32 ends of the result (`Mathri.F32.cpTail2FM`), with the exceptions `X`
around it. Under a cell axiom with the margin `b ≥ c`, the ends enclose `F x` strictly.

The binary64 the ends are taken of lies strictly inside the cell of `F|x|`: the kernel's, by the
margin or, at a listed word, by the evaluation checks `oddHardOKS`; an exception's, by
`oddExcOKS`. Both are the checks of `oddHardOK` and `oddExcOK` with the open cell
(`Mathri.Atan.acpInCellS`) in place of the closed cell some modes accept, which the ends need.
-/
module

public import Mathri.Atanpi.F32.CR.Odd
public import Mathri.Atan.F32.CR.CellPoly.Near
public import Mathri.F32.EndsSel
import Mathri.Atan.F32.CR.CellPoly.Spec
import Mathri.F32.CellInSigned

@[expose] public section

namespace Mathri.Atanpi

open Mathri.F64 Mathri.Atan Mathri.CellPoly FloatLib.Floats
open Mathri.IR (Mode)
open Mathri.F32 (cpLook_some' cpLook_none')

/-! ## The checks -/

/-- `oddExcOK` with the open cell: every exception is one of `exact`, or a word whose magnitude,
not `skip`, is listed in `near` with a cell that holds its binary64 strictly, with the sign of the
word. -/
def oddExcOKS (exact X near : List (ℕ × ℕ)) (skip : ℕ) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) &&
    (exact.contains p ||
      (decide (p.1 % 2 ^ 31 ≠ skip) &&
        match near.lookup (p.1 % 2 ^ 31) with
        | some n => acpInCellS (decide (2 ^ 31 ≤ p.1)) n (f64w p.2)
        | none => false))

/-- `oddHardOK` with the open cell: for each sign, an exception, or the kernel's results in all
modes lie strictly inside the cell. -/
def oddHardOKS (near X : List (ℕ × ℕ)) (hard : List (ℕ × List ℕ)) : Bool :=
  hard.all fun p => decide (p.1 < 2 ^ 31) &&
    match near.lookup p.1 with
    | some n =>
      ((X.map Prod.fst).contains p.1 ||
        allModes.all fun m => acpInCellS false n (f64w (p.2.getD (modeIx m) 0))) &&
      ((X.map Prod.fst).contains (p.1 + 2 ^ 31) ||
        allModes.all fun m => acpInCellS true n (-f64w (p.2.getD (modeIx m) 0)))
    | none => false

/-! ## The kernel path -/

/-- `±a` with `a` in the cell of `F`: the ends of `F`. -/
theorem odd_ends_cell (m : Mode) {s : Binary64} (sf : Fin64 s) {F : ℝ} {n : ℕ}
    (hmax : |val s| ≤ F32.maxR) (hF : (2 : ℝ) ^ (-149 : ℤ) ≤ |F|) (hs : val s < 0 ↔ F < 0)
    (h1 : F32.g25 n < |val s|) (h2 : |val s| < F32.g25 (n + 1)) (hf1 : F32.g25 n < |F|)
    (hf2 : |F| < F32.g25 (n + 1)) :
    F32.EnclX (F32.tail2FM m s).1 (F32.tail2FM m s).2.1 F :=
  F32.tail2M_enclX_cell_signed m sf hmax hF hs h1 h2 hf1 hf2

/-- **The kernel path, interval form**: at an input word `u` (`w = u mod 2^31`, the word of
`|x|`, not the one `skip` that the axiom leaves out) where the exact value `F` has the sign of `u`
and the magnitude `V ≥ 2^-149`, a kernel result `r` within `c·V` of `V`, signed, with the exceptions
`X` around it, has the ends of `F` in `m`. -/
theorem odd_main_in (m : Mode) {exact X near : List (ℕ × ℕ)} {hard : List (ℕ × List ℕ)}
    {skip u : ℕ} (hu32 : u < 2 ^ 32) (hws : u % 2 ^ 31 ≠ skip)
    (hexs : ∀ p ∈ exact, p.1 % 2 ^ 31 = skip)
    {F V b c : ℝ} (hneg : F < 0 ↔ 2 ^ 31 ≤ u) (hvabs : |F| = V) (hV0 : 0 < V) (hV1 : V ≤ 1)
    (hF : (2 : ℝ) ^ (-149 : ℤ) ≤ V) (hcb : c ≤ b) (hc : c ≤ 1 / 2) {r : Binary64} (fr : Fin64 r)
    (er : |val r - V| ≤ c * V)
    (hax : match near.lookup (u % 2 ^ 31) with
      | some n => F32.g25 n < V ∧ V < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < V - b * V ∧ V + b * V < F32.g25 (n + 1))
    (hexc : oddExcOKS exact X near skip = true)
    (hcov : oddCover near hard = true) (hok : oddHardOKS near X hard = true)
    (hev : ∀ ys, (u % 2 ^ 31, ys) ∈ hard → r = f64w (ys.getD (modeIx m) 0)) :
    F32.EnclX (F32.cpTail2FM m X (BitVec.ofNat 32 u) (acpSgn (BitVec.ofNat 32 u) r)).1
      (F32.cpTail2FM m X (BitVec.ofNat 32 u) (acpSgn (BitVec.ofNat 32 u) r)).2.1 F := by
  obtain ⟨w, hwd⟩ : ∃ w, u % 2 ^ 31 = w := ⟨_, rfl⟩
  rw [hwd] at hax hev hws
  have hFa : (2 : ℝ) ^ (-149 : ℤ) ≤ |F| := by rw [hvabs]; exact hF
  -- the kernel `r`, positive and bounded
  have er' := abs_le.1 er
  have hcV : c * V ≤ 1 / 2 * V := mul_le_mul_of_nonneg_right hc hV0.le
  have hr0 : 0 < val r := by linarith only [er'.1, hcV, hV0]
  have hrmax : val r ≤ F32.maxR := by
    have hM : (2 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    linarith only [er'.2, hcV, hV1, hM]
  obtain ⟨sf, sabs, ssg, spos, sneg⟩ := sgn_spec hu32 fr hr0
  have fin : ∀ n : ℕ, F32.g25 n < val r → val r < F32.g25 (n + 1) → F32.g25 n < V →
      V < F32.g25 (n + 1) →
      F32.EnclX (F32.tail2FM m (acpSgn (BitVec.ofNat 32 u) r)).1
        (F32.tail2FM m (acpSgn (BitVec.ofNat 32 u) r)).2.1 F :=
    fun n a1 a2 v1 v2 => odd_ends_cell m sf (by rw [sabs]; exact hrmax) hFa
      (ssg.trans hneg.symm) (by rw [sabs]; exact a1) (by rw [sabs]; exact a2)
      (by rw [hvabs]; exact v1) (by rw [hvabs]; exact v2)
  unfold F32.cpTail2FM
  cases hL : cpLook X (BitVec.ofNat 32 u) with
  | some z =>
    -- an exception: its binary64 lies in the cell, with the sign of `x`
    obtain ⟨p, hpE, hpu, hpz⟩ := cpLook_some' hL
    rw [← hpz]
    have hp := List.all_eq_true.1 hexc p hpE
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : u = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu32,
        Nat.mod_eq_of_lt hp32, eq_comm] at this
    rcases hpc with he | ⟨hp1, hpc⟩
    · exact absurd (by rw [← hwd, hpx]; exact hexs p (List.contains_iff_mem.1 he)) hws
    · rw [← hpx, hwd] at hp1 hpc
      cases hl : near.lookup w with
      | none => rw [hl] at hpc; exact absurd hpc (by simp)
      | some n =>
        rw [hl] at hpc
        simp only at hpc
        obtain ⟨zf, zs, -, z1, z2, zmax⟩ := acpInCellS_spec hpc
        rw [hl] at hax
        obtain ⟨hv1, hv2⟩ := hax
        refine odd_ends_cell m zf zmax hFa ?_ z1 z2 (by rw [hvabs]; exact hv1)
          (by rw [hvabs]; exact hv2)
        rw [zs, hneg, decide_eq_true_eq]
  | none =>
    have hnone := cpLook_none' hL
    have hnot : ∀ v, v < 2 ^ 32 → (X.map Prod.fst).contains v = true → u ≠ v := by
      intro v hv hc e
      obtain ⟨b', hb⟩ : ∃ b, (v, b) ∈ X := by simpa using hc
      exact hnone _ hb (by rw [e])
    cases hl : near.lookup w with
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
      -- a hard input: its kernel results, evaluated in each mode, lie inside the cell
      have hcov := List.all_eq_true.1 hcov _ (mem_of_lookup hl)
      obtain ⟨ys, hp⟩ : ∃ ys, (w, ys) ∈ hard := by simpa using hcov
      have hys := List.all_eq_true.1 hok _ hp
      simp only [hl, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hys
      have hr := hev ys hp
      by_cases hpos : u < 2 ^ 31
      · have huw : u = w := by omega
        rcases hys.2.1 with hc | hc
        · exact absurd huw (hnot w (by omega) hc)
        · have hc := List.all_eq_true.1 hc m (mem_allModes m)
          obtain ⟨-, -, -, c1, c2, -⟩ := acpInCellS_spec hc
          have e : val r = val (f64w (ys.getD (modeIx m) 0)) := by rw [hr]
          rw [← e, abs_of_pos hr0] at c1 c2
          exact fin n c1 c2 hv1 hv2
      · have huw : u = w + 2 ^ 31 := by omega
        rcases hys.2.2 with hc | hc
        · exact absurd huw (hnot (w + 2 ^ 31) (by omega) hc)
        · have hc := List.all_eq_true.1 hc m (mem_allModes m)
          obtain ⟨-, -, -, c1, c2, -⟩ := acpInCellS_spec hc
          have hcn : acpSgn (BitVec.ofNat 32 u) r = -f64w (ys.getD (modeIx m) 0) := by
            rw [sneg (by omega), hr]
          rw [← hcn, sabs] at c1 c2
          exact fin n c1 c2 hv1 hv2

end Mathri.Atanpi
