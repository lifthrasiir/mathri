/-
The kernel path of the CellPoly `asinhf`, `acoshf` and `atanhf`, for any of the three
(`cp_main`): at a positive word `ax` of the axiom's domain, with `F = F(|x|) > 0`, the exceptions
around the rounded kernel (`Mathri.Asinh.cpExcS`) give the rounding of `±F` in the mode `m`, the
sign `-` when `ax < ux` (a negative `x` of an odd function), from the axiom's statement at `ax` and
the checks of the instance:

* away from the 25-bit grid (the axiom's unlisted inputs), the kernel's `y` lies within
  `3·2^-50·F` of `F`, so in the cell of `F`;
* the listed inputs are exceptions whose binary64 lies in the cell (`cpExcOKS`), or have their
  kernel result evaluated in each mode (`cpEvalOK`, `cpEvalRun`); `cpCover` checks that every
  listed input is one or the other.

A binary64 of the sign of `±F` whose magnitude lies in the cell of `F` rounds like `±F` in every
mode (`Mathri.F32.isRound_of_cell_signed`).
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Check
public import Mathri.Asinh.F32.CR.CellPoly.Fn
public import Mathri.Asinh.F32.CR.CellPoly.TMD
public import Mathri.F32.CellNeg
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-- Every listed input is evaluated or an exception: its word is among `keys`. -/
def cpCover (near : List (ℕ × ℕ)) (keys : List ℕ) : Bool :=
  near.all fun p => keys.contains p.1

/-- The meaning of `cpCover`. -/
theorem cpCover_spec {near : List (ℕ × ℕ)} {keys : List ℕ} (h : cpCover near keys = true)
    {w n : ℕ} (hl : near.lookup w = some n) : w ∈ keys := by
  unfold cpCover at h
  have h1 := List.all_eq_true.1 h _ (mem_of_lookup hl)
  simpa only [List.contains_iff_mem] using h1

private theorem cpLook_none {E : List (ℕ × ℕ)} {a : BitVec 32} (h : cpLook E a = none) :
    ∀ p ∈ E, a ≠ BitVec.ofNat 32 p.1 := by
  induction E with
  | nil => simp
  | cons p l ih =>
    by_cases hw : a = BitVec.ofNat 32 p.1
    · simp only [cpLook, hw, ↓reduceIte, reduceCtorEq] at h
    · simp only [cpLook, hw, ↓reduceIte] at h
      intro q hq
      rcases List.mem_cons.1 hq with rfl | hq
      · exact hw
      · exact ih h q hq

private theorem cpLook_some {E : List (ℕ × ℕ)} {a : BitVec 32} {z : ℕ} (h : cpLook E a = some z) :
    ∃ p ∈ E, BitVec.ofNat 32 p.1 = a ∧ p.2 = z := by
  induction E with
  | nil => simp [cpLook] at h
  | cons p l ih =>
    by_cases hw : a = BitVec.ofNat 32 p.1
    · simp only [cpLook, hw, ↓reduceIte, Option.some_inj] at h
      exact ⟨p, List.mem_cons_self, hw.symm, h⟩
    · simp only [cpLook, hw, ↓reduceIte] at h
      obtain ⟨q, hq, e⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

/-- `±a` with `a` in the cell of `F` rounds like `±F`. -/
private theorem cp_round_pm (m : Mode) (neg : Prop) [Decidable neg] {a : Binary64} (ha : Fin64 a)
    {F : ℝ} {n : ℕ} (ha1 : F32.g25 n < val a) (ha2 : val a < F32.g25 (n + 1))
    (hmax : val a ≤ F32.maxR) (hv1 : F32.g25 n < F) (hv2 : F < F32.g25 (n + 1)) :
    F32.IsRound m (if neg then -F else F) (rndM m (if neg then -a else a)) := by
  have hg := g25_nonneg n
  have ha0 : 0 < val a := by linarith only [hg, ha1]
  have hF0 : 0 < F := by linarith only [hg, hv1]
  by_cases hn : neg
  · simp only [hn, ↓reduceIte]
    have hv := val_neg ha
    refine F32.isRound_of_cell_signed m n (neg_fin ha) (by rw [hv]; linarith only [ha0])
      (by rw [hv]; constructor <;> intro hh <;> linarith only [ha0, hF0, hh]) ?_ ?_ ?_ ?_ ?_
    · rw [hv, abs_neg, abs_of_pos ha0]; exact hmax
    · rw [hv, abs_neg, abs_of_pos ha0]; exact ha1
    · rw [hv, abs_neg, abs_of_pos ha0]; exact ha2
    · rw [abs_neg, abs_of_pos hF0]; exact hv1
    · rw [abs_neg, abs_of_pos hF0]; exact hv2
  · simp only [hn, ↓reduceIte]
    refine F32.isRound_of_cell_signed m n ha ha0.ne'
      (by constructor <;> intro hh <;> linarith only [ha0, hF0, hh]) ?_ ?_ ?_ ?_ ?_
    · rw [abs_of_pos ha0]; exact hmax
    · rw [abs_of_pos ha0]; exact ha1
    · rw [abs_of_pos ha0]; exact ha2
    · rw [abs_of_pos hF0]; exact hv1
    · rw [abs_of_pos hF0]; exact hv2

/-- **The kernel path**: at the positive word `ax` with `F = F(|x|)`, the exceptions around the
rounded kernel give the rounding of `±F` in `m`. -/
theorem cp_main (m : Mode) {E near : List (ℕ × ℕ)} {ev : List (ℕ × List ℕ)}
    {ker : BitVec 32 → Binary64} (hexc : cpExcOKS E near = true) (hev : cpEvalOK near ev = true)
    (hrun : cpEvalRun m ker ev = true)
    (hcov : cpCover near (ev.map Prod.fst ++ E.map Prod.fst) = true) (ux ax : BitVec 32) {F : ℝ}
    (hFm : F ≤ 2 ^ 127)
    (hT : match near.lookup ax.toNat with
      | some n => F32.g25 n < F ∧ F < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < F - Mathri.TMD.asinhfCellB F ∧
          F + Mathri.TMD.asinhfCellB F < F32.g25 (n + 1))
    (hker : near.lookup ax.toNat = none →
      Fin64 (ker ax) ∧ |val (ker ax) - F| ≤ Mathri.TMD.asinhfCellB F) :
    F32.IsRound m (if ax.toNat < ux.toNat then -F else F)
      (cpExcS m E ux ax (rndM m (if ax.toNat < ux.toNat then -(ker ax) else ker ax))) := by
  have hax : BitVec.ofNat 32 ax.toNat = ax := by simp
  unfold cpExcS
  cases hL : cpLook E ax with
  | some z =>
    simp only
    obtain ⟨p, hpE, hp1, hp2⟩ := cpLook_some hL
    obtain ⟨hp32, n, hl, zf, z1, z2, zmax⟩ := cpExcOKS_spec hexc hpE
    have hpa : p.1 = ax.toNat := by
      rw [← hp1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32]
    rw [hpa] at hl
    rw [hl] at hT
    rw [hp2] at zf z1 z2 zmax
    exact cp_round_pm m _ zf z1 z2 zmax hT.1 hT.2
  | none =>
    simp only
    have hnone := cpLook_none hL
    cases hl : near.lookup ax.toNat with
    | some n =>
      rw [hl] at hT
      have hmem := cpCover_spec hcov hl
      rcases List.mem_append.1 hmem with hm | hm
      · obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
        obtain ⟨n', hl', yf, y1, y2, ymax⟩ := cpEval_spec hev hrun hp
        rw [hp1, hax] at yf y1 y2 ymax
        rw [hp1, hl, Option.some_inj] at hl'
        subst hl'
        exact cp_round_pm m _ yf y1 y2 ymax hT.1 hT.2
      · obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
        exact absurd (by rw [hp1, hax]) (hnone p hp)
    | none =>
      rw [hl] at hT
      obtain ⟨n, c1, c2⟩ := hT
      obtain ⟨yf, ye⟩ := hker hl
      have hB : 0 ≤ Mathri.TMD.asinhfCellB F := by
        have := g25_nonneg n
        unfold Mathri.TMD.asinhfCellB at c1 c2 ⊢
        nlinarith only [c1, c2, this]
      have ye' := abs_le.1 ye
      have h1 : F32.g25 n < val (ker ax) := by linarith only [c1, ye'.1]
      have h2 : val (ker ax) < F32.g25 (n + 1) := by linarith only [c2, ye'.2]
      have hmax : val (ker ax) ≤ F32.maxR := by
        have : Mathri.TMD.asinhfCellB F ≤ 3 / 2 ^ 50 * 2 ^ 127 := by
          unfold Mathri.TMD.asinhfCellB; exact mul_le_mul_of_nonneg_left hFm (by norm_num)
        rw [F32.maxR, F32.posMax_eq]
        norm_num at this ⊢
        linarith only [ye'.2, this, hFm]
      exact cp_round_pm m _ yf h1 h2 hmax (by linarith only [c1, hB]) (by linarith only [c2, hB])

end Mathri.Asinh
