/-
The kernel path of `asinhf_in`, `acoshf_in` and `atanhf_in` on the CellPoly kernels, in every
mode (`cp_main_in`): the interval form of `Mathri.Asinh.cp_main`. The binary64 that the programs
take the ends of (`Mathri.Asinh.cpSV`: the kernel's, or the one listed for `ax`, with the sign of
`x`) has the sign of `±F` and its magnitude lies in the cell of `F` on the 25-bit grid, from the
same checks as for the `_cr` programs; so its ends are those of `±F`
(`Mathri.F32.tail2M_enclX_cell_signed`).
-/
module

public import Mathri.Asinh.F32.IN.CellFn
public import Mathri.Asinh.F32.CR.CellPoly.Main
public import Mathri.F32.EndsSel
public import Mathri.F32.EndsX
import Mathri.Real.HypTiny

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.F32 (cpLook_some' cpLook_none')

/-- `±a` with `a` in the cell of `F`: the ends of `±F`. -/
private theorem cp_ends_pm (m : Mode) (neg : Prop) [Decidable neg] {a : Binary64} (ha : Fin64 a)
    {F : ℝ} {n : ℕ} (ha1 : F32.g25 n < val a) (ha2 : val a < F32.g25 (n + 1))
    (hmax : val a ≤ F32.maxR) (hF : (2 : ℝ) ^ (-149 : ℤ) ≤ F) (hv1 : F32.g25 n < F)
    (hv2 : F < F32.g25 (n + 1)) :
    F32.EnclX (F32.tail2FM m (if neg then -a else a)).1 (F32.tail2FM m (if neg then -a else a)).2.1
      (if neg then -F else F) := by
  have hg := g25_nonneg n
  have ha0 : 0 < val a := by linarith only [hg, ha1]
  have hF0 : 0 < F := by linarith only [hg, hv1]
  by_cases hn : neg
  · simp only [hn, ↓reduceIte]
    have hv := val_neg ha
    refine F32.tail2M_enclX_cell_signed m (n := n) (neg_fin ha) ?_ (by rw [abs_neg, abs_of_pos hF0]; exact hF)
      (by rw [hv]; constructor <;> intro hh <;> linarith only [ha0, hF0, hh]) ?_ ?_ ?_ ?_
    · rw [hv, abs_neg, abs_of_pos ha0]; exact hmax
    · rw [hv, abs_neg, abs_of_pos ha0]; exact ha1
    · rw [hv, abs_neg, abs_of_pos ha0]; exact ha2
    · rw [abs_neg, abs_of_pos hF0]; exact hv1
    · rw [abs_neg, abs_of_pos hF0]; exact hv2
  · simp only [hn, ↓reduceIte]
    refine F32.tail2M_enclX_cell_signed m (n := n) ha ?_ (by rw [abs_of_pos hF0]; exact hF)
      (by constructor <;> intro hh <;> linarith only [ha0, hF0, hh]) ?_ ?_ ?_ ?_
    · rw [abs_of_pos ha0]; exact hmax
    · rw [abs_of_pos ha0]; exact ha1
    · rw [abs_of_pos ha0]; exact ha2
    · rw [abs_of_pos hF0]; exact hv1
    · rw [abs_of_pos hF0]; exact hv2

/-- **The kernel path, interval form**: at the positive word `ax` with `F = F(|x|) ≥ 2^-149`, the
ends of the signed kernel (or of the listed binary64) are those of `±F` in `m`. -/
theorem cp_main_in (m : Mode) {E near : List (ℕ × ℕ)} {ev : List (ℕ × List ℕ)}
    {ker : BitVec 32 → Binary64} (hexc : cpExcOKS E near = true) (hev : cpEvalOK near ev = true)
    (hrun : cpEvalRun m ker ev = true)
    (hcov : cpCover near (ev.map Prod.fst ++ E.map Prod.fst) = true) (ux ax : BitVec 32) {F : ℝ}
    (hF : (2 : ℝ) ^ (-149 : ℤ) ≤ F) (hFm : F ≤ 2 ^ 127)
    (hT : match near.lookup ax.toNat with
      | some n => F32.g25 n < F ∧ F < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < F - Mathri.TMD.asinhfCellB F ∧
          F + Mathri.TMD.asinhfCellB F < F32.g25 (n + 1))
    (hker : near.lookup ax.toNat = none →
      Fin64 (ker ax) ∧ |val (ker ax) - F| ≤ Mathri.TMD.asinhfCellB F) :
    F32.EnclX (cpSTailFM m E ux ax (ker ax)).1 (cpSTailFM m E ux ax (ker ax)).2.1
      (if ax.toNat < ux.toNat then -F else F) := by
  have hax : BitVec.ofNat 32 ax.toNat = ax := by simp
  unfold cpSTailFM cpSV
  cases hL : cpLook E ax with
  | some z =>
    simp only
    obtain ⟨p, hpE, hp1, hp2⟩ := cpLook_some' hL
    obtain ⟨hp32, n, hl, zf, z1, z2, zmax⟩ := cpExcOKS_spec hexc hpE
    have hpa : p.1 = ax.toNat := by
      rw [← hp1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32]
    rw [hpa] at hl
    rw [hl] at hT
    rw [hp2] at zf z1 z2 zmax
    exact cp_ends_pm m _ zf z1 z2 zmax hF hT.1 hT.2
  | none =>
    simp only
    have hnone := cpLook_none' hL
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
        exact cp_ends_pm m _ yf y1 y2 ymax hF hT.1 hT.2
      · obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
        exact absurd (by rw [hp1, hax]) (hnone p hp)
    | none =>
      rw [hl] at hT
      obtain ⟨n, c1, c2⟩ := hT
      obtain ⟨yf, ye⟩ := hker hl
      have hB : 0 ≤ Mathri.TMD.asinhfCellB F := by
        unfold Mathri.TMD.asinhfCellB
        have : (0 : ℝ) ≤ F := le_trans (by positivity) hF
        positivity
      have ye' := abs_le.1 ye
      have h1 : F32.g25 n < val (ker ax) := by linarith only [c1, ye'.1]
      have h2 : val (ker ax) < F32.g25 (n + 1) := by linarith only [c2, ye'.2]
      have hmax : val (ker ax) ≤ F32.maxR := by
        have : Mathri.TMD.asinhfCellB F ≤ 3 / 2 ^ 50 * 2 ^ 127 := by
          unfold Mathri.TMD.asinhfCellB; exact mul_le_mul_of_nonneg_left hFm (by norm_num)
        rw [F32.maxR, F32.posMax_eq]
        norm_num at this ⊢
        linarith only [ye'.2, this, hFm]
      exact cp_ends_pm m _ yf h1 h2 hmax hF (by linarith only [c1, hB]) (by linarith only [c2, hB])

/-! ## The functions stay above `2^-149` -/

private theorem p149 : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 8192 - (1 / 8192) ^ 3 / 2 := by norm_num

theorem arsinh_ge149 {t : ℝ} (h : 1 / 2 ^ 12 ≤ t) : (2 : ℝ) ^ (-149 : ℤ) ≤ Real.arsinh t := by
  have h1 := (Mathri.Real.arsinh_tiny (t := 1 / 8192) (by norm_num) (by norm_num)).1
  have h2 := Real.arsinh_le_arsinh.2 (show (1 / 8192 : ℝ) ≤ t by linarith only [h])
  exact le_trans p149 (le_trans h1 h2)

theorem artanh_ge149 {t : ℝ} (h : 1 / 2 ^ 12 ≤ t) (h1 : t < 1) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ Real.artanh t := by
  have a := (Mathri.Real.artanh_tiny (t := 1 / 8192) (by norm_num) (by norm_num)).1
  have b := Real.artanh_lt_artanh (x := 1 / 8192) (y := t) (by norm_num) h1
    (by linarith only [h])
  have c : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 8192 := by norm_num
  exact c.trans (a.le.trans b.le)

theorem arcosh_ge149 {t : ℝ} (h : 1 + 1 / 2 ^ 23 ≤ t) : (2 : ℝ) ^ (-149 : ℤ) ≤ Real.arcosh t := by
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = 1 / 2 ^ 100 := ⟨_, rfl⟩
  have hy0 : 0 < y := by rw [hy]; positivity
  -- `cosh y ≤ exp y ≤ 1 / (1 - y) ≤ 1 + 2^-23`
  have e1 : Real.cosh y ≤ Real.exp y := by
    rw [Real.cosh_eq]
    have : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.2 (by linarith only [hy0])
    linarith only [this]
  have e2 : Real.exp y < 1 / (1 - y) :=
    Real.exp_bound_div_one_sub_of_interval' hy0 (by rw [hy]; norm_num)
  have e3 : 1 / (1 - y) ≤ 1 + 1 / 2 ^ 23 := by
    rw [hy, div_le_iff₀ (by norm_num)]; norm_num
  have hc : Real.cosh y ≤ t := by linarith only [e1, e2, e3, h]
  have hm := (Real.arcosh_le_arcosh (Real.cosh_pos y) (by linarith only [h])).2 hc
  rw [Real.arcosh_cosh hy0.le] at hm
  have : (2 : ℝ) ^ (-149 : ℤ) ≤ y := by rw [hy]; norm_num
  linarith only [this, hm]

end Mathri.Asinh
