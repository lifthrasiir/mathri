/-
Facts the paths of the lgamma fast model share: the magnitude of a cell's polynomial
(`cellPv_le`, `cellPv_ge`), rounding to an integer (`lgRnd52_spec`) and the cell of
`log Γ(1 + t)` (`lgFCell_spec`).
-/
module

public import Mathri.Lgamma.F64.CR.FastPCheck
public import Mathri.Lgamma.Spec
import Mathri.Tgamma.F64.Red

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Erf (dq isFinW)
open Mathri.Lgamma.F64.CR.FastData
open Mathri.Tgamma (tg_rint sub_rint_exact mul32_exact)

set_option exponentiation.threshold 2000

/-! ## The magnitude of a cell -/

private theorem cellPv_near {ws : List Nat} (h : coefOK ws = true) {z : ℝ} {Z : ℚ}
    (hz : |z| ≤ (Z : ℝ)) :
    |cellPv ws z - (val (fw (ws.getD 0 0)) + val (fw (ws.getD 1 0)))| ≤ (qV ws Z : ℝ) := by
  have eV : (qV ws Z : ℝ) = (Z : ℝ) * (2 * (qH ws 1 : ℝ) + Z * (2 * qH ws 2 +
      Z * (2 * qH ws 3 + Z * qS Z (qB ws)))) := by unfold qV; push_cast; ring
  rw [eV]
  simp only [coefOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4),
    List.mem_range] at h
  obtain ⟨⟨⟨-, hfin⟩, hco⟩, -⟩ := h
  have Z0 : (0 : ℝ) ≤ Z := (abs_nonneg _).trans hz
  have hc : ∀ j, j < 4 → |val (fw (ws.getD (2 * j) 0)) + val (fw (ws.getD (2 * j + 1) 0))| ≤
      2 * (qH ws j : ℝ) := by
    intro j hj
    have a := val_word_dq hfin (2 * j)
    have b := val_word_dq hfin (2 * j + 1)
    have h1 := (Rat.cast_le (K := ℝ)).2 (hco j hj).1
    push_cast at h1
    have e : |val (fw (ws.getD (2 * j) 0))| = (qH ws j : ℝ) := by
      rw [a.2, qH, Rat.cast_abs]
    have h2 : |val (fw (ws.getD (2 * j + 1) 0))| ≤ (qH ws j : ℝ) := by
      rw [b.2]
      refine h1.trans (div_le_self ?_ (by norm_num))
      rw [← e]; exact abs_nonneg _
    have := abs_add_le (val (fw (ws.getD (2 * j) 0))) (val (fw (ws.getD (2 * j + 1) 0)))
    linarith only [this, e, h2]
  have hdrop : (ws.drop 8).all isFinW = true :=
    List.all_eq_true.2 fun w hm => List.all_eq_true.1 hfin w (List.mem_of_mem_drop hm)
  have hr : |rv z ((ws.drop 8).map fun w => val (fw w))| ≤ (qS Z (qB ws) : ℝ) := by
    have key : ∀ l : List Nat, l.all isFinW = true →
        |rv z (l.map fun w => val (fw w))| ≤ (qS Z (l.map fun w => |dq w|) : ℝ) := by
      intro l
      induction l with
      | nil => intro _; simp [rv, qS]
      | cons w l ih =>
        intro hl
        simp only [List.all_cons, Bool.and_eq_true] at hl
        have v : val (fw w) = (dq w : ℝ) := by
          have := val_word_dq (ws := [w]) (by simp [hl.1]) 0
          simpa using this.2
        simp only [List.map_cons, rv, qS]
        push_cast
        refine (abs_add_le _ _).trans (add_le_add (le_of_eq (by rw [v])) ?_)
        rw [abs_mul]; exact mul_le_mul hz (ih hl.2) (abs_nonneg _) Z0
    exact key _ hdrop
  rw [cellPv_eq_cellEx]
  unfold cellEx
  set r := rv z ((ws.drop 8).map fun w => val (fw w))
  have h1 := hc 1 (by norm_num)
  have h2 := hc 2 (by norm_num)
  have h3 := hc 3 (by norm_num)
  norm_num only at h1 h2 h3
  have step : ∀ a b : ℝ, ∀ A B : ℝ, |a| ≤ A → |b| ≤ B → |a + z * b| ≤ A + Z * B := by
    intro a b A B ha hb
    refine (abs_add_le _ _).trans (add_le_add ha ?_)
    rw [abs_mul]; exact mul_le_mul hz hb (abs_nonneg _) Z0
  have s3 := step _ _ _ _ h3 hr
  have s2 := step _ _ _ _ h2 s3
  have s1 := step _ _ _ _ h1 s2
  rw [add_sub_cancel_left, abs_mul]
  exact mul_le_mul hz s1 (abs_nonneg _) Z0

private theorem head_abs {ws : List Nat} (h : coefOK ws = true) :
    |val (fw (ws.getD 0 0))| = (qH ws 0 : ℝ) ∧
      |val (fw (ws.getD 1 0))| ≤ (qH ws 0 : ℝ) / 2 ^ 52 := by
  simp only [coefOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true (l := List.range 4),
    List.mem_range] at h
  obtain ⟨⟨⟨-, hfin⟩, hco⟩, -⟩ := h
  have a := val_word_dq hfin 0
  have b := val_word_dq hfin 1
  refine ⟨by rw [a.2, qH, Rat.cast_abs], ?_⟩
  have h1 := (Rat.cast_le (K := ℝ)).2 (hco 0 (by norm_num)).1
  push_cast at h1
  rw [b.2]; exact h1

/-- `|P(z)| ≤ q₀(1 + 2⁻⁵²) + V`. -/
theorem cellPv_le {ws : List Nat} (h : coefOK ws = true) {z : ℝ} {Z : ℚ} (hz : |z| ≤ (Z : ℝ)) :
    |cellPv ws z| ≤ (qH ws 0 : ℝ) * (1 + 1 / 2 ^ 52) + qV ws Z := by
  obtain ⟨a, b⟩ := head_abs h
  have n := cellPv_near h hz
  have s := abs_add_le (val (fw (ws.getD 0 0))) (val (fw (ws.getD 1 0)))
  have t := abs_le_of_sub n
  linarith only [a, b, s, t]

/-- `|P(z)| ≥ q₀(1 - 2⁻⁵²) - V`. -/
theorem cellPv_ge {ws : List Nat} (h : coefOK ws = true) {z : ℝ} {Z : ℚ} (hz : |z| ≤ (Z : ℝ)) :
    (qH ws 0 : ℝ) * (1 - 1 / 2 ^ 52) - qV ws Z ≤ |cellPv ws z| := by
  obtain ⟨a, b⟩ := head_abs h
  have n := cellPv_near h hz
  rw [abs_sub_comm] at n
  have s := abs_sub_abs_le_abs_add (val (fw (ws.getD 0 0))) (val (fw (ws.getD 1 0)))
  have t := abs_sub_abs_le_abs_sub (val (fw (ws.getD 0 0)) + val (fw (ws.getD 1 0)))
    (cellPv ws z)
  linarith only [a, b, s, t, n]

/-! ## Rounding to an integer -/

/-- `rnd52 v` is the nearest integer of `v`, as a binary64 and as an integer. -/
theorem lgRnd52_spec {v : Binary64} (fv : Fin64 v) (hv : |val v| ≤ 2 ^ 20) :
    ∃ M : ℤ, |val v - M| ≤ 1 / 2 ∧ (rnd52 v).2 = M ∧ Fin64 (rnd52 v).1 ∧
      val (rnd52 v).1 = M := by
  obtain ⟨M, hM, fs, vs, fd, vd⟩ := tg_rint fv (hv.trans (by norm_num))
  refine ⟨M, hM, ?_, fd, vd⟩
  have hMb : |M| ≤ 2 ^ 21 := by
    have h1 := abs_le.1 hv
    have h2 := abs_le.1 hM
    have a : (-(2 ^ 21) : ℝ) ≤ M := by linarith only [h1.1, h2.2]
    have b : (M : ℝ) ≤ 2 ^ 21 := by linarith only [h1.2, h2.1]
    rw [abs_le]; exact ⟨by exact_mod_cast a, by exact_mod_cast b⟩
  have hMb' := abs_le.1 hMb
  have h := toNatBits_int (v + f64w Mathri.Tgamma.wMagic) fs (M + 6755399441055744)
    (by rw [vs]; push_cast; ring) (by omega) (by omega)
  change ((ExecFloat.Binary.toNatBits (v + f64w Mathri.Tgamma.wMagic) % 2 ^ 52 : ℕ) : ℤ) -
    2 ^ 51 = M
  push_cast
  omega

/-! ## The cell of `log Γ(1 + t)` -/

private theorem thirtytwo : Fin64 (fw 0x4040000000000000) ∧
    val (fw 0x4040000000000000) = 32 := by
  have := of_decodes (w := 0x4040000000000000) (q := 32) (by decide +kernel)
  exact ⟨this.1, by rw [fw, this.2]; norm_num⟩

/-- **The cell.** -/
theorem lgFCell_spec (nf : Bool) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 2) :
    ∃ i : ℕ, i < 33 ∧ (i = 0 → val t ≤ -31 / 64) ∧
      Fin64 (lgFCell nf t).1 ∧ Fin64 (lgFCell nf t).2 ∧
      |val (lgFCell nf t).1 + val (lgFCell nf t).2 - Real.log (Real.Gamma (1 + val t))| ≤
        (lgBud i : ℝ) / 2 ^ 72 - 1 / 2 ^ 77 ∧
      |val (lgFCell nf t).1| ≤ 1 ∧ |val (lgFCell nf t).2| ≤ 1 / 2 ^ 49 := by
  obtain ⟨f32, v32⟩ := thirtytwo
  set c32 : Binary64 := fw 0x4040000000000000 with hc32
  -- `y = 32t`
  obtain ⟨fy0, vy0⟩ := mul32_exact ft (by
    exact ht.trans (by norm_num))
  have fy : Fin64 (c32 * t) := mul_fin f32 ft (by
    rw [v32, abs_mul]
    have : (32 : ℝ) * (1 / 2) ≤ 2 ^ (1023 : ℤ) := by norm_num
    refine le_trans ?_ this
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    exact mul_le_mul_of_nonneg_left ht (by norm_num))
  have vy : val (c32 * t) = 32 * val t := by
    have e1 := mul_val fy0
    rw [vy0] at e1
    have e2 : val (f64w Mathri.Tgamma.w32) = 32 := v32
    rw [mul_val fy, v32]
    rw [e2, mul_comm (val t)] at e1
    exact e1.symm
  have hy : |val (c32 * t)| ≤ 16 := by
    rw [vy, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]
    linarith only [ht]
  obtain ⟨M, hM, hk, fk, vk⟩ := lgRnd52_spec fy (hy.trans (by norm_num))
  obtain ⟨fz, vz⟩ := sub_rint_exact fy fk vk hM
  have hMb : |M| ≤ 16 := by
    have h1 := abs_le.1 hy
    have h2 := abs_le.1 hM
    have a : (-17 : ℝ) < M := by linarith only [h1.1, h2.2]
    have b : (M : ℝ) < 17 := by linarith only [h1.2, h2.1]
    have a' : (-17 : ℤ) < M := by exact_mod_cast a
    have b' : M < 17 := by exact_mod_cast b
    rw [abs_le]; omega
  have hM' := abs_le.1 hMb
  set i := (M + 16).toNat with hi
  have hi33 : i < 33 := by omega
  have hiM : (i : ℝ) = M + 16 := by
    have : (i : ℤ) = M + 16 := by omega
    exact_mod_cast this
  set z := c32 * t - (rnd52 (c32 * t)).1 with hz
  have vz' : val z = 32 * val t - M := by rw [vz, vy]
  have hzb : |val z| ≤ ((1 / 2 : ℚ) : ℝ) := by
    rw [vz]; push_cast; exact hM
  have eF : lgFCell nf t = cell4 nf (lgC.getD i []) z := by
    change cell4 nf (row17 lgC (((rnd52 (c32 * t)).2 + 16) % 64).toNat) z = _
    have e : ((M + 16) % 64).toNat = i := by omega
    rw [hk, e, row17_lgC hi33]
  have ok := List.all_eq_true.1 lg_okp i (List.mem_range.2 hi33)
  simp only [lgOKp, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨oc, oM⟩, oV⟩, oE⟩ := ok
  obtain ⟨g1, g2, g3, g4⟩ := cell4_q nf oc fz hzb le_rfl
  have hzr : |val z| ≤ 1 / 2 := by simpa using hzb
  have c := lgC_spec (k := i) hi33 hzr
  have harg : 1 + ((i : ℝ) - 16 + val z) / 32 = 1 + val t := by rw [hiM, vz']; ring
  rw [harg] at c
  have eE := (Rat.cast_le (K := ℝ)).2 oE
  push_cast at eE
  have eM := (Rat.cast_le (K := ℝ)).2 oM
  push_cast at eM
  have herr : |val (cell4 nf (lgC.getD i []) z).1 + val (cell4 nf (lgC.getD i []) z).2 -
      Real.log (Real.Gamma (1 + val t))| ≤ (lgBud i : ℝ) / 2 ^ 72 - 1 / 2 ^ 77 := by
    have := abs_sub_le (val (cell4 nf (lgC.getD i []) z).1 + val (cell4 nf (lgC.getD i []) z).2)
      (cellPv (lgC.getD i []) (val z)) (Real.log (Real.Gamma (1 + val t)))
    linarith only [this, g3, c, eE]
  have h2 : |val (cell4 nf (lgC.getD i []) z).2| ≤ 1 / 2 ^ 49 := by
    have h := g4
    have : (1 : ℝ) / 2 ^ 49 * (3 / 4) + 1 / 2 ^ 270 ≤ 1 / 2 ^ 49 := by norm_num
    have m := mul_le_mul_of_nonneg_left eM (show (0 : ℝ) ≤ 1 / 2 ^ 49 by positivity)
    linarith only [h, this, m]
  have hP : |cellPv (lgC.getD i []) (val z)| ≤ 7 / 8 := by
    have h := cellPv_le oc hzb
    have q := (Rat.cast_le (K := ℝ)).2 oV
    push_cast at q
    exact h.trans q
  have h1 : |val (cell4 nf (lgC.getD i []) z).1| ≤ 1 := by
    have a := abs_le_of_sub g3
    have b : |val (cell4 nf (lgC.getD i []) z).1| ≤
        |val (cell4 nf (lgC.getD i []) z).1 + val (cell4 nf (lgC.getD i []) z).2| +
          |val (cell4 nf (lgC.getD i []) z).2| := by
      have := abs_sub (val (cell4 nf (lgC.getD i []) z).1 + val (cell4 nf (lgC.getD i []) z).2)
        (val (cell4 nf (lgC.getD i []) z).2)
      rwa [add_sub_cancel_right] at this
    have e2 : (qE (lgC.getD i []) (1 / 2) : ℝ) ≤ 1 / 2 ^ 70 := by
      have : (lgBud i : ℝ) ≤ 5 / 4 := by
        unfold lgBud; split_ifs <;> norm_num
      have m := div_le_div_of_nonneg_right this (show (0 : ℝ) ≤ 2 ^ 72 by positivity)
      have n : (5 : ℝ) / 4 / 2 ^ 72 ≤ 1 / 2 ^ 70 := by norm_num
      have p75 : (0 : ℝ) ≤ 1 / 2 ^ 75 := by positivity
      have p77 : (0 : ℝ) ≤ 1 / 2 ^ 77 := by positivity
      linarith only [eE, m, n, p75, p77]
    have n : (7 : ℝ) / 8 + 1 / 2 ^ 70 + 1 / 2 ^ 49 + 1 / 2 ^ 49 ≤ 1 := by norm_num
    linarith only [a, b, hP, e2, h2, n]
  refine ⟨i, hi33, fun h0 => ?_, ?_⟩
  · have : (M : ℝ) = -16 := by
      have : M = -16 := by omega
      exact_mod_cast this
    have := (abs_le.1 hM).2
    rw [vy] at this
    linarith only [this, ‹(M : ℝ) = -16›]
  · rw [eF]
    exact ⟨g1, g2, herr, h1, h2⟩

end Mathri.Lgamma
