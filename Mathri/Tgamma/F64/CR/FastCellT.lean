/-
The cell of the fast paths of the correctly rounded binary64 `tgamma`: the rounding `rnd52`
(`rnd52_spec`) and `tgFCell t ≈ Γ(1 + t)` for `|t| ≤ 1/2`, within `11·2^-72`, relative
(`tgFCell_spec`): the certificate `tgC_spec` and Horner's rounding (`cell4_spec`).
-/
module

public import Mathri.Tgamma.F64.CR.Fast
public import Mathri.Lgamma.F64.CR.FastCell
public import Mathri.Lgamma.F64.CR.FastHorn
public import Mathri.Tgamma.F64.Red
import Mathri.Lgamma.F64.CR.FastCellPv
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats
open Mathri.Lgamma
open Mathri.Lgamma.F64.CR.FastData (tgC)
open Mathri.Erf (dq isFinW decodes_dq)

set_option exponentiation.threshold 2000

/-- **`rnd52`**: the nearest integer, as a binary64 and as an integer. -/
theorem rnd52_spec {v : Binary64} (fv : Fin64 v) (hv : |val v| ≤ 2 ^ 49) :
    ∃ M : ℤ, |val v - M| ≤ 1 / 2 ∧ Fin64 (rnd52 v).1 ∧ val (rnd52 v).1 = M ∧
      (rnd52 v).2 = M := by
  obtain ⟨M, hM, fs, vs, fr, vr⟩ := tg_rint fv (hv.trans (by norm_num))
  refine ⟨M, hM, fr, vr, ?_⟩
  have hMb : |(M : ℝ)| ≤ 2 ^ 50 := by
    have := abs_sub_abs_le_abs_sub (M : ℝ) (val v)
    rw [abs_sub_comm] at this
    have h2 : (2 : ℝ) ^ 49 + 1 / 2 ≤ 2 ^ 50 := by norm_num
    linarith only [this, hM, hv, h2]
  have hMi : |M| ≤ 2 ^ 50 := by
    rw [← Int.cast_abs] at hMb; exact_mod_cast hMb
  have hMi' := abs_le.1 hMi
  have hbits := toNatBits_int (v + f64w wMagic) fs (M + 6755399441055744)
    (by rw [vs]; push_cast; ring) (by omega) (by omega)
  show ((ExecFloat.Binary.toNatBits (v + f64w wMagic) % 2 ^ 52 : ℕ) : ℤ) - 2 ^ 51 = M
  rw [Int.natCast_emod, show ((2 ^ 52 : ℕ) : ℤ) = 4503599627370496 by norm_num, hbits]
  omega

private theorem small_words : ((List.range 16).all fun j =>
    Mathri.F64.decodes (0x4330000000000000 + j) (4503599627370496 + (j : ℚ))) = true := by
  decide +kernel

/-- **A small integer** as a binary64. -/
theorem ofSmall_spec {j : ℕ} (hj : j < 16) : Fin64 (ofSmall j) ∧ val (ofSmall j) = j := by
  have h := List.all_eq_true.1 small_words j (List.mem_range.2 hj)
  have h0 : Mathri.F64.decodes 0x4330000000000000 4503599627370496 = true := by decide +kernel
  obtain ⟨f1, v1⟩ := of_decodes h
  obtain ⟨f0, v0⟩ := of_decodes h0
  push_cast at v1 v0
  have hsub : val (fw (0x4330000000000000 + j)) - val (fw 0x4330000000000000) = j := by
    show val (ExecFloat.Binary.ofNatBits _ : Binary64) -
      val (ExecFloat.Binary.ofNatBits _ : Binary64) = _
    rw [v1, v0]; ring
  have hj' : (j : ℝ) ≤ 16 := by exact_mod_cast hj.le
  have f : Fin64 (ofSmall j) := sub_fin f1 f0 (by
    rw [hsub, abs_of_nonneg (Nat.cast_nonneg j)]
    exact hj'.trans (by norm_num))
  refine ⟨f, ?_⟩
  have e := sub_exact f (by
    rw [hsub]
    have := onGrid_int (j : ℤ) (by
      rw [Nat.abs_cast]; exact_mod_cast (by omega : j < 2 ^ 53))
    simpa using this)
  unfold ofSmall
  rw [e, hsub]

/-- The bounds of the coefficients above the fourth. -/
private def tB : List ℚ := [1 / 2 ^ 15, 1 / 2 ^ 19, 1 / 2 ^ 23, 1 / 2 ^ 27, 1 / 2 ^ 31,
  1 / 2 ^ 35, 1 / 2 ^ 39, 1 / 2 ^ 42, 1 / 2 ^ 46]

private def tH : List ℚ := [18 / 10, 11 / 100, 77 / 10000, 49 / 100000]

private def wordsOK : List ℕ → List ℚ → Bool
  | [], [] => true
  | w :: ws, b :: bs => decide (|dq w| ≤ b) && wordsOK ws bs
  | _, _ => false

private def rowOK (ws : List ℕ) : Bool :=
  ws.all isFinW && decide (ws.length = 17) &&
    ((List.range 4).all fun j => decide (|dq (ws.getD (2 * j) 0)| ≤ tH.getD j 0) &&
      decide (|dq (ws.getD (2 * j + 1) 0)| ≤ tH.getD j 0 / 2 ^ 52)) &&
    wordsOK (ws.drop 8) tB &&
    decide ((88 : ℚ) / 100 ≤ dq (ws.getD 0 0) + dq (ws.getD 1 0) -
      |dq (ws.getD 2 0) + dq (ws.getD 3 0)| / 2 - 1 / 400)

private theorem rows_ok : ((List.range 33).all fun k => rowOK (tgC.getD k [])) = true := by
  decide +kernel

private theorem wordsOK_le : ∀ {ws : List ℕ} {bs : List ℚ}, ws.all isFinW = true →
    wordsOK ws bs = true → WordsLe ws (bs.map fun b => (b : ℝ))
  | [], [], _, _ => List.Forall₂.nil
  | [], _ :: _, _, h => by simp [wordsOK] at h
  | _ :: _, [], _, h => by simp [wordsOK] at h
  | w :: ws, b :: bs, hf, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hf
    simp only [wordsOK, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨f, v⟩ := of_decodes (decodes_dq hf.1)
    refine List.Forall₂.cons ⟨f, ?_⟩ (wordsOK_le hf.2 h.2)
    change |val (ExecFloat.Binary.ofNatBits w : Binary64)| ≤ _
    rw [v]
    have := (Rat.cast_le (K := ℝ)).2 h.1
    rw [Rat.cast_abs] at this
    exact this

private theorem tH_le : ∀ j < 4, tH.getD j 0 ≤ 2 := by decide +kernel

/-- **The cell** at `u`, `|u| ≤ 1/2`: within `11·2^-72` of `Γ(1 + u)`, relative. -/
theorem tgFCell_spec (nf : Bool) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 2) :
    Fin64 (tgFCell nf t).1 ∧ Fin64 (tgFCell nf t).2 ∧
      |val (tgFCell nf t).1 + val (tgFCell nf t).2 - Real.Gamma (1 + val t)| ≤
        11 / 2 ^ 72 * Real.Gamma (1 + val t) ∧
      |val (tgFCell nf t).2| ≤ 1 / 2 ^ 48 ∧
      87 / 100 ≤ Real.Gamma (1 + val t) ∧ Real.Gamma (1 + val t) ≤ 2 := by
  have h32 : Mathri.F64.decodes 0x4040000000000000 32 = true := by decide +kernel
  obtain ⟨f32, v32⟩ := of_decodes h32
  have vy0 : val (fw 0x4040000000000000) = 32 := by
    change val (ExecFloat.Binary.ofNatBits _ : Binary64) = 32
    rw [v32]; norm_num
  have fw32 : Fin64 (fw 0x4040000000000000) := f32
  set y := fw 0x4040000000000000 * t with hy
  have hval : val (fw 0x4040000000000000) * val t = 32 * val t := by rw [vy0]
  have h16 : |32 * val t| ≤ 16 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 32)]; linarith only [ht]
  have fy : Fin64 y := mul_fin fw32 ft (by rw [hval]; exact h16.trans (by norm_num))
  have hg : OnGrid (val (fw 0x4040000000000000) * val t) := by
    rw [hval]
    obtain ⟨m, e, h, hm, he⟩ := onGrid_val ft
    refine ⟨m, e + 5, ?_, hm, by omega⟩
    rw [h, zpow_add₀ (by norm_num)]; norm_num; ring
  have vy : val y = 32 * val t := by rw [hy, mul_exact (hy ▸ fy) hg, hval]
  obtain ⟨M, hM, fr, vr, vi⟩ := rnd52_spec fy (by rw [vy]; exact h16.trans (by norm_num))
  obtain ⟨fz, vz⟩ := sub_rint_exact fy fr vr hM
  have hMb : |M| ≤ 16 := by
    have h1 := abs_sub_abs_le_abs_sub (M : ℝ) (val y)
    rw [abs_sub_comm, vy] at h1
    rw [vy] at hM
    have : |(M : ℝ)| < 17 := by linarith only [h1, hM, h16]
    have : |M| < 17 := by rw [← Int.cast_abs] at this; exact_mod_cast this
    omega
  have hM' := abs_le.1 hMb
  set k := (M + 16).toNat with hk
  have hk33 : k < 33 := by omega
  have hkM : (k : ℤ) = M + 16 := by omega
  set z := y - (rnd52 y).1 with hz
  have hzb : |val z| ≤ 1 / 2 := by rw [vz]; exact hM
  have eq : tgFCell nf t = cell4 nf (tgC.getD k []) z := by
    show cell4 nf (Mathri.Lgamma.row17 tgC (((rnd52 y).2 + 16) % 64).toNat) (y - (rnd52 y).1) = _
    have e : ((M + 16) % 64).toNat = k := by omega
    rw [vi, e, Mathri.Lgamma.row17_tgC hk33]
  have harg : (1 : ℝ) + ((k : ℝ) - 16 + val z) / 32 = 1 + val t := by
    have : (k : ℝ) = M + 16 := by exact_mod_cast hkM
    rw [this, vz, vy]; ring
  -- the row
  have row := List.all_eq_true.1 rows_ok k (List.mem_range.2 hk33)
  unfold rowOK at row
  simp only [Bool.and_eq_true, decide_eq_true_eq] at row
  obtain ⟨⟨⟨⟨hfin, hlen⟩, hH⟩, hW⟩, hlow⟩ := row
  set ws := tgC.getD k [] with hws
  have hword : ∀ i, Fin64 (fw (ws.getD i 0)) ∧ val (fw (ws.getD i 0)) = dq (ws.getD i 0) := by
    intro i
    rw [List.getD_eq_getElem?_getD]
    by_cases hi : i < ws.length
    · rw [List.getElem?_eq_getElem hi, Option.getD_some]
      exact of_decodes (decodes_dq ((List.all_eq_true.1 hfin) _ (List.getElem_mem hi)))
    · rw [List.getElem?_eq_none (by omega), Option.getD_none]
      exact of_decodes (w := 0) (q := dq 0) (by decide +kernel)
  have coef : ∀ j < 4, CoefLe ws j (tH.getD j 0 : ℝ) := by
    intro j hj
    have h := List.all_eq_true.1 hH j (List.mem_range.2 hj)
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    refine ⟨(hword _).1, ?_, (hword _).1, ?_⟩
    · rw [(hword _).2]; exact_mod_cast h.1
    · rw [(hword _).2]
      have h2 := (Rat.cast_le (K := ℝ)).2 h.2
      push_cast at h2
      exact h2
  have hB := wordsOK_le (ws := ws.drop 8) (bs := tB)
    (List.all_eq_true.2 fun w hm => (List.all_eq_true.1 hfin) w (List.mem_of_mem_drop hm)) hW
  have hH2 : ∀ j < 4, (tH.getD j 0 : ℝ) ≤ 2 ^ 60 := by
    intro j hj
    have h := (Rat.cast_le (K := ℝ)).2 (tH_le j hj)
    push_cast at h
    exact h.trans (by norm_num)
  have bsum : (tB.map fun b => (b : ℝ)).sum ≤ 2 ^ 60 := by
    norm_num [tB]
  obtain ⟨g1, g2, gerr, g3⟩ := cell4_spec nf (ws := ws) (z := z) fz (Z := 1 / 2) hzb le_rfl
    (coef 0 (by norm_num)) (coef 1 (by norm_num)) (coef 2 (by norm_num))
    (coef 3 (by norm_num)) hB (hH2 0 (by norm_num)) (hH2 1 (by norm_num))
    (hH2 2 (by norm_num)) (hH2 3 (by norm_num)) bsum (by omega)
  have e0 : (tH.getD 0 0 : ℝ) = 18 / 10 := by simp [tH]
  have e1 : (tH.getD 1 0 : ℝ) = 11 / 100 := by simp [tH]
  have e2 : (tH.getD 2 0 : ℝ) = 77 / 10000 := by simp [tH]
  have e3 : (tH.getD 3 0 : ℝ) = 49 / 100000 := by simp [tH]
  rw [e0, e1, e2, e3] at gerr g3
  have hE : 1 / 2 ^ 50 * ((1 / 2 : ℝ) ^ 4 * hornW (1 / 2) (tB.map fun b => (b : ℝ))) +
      1 / 2 ^ 95 * (18 / 10 + 1 / 2 * (11 / 100 + 1 / 2 * (77 / 10000 + 1 / 2 * (49 / 100000 +
        1 / 2 * hornSum (1 / 2) (tB.map fun b => (b : ℝ)))))) + 1 / 2 ^ 270 ≤ 1925 / 10 ^ 24 := by
    norm_num [tB, hornW, hornSum]
  have hM2 : 1 / 2 ^ 49 * (18 / 10 + 1 / 2 * (11 / 100 + 1 / 2 * (77 / 10000 +
      1 / 2 * (49 / 100000 + 1 / 2 * hornSum (1 / 2) (tB.map fun b => (b : ℝ)))))) +
        1 / 2 ^ 270 ≤ (1 : ℝ) / 2 ^ 48 := by
    norm_num [tB, hornSum]
  rw [eq]
  have gerr' := gerr.trans hE
  have g3' := g3.trans hM2
  -- the certificate
  have cert := tgC_spec hk33 hzb
  rw [harg, cellPv_eq_cellEx] at cert
  -- the lower and upper bounds of the polynomial
  have cup : |cellEx ws (val z)| ≤ 19 / 10 ∧ 877 / 1000 ≤ cellEx ws (val z) := by
    set c0 := val (fw (ws.getD 0 0)) + val (fw (ws.getD 1 0)) with hc0
    set c1 := val (fw (ws.getD 2 0)) + val (fw (ws.getD 3 0)) with hc1
    set c2 := val (fw (ws.getD 4 0)) + val (fw (ws.getD 5 0)) with hc2
    set c3 := val (fw (ws.getD 6 0)) + val (fw (ws.getD 7 0)) with hc3
    set R := rv (val z) ((ws.drop 8).map fun w => val (fw w)) with hR
    have ee : cellEx ws (val z) = c0 + val z * (c1 + val z * (c2 + val z * (c3 + val z * R))) :=
      rfl
    have cb : ∀ j < 4, |val (fw (ws.getD (2 * j) 0)) + val (fw (ws.getD (2 * j + 1) 0))| ≤
        (tH.getD j 0 : ℝ) * (1 + 1 / 2 ^ 52) := by
      intro j hj
      obtain ⟨-, a, -, b⟩ := coef j hj
      have := abs_add_le (val (fw (ws.getD (2 * j) 0))) (val (fw (ws.getD (2 * j + 1) 0)))
      have e : (tH.getD j 0 : ℝ) * (1 + 1 / 2 ^ 52) =
          (tH.getD j 0 : ℝ) + (tH.getD j 0 : ℝ) / 2 ^ 52 := by ring
      linarith only [this, a, b, e]
    have b0 := cb 0 (by norm_num)
    have b1 := cb 1 (by norm_num)
    have b2 := cb 2 (by norm_num)
    have b3 := cb 3 (by norm_num)
    rw [e0] at b0; rw [e1] at b1; rw [e2] at b2; rw [e3] at b3
    simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd]
      at b0 b1 b2 b3
    rw [← hc0] at b0; rw [← hc1] at b1; rw [← hc2] at b2; rw [← hc3] at b3
    have bR : |R| ≤ 1 / 2 ^ 14 := by
      refine (rv_le hzb hB).trans ?_
      norm_num [tB, hornSum]
    have step : ∀ (c p : ℝ) (C P : ℝ), |c| ≤ C → |p| ≤ P → |c + val z * p| ≤ C + 1 / 2 * P := by
      intro c p C P hc hp
      have h1 := abs_add_le c (val z * p)
      rw [abs_mul] at h1
      have h2 := mul_le_mul hzb hp (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith only [h1, h2, hc]
    have t3 := step c3 R _ _ b3 bR
    have t2 := step c2 _ _ _ b2 t3
    have t1 := step c1 _ _ _ b1 t2
    have t0 := step c0 _ _ _ b0 t1
    refine ⟨?_, ?_⟩
    · rw [ee]; refine t0.trans (by norm_num)
    · have hlow' := (Rat.cast_le (K := ℝ)).2 hlow
      push_cast at hlow'
      have w : ∀ i, (dq (ws.getD i 0) : ℝ) = val (fw (ws.getD i 0)) := fun i => (hword i).2.symm
      simp only [w] at hlow'
      rw [← hc0, ← hc1] at hlow'
      set T := c2 + val z * (c3 + val z * R)
      have tT : |T| ≤ 80 / 10000 := t2.trans (by norm_num)
      have h1 : |val z * (c1 + val z * T)| ≤ |c1| / 2 + 1 / 400 := by
        rw [abs_mul]
        have h2 := abs_add_le c1 (val z * T)
        rw [abs_mul] at h2
        have h3 := mul_le_mul hzb tT (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have h4 : |c1 + val z * T| ≤ |c1| + 1 / 2 * (80 / 10000) := by linarith only [h2, h3]
        have h5 := mul_le_mul hzb h4 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1 / 2)
        have e : 1 / 2 * (|c1| + 1 / 2 * (80 / 10000)) = |c1| / 2 + 80 / 40000 := by ring
        have n : (79 : ℝ) / 40000 ≤ 1 / 400 := by norm_num
        linarith only [h5, e, n]
      have h6 := (abs_le.1 h1).1
      rw [ee]
      have n : (877 : ℝ) / 1000 ≤ 88 / 100 := by norm_num
      linarith only [h6, hlow', n]
  obtain ⟨cu, cl⟩ := cup
  set G := Real.Gamma (1 + val t) with hG
  set P := cellEx ws (val z) with hP
  have hG0 : 0 < G := Real.Gamma_pos_of_pos (by
    have := (abs_le.1 ht).1; linarith only [this])
  have c1 := abs_le.1 cert
  have hG1 : 87 / 100 ≤ G := by
    have n : (87 : ℝ) / 100 * (1 + 1 / 2 ^ 73) ≤ 877 / 1000 := by norm_num
    have h : (87 : ℝ) / 100 * (1 + 1 / 2 ^ 73) ≤ G * (1 + 1 / 2 ^ 73) := by
      have e : G * (1 + 1 / 2 ^ 73) = G + G / 2 ^ 73 := by ring
      linarith only [n, e, c1.2, cl]
    exact le_of_mul_le_mul_right h (by positivity)
  have hG2 : G ≤ 2 := by
    have h : G * (1 - 1 / 2 ^ 73) ≤ 2 * (1 - 1 / 2 ^ 73) := by
      have e : G * (1 - 1 / 2 ^ 73) = G - G / 2 ^ 73 := by ring
      have n : (19 : ℝ) / 10 ≤ 2 * (1 - 1 / 2 ^ 73) := by norm_num
      have := (abs_le.1 cu).2
      linarith only [e, n, this, c1.1]
    exact le_of_mul_le_mul_right h (by norm_num)
  refine ⟨g1, g2, ?_, g3', hG1, hG2⟩
  have h1 := abs_sub_le (val (cell4 nf ws z).1 + val (cell4 nf ws z).2) P G
  have n : (1925 : ℝ) / 10 ^ 24 + 2 / 2 ^ 73 * (1 / 100) ≤ (11 / 2 ^ 72 - 1 / 2 ^ 73) *
      (87 / 100) := by norm_num
  have h2 := mul_le_mul_of_nonneg_left hG1
    (show (0 : ℝ) ≤ 11 / 2 ^ 72 - 1 / 2 ^ 73 by norm_num)
  have e : (11 / 2 ^ 72 - 1 / 2 ^ 73) * G = 11 / 2 ^ 72 * G - G / 2 ^ 73 := by ring
  have n2 : (0 : ℝ) ≤ 2 / 2 ^ 73 * (1 / 100) := by positivity
  linarith only [h1, gerr', cert, n, h2, e, n2]

end Mathri.Tgamma
