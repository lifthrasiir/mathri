/-
The zero cells of the lgamma fast model (`lgFZero`): `a0 + u·H(u)` within `2^-66·|log |Γ(x)||`
(`+ 2^-73·|a0|`), `lgFZero_spec`.
-/
module

public import Mathri.Lgamma.F64.CR.FastPCell
import Mathri.Lgamma.F64.CR.FastCell
import Mathri.Lgamma.F64.CR.FastPZeroAux
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Erf (dq isFinW decodes_dq)
open Mathri.Real (pv pv_cons)
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

/-- Zeros appended above the fourth coefficient leave a cell's polynomial as it is. -/
private theorem cellPv_pad {ws : List Nat} (h : 8 ≤ ws.length) (z : ℝ) :
    cellPv (zfPad ws) z = cellPv ws z := by
  obtain ⟨k, hk⟩ : ∃ k, zfPad ws = ws ++ List.replicate k 0 := ⟨_, rfl⟩
  have v0 : val (fw 0) = 0 := by
    have h := (of_decodes (w := 0) (q := 0) (by decide +kernel)).2
    rw [fw, h]; norm_num
  have g : ∀ i < 8, (ws ++ List.replicate k 0).getD i 0 = ws.getD i 0 := by
    intro i hi
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
  have e : cellR (ws ++ List.replicate k 0) = cellR ws ++ List.replicate k (0 : ℝ) := by
    unfold cellR
    rw [List.drop_append_of_le_length h, List.map_append, List.map_replicate, v0,
      List.append_assoc]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hj4 := List.mem_range.1 hj
    rw [g _ (by omega), g _ (by omega)]
  have s0 : ∀ (m n : ℕ), (((List.replicate m (0 : ℝ)).zipIdx n).map
      fun p => p.1 * z ^ p.2).sum = 0 := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      rw [List.replicate_succ, List.zipIdx_cons, List.map_cons, List.sum_cons, ih]
      simp
  unfold cellPv
  rw [hk, e, List.zipIdx_append, List.map_append, List.sum_append, s0, add_zero]

/-- **The zero cells**: within `2^-66·|L| + 2^-73·|a0|` (measured `2^-73.1` relatively). -/
theorem lgFZero_spec (nf : Bool) {j : Nat} (hj : j < zf.length) {x : Binary64} (fx : Fin64 x)
    (hx : |val x - val (fw ((zf.getD j []).getD 0 0))| ≤ val (fw ((zf.getD j []).getD 3 0))) :
    let r := lgFZero nf (zf.getD j []) x
    Fin64 r.1 ∧ Fin64 r.2 ∧
      |val r.1 + val r.2 - lgam (val x)| ≤
        |lgam (val x)| / 2 ^ 66 + |val (fw ((zf.getD j []).getD 1 0))| / 2 ^ 73 := by
  intro r
  have hj30 : j < 30 := by
    have : zf.length = 30 := by rfl
    omega
  have ok := List.all_eq_true.1 zf_okp j (List.mem_range.2 hj30)
  have zspec := zf_spec hj
  set z := zf.getD j [] with hz
  simp only [zfOKp, ← hz, Bool.and_eq_true, decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hfin, oc⟩, osc⟩, hHfin⟩, he⟩, ⟨hS, hSf⟩⟩, hR0⟩, hZ⟩, hR⟩, hc32⟩, hRk⟩,
    hm⟩, hE⟩, hM⟩, hM50⟩, haR⟩, ha0⟩, ha1⟩ := ok
  set e := zfExp (z.getD 3 0) with hee
  set Hs := zfPad (zfScale e (z.drop 4)) with hHs
  set k := zfK j with hkk
  have hk4 : k ≤ 4 := by rw [hkk]; unfold zfK; split_ifs <;> omega
  have w := fun i => val_word_dq hfin i
  set c := fw (z.getD 0 0) with hc
  set Rv := val (fw (z.getD 3 0)) with hRv
  have vc : val c = (dq (z.getD 0 0) : ℝ) := (w 0).2
  have vR : Rv = (dq (z.getD 3 0) : ℝ) := (w 3).2
  have castR := (Rat.cast_le (K := ℝ)).2 hR
  push_cast at castR
  have castc := (Rat.cast_le (K := ℝ)).2 hc32
  push_cast at castc
  have castk := (Rat.cast_le (K := ℝ)).2 hRk
  push_cast at castk
  rw [← vR] at castR castk
  rw [← vc] at castc castk
  obtain ⟨n, hn, hd, fu, vu⟩ := zf_sub fx (w 0).1 hk4 castR castk hx
  set u := x - c with hu
  -- `v = u·2^e`
  have fS : Fin64 (fw ((1023 + e) * 2 ^ 52)) := (of_decodes (decodes_dq hSf)).1
  have vS : val (fw ((1023 + e) * 2 ^ 52)) = 2 ^ e := by
    have := (of_decodes (decodes_dq hSf)).2
    rw [fw, this, hS]; push_cast; ring
  set v := u * fw ((1023 + e) * 2 ^ 52) with hv
  have hval : val u * 2 ^ e = (n : ℝ) * 2 ^ ((k : ℤ) - 53 + e) := by
    rw [vu, hd, zpow_add₀ two_ne_zero, zpow_natCast]; ring
  have hgv : OnGrid (val u * 2 ^ e) := by
    rw [hval]; exact onGrid_of_int_le _ _ hn (by omega)
  have hub : |val u| ≤ Rv := by rw [vu]; exact hx
  have hR0' : (0 : ℝ) ≤ Rv := (abs_nonneg _).trans hub
  set Z : ℚ := dq (z.getD 3 0) * 2 ^ e with hZd
  have hZr : (Z : ℝ) = Rv * 2 ^ e := by rw [hZd, vR]; push_cast; ring
  have castZ := (Rat.cast_le (K := ℝ)).2 hZ
  push_cast at castZ
  have hvb : |val u * 2 ^ e| ≤ (Z : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ e), hZr]
    exact mul_le_mul_of_nonneg_right hub (by positivity)
  have e60 : (2 : ℝ) ^ e ≤ 2 ^ 60 := pow_le_pow_right₀ (by norm_num) he
  have fv : Fin64 v := mul_fin fu fS (by
    rw [vS]
    refine hvb.trans (castZ.trans ?_)
    norm_num)
  have vv : val v = val u * 2 ^ e := by rw [mul_val fv, vS, roundAt_of_onGrid hgv]
  obtain ⟨H1, H2, H3, H4⟩ := cell4_q nf (ws := Hs) oc fv (Z := Z) (by rw [vv]; exact hvb) hZ
  have hHsfin : Hs.all isFinW = true := by
    have h := oc
    simp only [coefOK, Bool.and_eq_true] at h
    exact h.1.1.2
  set H := cell4 nf Hs v with hH
  set P := cellPv (z.drop 4) (val u) with hP
  have hPs : cellPv Hs (val v) = P := by
    have h8 : 8 ≤ (zfScale e (z.drop 4)).length := by
      have hl : ∀ j < 30, 12 ≤ (zf.getD j []).length := by decide +kernel
      have := hl j hj30
      rw [← hz] at this
      unfold zfScale
      rw [List.length_map, List.length_zipIdx, List.length_drop]
      omega
    have hfin' : (zfScale e (z.drop 4)).all isFinW = true := by
      refine List.all_eq_true.2 fun w hw => List.all_eq_true.1 hHsfin w ?_
      rw [hHs]; exact List.mem_append_left _ hw
    rw [vv, hHs, cellPv_pad h8]
    exact cellPv_scale hfin' hHfin osc _
  rw [hPs] at H3
  -- the size of `P`
  have pge := cellPv_ge oc hvb
  have ple := cellPv_le oc hvb
  have ev : val u * 2 ^ e = val v := vv.symm
  rw [ev, hPs] at pge ple
  set p := |P| with hp
  set m := zfLow Hs Z with hmd
  have castm := (Rat.cast_le (K := ℝ)).2 hm
  push_cast at castm
  have hmp : (m : ℝ) ≤ p := by
    have : (m : ℝ) = (qH Hs 0 : ℝ) * (1 - 1 / 2 ^ 52) - (qV Hs Z : ℝ) := by
      rw [hmd]; unfold zfLow; push_cast; ring
    linarith only [this, pge]
  have castE := (Rat.cast_le (K := ℝ)).2 hE
  push_cast at castE
  have castM := (Rat.cast_le (K := ℝ)).2 hM
  push_cast at castM
  have castM50 := (Rat.cast_le (K := ℝ)).2 hM50
  push_cast at castM50
  have p4 : (1 : ℝ) / 4 ≤ p := castm.trans hmp
  have hHP : |val H.1 + val H.2 - P| ≤ p / 2 ^ 69 := by
    refine H3.trans (castE.trans ?_)
    exact div_le_div_of_nonneg_right hmp (by positivity)
  have hH2 : |val H.2| ≤ p / 2 ^ 48 + 1 / 2 ^ 270 := by
    refine H4.trans ?_
    have h := mul_le_mul_of_nonneg_left
      (castM.trans (mul_le_mul_of_nonneg_left hmp (by norm_num : (0 : ℝ) ≤ 2)))
      (show (0 : ℝ) ≤ 1 / 2 ^ 49 by positivity)
    have e1 : (1 : ℝ) / 2 ^ 49 * (2 * p) = p / 2 ^ 48 := by ring
    linarith only [h, e1]
  have hH1 : |val H.1| ≤ 2 * p := by
    have a := abs_le_of_sub hHP
    have b : |val H.1| ≤ |val H.1 + val H.2| + |val H.2| := by
      have := abs_sub (val H.1 + val H.2) (val H.2)
      rwa [add_sub_cancel_right] at this
    have t : (1 : ℝ) / 2 ^ 270 ≤ 1 / 16 := by norm_num
    have s1 : p / 2 ^ 69 ≤ p / 4 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
      (by norm_num)
    have s2 : p / 2 ^ 48 ≤ p / 4 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num)
      (by norm_num)
    have pP : |P| = p := hp.symm
    linarith only [a, b, hH2, t, s1, s2, pP, p4]
  have p52 : p ≤ 2 ^ 52 := by
    have hV : (qV Hs Z : ℝ) ≤ 2 * (qM Hs Z : ℝ) ∧ (qH Hs 0 : ℝ) ≤ (qM Hs Z : ℝ) := by
      have Z0 : (0 : ℝ) ≤ Z := (abs_nonneg _).trans hvb
      have hq : ∀ i, (0 : ℝ) ≤ qH Hs i := fun i => by
        unfold qH; push_cast; exact abs_nonneg _
      have hqs : (0 : ℝ) ≤ qS Z (qB Hs) := by
        have Z0' : (0 : ℚ) ≤ Z := by exact_mod_cast Z0
        have : ∀ l : List ℚ, (∀ b ∈ l, 0 ≤ b) → 0 ≤ qS Z l := by
          intro l
          induction l with
          | nil => intro _; simp [qS]
          | cons b l ih =>
            intro h
            exact add_nonneg (h b (by simp))
              (mul_nonneg Z0' (ih fun c hc => h c (by simp [hc])))
        exact_mod_cast this (qB Hs) (fun b hb => by
          obtain ⟨w, -, rfl⟩ := List.mem_map.1 hb; exact abs_nonneg _)
      have eM : (qM Hs Z : ℝ) = qH Hs 0 + Z * (qH Hs 1 + Z * (qH Hs 2 + Z * (qH Hs 3 +
          Z * qS Z (qB Hs)))) := by unfold qM; push_cast; ring
      have eV : (qV Hs Z : ℝ) = Z * (2 * qH Hs 1 + Z * (2 * qH Hs 2 + Z * (2 * qH Hs 3 +
          Z * qS Z (qB Hs)))) := by unfold qV; push_cast; ring
      have n1 := mul_nonneg Z0 hqs
      have n2 := mul_nonneg Z0 (mul_nonneg Z0 hqs)
      have n3 := mul_nonneg Z0 (mul_nonneg Z0 (mul_nonneg Z0 hqs))
      have n4 := mul_nonneg Z0 (mul_nonneg Z0 (mul_nonneg Z0 (mul_nonneg Z0 hqs)))
      have m1 := mul_nonneg Z0 (hq 1)
      have m2 := mul_nonneg Z0 (mul_nonneg Z0 (hq 2))
      have m3 := mul_nonneg Z0 (mul_nonneg Z0 (mul_nonneg Z0 (hq 3)))
      constructor
      · rw [eV, eM]; nlinarith only [hq 0, n4]
      · rw [eM]; nlinarith only [n4, m1, m2, m3]
    have t : (1 : ℝ) + 1 / 2 ^ 52 ≤ 2 := by norm_num
    have h0 : (0 : ℝ) ≤ qH Hs 0 := by unfold qH; push_cast; exact abs_nonneg _
    have m := mul_le_mul_of_nonneg_left t h0
    have e50 : (4 : ℝ) * 2 ^ 50 = 2 ^ 52 := by norm_num
    linarith only [ple, hV.1, hV.2, m, castM50, e50]
  -- the product with `u`
  have u1 : |val u| ≤ 1 := by
    have : (1 : ℝ) / 16 ≤ 1 := by norm_num
    exact hub.trans (castR.trans this)
  obtain ⟨q1, q2, qe, ql, qh⟩ := ddMulD_spec nf (a := H) (b := u) (A := 2 * p)
    (α := p / 2 ^ 48 + 1 / 2 ^ 270) (B := |val u|) H1 H2 fu hH1 hH2 le_rfl
    (by
      have : (2 : ℝ) * 2 ^ 52 ≤ 2 ^ 64 := by norm_num
      linarith only [this, p52])
    (by
      have : (2 : ℝ) ^ 52 / 2 ^ 48 + 1 / 2 ^ 270 ≤ 2 ^ 64 := by norm_num
      have := div_le_div_of_nonneg_right p52 (show (0 : ℝ) ≤ 2 ^ 48 by positivity)
      linarith)
    (u1.trans (by norm_num))
  set q := ddMulD nf H u with hq
  set a0h := val (fw (z.getD 1 0)) with hah
  set a0l := val (fw (z.getD 2 0)) with hal
  have vah : a0h = (dq (z.getD 1 0) : ℝ) := (w 1).2
  have val' : a0l = (dq (z.getD 2 0) : ℝ) := (w 2).2
  have castaR := (Rat.cast_le (K := ℝ)).2 haR
  push_cast at castaR
  rw [← vah] at castaR
  have casta1 := (Rat.cast_le (K := ℝ)).2 ha1
  push_cast at casta1
  rw [← vah, ← val'] at casta1
  set a := |a0h| with ha
  have a1 : a ≤ 2 ^ 52 := by
    have hk16 : (2 : ℝ) ^ k ≤ 2 ^ 4 := pow_le_pow_right₀ (by norm_num) hk4
    have hm' : (m : ℝ) ≤ 2 ^ 52 := hmp.trans p52
    have h1 : (3 : ℝ) / 4 * (2 ^ k / 2 ^ 53) ≤ 1 := by
      have := div_le_div_of_nonneg_right hk16 (show (0 : ℝ) ≤ 2 ^ 53 by positivity)
      have n : (3 : ℝ) / 4 * (2 ^ 4 / 2 ^ 53) ≤ 1 := by norm_num
      linarith only [this, n]
    have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ m from le_trans (by norm_num) castm)
    linarith only [castaR, h2, hm']
  have a400 : (2 : ℝ) ^ 56 ≤ 2 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have al400 : |a0l| ≤ 2 ^ 400 := by
    have h := casta1.trans (div_le_div_of_nonneg_right a1 (by positivity))
    have n : (2 : ℝ) ^ 52 / 2 ^ 52 ≤ 2 ^ 400 := by
      rw [div_self (by positivity)]; exact one_le_pow₀ (by norm_num)
    exact h.trans n
  have qhb : |val q.1| ≤ 5 * p * |val u| + 1 / 2 ^ 260 := by
    have h := abs_le_of_sub qh
    have h1 : |val H.1 * val u| ≤ 2 * p * |val u| := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right hH1 (abs_nonneg _)
    have pu : 0 ≤ p * |val u| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have t : (2 : ℝ) * (1 / 2 ^ 270 * |val u|) + 1 / 2 ^ 280 ≤ 1 / 2 ^ 260 := by
      have m := mul_le_mul_of_nonneg_left u1 (show (0 : ℝ) ≤ 2 * (1 / 2 ^ 270) by positivity)
      have n : (2 : ℝ) * (1 / 2 ^ 270) * 1 + 1 / 2 ^ 280 ≤ 1 / 2 ^ 260 := by norm_num
      linarith only [m, n]
    have c1 : (1 : ℝ) / 2 ^ 50 * 2 + 2 * (1 / 2 ^ 48) ≤ 1 := by norm_num
    have c2 := mul_le_mul_of_nonneg_right c1 pu
    have e1 : (1 / 2 ^ 50 * (2 * p) + 2 * (p / 2 ^ 48 + 1 / 2 ^ 270)) * |val u| =
        (1 / 2 ^ 50 * 2 + 2 * (1 / 2 ^ 48)) * (p * |val u|) +
          2 * (1 / 2 ^ 270 * |val u|) := by ring
    linarith only [h, h1, t, c2, e1, pu]
  have qlb : |val q.2| ≤ p * |val u| / 2 ^ 46 + 1 / 2 ^ 260 := by
    have pu : 0 ≤ p * |val u| := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have t : (1 : ℝ) / 2 ^ 49 * (1 / 2 ^ 270 * |val u|) + 1 / 2 ^ 280 ≤ 1 / 2 ^ 260 := by
      have m := mul_le_mul_of_nonneg_left u1
        (show (0 : ℝ) ≤ 1 / 2 ^ 49 * (1 / 2 ^ 270) by positivity)
      have n : (1 : ℝ) / 2 ^ 49 * (1 / 2 ^ 270) * 1 + 1 / 2 ^ 280 ≤ 1 / 2 ^ 260 := by norm_num
      linarith only [m, n]
    have c1 : (1 : ℝ) / 2 ^ 51 * 2 + 1 / 2 ^ 49 * (1 / 2 ^ 48) ≤ 1 / 2 ^ 46 := by norm_num
    have c2 := mul_le_mul_of_nonneg_right c1 pu
    have e1 : (1 / 2 ^ 51 * (2 * p) + 1 / 2 ^ 49 * (p / 2 ^ 48 + 1 / 2 ^ 270)) * |val u| =
        (1 / 2 ^ 51 * 2 + 1 / 2 ^ 49 * (1 / 2 ^ 48)) * (p * |val u|) +
          1 / 2 ^ 49 * (1 / 2 ^ 270 * |val u|) := by ring
    have e2 : p * |val u| / 2 ^ 46 = 1 / 2 ^ 46 * (p * |val u|) := by ring
    linarith only [ql, t, c2, e1, e2]
  have pu64 : 5 * p * |val u| + 1 / 2 ^ 260 ≤ 2 ^ 56 := by
    have h := mul_le_mul p52 u1 (abs_nonneg _) (by positivity)
    have n : (5 : ℝ) * 2 ^ 52 + 1 / 2 ^ 260 ≤ 2 ^ 56 := by norm_num
    linarith only [h, n]
  have pl : p * |val u| / 2 ^ 46 + 1 / 2 ^ 260 ≤ 2 ^ 400 := by
    have h := mul_le_mul p52 u1 (abs_nonneg _) (by positivity)
    have h' := div_le_div_of_nonneg_right h (show (0 : ℝ) ≤ 2 ^ 46 by positivity)
    have n : (2 : ℝ) ^ 52 * 1 / 2 ^ 46 + 1 / 2 ^ 260 ≤ 2 ^ 7 := by norm_num
    have m : (2 : ℝ) ^ 7 ≤ 2 ^ 400 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [h', n, m]
  obtain ⟨g1, g2, ge, -, -⟩ := ddAdd_spec (a := q) (b := (fw (z.getD 1 0), fw (z.getD 2 0)))
    (A := 5 * p * |val u| + 1 / 2 ^ 260) (α := p * |val u| / 2 ^ 46 + 1 / 2 ^ 260) (B := a)
    (β := a / 2 ^ 52) q1 q2 (w 1).1 (w 2).1 qhb qlb le_rfl casta1 (pu64.trans a400) pl
    (a1.trans (le_trans (by norm_num) a400))
    (by
      have h := div_le_div_of_nonneg_right a1 (show (0 : ℝ) ≤ 2 ^ 52 by positivity)
      have n : (2 : ℝ) ^ 52 / 2 ^ 52 ≤ 2 ^ 400 := by
        rw [div_self (by positivity)]; exact one_le_pow₀ (by norm_num)
      exact h.trans n)
  have er : r = ddAdd q (fw (z.getD 1 0), fw (z.getD 2 0)) := rfl
  obtain ⟨za0, zH⟩ := zspec
  change |a0h + a0l - Real.log (abs (Real.Gamma (val c)))| ≤ |a0h + a0l| / 2 ^ 106 at za0
  have lgc : lgam (val c) = Real.log (abs (Real.Gamma (val c))) := rfl
  have ab : |a0h + a0l| ≤ 2 * a := by
    have h := abs_add_le a0h a0l
    have h2 : a / 2 ^ 52 ≤ a := div_le_self (abs_nonneg _) (by norm_num)
    linarith only [h, casta1, h2, ha]
  have za : |a0h + a0l - lgam (val c)| ≤ a / 2 ^ 105 := by
    rw [lgc]; refine za0.trans ?_
    have := div_le_div_of_nonneg_right ab (show (0 : ℝ) ≤ 2 ^ 106 by positivity)
    refine this.trans (le_of_eq ?_)
    ring
  have L0 : 0 ≤ |lgam (val x)| / 2 ^ 66 := by positivity
  have er1 : r.1 = (ddAdd q (fw (z.getD 1 0), fw (z.getD 2 0))).1 := by rw [er]
  have er2 : r.2 = (ddAdd q (fw (z.getD 1 0), fw (z.getD 2 0))).2 := by rw [er]
  rw [er1, er2]
  refine ⟨g1, g2, ?_⟩
  by_cases h0 : val u = 0
  · have exc : val x = val c := by rw [vu] at h0; linarith only [h0]
    rcases ha0 with h | h
    · have ah : a0h = 0 := by rw [vah, h, Rat.cast_zero]
      have az : a = 0 := by rw [ha, ah, abs_zero]
      have al : a0l = 0 := by
        have := casta1
        rw [az, zero_div] at this
        exact abs_nonpos_iff.1 this
      have hH64 : |val H.1| ≤ 2 ^ 64 := by
        have : (2 : ℝ) * 2 ^ 52 ≤ 2 ^ 64 := by norm_num
        linarith only [hH1, p52, this]
      obtain ⟨s1, s2, s3, s4⟩ := ddMulD_zero nf H1 H2 fu hH64 h0
      obtain ⟨-, -, t3, t4⟩ := ddAdd_zero (a := q) (b := (fw (z.getD 1 0), fw (z.getD 2 0)))
        s1 s2 (w 1).1 (w 2).1 s3 s4 ah al
      have lz : lgam (val c) = 0 := by
        have := za
        rw [ah, al, az, add_zero, zero_sub, abs_neg, zero_div] at this
        exact abs_nonpos_iff.1 this
      rw [t3, t4, exc, lz, add_zero, sub_zero, abs_zero]
      positivity
    · have a200 : (1 : ℝ) / 2 ^ 200 ≤ a := by
        have := (Rat.cast_le (K := ℝ)).2 h
        push_cast at this
        rwa [← vah] at this
      have qz : |val q.1 + val q.2| ≤ 1 / 2 ^ 280 := by
        have h := qe
        rw [h0] at h
        simpa using h
      have q1z : |val q.1| ≤ 1 / 2 ^ 260 := by
        have h := qhb; rw [h0, abs_zero, mul_zero, zero_add] at h; exact h
      have q2z : |val q.2| ≤ 1 / 2 ^ 260 := by
        have h := qlb; rw [h0, abs_zero, mul_zero, zero_div, zero_add] at h; exact h
      have ge' := ge
      rw [h0, abs_zero, mul_zero, mul_zero, zero_div, zero_add] at ge'
      set S := val (ddAdd q (fw (z.getD 1 0), fw (z.getD 2 0))).1 +
        val (ddAdd q (fw (z.getD 1 0), fw (z.getD 2 0))).2 with hS'
      rw [exc]
      have t1 := abs_sub_le S (val q.1 + val q.2 + (a0h + a0l)) (lgam (val c))
      have t2 : |val q.1 + val q.2 + (a0h + a0l) - lgam (val c)| ≤ 1 / 2 ^ 280 + a / 2 ^ 105 := by
        have e1 : val q.1 + val q.2 + (a0h + a0l) - lgam (val c) =
            (val q.1 + val q.2) + (a0h + a0l - lgam (val c)) := by ring
        rw [e1]
        exact (abs_add_le _ _).trans (add_le_add qz za)
      have c1 : (1 : ℝ) / 2 ^ 102 * (1 / 2 ^ 260) + 1 / 2 ^ 50 * (1 / 2 ^ 260) + 1 / 2 ^ 280 +
          1 / 2 ^ 280 ≤ 1 / 2 ^ 275 := by norm_num
      have c2 : (1 : ℝ) / 2 ^ 275 ≤ 1 / 2 ^ 200 / 2 ^ 74 := by norm_num
      have c3 := div_le_div_of_nonneg_right a200 (show (0 : ℝ) ≤ 2 ^ 74 by positivity)
      have c4 : (1 : ℝ) / 2 ^ 102 + 1 / 2 ^ 50 / 2 ^ 52 + 1 / 2 ^ 105 ≤ 1 / 2 ^ 74 := by norm_num
      have c5 := mul_le_mul_of_nonneg_right c4 (show 0 ≤ a from abs_nonneg _)
      have c6 : a / 2 ^ 74 + a / 2 ^ 74 = a / 2 ^ 73 := by ring
      have n0 : 0 ≤ |lgam (val c)| / 2 ^ 66 := div_nonneg (abs_nonneg _) (by positivity)
      linarith only [t1, t2, ge', c1, c2, c3, c5, c6, n0]
  · -- `u ≠ 0`
    have hu53 : (2 : ℝ) ^ k / 2 ^ 53 ≤ |val u| := by
      have n0 : n ≠ 0 := by
        intro hn0; apply h0; rw [vu, hd, hn0]; simp
      have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs n0
      have e53 : (2 : ℝ) ^ ((k : ℤ) - 53) = 2 ^ k / 2 ^ 53 := by
        rw [zpow_sub₀ two_ne_zero, zpow_natCast]; norm_num
      rw [vu, hd, abs_mul, abs_of_pos (two_zpow_pos _), e53]
      exact le_mul_of_one_le_left (by positivity) h1
    set pu := p * |val u| with hpu
    have pu0 : 0 ≤ pu := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have apu : a ≤ 3 / 4 * pu := by
      have h1 := mul_le_mul hmp hu53 (by positivity) (abs_nonneg _)
      have e1 : (3 : ℝ) / 4 * (2 ^ k / 2 ^ 53) * (m : ℝ) = 3 / 4 * ((m : ℝ) * (2 ^ k / 2 ^ 53)) :=
          by
        ring
      linarith only [castaR, h1, e1]
    have pu55 : (1 : ℝ) / 2 ^ 56 ≤ pu := by
      have h1 : (1 : ℝ) / 2 ^ 53 ≤ |val u| := by
        refine le_trans ?_ hu53
        exact div_le_div_of_nonneg_right (one_le_pow₀ (by norm_num)) (by positivity)
      have h2 := mul_le_mul p4 h1 (by positivity) (abs_nonneg _)
      have n : (1 : ℝ) / 2 ^ 56 ≤ 1 / 4 * (1 / 2 ^ 53) := by norm_num
      linarith only [h2, n, hpu]
    -- `L = lgam c + u·(P + δ)`
    have zu := zH (val u) h0 (by rw [← hRv]; exact hub)
    rw [← hP] at zu
    have exu : val c + val u = val x := by rw [vu]; ring
    rw [exu] at zu
    set L := lgam (val x) with hL
    have hLd : |lgam (val x) - lgam (val c) - val u * P| ≤ pu / 2 ^ 73 := by
      have h := mul_le_mul_of_nonneg_right zu (abs_nonneg (val u))
      rw [abs_sub_comm, ← abs_mul] at h
      have e1 : ((lgam (val x) - lgam (val c)) / val u - P) * val u =
          lgam (val x) - lgam (val c) - val u * P := by field_simp
      change |((lgam (val x) - lgam (val c)) / val u - P) * val u| ≤ _ at h
      rw [e1] at h
      refine h.trans (le_of_eq ?_)
      rw [hpu, hp]; ring
    have hLlow : pu / 5 ≤ |L| := by
      have h1 : |val u * P| = pu := by rw [abs_mul, hpu, hp, mul_comm]
      have h2 : |lgam (val c)| ≤ a * (1 + 1 / 2 ^ 52) + a / 2 ^ 105 := by
        have h := abs_add_le a0h a0l
        have k1 := abs_sub_abs_le_abs_sub (lgam (val c)) (a0h + a0l)
        rw [abs_sub_comm] at k1
        linear_combination k1 + za + h + casta1 + ha
      have h3 : pu - |lgam (val c)| - pu / 2 ^ 73 ≤ |L| := by
        have k1 := abs_sub_abs_le_abs_sub (val u * P) (L - lgam (val c))
        rw [abs_sub_comm (val u * P)] at k1
        have k2 := abs_sub L (lgam (val c))
        linear_combination k1 + k2 + hLd - h1
      have c1 : (1 : ℝ) + 1 / 2 ^ 52 + 1 / 2 ^ 105 ≤ 1025 / 1024 := by norm_num
      have c2 := mul_le_mul_of_nonneg_left c1 (show 0 ≤ a from abs_nonneg _)
      have c3 : pu / 2 ^ 73 ≤ pu / 2 ^ 10 := div_le_div_of_nonneg_left pu0 (by norm_num)
          (by norm_num)
      linarith only [h2, h3, c2, c3, apu, pu0]
    set S := val (ddAdd q (fw (z.getD 1 0), fw (z.getD 2 0))).1 +
      val (ddAdd q (fw (z.getD 1 0), fw (z.getD 2 0))).2 with hS'
    have qe' : |val q.1 + val q.2 - (val H.1 + val H.2) * val u| ≤ pu / 2 ^ 90 := by
      refine qe.trans ?_
      have c1 : (1 : ℝ) / 2 ^ 101 * 2 + 1 / 2 ^ 50 * (1 / 2 ^ 48) ≤ 1 / 2 ^ 92 := by norm_num
      have c2 := mul_le_mul_of_nonneg_right c1 pu0
      have t : (1 : ℝ) / 2 ^ 50 * (1 / 2 ^ 270) * |val u| + 1 / 2 ^ 280 ≤ 1 / 2 ^ 92 * pu := by
        have m1 := mul_le_mul_of_nonneg_left u1
          (show (0 : ℝ) ≤ 1 / 2 ^ 50 * (1 / 2 ^ 270) by positivity)
        have m2 := mul_le_mul_of_nonneg_left pu55 (show (0 : ℝ) ≤ 1 / 2 ^ 92 by positivity)
        have n : (1 : ℝ) / 2 ^ 50 * (1 / 2 ^ 270) * 1 + 1 / 2 ^ 280 ≤ 1 / 2 ^ 92 * (1 / 2 ^ 56) :=
            by
          norm_num
        linarith only [m1, m2, n]
      have e1 : (1 / 2 ^ 101 * (2 * p) + 1 / 2 ^ 50 * (p / 2 ^ 48 + 1 / 2 ^ 270)) * |val u| =
          (1 / 2 ^ 101 * 2 + 1 / 2 ^ 50 * (1 / 2 ^ 48)) * pu +
            1 / 2 ^ 50 * (1 / 2 ^ 270) * |val u| := by rw [hpu]; ring
      have e2 : pu / 2 ^ 90 = 4 * (1 / 2 ^ 92 * pu) := by ring
      have n0 : 0 ≤ 1 / 2 ^ 92 * pu := mul_nonneg (by positivity) pu0
      linarith only [e1, e2, c2, t, n0]
    have hu' : |(val H.1 + val H.2) * val u - P * val u| ≤ pu / 2 ^ 69 := by
      rw [← sub_mul, abs_mul]
      refine (mul_le_mul_of_nonneg_right hHP (abs_nonneg _)).trans (le_of_eq ?_)
      rw [hpu]; ring
    have gee : |S - (val q.1 + val q.2 + (a0h + a0l))| ≤ pu / 2 ^ 90 := by
      refine ge.trans ?_
      have c1 : (1 : ℝ) / 2 ^ 102 * (5 + 3 / 4) + 1 / 2 ^ 50 * (1 / 2 ^ 46 + 3 / 4 / 2 ^ 52) ≤
          1 / 2 ^ 93 := by norm_num
      have c2 := mul_le_mul_of_nonneg_right c1 pu0
      have m1 := mul_le_mul_of_nonneg_left apu (show (0 : ℝ) ≤ 1 / 2 ^ 102 by positivity)
      have m2 := mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right apu
        (show (0 : ℝ) ≤ 2 ^ 52 by positivity)) (show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity)
      have t : (1 : ℝ) / 2 ^ 102 * (1 / 2 ^ 260) + 1 / 2 ^ 50 * (1 / 2 ^ 260) + 1 / 2 ^ 280 ≤
          1 / 2 ^ 93 * (1 / 2 ^ 56) := by norm_num
      have m3 := mul_le_mul_of_nonneg_left pu55 (show (0 : ℝ) ≤ 1 / 2 ^ 93 by positivity)
      have e1 : 5 * p * |val u| = 5 * pu := by rw [hpu]; ring
      have e3 : pu / 2 ^ 90 = 8 * (1 / 2 ^ 93 * pu) := by ring
      have n0 : 0 ≤ 1 / 2 ^ 93 * pu := mul_nonneg (by positivity) pu0
      rw [e1]
      linarith only [c2, m1, m2, t, m3, e3, n0]
    have total : |S - L| ≤ pu / 2 ^ 90 + pu / 2 ^ 90 + pu / 2 ^ 69 + a / 2 ^ 105 + pu / 2 ^ 73 := by
      have e1 : S - L = (S - (val q.1 + val q.2 + (a0h + a0l))) +
          (val q.1 + val q.2 - (val H.1 + val H.2) * val u) +
          ((val H.1 + val H.2) * val u - P * val u) + (a0h + a0l - lgam (val c)) -
          (lgam (val x) - lgam (val c) - val u * P) := by rw [hL]; ring
      rw [e1]
      refine (abs_sub _ _).trans (add_le_add ?_ hLd)
      refine (abs_add_le _ _).trans (add_le_add ?_ za)
      refine (abs_add_le _ _).trans (add_le_add ?_ hu')
      exact (abs_add_le _ _).trans (add_le_add gee qe')
    have c1 : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 90 + 1 / 2 ^ 69 + 3 / 4 / 2 ^ 105 + 1 / 2 ^ 73 ≤
        1 / 5 / 2 ^ 66 := by norm_num
    have c2 := mul_le_mul_of_nonneg_right c1 pu0
    have m1 := div_le_div_of_nonneg_right apu (show (0 : ℝ) ≤ 2 ^ 105 by positivity)
    have m2 := div_le_div_of_nonneg_right hLlow (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
    have a73 : 0 ≤ a / 2 ^ 73 := div_nonneg (abs_nonneg _) (by positivity)
    linarith only [total, c2, m1, m2, a73]

end Mathri.Lgamma
