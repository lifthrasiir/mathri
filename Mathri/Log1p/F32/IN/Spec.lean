/-
`mathri_log1pf_in` encloses `log(1 + x)` strictly in every rounding mode (`lpInFn_spec`), under the
axiom of `mathri_log1pf_cr` (`Mathri.TMD.log1pf_cell`) and the checks of its instance
(`Mathri.Log1p.LpCPOK`), with no other axiom:

* `2^-25 ≤ |x|`: the signed kernel, or `±z` for the listed binary64 `z`, lies in the cell of the
  25-bit grid that holds `|log(1 + x)| ≥ 2^-26`, with its sign (`lp_main_in`, the interval form of
  `log1pf_cr`'s `lp_main`): its ends are those of `log(1 + x)`
  (`Mathri.F32.tail2M_enclX_cell_signed`);
* `0 < |x| < 2^-25`, `x ≠ 2^-149`: the exact `x·(1 ∓ 2^-26)` lies in the cell next to `|x|` that
  holds `|log(1 + x)|` (`lpTinyIn_pos`, `lpTinyIn_neg`);
* `x = 2^-149`: `0 < log(1 + x) < 2^-149`, so `[+0, 2^-149]`;
* `±0`, `+∞`, `-1` and the inputs off the domain as `Log1pSpec32In` has them.
-/
module

public import Mathri.Log1p.F32.IN.Fn
public import Mathri.Log1p.F32.CR.Spec
import Mathri.Log1p.F32.Word
import Mathri.Log1p.F32.P0.Spec
import Mathri.Log1p.Real
import Mathri.Asinh.F32.CR.CellPoly.Tiny
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.EndsX
import Mathri.F32.InMin
import Mathri.F32.Sign
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Log1p

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Asinh FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (inf32 ninf32 endsW endsW_eq tail2FM cpLook_some' cpLook_none' wordOf)

set_option exponentiation.threshold 2000

private theorem one_le_maxR : (1 : ℝ) ≤ F32.maxR := by
  rw [F32.maxR, F32.posMax_eq]; norm_num

/-! ## The kernel path -/

/-- `±a` with `a` in the cell of `|V|`, the sign of `V`: the ends of `V`. -/
private theorem lp_ends_pm (m : Mode) (neg : Prop) [Decidable neg] {a : Binary64} (ha : Fin64 a)
    {V : ℝ} {n : ℕ} (hneg : neg ↔ V < 0) (ha1 : F32.g25 n < val a) (ha2 : val a < F32.g25 (n + 1))
    (hmax : val a ≤ F32.maxR) (hV : (2 : ℝ) ^ (-149 : ℤ) ≤ |V|) (hV1 : F32.g25 n < |V|)
    (hV2 : |V| < F32.g25 (n + 1)) :
    F32.EnclX (tail2FM m (if neg then -a else a)).1 (tail2FM m (if neg then -a else a)).2.1 V := by
  have hg := g25_nonneg n
  have ha0 : 0 < val a := by linarith only [hg, ha1]
  by_cases hn : neg
  · simp only [hn, ↓reduceIte]
    have hv := val_neg ha
    refine F32.tail2M_enclX_cell_signed m (n := n) (neg_fin ha) ?_ hV
      (by rw [hv]; exact ⟨fun _ => hneg.1 hn, fun _ => by linarith only [ha0]⟩) ?_ ?_ hV1 hV2
    · rw [hv, abs_neg, abs_of_pos ha0]; exact hmax
    · rw [hv, abs_neg, abs_of_pos ha0]; exact ha1
    · rw [hv, abs_neg, abs_of_pos ha0]; exact ha2
  · simp only [hn, ↓reduceIte]
    refine F32.tail2M_enclX_cell_signed m (n := n) ha ?_ hV
      ⟨fun h => absurd h (not_lt.2 ha0.le), fun h => absurd (hneg.2 h) hn⟩ ?_ ?_ hV1 hV2
    · rw [abs_of_pos ha0]; exact hmax
    · rw [abs_of_pos ha0]; exact ha1
    · rw [abs_of_pos ha0]; exact ha2

/-- **The kernel path, interval form**, for `2^-25 ≤ |x|`. -/
theorem lp_main_in {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : LpCPOK W c2 c3 c4 c5 c6 c7 E near ev)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h1 : -1 < F32.val x)
    (ht : 1 / 2 ^ 25 ≤ |F32.val x|) (hx0 : F32.val x ≠ 0)
    (hT : match near.lookup (wordOf x).toNat with
      | some n => F32.g25 n < |Real.log (1 + F32.val x)| ∧
          |Real.log (1 + F32.val x)| < F32.g25 (n + 1)
      | none => ∃ n : ℕ, F32.g25 n < |Real.log (1 + F32.val x)| -
            Mathri.TMD.asinhfCellB (|Real.log (1 + F32.val x)|) ∧
          |Real.log (1 + F32.val x)| + Mathri.TMD.asinhfCellB (|Real.log (1 + F32.val x)|) <
            F32.g25 (n + 1)) :
    F32.EnclX
      (tail2FM m (lpSV E (0#32 - (wordOf x >>> 31)) (wordOf x) (lpKerM m W (wordOf x)))).1
      (tail2FM m (lpSV E (0#32 - (wordOf x >>> 31)) (wordOf x) (lpKerM m W (wordOf x)))).2.1
      (Real.log (1 + F32.val x)) := by
  set V := Real.log (1 + F32.val x)
  have hux : BitVec.ofNat 32 (wordOf x).toNat = wordOf x := by
    apply BitVec.eq_of_toNat_eq; simp
  have hVneg : F32.val x < 0 ↔ V < 0 := by
    constructor
    · intro hn; exact Real.log_neg (by linarith only [h1]) (by linarith only [hn])
    · intro hV; by_contra hp; push Not at hp
      have := Real.log_nonneg (show (1 : ℝ) ≤ 1 + F32.val x by linarith only [hp])
      linarith only [this, hV]
  have hV149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |V| := by
    have := Mathri.Log1p.log1p_abs_ge h1 (a := 1 / 2 ^ 25) (by norm_num) ht (by norm_num)
    have e : (2 : ℝ) ^ (-149 : ℤ) ≤ 1 / 2 ^ 25 / 2 := by norm_num
    exact e.trans this
  unfold lpSV
  cases hL : cpLook E (wordOf x) with
  | some z =>
    simp only
    obtain ⟨p, hpE, hp1, hp2⟩ := cpLook_some' hL
    obtain ⟨hp32, n, hl, zf, z1, z2, zmax⟩ := cpExcOKS_spec h.excOK hpE
    have hpa : p.1 = (wordOf x).toNat := by
      rw [← hp1, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32]
    rw [hpa] at hl; rw [hl] at hT; rw [hp2] at zf z1 z2 zmax
    exact lp_ends_pm m _ zf ((lp_sgn hx hx0).trans hVneg) z1 z2 zmax hV149 hT.1 hT.2
  | none =>
    simp only
    have hnone := cpLook_none' hL
    cases hl : near.lookup (wordOf x).toNat with
    | some n =>
      rw [hl] at hT
      have hmem := cpCover_spec h.cover hl
      rcases List.mem_append.1 hmem with hm | hm
      · obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
        have hrun := List.all_eq_true.1 (h.run m) p hp
        simp only [decide_eq_true_eq] at hrun
        have hok := List.all_eq_true.1 h.evalOK p hp
        rw [hp1, hl] at hok
        have hcm := List.all_eq_true.1 hok m (mem_allModes m)
        set y := lpKerM m W (wordOf x)
        have hy_eq : y = f64w (p.2.getD (modeIx m) 0) := by
          rw [show y = lpKerM m W (wordOf x) from rfl, ← hux, ← hp1]; exact hrun
        rw [← hy_eq] at hcm
        obtain ⟨s0, s1, -, -⟩ := F32.val_word_sign x hx
        by_cases hpos : (wordOf x).toNat < 2 ^ 31
        · simp only [hpos, ↓reduceIte] at hcm
          obtain ⟨fy, y1, y2, ymax⟩ := cpInCell_spec hcm
          have hg := g25_nonneg n
          have hy0 : 0 < val y := by linarith only [hg, y1]
          have hxp : 0 ≤ F32.val x := s0 (by rwa [← F32.wordOf_toNat])
          have hVp : 0 ≤ V := Real.log_nonneg (by linarith only [hxp])
          refine F32.tail2M_enclX_cell_signed m fy (by rw [abs_of_pos hy0]; exact ymax) hV149
            ⟨fun h => absurd h (not_lt.2 hy0.le), fun h => absurd h (not_lt.2 hVp)⟩
            (by rw [abs_of_pos hy0]; exact y1) (by rw [abs_of_pos hy0]; exact y2) hT.1 hT.2
        · simp only [hpos, ↓reduceIte] at hcm
          obtain ⟨fny, ny1, ny2, nymax⟩ := cpInCell_spec hcm
          have fy : Fin64 y := (lpKer_ok m (cpWordsOK_spec h.words) hx ht h1).1
          have hvn : val (-y) = -val y := val_neg fy
          rw [hvn] at ny1 ny2 nymax
          have hg := g25_nonneg n
          have hyn : val y < 0 := by linarith only [hg, ny1]
          have hxn : F32.val x < 0 := lt_of_le_of_ne
            (s1 (by rw [← F32.wordOf_toNat]; omega)) hx0
          have hVn : V < 0 := hVneg.1 hxn
          refine F32.tail2M_enclX_cell_signed m fy (by rw [abs_of_neg hyn]; exact nymax) hV149
            ⟨fun _ => hVn, fun _ => hyn⟩
            (by rw [abs_of_neg hyn]; exact ny1) (by rw [abs_of_neg hyn]; exact ny2) hT.1 hT.2
      · obtain ⟨p, hp, hp1⟩ := List.mem_map.1 hm
        exact absurd (by rw [hp1, hux]) (hnone p hp)
    | none =>
      rw [hl] at hT
      obtain ⟨n, c1, c2⟩ := hT
      obtain ⟨yf, ye⟩ := lpKer_ok m (cpWordsOK_spec h.words) hx ht h1
      set y := lpKerM m W (wordOf x)
      have hg := g25_nonneg n
      have hB0 : 0 ≤ Mathri.TMD.asinhfCellB (|V|) := by
        unfold Mathri.TMD.asinhfCellB; positivity
      have hVpos : 0 < |V| := by linarith only [hg, c1, hB0]
      have hB_lt : Mathri.TMD.asinhfCellB (|V|) < |V| := by
        unfold Mathri.TMD.asinhfCellB; linarith only [hVpos]
      have ye' := abs_le.1 ye
      have hsgn : val y < 0 ↔ V < 0 := by
        rcases lt_or_gt_of_ne (abs_pos.1 hVpos) with hVn | hVp
        · rw [abs_of_neg hVn] at ye' hB_lt
          exact ⟨fun _ => hVn, fun _ => by linarith only [ye'.2, hB_lt]⟩
        · rw [abs_of_pos hVp] at ye' hB_lt
          exact ⟨fun h => absurd h (not_lt.2 (by linarith only [ye'.1, hB_lt])),
                 fun h => absurd h (not_lt.2 hVp.le)⟩
      have habs : abs (|val y| - |V|) ≤ Mathri.TMD.asinhfCellB (|V|) :=
        (abs_abs_sub_abs_le (val y) V).trans ye
      have habs' := abs_le.1 habs
      have hy1 : F32.g25 n < |val y| := by linarith only [c1, habs'.1]
      have hy2 : |val y| < F32.g25 (n + 1) := by linarith only [c2, habs'.2]
      have hymax : |val y| ≤ F32.maxR := by
        have hVm : |V| ≤ 2 ^ 25 := lp_abs_le hx h1
        have hB : Mathri.TMD.asinhfCellB (|V|) ≤ 1 := by
          unfold Mathri.TMD.asinhfCellB; linarith only [hVm]
        rw [F32.maxR, F32.posMax_eq]; norm_num at hVm hB ⊢; linarith only [habs'.2, hVm, hB]
      exact F32.tail2M_enclX_cell_signed m yf hymax hV149 hsgn hy1 hy2
        (by linarith only [c1, hB0]) (by linarith only [c2, hB0])

/-! ## The tiny path -/

/-- **`2^-148 ≤ x < 2^-25`.** -/
theorem lpTinyIn_pos (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hp : 0 < F32.val x)
    (h1 : |F32.val x| < 1 / 2 ^ 25) (h2 : 2 * 2 ^ (-149 : ℤ) ≤ F32.val x) :
    F32.EnclX (tail2FM m (mul64M m (extM m x) (f64w wTp))).1
      (tail2FM m (mul64M m (extM m x) (f64w wTp))).2.1 (Real.log (1 + F32.val x)) := by
  obtain ⟨cf, cv⟩ := lpWTp
  obtain ⟨yf, yv⟩ := cp_mul_exact m hx cf (C := 2 ^ 27 - 2) (by rw [cv]; norm_num) (by norm_num)
    (by linarith only [h1])
  have h0 : F32.val x ≠ 0 := hp.ne'
  obtain ⟨n, g1, g2⟩ := cp_cell_down hx h0
  rw [abs_of_pos hp] at g1 g2 h1
  rw [cv] at yv
  set a := F32.val x
  have hs := log1p_ser (x := a) (by rw [abs_of_pos hp]; linarith only [h1])
  rw [abs_of_pos hp] at hs
  have hlt : Real.log (1 + a) < a := by
    have := Real.log_lt_sub_one_of_pos (by linarith only [hp] : (0 : ℝ) < 1 + a)
      (by linarith only [hp]); linarith only [this]
  have hpos : 0 < Real.log (1 + a) := Real.log_pos (by linarith only [hp])
  have ha2 : a ^ 2 ≤ a * (1 / 2 ^ 25) := by rw [sq]; exact mul_le_mul_of_nonneg_left h1.le hp.le
  have ha3 : 0 ≤ a ^ 3 := by positivity
  have ha4 : a ^ 4 ≤ a * (1 / 2 ^ 75) := by
    have : a ^ 3 ≤ (1 / 2 ^ 25) ^ 3 := pow_le_pow_left₀ hp.le h1.le 3
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (this.trans (by norm_num)) hp.le
  have hlo : a * (1 - 1 / 2 ^ 25) < Real.log (1 + a) := by
    have := (abs_le.1 hs).1; nlinarith only [this, ha2, ha3, ha4, hp]
  have hy0 : 0 < a * (1 - 1 / 2 ^ 26) := by nlinarith only [hp]
  have hp149 : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  refine F32.tail2M_enclX_cell_signed m (n := n) yf ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [yv, abs_of_pos hy0]; nlinarith only [h1, hp, one_le_maxR]
  · rw [abs_of_pos hpos]; nlinarith only [hlo, h2, hp149]
  · rw [yv]; exact ⟨fun h => absurd h (not_lt.2 hy0.le), fun h => absurd h (not_lt.2 hpos.le)⟩
  · rw [yv, abs_of_pos hy0]; nlinarith only [g1, hp]
  · rw [yv, abs_of_pos hy0, g2]; nlinarith only [hp]
  · rw [abs_of_pos hpos]; linarith only [g1, hlo]
  · rw [abs_of_pos hpos, g2]; exact hlt

/-- **`-2^-25 < x < 0`.** -/
theorem lpTinyIn_neg (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hn : F32.val x < 0)
    (h1 : |F32.val x| < 1 / 2 ^ 25) :
    F32.EnclX (tail2FM m (mul64M m (extM m x) (f64w wTinyAt))).1
      (tail2FM m (mul64M m (extM m x) (f64w wTinyAt))).2.1 (Real.log (1 + F32.val x)) := by
  obtain ⟨cf, cv⟩ := cpWTinyAt
  obtain ⟨yf, yv⟩ := cp_mul_exact m hx cf (C := 2 ^ 27 + 2) (by rw [cv]; norm_num) (by norm_num)
    (by linarith only [h1])
  have h0 : F32.val x ≠ 0 := hn.ne
  have hmin : 2 ^ (-149 : ℤ) ≤ |F32.val x| := by
    have hw : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra hc; exact h0 ((F32.val_word_sign x hx).2.2.2 (by omega))
    have := F32.abs_ge_word hx (k := 1) (by norm_num) hw
    push_cast at this; linarith only [this]
  obtain ⟨n, g1, g2⟩ := cp_cell_up hx h0
  rw [abs_of_neg hn] at g1 g2 h1 hmin
  rw [cv] at yv
  set a := -F32.val x with had
  have ha : 0 < a := by linarith only [hn]
  have hs := log1p_ser (x := F32.val x) (by rw [abs_of_neg hn]; linarith only [h1])
  rw [abs_of_neg hn, ← had] at hs
  have hxa : F32.val x = -a := by rw [had]; ring
  rw [hxa] at hs yv
  have hlt : Real.log (1 + -a) < -a := by
    have := Real.log_lt_sub_one_of_pos (by linarith only [h1] : (0 : ℝ) < 1 + -a)
      (by linarith only [ha]); linarith only [this]
  have hneg : Real.log (1 + -a) < 0 := by linarith only [hlt, ha]
  have ha2 : a ^ 2 ≤ a * (1 / 2 ^ 25) := by rw [sq]; exact mul_le_mul_of_nonneg_left h1.le ha.le
  have ha3 : a ^ 3 ≤ a * (1 / 2 ^ 50) := by
    have : a ^ 2 ≤ (1 / 2 ^ 25) ^ 2 := pow_le_pow_left₀ ha.le h1.le 2
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (this.trans (by norm_num)) ha.le
  have ha4 : a ^ 4 ≤ a * (1 / 2 ^ 75) := by
    have : a ^ 3 ≤ (1 / 2 ^ 25) ^ 3 := pow_le_pow_left₀ ha.le h1.le 3
    rw [pow_succ, mul_comm]; exact mul_le_mul_of_nonneg_left (this.trans (by norm_num)) ha.le
  have e2 : (-a) ^ 2 = a ^ 2 := by ring
  have e3 : (-a) ^ 3 = -a ^ 3 := by ring
  rw [e2, e3] at hs
  have hhi : -Real.log (1 + -a) < a * (1 + 1 / 2 ^ 25) := by
    have := (abs_le.1 hs).1; nlinarith only [this, ha2, ha3, ha4, ha]
  have hyv : val (mul64M m (extM m x) (f64w wTinyAt)) = -(a * (1 + 1 / 2 ^ 26)) := by
    rw [yv]; ring
  have hy0 : 0 < a * (1 + 1 / 2 ^ 26) := by positivity
  rw [hxa]
  refine F32.tail2M_enclX_cell_signed m (n := n) yf ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hyv, abs_neg, abs_of_pos hy0]; nlinarith only [h1, ha, one_le_maxR]
  · rw [abs_of_neg hneg]; linarith only [hlt, hmin]
  · rw [hyv]; exact ⟨fun _ => hneg, fun _ => by linarith only [hy0]⟩
  · rw [hyv, abs_neg, abs_of_pos hy0, g1]; nlinarith only [ha]
  · rw [hyv, abs_neg, abs_of_pos hy0]; nlinarith only [g2, ha]
  · rw [abs_of_neg hneg, g1]; linarith only [hlt]
  · rw [abs_of_neg hneg]; linarith only [g2, hhi]

/-! ## The shell -/

private theorem ifT {c : Prop} [Decidable c] (h : c) {α : Sort _} (a b : α) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ifF {c : Prop} [Decidable c] (h : ¬ c) {α : Sort _} (a b : α) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

private theorem tiny_iff (x : Binary32) :
    ((wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x32ffffff#32).toNat ↔
      1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000 := by
  have hax : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.ax_toNat x
  have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  rw [BitVec.toNat_sub, hax, show (1#32).toNat = 1 from rfl,
    show (0x32ffffff#32).toNat = 0x32ffffff from rfl]
  omega

private theorem ax_zero_iff (x : Binary32) :
    (wordOf x &&& 0x7fffffff#32) = 0#32 ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
  rw [← BitVec.toNat_inj, F32.ax_toNat]; rfl

private theorem fold_word (x : Binary32) :
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = wordOf x := rfl

/-- **Every finite `x > -1`.** -/
theorem lpInF_encl {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : LpCPOK W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.Log1pfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : -1 < F32.val x) :
    F32.EnclX (lpInF m W E x).1 (lpInF m W E x).2.1 (Real.log (1 + F32.val x)) := by
  have w25 : F32.wordAbs32 0x33000000 = 1 / 2 ^ 25 := by unfold F32.wordAbs32; norm_num
  have hw := F32.bits32_lt x
  obtain ⟨s0, s1, s2, s3⟩ := F32.val_word_sign x hx
  have hf_ux := dom_lt hx h1
  unfold lpInF; dsimp only
  rw [fold_word]
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000
  · rw [ifF (by rw [fastFlag_iff]; omega)]
    by_cases hz : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0
    · -- `±0`
      rw [ifF (by rw [tiny_iff]; omega),
        ifF (by rw [wordOf_eq_iff x 0x7f800000 (by norm_num)]; omega),
        ifF (by rw [wordOf_eq_iff x 0xbf800000 (by norm_num)]; omega),
        ifT (by rw [ax_zero_iff]; exact hz)]
      have h0 := s3 hz
      rw [h0, add_zero, Real.log_one, ← h0]
      exact F32.enclX_self hx
    · rw [ifT (by rw [tiny_iff]; omega)]
      have hx0 := s2 hz
      by_cases h1w : ExecFloat.Binary.toNatBits x = 1
      · -- `2^-149`
        rw [ifT (by rw [wordOf_eq_iff x 1 (by norm_num)]; exact h1w), endsW_eq]
        have hv : |F32.val x| = 2 ^ (-149 : ℤ) := by
          rw [F32.abs_val_sub (by omega), show ExecFloat.Binary.toNatBits x % 2 ^ 31 = 1 by omega]
          simp
        have xp : 0 < F32.val x := lt_of_le_of_ne (s0 (by omega)) (Ne.symm hx0)
        rw [abs_of_pos xp] at hv
        have hlt : Real.log (1 + F32.val x) < F32.val x := by
          have := Real.log_lt_sub_one_of_pos (by linarith only [xp] : (0 : ℝ) < 1 + F32.val x)
            (by linarith only [xp]); linarith only [this]
        exact F32.enclX_min_pos (Real.log_pos (by linarith only [xp])) (by rw [← hv]; exact hlt)
      · rw [ifF (by rw [wordOf_eq_iff x 1 (by norm_num)]; exact h1w)]
        have ht' := (ax_lt_iff hx (by norm_num)).1 ht
        rw [w25] at ht'
        by_cases hp : ExecFloat.Binary.toNatBits x < 0x80000000
        · rw [ifT (by rw [F32.wordOf_toNat]; show _ < 0x80000000; exact hp)]
          have xp : 0 < F32.val x := lt_of_le_of_ne (s0 hp) (Ne.symm hx0)
          have h2 := F32.abs_ge_word hx (k := 2) (by norm_num) (by omega)
          rw [abs_of_pos xp] at h2
          push_cast at h2
          exact lpTinyIn_pos m hx xp ht' h2
        · rw [ifF (by rw [F32.wordOf_toNat]; show ¬ _ < 0x80000000; exact hp)]
          exact lpTinyIn_neg m hx (lt_of_le_of_ne (s1 (by omega)) hx0) ht'
  · have hf_ax : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 := by
      have := F32.fin_ax hx; rwa [F32.ax_toNat] at this
    rw [ifT (by rw [fastFlag_iff]; exact ⟨by omega, hf_ax, hf_ux⟩)]
    have ht' := not_lt.1 (mt (ax_lt_iff hx (by norm_num)).2 ht)
    rw [w25] at ht'
    have hx0 : F32.val x ≠ 0 := fun e => by
      rw [e, abs_zero] at ht'; norm_num at ht'
    have hT := hax x hx ht' h1
    rw [← F32.wordOf_toNat] at hT
    exact lp_main_in h m hx h1 ht' hx0 hT

private theorem lpInF_inf (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) :
    lpInF m W E inf32 = (inf32, inf32, ()) := by
  unfold lpInF
  simp +decide only [F32.inf32, ite_false, ite_true]

private theorem lpInF_m1 (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) :
    lpInF m W E (ExecFloat.Binary.ofNatBits 0xbf800000) = (ninf32, ninf32, ()) := by
  unfold lpInF
  simp +decide only [ite_false, ite_true, endsW_eq]

private theorem lpInF_zero (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) : lpInF m W E x = (x, x, ()) := by
  have hz := zero_ax hx h0
  have hw := F32.bits32_lt x
  have hx' : x = ExecFloat.Binary.ofNatBits 0 ∨ x = ExecFloat.Binary.ofNatBits 0x80000000 := by
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h | h
    · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
  rcases hx' with rfl | rfl <;>
  · unfold lpInF; simp +decide only [ite_true, ite_false]

private theorem lpInF_nan (m : Mode) (W : CPWords) (E : List (ℕ × ℕ)) {x : Binary32}
    (hd : ¬ (F32.Fin32 x ∧ -1 ≤ F32.val x)) (hi : x ≠ inf32) :
    ExecFloat.Binary.isNaN (lpInF m W E x).1 = true ∧
      ExecFloat.Binary.isNaN (lpInF m W E x).2.1 = true := by
  obtain ⟨ha, hc⟩ := off_dom hd hi
  unfold lpInF; dsimp only
  rw [fold_word]
  rw [ifF (by rw [fastFlag_iff]; rcases hc with ⟨_, k2, _⟩ | k <;> omega),
    ifF (by rw [tiny_iff]; omega),
    ifF (by rw [wordOf_eq_iff x 0x7f800000 (by norm_num)]; rcases hc with ⟨_, _, k3⟩ | k <;> omega),
    ifF (by rw [wordOf_eq_iff x 0xbf800000 (by norm_num)]; rcases hc with ⟨k1, _, _⟩ | k <;> omega),
    ifF (by rw [ax_zero_iff]; omega), endsW_eq]
  exact ⟨by decide, by decide⟩

/-- **`mathri_log1pf_in` in every mode.** -/
theorem lpInFn_spec {W : CPWords} {c2 c3 c4 c5 c6 c7 : ℚ} {E near : List (ℕ × ℕ)}
    {ev : List (ℕ × List ℕ)} (h : LpCPOK W c2 c3 c4 c5 c6 c7 E near ev)
    (hax : Mathri.TMD.Log1pfCell near) {H : ExHash} (hok : E ≠ [] → cpHashOK H E = true)
    (name : String) (m : Mode) : Log1pSpec32In ((lpInFn W E H name).runM m) := by
  rw [show (lpInFn W E H name).runM m = fun x => ((lpInF m W E x).1, (lpInF m W E x).2.1) from
    funext (lpInFn_runM m W hok name)]
  refine ⟨fun x hx h1 => lpInF_encl h hax m hx h1, ?_, ?_, fun x hd hi => lpInF_nan m W E hd hi,
    fun x hx h0 => ?_⟩
  · show ((lpInF m W E inf32).1, (lpInF m W E inf32).2.1) = _
    rw [lpInF_inf]
  · show ((lpInF m W E (ExecFloat.Binary.ofNatBits 0xbf800000)).1,
      (lpInF m W E (ExecFloat.Binary.ofNatBits 0xbf800000)).2.1) = _
    rw [lpInF_m1]
  · show ((lpInF m W E x).1, (lpInF m W E x).2.1) = _
    rw [lpInF_zero m W E hx h0]

end Mathri.Log1p
