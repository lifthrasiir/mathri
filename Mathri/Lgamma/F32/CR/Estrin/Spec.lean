/-
`mathri_lgammaf_cr` by 44 cells (`Mathri.Lgamma.lgEstFn`), from the axiom `Mathri.TMD.lgammaf_cell`
and the checks of an instance (`LgEstOK`): in round-to-nearest-even

* in a cell, an input that the axiom lists rounds as a binary64 of its listed cell does (checked one
  by one against the exceptions of the program of every mode), any other gives a value within
  `(5·|l| + 49)/2^53` of `l = log |Γ(x)|` (`lgEstKer_spec`), so in the cell of `l`;
* elsewhere, and in the other modes, that program runs.
-/
module

public import Mathri.Lgamma.F32.CR.Estrin.Fn
public import Mathri.Lgamma.F32.CR.Spec
import Mathri.Lgamma.F32.CR.Estrin.LogErr
import Mathri.Tgamma.F32.CR.Estrin.Spec
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Decode
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.CellPoly Mathri.Erf Mathri.Tgamma
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode Fn1)
open Mathri.Real (TMod)
open Mathri.F32 (inf32 ninf32 zero32)
open Mathri.TMD (lgB LgammafCell)

/-- The check of an exception `(w, z)`: in a cell, the result is that of the rounding of `z`. -/
def lgSameOK (T U : List (BitVec 64)) (Q : List ℕ) (p : ℕ × ℕ) : Bool :=
  !decide (poleIn (ExecFloat.Binary.ofNatBits p.1)) ||
    decide (ExecFloat.Binary.toNatBits (rndF (lgEstKer T U Q (ExecFloat.Binary.ofNatBits p.1))) =
      ExecFloat.Binary.toNatBits (rndF (f64w p.2)))

/-- The checks of an instance. -/
structure LgEstOK (T U : List (BitVec 64)) (Q : List ℕ) (W : TMod) (X : List (ℕ × ℕ))
    (near : List (ℕ × ℕ × Bool)) : Prop where
  tm : LogGammaWTM W
  log : LgOK U Q
  cells : ∀ i < 44, ∃ C, lcellOK W (row16 T 12 (BitVec.ofNat 32 i)) i C = true
  cover : lgCover near X = true
  excOK : lgExcOK X near = true
  same : X.all (lgSameOK T U Q) = true

/-- **The kernel** in a cell. -/
theorem lgEstKer_spec {T U : List (BitVec 64)} {Q : List ℕ} {W : TMod} {X : List (ℕ × ℕ)}
    {near : List (ℕ × ℕ × Bool)} (h : LgEstOK T U Q W X near) {x : Binary32} (hin : poleIn x) :
    Fin64 (lgEstKer T U Q x) ∧ |val (lgEstKer T U Q x)| ≤ 2 ^ 20 ∧
      |val (lgEstKer T U Q x) - lgam (F32.val x)| ≤ (5 * |lgam (F32.val x)| + 49) / 2 ^ 53 := by
  obtain ⟨hx, hd, hrf, hrv, hq, hne, hp⟩ := pole_red hin
  have hreg : Reg (F32.val x) := fun n hn => (poleIn_dom hin).2.2.2.2 (-n) (by rw [hn]; push_cast; ring)
  have hi := hin.1
  have hside := side_iff hi
  obtain ⟨C, hC⟩ := h.cells _ hi
  set i := (magI 3 19 x).toNat with hid
  have hib : magI 3 19 x = BitVec.ofNat 32 i := by rw [hid, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨ef, ev⟩ := ext_spec hrf
  rw [hrv] at ev
  obtain ⟨Lf, L4, Le⟩ := lcellOK_spec h.tm hC hi (h := cellH x) ef
    (by unfold cellH; rw [ev]; exact hd) (x := F32.val x)
    (by unfold cellH; rw [ev]; ring) hq (sub_ne_zero.2 hne)
  -- the logarithm's argument
  obtain ⟨vf, vv, v1, v2⟩ : F32.Fin32 (lgfV x) ∧
      |cellR (cellQ i) (F32.val x)| = |Real.Gamma (F32.val x)| * F32.val (lgfV x) ∧
      1 / 2 ^ 18 ≤ F32.val (lgfV x) ∧ F32.val (lgfV x) ≤ 1 := by
    have hc : ∀ j : ℕ, j < 44 → (cellQ j ≤ 0 ↔ j < 24) := by decide
    unfold lgfV
    by_cases h24 : i < 24
    · obtain ⟨tf, tv, t18⟩ := hp h24
      rw [ite_eq_left (hside.2 h24), F32.val_abs tf, tv]
      refine ⟨F32.abs_fin tf, ?_, t18.le, hq.trans (by norm_num)⟩
      unfold cellR; rw [ite_eq_left ((hc i hi).2 h24), abs_mul]
    · obtain ⟨wf, ov⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      rw [ite_eq_right fun h => h24 (hside.1 h), ov]
      refine ⟨wf, ?_, by push_cast; norm_num, by push_cast; norm_num⟩
      unfold cellR; rw [ite_eq_right fun h => h24 ((hc i hi).1 h)]; push_cast; ring
  obtain ⟨yf, oe⟩ := lgfOut_spec h.log vf v1 v2 Lf L4
  have hker : lgEstKer T U Q x = lgfOut U Q (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (lgfV x)))
      (est12.flt (cellH x) (row16 T 12 (BitVec.ofNat 32 i))) := by unfold lgEstKer; rw [hib]
  rw [← hker] at yf oe
  have hv0 : F32.val (lgfV x) ≠ 0 := (lt_of_lt_of_le (by positivity) v1).ne'
  have hl : lgam (F32.val x) = Real.log |cellR (cellQ i) (F32.val x)| - Real.log (F32.val (lgfV x)) := by
    rw [vv, Real.log_mul (abs_ne_zero.2 (_root_.Real.Gamma_ne_zero hreg)) hv0]; unfold lgam; ring
  set l := lgam (F32.val x)
  set lv := Real.log (F32.val (lgfV x))
  set lR := Real.log |cellR (cellQ i) (F32.val x)|
  set L := val (est12.flt (cellH x) (row16 T 12 (BitVec.ofNat 32 i)))
  set y := val (lgEstKer T U Q x)
  have e1 : y - l = (y - (L - lv)) + (L - lR) := by rw [hl]; ring
  have e2 : lv = (L - l) - (L - lR) := by rw [hl]; ring
  have a1 : |lv| ≤ |L| + |l| + |L - lR| := by
    rw [e2]; exact (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
  have a2 : |y - l| ≤ |y - (L - lv)| + |L - lR| := by rw [e1]; exact abs_add_le _ _
  have t1 : (17 : ℝ) / 2 ^ 53 ≤ 1 / 5 := by norm_num
  have b1 : |lv| ≤ 2 ^ 18 := by
    have hvp : 0 < F32.val (lgfV x) := lt_of_lt_of_le (by positivity) v1
    have h1 := Real.one_sub_inv_le_log_of_pos hvp
    have h2 : (F32.val (lgfV x))⁻¹ ≤ 2 ^ 18 := by
      rw [inv_le_comm₀ hvp (by positivity), ← one_div]; exact v1
    rw [abs_of_nonpos (Real.log_nonpos hvp.le v2)]
    linarith only [h1, h2]
  refine ⟨yf, ?_, (a2.trans (add_le_add oe Le)).trans ?_⟩
  · have a3 := abs_sub_abs_le_abs_sub y (L - lv)
    have a4 := abs_sub L lv
    have t2 : (5 * |lv| + 2 * |L| + 3) / 2 ^ 53 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact (by linarith only [b1, L4] : _ ≤ (5 * 2 ^ 18 + 2 * 4 + 3 : ℝ)).trans (by norm_num)
    have t3 : (2 : ℝ) ^ 18 + 4 + 1 ≤ 2 ^ 20 := by norm_num
    linarith only [a3, a4, t2, t3, oe, b1, L4]
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith only [a1, Le, L4, t1]) (by positivity)

/-- **`mathri_lgammaf_cr` in every mode**, from the checks, the axiom's statement and the program
`g` of every mode. -/
theorem lgEst_spec {T U : List (BitVec 64)} {Q : List ℕ} {W : TMod} {X : List (ℕ × ℕ)}
    {near : List (ℕ × ℕ × Bool)} {g : Fn1} (h : LgEstOK T U Q W X near) (hax : LgammafCell near)
    (hg : ∀ m, LgammaSpec32RM m (g.runM m)) (cold name : String) (m : Mode) :
    LgammaSpec32RM m ((lgEstFn T U Q cold g name).runM m) := by
  unfold lgEstFn
  rw [poleFn_runM]
  split_ifs with hm
  swap
  · exact hg m
  subst hm
  have hgn := hg .nearest
  rw [show g.runM .nearest = g.run from funext g.runM_nearest] at hgn
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9⟩ := hgn
  have hrun := lgEstFn_run T U Q cold g name
  have off : ∀ x : Binary32, ¬ (F32.Fin32 x ∧ ∀ n : ℤ, F32.val x ≠ n) →
      (poleRnFn (lgFast T U Q) cold g name).run x = g.run x := fun x hx => by
    rw [hrun, ite_eq_right]
    exact fun hi => hx ⟨(poleIn_dom hi).1, (poleIn_dom hi).2.2.2.2⟩
  have offw : ∀ (w : ℕ) (q : ℤ), F32.decodes w q = true → (poleRnFn (lgFast T U Q) cold g name).run (ExecFloat.Binary.ofNatBits w) =
        g.run (ExecFloat.Binary.ofNatBits w) := fun w q hw =>
    off _ fun h => h.2 q (by rw [(F32.of_decodes hw).2]; push_cast; rfl)
  refine ⟨fun x hx hreg => ?_, fun x hx => ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun x hx n hn hv => ?_⟩
  · rw [hrun]
    split_ifs with hi
    swap
    · exact g1 x hx hreg
    obtain ⟨-, x18, x1, x2, xint⟩ := poleIn_dom hi
    obtain ⟨yf, ym, ye⟩ := lgEstKer_spec h hi
    have hB : lgB (F32.val x) (lgam (F32.val x)) = (9 * |lgam (F32.val x)| + 33) / 2 ^ 52 := by
      unfold lgB
      rw [ite_eq_right (not_le.2 (x2.trans (by norm_num))),
        ite_eq_right (not_lt.2 ((by norm_num : (-85 / 2 : ℝ) ≤ -5 / 2).trans x1)),
        ite_eq_right (not_lt.2 x18.le), ite_eq_left ⟨x1, x2⟩]
    have hc := hax x hx (x2.trans (by norm_num)) hreg (by exact_mod_cast xint 1)
      (by exact_mod_cast xint 2)
    set l := lgam (F32.val x)
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | some v =>
      obtain ⟨n, s⟩ := v
      rw [hl] at hc
      obtain ⟨c1, c2, cs⟩ := hc
      have hcov := List.all_eq_true.1 h.cover (ExecFloat.Binary.toNatBits x)
        (List.mem_map_of_mem (f := Prod.fst) (lookup_mem hl))
      simp only [List.contains_iff_mem, List.mem_map] at hcov
      obtain ⟨p, hpX, hp1⟩ := hcov
      have hs := List.all_eq_true.1 h.same p hpX
      unfold lgSameOK at hs
      rw [hp1, ExecFloat.Binary.ofNatBits_toNatBits] at hs
      simp only [hi, decide_true, Bool.not_true, Bool.false_or, decide_eq_true_eq] at hs
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (rndF (lgEstKer T U Q x)), hs,
        ExecFloat.Binary.ofNatBits_toNatBits]
      have hp := List.all_eq_true.1 h.excOK p hpX
      simp only [Bool.and_eq_true] at hp
      have hpc := hp.2
      rw [hp1, hl] at hpc
      obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
      have hz0 : val (f64w p.2) ≠ 0 := by
        intro hz; rw [hz, abs_zero] at z1
        exact absurd z1 (not_lt.2 (g25_nonneg n))
      exact F32.isRound_of_cell_signed .nearest n zf hz0 (zs.trans cs.symm) zmax z1 z2 c1 c2
    | none =>
      rw [hl] at hc
      obtain ⟨n, c1, c2⟩ := hc
      have hle : |val (lgEstKer T U Q x) - l| ≤ lgB (F32.val x) l := by
        refine ye.trans ?_
        rw [hB, div_le_div_iff₀ (by positivity) (by positivity)]
        have := abs_nonneg l
        norm_num; linarith only [this]
      obtain ⟨y1, y2, y0, ys⟩ := cell_of_close c1 c2 hle
      refine F32.isRound_of_cell_signed .nearest n yf y0 ys (ym.trans (by
          rw [F32.maxR, F32.posMax_eq]; norm_num)) y1 y2
        (by linarith only [c1, lgB_nonneg (F32.val x) l])
        (by linarith only [c2, lgB_nonneg (F32.val x) l])
  · rw [off x fun h => F32.nan_not_fin hx h.1]; exact g2 x hx
  · rw [show zero32 = ExecFloat.Binary.ofNatBits 0 from rfl, offw 0 0 (by decide +kernel)]; exact g3
  · rw [show nzero32 = ExecFloat.Binary.ofNatBits 0x80000000 from rfl,
      offw 0x80000000 0 (by decide +kernel)]; exact g4
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g5
  · rw [off _ fun h => absurd h.1 (by decide)]; exact g6
  · rw [show one32 = ExecFloat.Binary.ofNatBits 0x3f800000 from rfl,
      offw 0x3f800000 1 (by decide +kernel)]; exact g7
  · rw [show two32 = ExecFloat.Binary.ofNatBits 0x40000000 from rfl,
      offw 0x40000000 2 (by decide +kernel)]; exact g8
  · rw [off x fun h => h.2 (-(n : ℤ)) (by rw [hv]; push_cast; ring)]; exact g9 x hx n hn hv

end Mathri.Lgamma
