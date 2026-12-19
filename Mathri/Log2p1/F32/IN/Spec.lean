/-
`mathri_log2p1f_in` encloses `log2 (1 + x)` strictly in every rounding mode (`lpfInFn_spec`), under
the axiom of `mathri_log2p1f_cr` (`Mathri.TMD.log2p1f_cell`) and the checks of its instance, with no
other axiom. On a finite nonzero `x > -1` the program takes the ends (`Mathri.F32.tailFM`) of the
arm of `mathri_log2p1f_cr`, or of the binary64 listed for the word of `x` (`lpIn_encl`):

* at an exception, the listed binary64 lies in the cell of `|log2 (1 + x)|` with its sign
  (`lpExcOK`), and so does the arm at an evaluated input (`lpEvalOK`): its ends are those of
  `log2 (1 + x)` (`Mathri.F32.tailM_enclX_cell_signed`);
* at `x = 2^k - 1` the main arm is exactly `k`: `[k, k]` (`Mathri.F32.tailM_exact`);
* elsewhere the arm lies within the axiom's margin (`lpCR_arm`, `Mathri.F32.enclX_of_margin`).

`|log2 (1 + x)| ≥ 2^-149` on every nonzero binary32 `x > -1` (`log2p1_ge149`). The special inputs
are those of `lpShell` at both ends (`Mathri.Log2p1.lpShell_ends`).
-/
module

public import Mathri.Log2p1.F32.IN.Fn
public import Mathri.Log2p1.F32.CR.Spec
import Mathri.Log2p1.F32.Shell
import Mathri.Log2p1.F32.Word
import Mathri.Log2p1.F32.Arm
import Mathri.Log2p1.F32.Main
import Mathri.Log2p1.F32.P0.Spec
import Mathri.Log2p1.Real
import Mathri.Log2.F32.CR.CellPoly.Spec
import Mathri.F32.CellInSigned
import Mathri.F32.EndsM
import Mathri.F32.EndsX
import Mathri.F32.Grid
import Mathri.F32.InMin
import Mathri.F32.Sign

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (cpTailFM tailFM cpLook_some' cpLook_none')

set_option exponentiation.threshold 2000

/-- `|log2 (1 + x)| ≥ |x|` for `|x| ≤ 1/4`. -/
private theorem abs_log2p1_ge_self {x : ℝ} (hx : |x| ≤ 1 / 4) : |x| ≤ |log2p1R x| := by
  have hl : -1 < x := by have := (abs_le.1 hx).1; linarith only [this]
  have h := abs_log_one_add_ge hl
  obtain ⟨h1, -⟩ := lam_bounds
  have e : log2p1R x = Real.log (1 + x) * (1 / Real.log 2) := by
    unfold log2p1R; rw [Real.logb]; ring
  rw [e, abs_mul, abs_of_pos (by linarith only [h1] : (0 : ℝ) < 1 / Real.log 2)]
  have ha := abs_nonneg x
  have h2 : |x| / (1 + |x|) * (1 + |x|) = |x| := by field_simp
  have h3 : |x| ≤ |x| / (1 + |x|) * 1.442695040888963 := by
    have hq : 0 ≤ |x| / (1 + |x|) := by positivity
    nlinarith only [h2, hq, hx]
  nlinarith only [h, h1, h3, abs_nonneg (Real.log (1 + x)), div_nonneg ha (by linarith only [ha] : (0 : ℝ) ≤ 1 + |x|)]

/-- **`|log2 (1 + x)| ≥ 2^-149`** on every nonzero binary32 `x > -1`. -/
theorem log2p1_ge149 {x : Binary32} (hx : F32.Fin32 x) (hl : -1 < F32.val x) (h0 : F32.val x ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |log2p1R (F32.val x)| := by
  have hw : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_contra hc; exact h0 ((F32.val_word_sign x hx).2.2.2 (by omega))
  have hm := F32.abs_ge_word hx (k := 1) (by norm_num) hw
  push_cast at hm
  rw [one_mul] at hm
  rcases le_or_gt (1 / 2 ^ 13) |F32.val x| with hs | hs
  · exact le_trans (by norm_num) (abs_log2p1_ge_small hl hs)
  · exact hm.trans (abs_log2p1_ge_self (by linarith only [hs]))

/-- `±a` in the cell of `|F|` with the sign of `F`: the ends of `F`. -/
private theorem lp_tail_cell (m : Mode) {v : Binary64} (hv : Fin64 v) {F : ℝ} {n : ℕ}
    (hF : (2 : ℝ) ^ (-149 : ℤ) ≤ |F|) (hs : val v < 0 ↔ F < 0) (hv1 : F32.g25 n < |val v|)
    (hv2 : |val v| < F32.g25 (n + 1)) (hmax : |val v| ≤ F32.maxR) (hF1 : F32.g25 n < |F|)
    (hF2 : |F| < F32.g25 (n + 1)) :
    F32.EnclX (tailFM m v).1 (tailFM m v).2.1 F :=
  F32.tailM_enclX_cell_signed m hv hmax hF hs hv1 hv2 hF1 hF2

/-- **The ends of the arm**, or of the listed binary64, on a finite nonzero `x > -1`. -/
theorem lpIn_encl (m : Mode) {W : L2Words} {C : CPWords} {c : CPC}
    (htab : l2TabOK W.R W.Lh W.Ll = true) (hI : CPInst C c) (hacc : CPAcc c)
    {E near : List (ℕ × ℕ)} {ev : List (ℕ × List ℕ)} (hax : Mathri.TMD.Log2p1fCell near)
    (hE : lpExcOK E near = true) (hN : lpNearExc E near ev = true)
    (hev : lpEvalOK near ev = true) (hrun : lpEvalRun m W C ev = true) {x : Binary32}
    (hx : F32.Fin32 x) (hl : -1 < F32.val x) (h0 : F32.val x ≠ 0) :
    F32.EnclX
      (cpTailFM m E (F32.wordOf x) (if |F32.val x| < 1 / 2 ^ 13 then lpSmallM m lpW x
        else lpMainM m (lcpKerM m W C) lpW (F32.wordOf x) x)).1
      (cpTailFM m E (F32.wordOf x) (if |F32.val x| < 1 / 2 ^ 13 then lpSmallM m lpW x
        else lpMainM m (lcpKerM m W C) lpW (F32.wordOf x) x)).2.1
      (log2p1R (F32.val x)) := by
  have hw := F32.bits32_lt x
  have hsg : log2p1R (F32.val x) < 0 ↔ F32.val x < 0 := log2p1_neg_iff hl
  have h130 := abs_log2p1_le hx hl
  have hF := log2p1_ge149 hx hl h0
  obtain ⟨hs0, hs1, hs2, -⟩ := F32.val_word_sign x hx
  have hneg : F32.val x < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
    constructor
    · intro h; by_contra h'; push Not at h'; linarith [hs0 h']
    · intro h
      have h1 := hs1 h
      have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h3 => by
        have := (F32.val_word_sign x hx).2.2.2 h3; exact h0 this
      exact lt_of_le_of_ne h1 (hs2 h2)
  unfold cpTailFM
  cases hL : cpLook E (F32.wordOf x) with
  | some z =>
    -- an exception
    simp only
    obtain ⟨p, hp, hpx, hpz⟩ := cpLook_some' hL
    have h := List.all_eq_true.1 hE p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp32, hc⟩ := h
    have hxw : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpx
      rwa [F32.wordOf_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32, eq_comm] at this
    have hax' := hax x hx hl h0
    rw [hxw] at hax' hneg
    cases hl' : near.lookup p.1 with
    | none => rw [hl'] at hc; exact absurd hc (by simp)
    | some n =>
      rw [hl'] at hc hax'
      obtain ⟨hv1, hv2⟩ := hax'
      rw [hpz] at hc
      obtain ⟨fz, hzs, hz1, hz2, hzm⟩ := lpInCellS_spec hc
      refine lp_tail_cell m fz hF ?_ hz1 hz2 hzm hv1 hv2
      rw [hzs, decide_eq_true_eq]
      exact (hsg.trans hneg).symm
  | none =>
    simp only
    have hnE := cpLook_none' hL
    cases hlk : near.lookup (ExecFloat.Binary.toNatBits x) with
    | some n =>
      -- an evaluated input
      have hm := mem_of_lookup hlk
      have hc := List.all_eq_true.1 hN _ hm
      simp only [Bool.or_eq_true, List.contains_iff_mem, List.mem_map] at hc
      rcases hc with ⟨q, hq, hqe⟩ | ⟨q, hq, hqe⟩
      swap
      · exact absurd (by rw [hqe]) (hnE q hq)
      have hr := List.all_eq_true.1 hrun q hq
      simp only [decide_eq_true_eq] at hr
      rw [hqe, ExecFloat.Binary.ofNatBits_toNatBits] at hr
      have ho := List.all_eq_true.1 hev q hq
      simp only [Bool.and_eq_true, decide_eq_true_eq] at ho
      obtain ⟨-, ho⟩ := ho
      rw [hqe, hlk] at ho
      have hc' := List.all_eq_true.1 ho m (mem_allModes m)
      obtain ⟨fz, hzs, hz1, hz2, hzm⟩ := lpInCellS_spec hc'
      have hax' := hax x hx hl h0
      rw [hlk] at hax'
      obtain ⟨hv1, hv2⟩ := hax'
      have harm : (if |F32.val x| < 1 / 2 ^ 13 then lpSmallM m lpW x
          else lpMainM m (lcpKerM m W C) lpW (F32.wordOf x) x) = lpArmW m W C x := by
        unfold lpArmW; rw [lpSmall_eq hx]; simp only [decide_eq_true_eq]
      rw [harm, hr]
      refine lp_tail_cell m fz hF ?_ hz1 hz2 hzm hv1 hv2
      rw [hzs, decide_eq_true_eq]
      exact (hsg.trans hneg).symm
    | none =>
      have hax' := hax x hx hl h0
      rw [hlk] at hax'
      rcases hax' with ⟨k, hk⟩ | ⟨n, h1, h2⟩
      · -- `x = 2^k - 1`
        have hb := exact_lt24 hx hk
        have hk0 : k ≠ 0 := by rintro rfl; apply h0; simp at hk; linarith only [hk]
        have hs : ¬ |F32.val x| < 1 / 2 ^ 13 := by
          intro hs
          rcases lt_or_gt_of_ne hk0 with hk' | hk'
          · have : (2 : ℝ) ^ k ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
            have := (abs_lt.1 hs).1; norm_num at *; linarith
          · have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) (by omega)
            have := (abs_lt.1 hs).2; norm_num at *; linarith
        simp only [hs, ite_false]
        obtain ⟨fh, -, -, -⟩ := lpFront m hx hl (not_lt.1 hs) hb
        obtain ⟨fy, vy⟩ := lpMain_exact m (kerF := lcpKerM m W C) hx hl hb hk
          (fun hv => lcpKerM_pow2 m htab hI fh hv)
        have hL : log2p1R (F32.val x) = k := by rw [log2p1R, hk, logb2_zpow]
        rw [hL] at h130 ⊢
        rw [← vy]
        have hk130 : |(k : ℝ)| ≤ 130 := h130
        have hmax : |val (lpMainM m (lcpKerM m W C) lpW (F32.wordOf x) x)| ≤ F32.maxR := by
          rw [vy]; refine hk130.trans ?_; rw [F32.maxR, F32.posMax_eq]; norm_num
        obtain ⟨hc, hcv⟩ := F32.rndM_roundAt m fy hmax
        have hg : F32.OnGrid (val (lpMainM m (lcpKerM m W C) lpW (F32.wordOf x) x)) := by
          have hkz : |k| < 2 ^ 24 := by
            have : |(k : ℝ)| < 2 ^ 24 := by linarith only [hk130]
            exact_mod_cast this
          have := F32.onGrid_of_int k 0 hkz (by norm_num)
          rwa [zpow_zero, mul_one, ← vy] at this
        have he : F32.val (rndM m (lpMainM m (lcpKerM m W C) lpW (F32.wordOf x) x)) =
            val (lpMainM m (lcpKerM m W C) lpW (F32.wordOf x) x) := by
          rw [hcv]; exact Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 hg) m
        exact F32.tailM_exact m fy hc hcv hg (by rw [he, sub_self, abs_zero]; positivity)
      · obtain ⟨fy, ey⟩ := lpCR_arm m htab hI hacc hx hl h0
        have hB : Mathri.TMD.log2p1fCellB (F32.val x) ≤ |log2p1R (F32.val x)| := by
          show (if |F32.val x| < 1 / 16 then 1 / 2 ^ 48 else 1 / 2 ^ 50) * |log2p1R (F32.val x)| ≤ _
          have := abs_nonneg (log2p1R (F32.val x))
          split_ifs <;> nlinarith only [this]
        have hm : |log2p1R (F32.val x)| + Mathri.TMD.log2p1fCellB (F32.val x) ≤ F32.maxR := by
          have : |log2p1R (F32.val x)| + Mathri.TMD.log2p1fCellB (F32.val x) ≤ 260 := by
            linarith only [hB, h130]
          refine this.trans ?_; rw [F32.maxR, F32.posMax_eq]; norm_num
        exact F32.enclX_of_margin m fy ey hB hm hF h1 h2

/-! ## The program -/

/-- **The program in the mode `m` is the model.** -/
theorem lpfInFn_runM (m : Mode) (kname : String) (W : L2Words) (C : CPWords)
    {E : List (ℕ × ℕ)} {H : ExHash} (hok : E = [] ∨ cpHashOK H E = true) (name : String) :
    (lpfInFn kname W C E H name).runM m = fun x =>
      ((lpShellIn (fun ux k => cpTailFM m E ux k) (fun _ x => lpSmallM m lpW x)
        (lpMainM m (lcpKerM m W C) lpW) x).1,
       (lpShellIn (fun ux k => cpTailFM m E ux k) (fun _ x => lpSmallM m lpW x)
        (lpMainM m (lcpKerM m W C) lpW) x).2.1) := by
  funext x
  unfold Fn1I.runM lpfInFn
  dsimp only
  rw [lpShellInIR_evalM m (fin := fun e => F32.cpTailIR H E e)
    (finF := fun ux k => cpTailFM m E ux k) (fun e ux x => ?_)
    (fun _ x => lpSmallIR_evalM m lpW _ x)
    (fun ux x => lpMainIR_evalM m _ (fun u y => lcpKerIR_evalM m W C u y) lpW ux x) x]
  rcases hok with rfl | hok
  · rfl
  · exact F32.cpTailIR_evalM m hok e ux _

/-- **`mathri_log2p1f_in` keeps its promise in every mode**, under the checks of `lpCR_spec`. -/
theorem lpfInFn_spec (kname : String) {W : L2Words} {C : CPWords} {c : CPC}
    (htab : l2TabOK W.R W.Lh W.Ll = true) (hI : CPInst C c) (hacc : CPAcc c)
    {E near : List (ℕ × ℕ)} {ev : List (ℕ × List ℕ)} {H : ExHash}
    (hH : E = [] ∨ cpHashOK H E = true) (hax : Mathri.TMD.Log2p1fCell near)
    (hE : lpExcOK E near = true) (hN : lpNearExc E near ev = true)
    (hev : lpEvalOK near ev = true) (hrun : ∀ m, lpEvalRun m W C ev = true) (name : String)
    (m : Mode) :
    Log2p1Spec32In ((lpfInFn kname W C E H name).runM m) := by
  rw [lpfInFn_runM m kname W C hH name]
  simp only [lpShellIn_fst, lpShellIn_snd]
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := lpShell_ends (fun u k => (cpTailFM m E u k).1)
    (fun _ x => lpSmallM m lpW x) (lpMainM m (lcpKerM m W C) lpW)
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := lpShell_ends (fun u k => (cpTailFM m E u k).2.1)
    (fun _ x => lpSmallM m lpW x) (lpMainM m (lcpKerM m W C) lpW)
  refine ⟨fun x hx hl h0 => ?_, fun x hx h0 => ?_, fun x hx h1 => ?_, fun x hx h1 => ⟨e3 x hx h1,
    f3 x hx h1⟩, fun x hx => ⟨e4 x hx, f4 x hx⟩, ?_, e6, f6⟩
  · dsimp only
    rw [lpShell_dom _ _ _ hx hl h0, lpShell_dom _ _ _ hx hl h0]
    exact lpIn_encl m htab hI hacc hax hE hN hev (hrun m) hx hl h0
  · dsimp only; rw [e1 x hx h0, f1 x hx h0]
  · dsimp only; rw [e2 x hx h1, f2 x hx h1]
  · dsimp only; rw [e5, f5]

end Mathri.Log2p1
