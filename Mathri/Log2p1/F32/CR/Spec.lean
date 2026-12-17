/-
`mathri_log2p1f_cr`, one program for every rounding mode (docs/cellpoly.md): the shell
`Mathri.Log2p1.lpShellIR` with the exceptions (`Mathri.CellPoly.cpExcIR`) around the conversion, the
small arm, and the main arm around the kernel of `mathri_log2f_cr` (`Mathri.Log2.lcpKerIR`), called
as the C function `log2p1f_cr_ker`. It rounds `log2 (1 + x)` correctly in every mode under the axiom
`Mathri.TMD.log2p1f_cell` (`lpCR_spec`):

* at an exception, the listed binary64 lies in the cell of `|log2 (1 + x)|` with its sign
  (`lpExcOK`); every input of the axiom's list is an exception (`lpNearExc`);
* at `x = 2^k - 1` the main arm is exactly `k` (`Mathri.Log2p1.lpMain_exact`,
  `Mathri.Log2.lcpKerM_pow2`);
* elsewhere the arm is within `11.97·2^-52·|log2 (1 + x)|` of it for `|x| < 1/16` and
  `3.64·2^-52·|log2 (1 + x)|` beyond, less than the axiom's margins `2^-48` and `2^-50`.
-/
module

public import Mathri.Log2p1.F32.Fn
public import Mathri.Log2p1.Spec
public import Mathri.Log2p1.F32.CR.TMD
public import Mathri.Log2.F32.CR.CellPoly.Err
public import Mathri.F32.CellPoly
import Mathri.Log2.F32.CR.CellPoly.Spec
import Mathri.Log2.F32.CR.CellPoly.Shell
import Mathri.Log2p1.F32.Shell
import Mathri.Log2p1.F32.Word
import Mathri.Log2p1.F32.Arm
import Mathri.Log2p1.F32.Main
import Mathri.Log2p1.F32.Small
import Mathri.Log2p1.F32.P0.Spec
import Mathri.Log2p1.Real
import Mathri.F32.CellNeg
import Mathri.F32.Sign
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log2p1

open Mathri.IR Mathri.F64 Mathri.CellPoly Mathri.Log2 FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The checks -/

/-- A binary64 of sign `neg` whose magnitude lies strictly inside the cell `n`, at most the largest
binary32. -/
def lpInCellS (neg : Bool) (n : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q =>
    let a := if neg then -q else q
    decide (g25Q n < a) && decide (a < g25Q (n + 1)) && decide (a ≤ 16777215 * 2 ^ 104)
  | none => false

/-- Every exception `(w, z)`: a binary32 word listed in `near` with a cell `n`, and `z` in that
cell with the sign of the word. -/
def lpExcOK (E near : List (ℕ × ℕ)) : Bool :=
  E.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => lpInCellS (decide (2 ^ 31 ≤ p.1)) n (f64w p.2)
    | none => false

/-- Every input of `near` is evaluated (`ev`) or an exception. -/
def lpNearExc (E near : List (ℕ × ℕ)) (ev : List (ℕ × List ℕ)) : Bool :=
  near.all fun p => (ev.map Prod.fst).contains p.1 || (E.map Prod.fst).contains p.1

/-- The binary64 before the conversion, on the word test of the program. -/
def lpArmW (m : Mode) (W : L2Words) (C : CPWords) (x : Binary32) : Binary64 :=
  if lpSmall (F32.wordOf x) then lpSmallM m lpW x
  else lpMainM m (lcpKerM m W C) lpW (F32.wordOf x) x

/-- Every evaluated input `(w, ys)`: listed in `near` with a cell `n`, and the binary64 word of `ys`
at `modeIx m` in that cell with the sign of the word, for every mode `m`. -/
def lpEvalOK (near : List (ℕ × ℕ)) (ev : List (ℕ × List ℕ)) : Bool :=
  ev.all fun p => decide (p.1 < 2 ^ 32) &&
    match near.lookup p.1 with
    | some n => allModes.all fun m =>
        lpInCellS (decide (2 ^ 31 ≤ p.1)) n (f64w (p.2.getD (modeIx m) 0))
    | none => false

/-- At every evaluated input `(w, ys)` the arm gives the word of `ys` at `modeIx m`. -/
def lpEvalRun (m : Mode) (W : L2Words) (C : CPWords) (ev : List (ℕ × List ℕ)) : Bool :=
  ev.all fun p => decide (lpArmW m W C (ExecFloat.Binary.ofNatBits p.1) =
    f64w (p.2.getD (modeIx m) 0))

theorem lpEvalRun_append {m : Mode} {W : L2Words} {C : CPWords} {a b : List (ℕ × List ℕ)}
    (ha : lpEvalRun m W C a = true) (hb : lpEvalRun m W C b = true) :
    lpEvalRun m W C (a ++ b) = true := by
  unfold lpEvalRun at *
  rw [List.all_append, ha, hb]
  rfl

theorem lpInCellS_spec {neg : Bool} {n : ℕ} {z : Binary64} (h : lpInCellS neg n z = true) :
    Fin64 z ∧ (val z < 0 ↔ neg = true) ∧ F32.g25 n < |val z| ∧ |val z| < F32.g25 (n + 1) ∧
      |val z| ≤ F32.maxR := by
  unfold lpInCellS at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    have hg0 : (0 : ℚ) ≤ g25Q n := by
      have := g25_nonneg n; rw [← g25Q_eq] at this; exact_mod_cast this
    have hmax : (16777215 * 2 ^ 104 : ℝ) = F32.maxR := by
      rw [F32.maxR, F32.posMax_eq]; norm_num
    refine ⟨hf, ?_, ?_⟩
    · cases neg
      · simp only [Bool.false_eq_true, ite_false] at h1
        simp only [Bool.false_eq_true, iff_false, not_lt]
        rw [hv]; exact_mod_cast (hg0.trans h1.le)
      · simp only [ite_true] at h1
        simp only [iff_true]
        rw [hv]; have : (q : ℝ) < 0 := by exact_mod_cast (by linarith only [hg0, h1] : q < 0)
        exact this
    · cases neg
      · simp only [Bool.false_eq_true, ite_false] at h1 h2 h3
        have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast (hg0.trans h1.le)
        rw [hv, abs_of_nonneg hq0, ← g25Q_eq, ← g25Q_eq, ← hmax]
        refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
        have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this
      · simp only [ite_true] at h1 h2 h3
        have hq0 : (q : ℝ) ≤ 0 := by exact_mod_cast (by linarith only [hg0, h1] : q ≤ 0)
        rw [hv, abs_of_nonpos hq0, ← g25Q_eq, ← g25Q_eq, ← hmax]
        refine ⟨by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
        have := (Rat.cast_le (K := ℝ)).2 h3; push_cast at this; exact this

/-! ## The program -/

/-- `mathri_log2p1f_cr`, around the kernel words `W`, `C` of `mathri_log2f_cr`. -/
def lpFnCR (W : L2Words) (C : CPWords) (E : List (ℕ × ℕ)) (H : ExHash) (name : String) : Fn1 :=
  ⟨name, lpShellIR (fun e => cpExcIR H E (.rnd e)) (lpSmallIR lpW)
    (lpMainIR "log2p1f_cr_ker" (lcpKerIR W C) lpW)⟩

private theorem lcpKerIR_evalM' (m : Mode) (W : L2Words) (C : CPWords) (ux : BitVec 32)
    (x : Binary32) :
    (lcpKerIR W C).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      lcpKerM m W C x := by
  simp only [lcpKerIR, l2KerIRG, l2TabIR, cpTailIR, cpPolyIR, Exp.evalM, Env.get]
  rfl

/-- **The program in the mode `m` is the model.** -/
theorem lpFnCR_runM (m : Mode) (W : L2Words) (C : CPWords) {E : List (ℕ × ℕ)} {H : ExHash}
    (hok : E = [] ∨ cpHashOK H E = true) (name : String) :
    (lpFnCR W C E H name).runM m =
      lpShell (fun ux k => cpExc m E ux (rndM m k)) (fun _ x => lpSmallM m lpW x)
        (lpMainM m (lcpKerM m W C) lpW) := by
  funext x
  refine lpShellIR_evalM m (fin := fun e => cpExcIR H E (.rnd e))
    (finF := fun ux k => cpExc m E ux (rndM m k)) (fun e ux x => ?_) (fun _ x => lpSmallIR_evalM m lpW _ x)
    (fun ux x => lpMainIR_evalM m _ (lcpKerIR_evalM' m W C) lpW ux x) x
  rcases hok with rfl | hok
  · rfl
  · rw [cpExcIR_evalM m hok]; rfl

/-! ## The exact results -/

/-- At `1 + x = 2^k`, `x` is below `2^24`: from `2^24` on, a binary32 is even. -/
theorem exact_lt24 {x : Binary32} (hx : F32.Fin32 x) {k : ℤ} (hk : 1 + F32.val x = 2 ^ k) :
    F32.val x < 2 ^ 24 := by
  by_contra h
  push Not at h
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 24 (by
    rw [abs_of_nonneg (by linarith only [h])]; exact_mod_cast h)
  norm_num at hn
  have hk1 : 1 ≤ k := by
    by_contra hk1
    have : (2 : ℝ) ^ k ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_zero] at this; linarith only [hk, h, this]
  obtain ⟨j, rfl⟩ : ∃ j : ℕ, k = (j : ℤ) + 1 := ⟨(k - 1).toNat, by omega⟩
  rw [hn, zpow_add_one₀ (by norm_num), zpow_natCast] at hk
  have : (1 + 2 * n : ℤ) = 2 ^ j * 2 := by exact_mod_cast (by linarith only [hk] : (1 : ℝ) + 2 * n = 2 ^ j * 2)
  omega

/-! ## The correct rounding -/

/-- `log2 (1 + x) < 0` exactly when `x < 0`. -/
theorem log2p1_neg_iff {x : ℝ} (hl : -1 < x) : log2p1R x < 0 ↔ x < 0 := by
  rw [log2p1R, Real.logb, div_neg_iff]
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [← log_one_add_neg_iff hl]
  constructor
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · linarith only [h2, h]
    · exact h
  · intro h; exact Or.inr ⟨h, h2⟩

/-- **The arm within the axiom's margin.** -/
theorem lpCR_arm (m : Mode) {W : L2Words} {C : CPWords} {c : CPC}
    (htab : l2TabOK W.R W.Lh W.Ll = true) (hI : CPInst C c) (hacc : CPAcc c) {x : Binary32}
    (hx : F32.Fin32 x) (hl : -1 < F32.val x) (h0 : F32.val x ≠ 0) :
    Fin64 (if |F32.val x| < 1 / 2 ^ 13 then lpSmallM m lpW x
      else lpMainM m (lcpKerM m W C) lpW (F32.wordOf x) x) ∧
    |val (if |F32.val x| < 1 / 2 ^ 13 then lpSmallM m lpW x
      else lpMainM m (lcpKerM m W C) lpW (F32.wordOf x) x) - log2p1R (F32.val x)| <
      Mathri.TMD.log2p1fCellB (F32.val x) := by
  have hLp : 0 < |log2p1R (F32.val x)| := by
    have := abs_log2p1_ge hl
    exact lt_of_lt_of_le (div_pos (abs_pos.2 h0) (by positivity)) this
  have hB : Mathri.TMD.log2p1fCellB (F32.val x) =
      (if |F32.val x| < 1 / 16 then 1 / 2 ^ 48 else 1 / 2 ^ 50) * |log2p1R (F32.val x)| := rfl
  rw [hB]
  split_ifs with hs h16 h16
  · obtain ⟨f, e⟩ := lpSmall_err m hx h0 hs
    exact ⟨f, e.trans_lt (mul_lt_mul_of_pos_right (by norm_num) hLp)⟩
  · exact absurd (hs.trans (by norm_num)) h16
  · obtain ⟨f, e⟩ := lpMain_err m (eK := 107 / 10 / 2 ^ 52) (by norm_num) (by norm_num) hx hl
      (not_lt.1 hs) (fun fh h0 => by
        obtain ⟨f', e'⟩ := lcpKerM_err m htab hI hacc fh h0
        refine ⟨f', e'.trans ?_⟩
        gcongr
        split_ifs <;> norm_num)
    exact ⟨f, e.trans_lt (mul_lt_mul_of_pos_right (by norm_num) hLp)⟩
  · -- `|x| ≥ 1/16`: `vh` is away from `1`
    have hfar : ∀ (fh : F32.Fin32 (lpVh m (F32.wordOf x) x)),
        ¬ |F32.val (lpVh m (F32.wordOf x) x) - 1| < 1 / 32 := by
      intro fh hc
      rcases lt_or_ge (F32.val x) (2 ^ 24) with hb | hb
      · obtain ⟨-, eh, -, -⟩ := lpFront m hx hl (not_lt.1 hs) hb
        have h1 := abs_sub (F32.val (lpVh m (F32.wordOf x) x) - 1)
          (F32.val (lpVh m (F32.wordOf x) x) - (1 + F32.val x))
        rw [show F32.val (lpVh m (F32.wordOf x) x) - 1 -
          (F32.val (lpVh m (F32.wordOf x) x) - (1 + F32.val x)) = F32.val x by ring] at h1
        have h16' := not_lt.1 h16
        have hV : 1 + F32.val x ≤ 2 ^ 24 + 1 := by linarith only [hb]
        rcases le_or_gt 0 (F32.val x) with hx0 | hx0
        · rw [abs_of_nonneg hx0] at h16' h1
          have : (1 + F32.val x) / 2 ^ 23 ≤ 1 / 2 ^ 23 + F32.val x / 2 ^ 23 := by ring_nf; rfl
          linarith only [hc, eh, h1, h16']
        · rw [abs_of_neg hx0] at h16' h1
          have : (1 + F32.val x) / 2 ^ 23 ≤ 1 / 2 ^ 23 := by
            rw [div_le_div_iff_of_pos_right (by norm_num)]; linarith only [hx0]
          linarith only [hc, eh, h1, h16']
      · obtain ⟨-, eh, -, -⟩ := lpFrontBig m hx hb
        rw [eh] at hc
        have := (abs_lt.1 hc).2
        linarith only [hb, this]
    obtain ⟨f, e⟩ := lpMain_err m (eK := 19 / 8 / 2 ^ 52) (by norm_num) (by norm_num) hx hl
      (not_lt.1 hs) (fun fh h0 => by
        obtain ⟨f', e'⟩ := lcpKerM_err m htab hI hacc fh h0
        simp only [hfar fh] at e'
        exact ⟨f', e'⟩)
    exact ⟨f, e.trans_lt (mul_lt_mul_of_pos_right (by norm_num) hLp)⟩

/-- **`mathri_log2p1f_cr` rounds `log2 (1 + x)` correctly in the mode `m`** on a finite nonzero
`x > -1`, under the axiom for the list `near`. -/
theorem lpCR_isRound (m : Mode) {W : L2Words} {C : CPWords} {c : CPC}
    (htab : l2TabOK W.R W.Lh W.Ll = true) (hI : CPInst C c) (hacc : CPAcc c)
    {E near : List (ℕ × ℕ)} {ev : List (ℕ × List ℕ)} (hax : Mathri.TMD.Log2p1fCell near)
    (hE : lpExcOK E near = true) (hN : lpNearExc E near ev = true)
    (hev : lpEvalOK near ev = true) (hrun : lpEvalRun m W C ev = true) {x : Binary32} (hx : F32.Fin32 x) (hl : -1 < F32.val x)
    (h0 : F32.val x ≠ 0) :
    F32.IsRound m (log2p1R (F32.val x))
      (lpShell (fun ux k => cpExc m E ux (rndM m k)) (fun _ x => lpSmallM m lpW x)
        (lpMainM m (lcpKerM m W C) lpW) x) := by
  rw [lpShell_dom _ _ _ hx hl h0]
  have hw := F32.bits32_lt x
  have hsg : log2p1R (F32.val x) < 0 ↔ F32.val x < 0 := log2p1_neg_iff hl
  have h130 := abs_log2p1_le hx hl
  obtain ⟨hs0, hs1, hs2, -⟩ := F32.val_word_sign x hx
  have hneg : F32.val x < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
    constructor
    · intro h; by_contra h'; push Not at h'; linarith [hs0 h']
    · intro h
      have h1 := hs1 h
      have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h3 => by
        have := (F32.val_word_sign x hx).2.2.2 h3; exact h0 this
      exact lt_of_le_of_ne h1 (hs2 h2)
  rcases cpExc_cases m E (F32.wordOf x) (rndM m _) with ⟨he, hnE⟩ | ⟨p, hp, hpx, he⟩
  swap
  · -- an exception
    rw [he]
    have h := List.all_eq_true.1 hE p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp32, hc⟩ := h
    have hxw : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpx
      rwa [Mathri.F32.word32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32] at this
    have hax' := hax x hx hl h0
    rw [hxw] at hax' hneg
    cases hl' : near.lookup p.1 with
    | none => rw [hl'] at hc; exact absurd hc (by simp)
    | some n =>
      rw [hl'] at hc hax'
      obtain ⟨hv1, hv2⟩ := hax'
      obtain ⟨fz, hzs, hz1, hz2, hzm⟩ := lpInCellS_spec hc
      have hz0 : val (f64w p.2) ≠ 0 := by
        intro h; rw [h, abs_zero] at hz1; linarith [g25_nonneg n]
      refine F32.isRound_of_cell_signed m n fz hz0 ?_ hzm hz1 hz2 hv1 hv2
      rw [hzs, decide_eq_true_eq]
      exact (hsg.trans hneg).symm
  · rw [he]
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
      have hz0 : val (f64w (q.2.getD (modeIx m) 0)) ≠ 0 := by
        intro h; rw [h, abs_zero] at hz1; linarith [g25_nonneg n]
      refine F32.isRound_of_cell_signed m n fz hz0 ?_ hzm hz1 hz2 hv1 hv2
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
        simp only [hs]
        obtain ⟨fh, -, -, -⟩ := lpFront m hx hl (not_lt.1 hs) hb
        obtain ⟨fy, vy⟩ := lpMain_exact m (kerF := lcpKerM m W C) hx hl hb hk
          (fun hv => lcpKerM_pow2 m htab hI fh hv)
        have hL : log2p1R (F32.val x) = k := by rw [log2p1R, hk, logb2_zpow]
        rw [hL] at h130 ⊢
        exact isRound_exact m fy vy hk0 (h130.trans (by norm_num))
      · obtain ⟨fy, ey⟩ := lpCR_arm m htab hI hacc hx hl h0
        have hB : Mathri.TMD.log2p1fCellB (F32.val x) ≤ |log2p1R (F32.val x)| := by
          show (if |F32.val x| < 1 / 16 then 1 / 2 ^ 48 else 1 / 2 ^ 50) * |log2p1R (F32.val x)| ≤ _
          have := abs_nonneg (log2p1R (F32.val x))
          split_ifs <;> nlinarith only [this]
        have hB' : Mathri.TMD.log2p1fCellB (F32.val x) ≤ |log2p1R (F32.val x)| / 2 ^ 48 := by
          show (if |F32.val x| < 1 / 16 then 1 / 2 ^ 48 else 1 / 2 ^ 50) * |log2p1R (F32.val x)| ≤ _
          have := abs_nonneg (log2p1R (F32.val x))
          split_ifs <;> nlinarith only [this]
        have hB2 : |log2p1R (F32.val x)| + Mathri.TMD.log2p1fCellB (F32.val x) ≤ 151 := by
          linarith only [hB', h130]
        exact isRound_of_margin m fy ey hB hB2 h1 h2

/-- **`mathri_log2p1f_cr` rounds `log2 (1 + x)` correctly in every rounding mode**, under the
axiom for the list `near`. -/
theorem lpCR_spec {W : L2Words} {C : CPWords} {c : CPC}
    (htab : l2TabOK W.R W.Lh W.Ll = true) (hI : CPInst C c) (hacc : CPAcc c)
    {E near : List (ℕ × ℕ)} {ev : List (ℕ × List ℕ)} {H : ExHash}
    (hH : E = [] ∨ cpHashOK H E = true) (hax : Mathri.TMD.Log2p1fCell near)
    (hE : lpExcOK E near = true) (hN : lpNearExc E near ev = true)
    (hev : lpEvalOK near ev = true) (hrun : ∀ m, lpEvalRun m W C ev = true) (name : String)
    (m : Mode) :
    Log2p1Spec32RM m ((lpFnCR W C E H name).runM m) := by
  rw [lpFnCR_runM m W C hH name]
  exact ⟨fun x hx hl h0 => lpCR_isRound m htab hI hacc hax hE hN hev (hrun m) hx hl h0, lpShell_ends _ _ _⟩

/-- **Round-to-nearest**: a function that rounds `log2 (1 + x)` in `.nearest` keeps the family's
promise `.cr`. -/
theorem log2p1Spec32CR_of_RM {f : Binary32 → Binary32} (h : Log2p1Spec32RM .nearest f) :
    Log2p1Spec32CR f := by
  refine ⟨fun x hx hl h0 => ?_, h.2⟩
  have hr := h.1 x hx hl h0
  unfold F32.IsRound at hr
  rw [ite_eq_left (roundAt_le_max ((abs_log2p1_le hx hl).trans (by norm_num)))] at hr
  exact ⟨hr.1, hr.2.1⟩

end Mathri.Log2p1
