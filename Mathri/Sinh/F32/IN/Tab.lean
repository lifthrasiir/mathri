/-
`mathri_sinhf_in`, `mathri_coshf_in` and `mathri_tanhf_in` in round-to-nearest, on the binary64
kernels of the `_cr` programs with FMA (`Mathri.Sinh.Tab.hypF`, `bigF`, `Mathri.Sinh.Tanh.cellF`,
`smallF`), whose errors are proved with no axiom, and the binary32 neighbour test
(`Mathri.F32.nbrFast2Fn`):

    sinhf, coshf:  2^-7 ≤ |x| < 255/128  the addition theorem;  255/128 ≤ |x| < 88  E/2 ∓ 1/(2E)
    tanhf:         2^-5 ≤ |x| < 8        the cells;             2^-12 ≤ |x| < 2^-5  the polynomial

The other inputs, and those that the test rejects, run `slow`, a whole interval program.
-/
module

public import Mathri.F32.NbrFast
public import Mathri.Sinh.F32.CR.TabSpec
public import Mathri.Sinh.F32.CR.TanhSpec
public import Mathri.Sinh.Spec
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F32.Word
import Mathri.Sinh.F32.CR.TanhCell
import Mathri.Sinh.F32.CR.TanhSmall

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.FastM Mathri.F32 FloatLib.Floats

-- The linter misses that `rfl` closes the goals `simp_all` leaves.
set_option linter.unusedTactic false in
/-- In round-to-nearest, `evalM` is `evalP` (`Mathri.IR.Exp.evalM_nearest`, which is private). -/
private theorem evalP_eq (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ρ : Env Γ) :
    e.evalP pool ρ = e.evalM .nearest pool ρ := by
  symm
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

private theorem lo_pos {Y : ℝ} (h : 1 / 2 ^ 20 ≤ |Y|) : (2 : ℝ) ^ (-120 : ℤ) ≤ |Y| := by
  have e : (2 : ℝ) ^ (-120 : ℤ) ≤ 2 ^ (-20 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact e.trans (le_trans (by norm_num) h)

/-- The ends of a kernel value within `b·|Y|` of `Y`, or those of `slow`. -/
private theorem sel_encl {y : Binary64} {Y b : ℝ} {z : Binary32 × Binary32}
    (h : F64.Fin64 y ∧ |F64.val y - Y| ≤ b * |Y|) (hb : b ≤ 15 / 2 ^ 52) (h1 : 1 / 2 ^ 20 ≤ |Y|)
    (h2 : |Y| ≤ 2 ^ (127 : ℤ)) (hz : EnclX z.1 z.2 Y) :
    EnclX (nbrSel32 (nbrF32 wNbr32 y) z).1 (nbrSel32 (nbrF32 wNbr32 y) z).2 Y :=
  nbrSel32_enclX (nbrFast_enclX h.1 (lo_pos h1) h2
    (h.2.trans (mul_le_mul_of_nonneg_right hb (abs_nonneg Y)))) hz

/-! ## `sinhf` and `coshf` -/

namespace Tab

/-- The program. -/
def hypInFn (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1I) (slowName name : String) : Fn1I :=
  nbrFast2Fn range (hypIR T cosh) rangeB (bigIR cosh) slow slowName name

theorem hypInFn_run (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1I) (slowName name : String)
    (x : Binary32) : (hypInFn T cosh slow slowName name).run x =
      nbrBranchF range (hypF T cosh .nearest) slow.run
        (nbrBranchF rangeB (bigF cosh .nearest) slow.run slow.run) x :=
  nbrFast2Fn_run (fun ux x => by rw [evalP_eq]; exact hypIR_evalM T cosh .nearest ux x)
    (fun ux x => by rw [evalP_eq]; exact bigIR_evalM cosh .nearest ux x) slow slowName name x

private theorem range_ok : range.ok := by unfold Range.ok range; norm_num
private theorem rangeB_ok : rangeB.ok := by unfold Range.ok rangeB; norm_num

private theorem hypR_ge (cosh : Bool) {x : ℝ} (h : 1 / 128 ≤ |x|) : 1 / 2 ^ 20 ≤ |hypR cosh x| := by
  cases cosh with
  | false =>
    simp only [hypR, Bool.false_eq_true, ite_false]
    rw [Real.abs_sinh]
    exact (le_trans (by norm_num) h).trans (Real.self_le_sinh_iff.2 (abs_nonneg x))
  | true =>
    simp only [hypR, ite_true]
    rw [abs_of_pos (Real.cosh_pos x)]
    exact le_trans (by norm_num) (Real.one_le_cosh x)

/-- **Every finite input is enclosed strictly** if it is by `slow`. -/
theorem hypIn_encl {T : List (BitVec 64)} (hT : scOK T = true) (cosh : Bool) {slow : Fn1I}
    (hs : ∀ x, Fin32 x → EnclX (slow.run x).1 (slow.run x).2 (hypR cosh (val x)))
    (slowName name : String) (x : Binary32) (hx : Fin32 x) :
    EnclX ((hypInFn T cosh slow slowName name).run x).1 ((hypInFn T cosh slow slowName name).run x).2
      (hypR cosh (val x)) := by
  rw [hypInFn_run]
  refine nbrBranchF_spec range_ok (P := fun x p => Fin32 x → EnclX p.1 p.2 (hypR cosh (val x)))
    (fun x => ?_) (fun x hx _ _ hlo hhi _ => ?_) x hx
  · refine nbrBranchF_spec rangeB_ok (P := fun x p => Fin32 x → EnclX p.1 p.2 (hypR cosh (val x)))
      hs (fun x hx _ _ hlo hhi _ => ?_) x
    rw [show wordAbs32 rangeB.lo = 255 / 128 by unfold rangeB wordAbs32; norm_num] at hlo
    rw [show wordAbs32 rangeB.hi = 88 by unfold rangeB wordAbs32; norm_num] at hhi
    exact sel_encl (bigF_spec cosh .nearest hx hlo hhi) (by norm_num)
      (hypR_ge cosh (le_trans (by norm_num) hlo)) (hypR_le cosh hhi) (hs x hx)
  · rw [show wordAbs32 range.lo = 1 / 128 by unfold range wordAbs32; norm_num] at hlo
    rw [show wordAbs32 range.hi = 255 / 128 by unfold range wordAbs32; norm_num] at hhi
    exact sel_encl (hypF_spec hT cosh .nearest hx hlo hhi) (by norm_num) (hypR_ge cosh hlo)
      (hypR_le cosh (hhi.trans (by norm_num))) (hs x hx)

private theorem hypIn_off (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1I) (slowName name : String)
    {x : Binary32} (hx : ¬ (0x3c000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x42b00000)) :
    (hypInFn T cosh slow slowName name).run x = slow.run x := by
  rw [hypInFn_run, nbrBranchF_off range_ok _ _ _ (by unfold range; dsimp only; omega),
    nbrBranchF_off rangeB_ok _ _ _ (by unfold rangeB; dsimp only; omega)]

private theorem hypIn_nan (T : List (BitVec 64)) (cosh : Bool) (slow : Fn1I) (slowName name : String)
    {x : Binary32} (hx : ExecFloat.Binary.isNaN x = true) :
    (hypInFn T cosh slow slowName name).run x = slow.run x := by
  rw [hypInFn_run, nbrBranchF_nan range_ok _ _ _ hx, nbrBranchF_nan rangeB_ok _ _ _ hx]

/-- **`sinhf_in`**, in front of a program that keeps the promise. -/
theorem sinhInTab_spec {T : List (BitVec 64)} (hT : scOK T = true) {slow : Fn1I}
    (hs : SinhSpec32In slow.run) (slowName name : String) :
    SinhSpec32In (hypInFn T false slow slowName name).run := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  refine ⟨fun x hx => hypIn_encl hT false (fun x hx => ?_) _ _ x hx, ?_, ?_, fun x hx => ?_,
    fun x hx h0 => ?_⟩
  · exact h1 x hx
  · rw [hypIn_off _ _ _ _ _ (by decide)]; exact h2
  · rw [hypIn_off _ _ _ _ _ (by decide)]; exact h3
  · rw [hypIn_nan _ _ _ _ _ hx]; exact h4 x hx
  · rw [hypIn_off _ _ _ _ _ (by rw [word_zero hx h0]; decide)]; exact h5 x hx h0

/-- **`coshf_in`**, in front of a program that keeps the promise. -/
theorem coshInTab_spec {T : List (BitVec 64)} (hT : scOK T = true) {slow : Fn1I}
    (hs : CoshSpec32In slow.run) (slowName name : String) :
    CoshSpec32In (hypInFn T true slow slowName name).run := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  refine ⟨fun x hx => hypIn_encl hT true (fun x hx => ?_) _ _ x hx, ?_, ?_, fun x hx => ?_⟩
  · exact h1 x hx
  · rw [hypIn_off _ _ _ _ _ (by decide)]; exact h2
  · rw [hypIn_off _ _ _ _ _ (by decide)]; exact h3
  · rw [hypIn_nan _ _ _ _ _ hx]; exact h4 x hx

end Tab

/-! ## `tanhf` -/

namespace Tanh

/-- The program. -/
def tanhInFn (T : List (BitVec 64)) (slow : Fn1I) (slowName name : String) : Fn1I :=
  nbrFast2Fn range (cellIR T) rangeS smallIR slow slowName name

theorem tanhInFn_run (T : List (BitVec 64)) (slow : Fn1I) (slowName name : String) (x : Binary32) :
    (tanhInFn T slow slowName name).run x =
      nbrBranchF range (cellF T .nearest) slow.run
        (nbrBranchF rangeS (smallF .nearest) slow.run slow.run) x :=
  nbrFast2Fn_run (fun ux x => by rw [evalP_eq]; exact cellIR_evalM T .nearest ux x)
    (fun ux x => by rw [evalP_eq]; exact smallIR_evalM .nearest ux x) slow slowName name x

private theorem range_ok : range.ok := by unfold Range.ok range; norm_num
private theorem rangeS_ok : rangeS.ok := by unfold Range.ok rangeS; norm_num

private theorem tanh_ge {x : ℝ} (h : 1 / 4096 ≤ |x|) : 1 / 2 ^ 20 ≤ |Real.tanh x| := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos x), Real.abs_sinh,
    show Real.cosh x = Real.cosh |x| from (Real.cosh_abs x).symm, le_div_iff₀ (Real.cosh_pos _)]
  have h0 := abs_nonneg x
  rcases le_or_gt |x| 1 with h1 | h1
  · have c1 : Real.cosh |x| ≤ 2 := by
      have h3 : Real.cosh |x| ≤ Real.cosh 1 :=
        Real.cosh_le_cosh.2 (by rw [abs_abs, abs_one]; exact h1)
      rw [Real.cosh_eq 1] at h3
      have e1 := Real.exp_one_lt_d9
      have e2 : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
      linarith only [e1, e2, h3]
    have := h.trans (Real.self_le_sinh_iff.2 h0)
    linarith only [this, c1]
  · have s1 : 1 ≤ Real.sinh |x| := h1.le.trans (Real.self_le_sinh_iff.2 h0)
    have := Real.cosh_sub_sinh |x|
    have e2 : Real.exp (-|x|) ≤ 1 := Real.exp_le_one_iff.2 (by linarith only [h0])
    linarith only [this, e2, s1]

/-- **`tanhf_in`**, in front of a program that keeps the promise. -/
theorem tanhInTab_spec {T : List (BitVec 64)} (hl : T.length = 1024) (hT : ∀ n < 128, rowAt T n)
    {slow : Fn1I} (hs : TanhSpec32In slow.run) (slowName name : String) :
    TanhSpec32In (tanhInFn T slow slowName name).run := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs
  have hoff : ∀ x : Binary32, ¬ (0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41000000) →
      (tanhInFn T slow slowName name).run x = slow.run x := fun x hx => by
    rw [tanhInFn_run, nbrBranchF_off range_ok _ _ _ (by unfold range; dsimp only; omega),
      nbrBranchF_off rangeS_ok _ _ _ (by unfold rangeS; dsimp only; omega)]
  have tle : ∀ x : ℝ, |Real.tanh x| ≤ 2 ^ (127 : ℤ) := fun x =>
    (Real.abs_tanh_lt_one x).le.trans (by norm_num)
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h0 => ?_⟩
  · rw [tanhInFn_run]
    refine nbrBranchF_spec range_ok (P := fun x p => Fin32 x → EnclX p.1 p.2 (Real.tanh (val x)))
      (fun x => ?_) (fun x hx w1 w2 hlo hhi _ => ?_) x hx
    · refine nbrBranchF_spec rangeS_ok (P := fun x p => Fin32 x → EnclX p.1 p.2 (Real.tanh (val x)))
        h1 (fun x hx _ _ hlo hhi _ => ?_) x
      rw [show wordAbs32 rangeS.lo = 1 / 4096 by unfold rangeS wordAbs32; norm_num] at hlo
      rw [show wordAbs32 rangeS.hi = 1 / 32 by unfold rangeS wordAbs32; norm_num] at hhi
      exact sel_encl (smallF_spec .nearest hx hlo hhi) (by norm_num)
        (tanh_ge hlo) (tle _) (h1 x hx)
    · rw [show wordAbs32 range.lo = 1 / 32 by unfold range wordAbs32; norm_num] at hlo
      rw [show wordAbs32 range.hi = 8 by unfold range wordAbs32; norm_num] at hhi
      exact sel_encl (cellF_spec .nearest hT hl hx w1 w2) (by norm_num)
        (tanh_ge (le_trans (by norm_num) hlo)) (tle _) (h1 x hx)
  · rw [hoff _ (by decide)]; exact h2
  · rw [hoff _ (by decide)]; exact h3
  · rw [tanhInFn_run, nbrBranchF_nan range_ok _ _ _ hx, nbrBranchF_nan rangeS_ok _ _ _ hx]
    exact h4 x hx
  · rw [hoff _ (by rw [word_zero hx h0]; decide)]; exact h5 x hx h0

end Tanh

end Mathri.Sinh
