/-
`mathri_logf_cr` with one polynomial (`Mathri.Log2.lcpFnE`) rounds `log x` correctly in every
rounding mode, under the axiom `Mathri.TMD.logf_cell` (`lcpFnE_spec`).

The kernel is that of `mathri_log2f_cr` times `LN2 = RN(log 2)` (`Mathri.Log.lcpKerEM_err`). For a
finite `x > 0`:
* at `x = 1` the shell returns `+0`, the rounding of `0` in every mode;
* at an exception, the listed binary64 lies in the cell of `log x` (`Mathri.Log2.lcpExcOK`);
* at an input of the axiom's list, the kernel's result lies in the cell of `log x`: by the rational
  check of `LN2·Q`, `Q` the real result of `log2f`'s kernel, and its error (`lcpNearOK` with
  `lnS`), or by evaluation in each mode (`lcpHardEval`);
* at every other input, the kernel is within `12·2^-52·|log x|` of `log x` near `1` and
  `3.7·2^-52·|log x|` elsewhere, less than the axiom's margin `2^-48·|log x|` and
  `2^-50·|log x|`, so in the cell of `log x` with its sign.

Unlike `log2 x`, `log x` is exact only at `1`: the powers of two are ordinary inputs.
-/
module

public import Mathri.Log.F32.CR.CellPoly.Err
public import Mathri.Log.F32.CR.CellPoly.TMD
public import Mathri.Log2.F32.CR.CellPoly.Shell
public import Mathri.Log2.F32.CR.CellPoly.Poly
public import Mathri.Log.Spec
import Mathri.Log2.F32.Spec
import Mathri.Real.Log2
import Mathri.Real.Exp2
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log

open Mathri.Log2 Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The promise in every mode -/

/-- What `mathri_logf_cr` promises in the mode `m`: on every finite positive input the rounding
of `log x` in `m` (`F32.IsRound`; at `x = 1`, `+0`), and the special inputs. -/
def LogSpec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.IsRound m (Real.log (F32.val x)) (f x)) ∧
  Log2SpecEnds32 f

/-- `log x = log 2 · log2 x`. -/
theorem log_eq (X : ℝ) : Real.log X = Real.log 2 * Real.logb 2 X := by
  rw [Mathri.Real.log_eq_logb2, mul_comm]

/-- `69/100 ≤ log 2 ≤ 7/10`. -/
theorem log2_bounds : (69 / 100 : ℝ) ≤ Real.log 2 ∧ Real.log 2 ≤ 7 / 10 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_mem
  have a : (69 / 100 : ℝ) ≤ Mathri.Real.ln2Lo := by unfold Mathri.Real.ln2Lo; norm_num
  have b : (Mathri.Real.ln2Hi : ℝ) ≤ 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
  exact ⟨a.trans h1, h2.trans b⟩

/-- `|log x| = log 2 · |log2 x|`. -/
theorem abs_log_eq (X : ℝ) : |Real.log X| = Real.log 2 * |Real.logb 2 X| := by
  rw [log_eq, abs_mul, abs_of_pos (by linarith [log2_bounds.1])]

/-- `|log x| ≤ 105` on a positive finite binary32. -/
theorem abs_log_le {x : Binary32} (hx : F32.Fin32 x) (hpos : 0 < F32.val x) :
    |Real.log (F32.val x)| ≤ 105 := by
  rw [abs_log_eq]
  have h := abs_logb2_le hx hpos
  have := mul_le_mul log2_bounds.2 h (abs_nonneg _) (by norm_num)
  linarith

/-- **Round-to-nearest**: a function that rounds `log x` in `.nearest` keeps the family's promise
`.cr` (`LogSpec32CR`). -/
theorem logSpec32CR_of_RM {f : Binary32 → Binary32} (h : LogSpec32RM .nearest f) :
    LogSpec32CR f := by
  refine ⟨fun x hx hpos => ?_, h.2⟩
  have hr := h.1 x hx hpos
  unfold F32.IsRound at hr
  rw [ite_eq_left (roundAt_le_max ((abs_log_le hx hpos).trans (by norm_num)))] at hr
  exact ⟨hr.1, hr.2.1⟩

/-! ## The checks of an instance -/

/-- The checks of one instance of `mathri_logf_cr`, beside the axiom. -/
structure LCPOKE (W : L2Words) (C : CPWords) (c : CPC) (E near : List (ℕ × ℕ))
    (red : List (ℕ × (ℤ × ℕ))) (hard : List (ℕ × ℕ)) : Prop where
  tab : l2TabOK W.R W.Lh W.Ll = true
  inst : CPInst C c
  poly : CPPolyOK c
  nearOK : lcpNearOK W c lnS near red (hard.map Prod.fst ++ E.map Prod.fst) = true
  excOK : lcpExcOK E near = true
  hardCell : lcpExcOK hard near = true
  hardEval : ∀ m : Mode, lcpHardEval m (lcpKerEM m W C) hard = true

/-! ## The program -/

/-- The sign of `log x`. -/
theorem log_neg_iff {X : ℝ} (hX : 0 < X) : Real.log X < 0 ↔ X < 1 :=
  Real.log_neg_iff hX

/-- The margin of the axiom covers the kernel's error, with `|log x| ≥ 0.69·2^-26`. -/
private theorem margin_ok {d f a e H : ℝ} (hd : d ≤ e * f + 16 * H) (hH : H ≤ 1 / 2 ^ 200)
    (hf : a ≤ f) (ha : 69 / 100 * (1 / 2 ^ 26) ≤ a) (he : e ≤ 37 / 10 / 2 ^ 52) :
    d < 1 / 2 ^ 50 * f := by
  have h1 : e * f ≤ 37 / 10 / 2 ^ 52 * f :=
    mul_le_mul_of_nonneg_right he (by linarith only [hf, ha])
  have h2 : (16 : ℝ) * H < (1 / 2 ^ 50 - 37 / 10 / 2 ^ 52) * (69 / 100 * (1 / 2 ^ 26)) := by
    have : (16 : ℝ) * (1 / 2 ^ 200) < (1 / 2 ^ 50 - 37 / 10 / 2 ^ 52) * (69 / 100 * (1 / 2 ^ 26)) := by
      norm_num
    linarith only [this, hH]
  have h3 : (1 / 2 ^ 50 - 37 / 10 / 2 ^ 52) * (69 / 100 * (1 / 2 ^ 26)) ≤
      (1 / 2 ^ 50 - 37 / 10 / 2 ^ 52) * f :=
    mul_le_mul_of_nonneg_left (by linarith only [hf, ha]) (by norm_num)
  have h4 : 37 / 10 / 2 ^ 52 * f + (1 / 2 ^ 50 - 37 / 10 / 2 ^ 52) * f = 1 / 2 ^ 50 * f := by ring
  linarith only [hd, h1, h2, h3, h4]

private theorem margin_ok_near {d f a e H : ℝ} (hd : d ≤ e * f + 16 * H) (hH : H ≤ 1 / 2 ^ 200)
    (hf : a ≤ f) (ha : 69 / 100 * (1 / 2 ^ 26) ≤ a) (he : e ≤ 12 / 2 ^ 52) :
    d < 1 / 2 ^ 48 * f := by
  have h1 : e * f ≤ 12 / 2 ^ 52 * f :=
    mul_le_mul_of_nonneg_right he (by linarith only [hf, ha])
  have h2 : (16 : ℝ) * H < (1 / 2 ^ 48 - 12 / 2 ^ 52) * (69 / 100 * (1 / 2 ^ 26)) := by
    have : (16 : ℝ) * (1 / 2 ^ 200) < (1 / 2 ^ 48 - 12 / 2 ^ 52) * (69 / 100 * (1 / 2 ^ 26)) := by
      norm_num
    linarith only [this, hH]
  have h3 : (1 / 2 ^ 48 - 12 / 2 ^ 52) * (69 / 100 * (1 / 2 ^ 26)) ≤
      (1 / 2 ^ 48 - 12 / 2 ^ 52) * f :=
    mul_le_mul_of_nonneg_left (by linarith only [hf, ha]) (by norm_num)
  have h4 : 12 / 2 ^ 52 * f + (1 / 2 ^ 48 - 12 / 2 ^ 52) * f = 1 / 2 ^ 48 * f := by ring
  linarith only [hd, h1, h2, h3, h4]

set_option maxHeartbeats 1000000 in
/-- **The kernel path**: on a finite `x > 0` other than `1`, the exceptions around the rounded
kernel give the rounding of `log x` in `m`. -/
theorem lcpE_main {W : L2Words} {C : CPWords} {c : CPC} {E near : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {hard : List (ℕ × ℕ)} (h : LCPOKE W C c E near red hard)
    (hax : Mathri.TMD.LogfCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hpos : 0 < F32.val x) (hx1 : F32.val x ≠ 1) :
    F32.IsRound m (Real.log (F32.val x))
      (cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (lcpKerEM m W C x))) := by
  have hsg : ∀ X : ℝ, 0 < X → (Real.log X < 0 ↔ X < 1) := fun X hX => log_neg_iff hX
  have hcell : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → (∀ k : ℤ, F32.val x ≠ 2 ^ k) →
      ∀ n, near.lookup (ExecFloat.Binary.toNatBits x) = some n →
        F32.g25 n < |Real.log (F32.val x)| ∧ |Real.log (F32.val x)| < F32.g25 (n + 1) := by
    intro x hx hpos hnp n hl
    have := hax x hx hpos (by simpa using hnp 0)
    rw [hl] at this; exact this
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    (rndM m (lcpKerEM m W C x)) with ⟨he, hnE⟩ | ⟨p, hp, hpx, he⟩
  swap
  · rw [he]; exact lcp_exc h.excOK m hcell hsg hp hpx
  rw [he]
  have h150 := abs_log_le hx hpos
  have hf26 := (logb2_ok x hx hpos).2.2 hx1
  have hfa : Real.log 2 * (1 / 2 ^ 26) ≤ |Real.log (F32.val x)| := by
    rw [abs_log_eq]; exact mul_le_mul_of_nonneg_left hf26 (by linarith [log2_bounds.1])
  have hla : 69 / 100 * (1 / 2 ^ 26) ≤ Real.log 2 * (1 / 2 ^ 26) :=
    mul_le_mul_of_nonneg_right log2_bounds.1 (by norm_num)
  set f := Real.log (F32.val x) with hfd
  have hax' := hax x hx hpos hx1
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hax'
    obtain ⟨n, h1, h2⟩ := hax'
    obtain ⟨fy, ey⟩ := lcpKerEM_err m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
    rw [← hfd] at ey h1 h2
    have hf0 := abs_nonneg f
    set b := Mathri.TMD.logfCellB (F32.val x) with hbd
    have hb : |val (lcpKerEM m W C x) - f| < b := by
      rw [hbd, Mathri.TMD.logfCellB, ← hfd]
      split_ifs at ey ⊢
      · exact margin_ok_near ey η_le hfa hla le_rfl
      · exact margin_ok ey η_le hfa hla le_rfl
    have hbf : b ≤ |f| := by
      rw [hbd, Mathri.TMD.logfCellB, ← hfd]
      split_ifs <;> nlinarith only [hf0]
    have hb150 : |f| + b ≤ 151 := by
      rw [hbd, Mathri.TMD.logfCellB, ← hfd]
      split_ifs <;> nlinarith only [hf0, h150]
    exact isRound_of_margin m fy hb hbf hb150 h1 h2
  | some n =>
    rw [hl] at hax'
    obtain ⟨hv1, hv2⟩ := hax'
    by_cases hh : ExecFloat.Binary.toNatBits x ∈ hard.map Prod.fst
    · -- evaluated in each mode
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hh
      rw [lcp_hardEq (h.hardEval m) hp hpx]
      exact lcp_exc h.hardCell m hcell hsg hp (by rw [hpx])
    · -- the rational check
      have hs : (hard.map Prod.fst ++ E.map Prod.fst).contains (ExecFloat.Binary.toNatBits x) = false := by
        rw [Bool.eq_false_iff]
        intro hc
        rw [List.contains_iff_mem, List.mem_append] at hc
        rcases hc with hc | hc
        · exact hh hc
        · obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hc
          apply hnE p hp
          rw [hpe]
      obtain ⟨k, j, z, hj, hz1, hz2, hzx, hQ⟩ :=
        lcpKerEM_Q m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
      obtain ⟨fy, -⟩ := lcpKerEM_err m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
      obtain ⟨hy0, hysg, hy1, hy2, hymax⟩ := lcpNearOK_spec h.nearOK hl hs hj hz1 hz2 hzx hQ
      exact F32.isRound_of_cell_signed m n fy hy0 (hysg.trans (hsg _ hpos).symm) hymax hy1 hy2
        hv1 hv2

/-- **`mathri_logf_cr` rounds `log x` correctly in every mode**, under `Mathri.TMD.logf_cell`
for the list `near`. -/
theorem lcpFnE_spec {W : L2Words} {C : CPWords} {c : CPC} {E near : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {hard : List (ℕ × ℕ)} {H : ExHash} (h : LCPOKE W C c E near red hard)
    (hH : E = [] ∨ cpHashOK H E = true) (hax : Mathri.TMD.LogfCell near) (name : String)
    (m : Mode) : LogSpec32RM m ((lcpFnE W C E H name).runM m) := by
  have hrun : (lcpFnE W C E H name).runM m = lcpShell m E (lcpKerEM m W C) :=
    funext (lcpFnE_runM m W C hH name)
  rw [hrun]
  exact ⟨fun x hx hpos => lcpShell_pos m E _ hx hpos Real.log_one
    (fun hx1 => lcpE_main h hax m hx hpos hx1), lcpShell_ends m E _⟩

end Mathri.Log
