/-
`mathri_log2f_cr` with one polynomial (`Mathri.Log2.lcpFn`) rounds `log2 x` correctly in every
rounding mode, under the axiom `Mathri.TMD.log2f_cell` (`lcpFn_spec`).

For a finite `x > 0`:
* at `x = 1` the shell returns `+0`, the rounding of `0` in every mode;
* at the other powers of two `2^k` the kernel is exactly `k` (`Mathri.Log2.lcpKerM_pow2`);
* at an exception, the listed binary64 lies in the cell of `log2 x` (`lcpExcOK`);
* at an input of the axiom's list, the kernel's result lies in the cell of `log2 x`: by the rational
  check of its real result and error (`lcpNearOK`), or by evaluation in each mode
  (`lcpHardEval`);
* at every other input, the kernel is within `10.7·2^-52·|log2 x|` of `log2 x` near `1` and
  `2.4·2^-52·|log2 x|` elsewhere (`lcpKerM_err`), less than the axiom's margin `2^-48·|log2 x|`
  and `2^-50·|log2 x|`, so in the cell of `log2 x` with its sign.

A binary64 whose magnitude lies in the cell of `|v|` on the 25-bit grid, with the sign of `v`,
rounds like `v` in every mode (`Mathri.F32.isRound_of_cell_signed`).
-/
module

public import Mathri.Log2.F32.CR.CellPoly.Shell
public import Mathri.Log2.F32.CR.CellPoly.Poly
public import Mathri.Log2.F32.CR.CellPoly.TMD
import Mathri.Log2.F32.Spec
import Mathri.Real.Log2
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Log2

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The promise in every mode -/

/-- What `mathri_log2f_cr` promises in the mode `m`: on every finite positive input the rounding
of `log2 x` in `m` (`F32.IsRound`; at `x = 1`, `+0`), and the special inputs. -/
def Log2Spec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → F32.IsRound m (Real.logb 2 (F32.val x)) (f x)) ∧
  Log2SpecEnds32 f

/-- **Round-to-nearest**: a function that rounds `log2 x` in `.nearest` keeps the family's promise
`.cr` (`Log2Spec32CR`). -/
theorem log2Spec32CR_of_RM {f : Binary32 → Binary32} (h : Log2Spec32RM .nearest f) :
    Log2Spec32CR f := by
  refine ⟨fun x hx hpos => ?_, h.2⟩
  have hr := h.1 x hx hpos
  unfold F32.IsRound at hr
  rw [ite_eq_left (roundAt_le_max (abs_logb2_le hx hpos))] at hr
  exact ⟨hr.1, hr.2.1⟩

/-! ## The checks of an instance -/

/-- The checks of one instance of `mathri_log2f_cr`, beside the axiom. -/
structure LCPOK (W : L2Words) (C : CPWords) (c : CPC) (E near : List (ℕ × ℕ))
    (red : List (ℕ × (ℤ × ℕ))) (hard : List (ℕ × ℕ)) : Prop where
  tab : l2TabOK W.R W.Lh W.Ll = true
  inst : CPInst C c
  poly : CPPolyOK c
  nearOK : lcpNearOK W c none near red (hard.map Prod.fst ++ E.map Prod.fst) = true
  excOK : lcpExcOK E near = true
  hardCell : lcpExcOK hard near = true
  hardEval : ∀ m : Mode, lcpHardEval m (lcpKerM m W C) hard = true

/-! ## The kernel's cases -/

/-- An exact kernel result `k` at a power of two rounds like `k`. -/
theorem isRound_exact (m : Mode) {y : Binary64} (fy : Fin64 y) {k : ℤ} (hy : val y = k)
    (hk0 : k ≠ 0) (hk : |(k : ℝ)| ≤ 150) : F32.IsRound m (k : ℝ) (rndM m y) := by
  have h150 : (150 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  rcases lt_or_gt_of_ne hk0 with h | h
  · have h' : (k : ℝ) < 0 := by exact_mod_cast h
    exact rndM_isRound_neg m fy (by rw [hy]; exact h')
      (by rw [hy]; linarith [(abs_le.1 hk).1]) h' (by rw [hy])
  · have h' : (0 : ℝ) < k := by exact_mod_cast h
    exact rndM_isRound m fy (by rw [hy]; exact h') (by rw [hy]; linarith [(abs_le.1 hk).2]) h'
      (by rw [hy])

/-- `log2 (2^k) = k`. -/
theorem logb2_zpow (k : ℤ) : Real.logb 2 ((2 : ℝ) ^ k) = k := by
  rw [← Real.rpow_intCast, Real.logb_rpow (by norm_num) (by norm_num)]

/-- The kernel's error against its real result, in the form of `lcpE`. -/
theorem lcpE_none {y Q w : ℝ}
    (h : |y - Q| ≤ 1 / 2 ^ 52 * |Q| + 1 / 2 ^ 52 * (9 / 2 * |w| + 1 / 2 ^ 43)) :
    |y - (lcpS none : ℝ) * Q| ≤ lcpE none Q w := by
  have e1 : ((lcpS none : ℚ) : ℝ) = 1 := by simp [lcpS]
  have e2 : lcpE none Q w = 1 / 2 ^ 52 * |Q| + 1 / 2 ^ 52 * (9 / 2 * |w| + 1 / 2 ^ 43) := by
    simp only [lcpE]; ring
  rw [e1, one_mul, e2]; exact h

/-! ## The program -/

set_option maxHeartbeats 1000000 in
/-- **The kernel path**: on a finite `x > 0` other than `1`, the exceptions around the rounded
kernel give the rounding of `log2 x` in `m`. -/
theorem lcp_main {W : L2Words} {C : CPWords} {c : CPC} {E near : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {hard : List (ℕ × ℕ)} (h : LCPOK W C c E near red hard)
    (hax : Mathri.TMD.Log2fCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hpos : 0 < F32.val x) (hx1 : F32.val x ≠ 1) :
    F32.IsRound m (Real.logb 2 (F32.val x))
      (cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (lcpKerM m W C x))) := by
  have hsg : ∀ X : ℝ, 0 < X → (Real.logb 2 X < 0 ↔ X < 1) := fun X hX => logb2_neg_iff hX
  have hcell : ∀ x : Binary32, F32.Fin32 x → 0 < F32.val x → (∀ k : ℤ, F32.val x ≠ 2 ^ k) →
      ∀ n, near.lookup (ExecFloat.Binary.toNatBits x) = some n →
        F32.g25 n < |Real.logb 2 (F32.val x)| ∧ |Real.logb 2 (F32.val x)| < F32.g25 (n + 1) := by
    intro x hx hpos hnp n hl
    have := hax x hx hpos hnp
    rw [hl] at this; exact this
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    (rndM m (lcpKerM m W C x)) with ⟨he, hnE⟩ | ⟨p, hp, hpx, he⟩
  swap
  · rw [he]; exact lcp_exc h.excOK m hcell hsg hp hpx
  rw [he]
  have h150 := abs_logb2_le hx hpos
  -- a power of two: the kernel is exact
  by_cases hp2 : ∃ k : ℤ, F32.val x = 2 ^ k
  · obtain ⟨k, hk⟩ := hp2
    obtain ⟨fy, vy⟩ := lcpKerM_pow2 m h.tab h.inst hx hk
    rw [hk, logb2_zpow] at h150 ⊢
    exact isRound_exact m fy vy (by rintro rfl; exact hx1 (by rw [hk]; simp)) h150
  push Not at hp2
  set f := Real.logb 2 (F32.val x) with hfd
  set y := lcpKerM m W C x with hyd
  have hax' := hax x hx hpos hp2
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none =>
    rw [hl] at hax'
    obtain ⟨n, h1, h2⟩ := hax'
    obtain ⟨fy, ey⟩ := lcpKerM_err m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
    have hf26 := (logb2_ok x hx hpos).2.2 hx1
    rw [← hfd] at hf26 ey h1 h2
    have hη : 16 * η ≤ 16 / 2 ^ 1000 := by
      have := η_le; linarith
    have hf0 := abs_nonneg f
    set b := Mathri.TMD.log2fCellB (F32.val x) with hbd
    have hb : |val y - f| < b := by
      rw [hbd, Mathri.TMD.log2fCellB, ← hfd]
      split_ifs at ey ⊢ with hn
      · have : (16 : ℝ) / 2 ^ 1000 < (1 / 2 ^ 48 - 107 / 10 / 2 ^ 52) * (1 / 2 ^ 26) := by norm_num
        have h2 := mul_le_mul_of_nonneg_left hf26 (show (0 : ℝ) ≤ 1 / 2 ^ 48 - 107 / 10 / 2 ^ 52 by
          norm_num)
        nlinarith only [ey, hη, this, h2]
      · have : (16 : ℝ) / 2 ^ 1000 < (1 / 2 ^ 50 - 19 / 8 / 2 ^ 52) * (1 / 2 ^ 26) := by norm_num
        have h2 := mul_le_mul_of_nonneg_left hf26 (show (0 : ℝ) ≤ 1 / 2 ^ 50 - 19 / 8 / 2 ^ 52 by
          norm_num)
        nlinarith only [ey, hη, this, h2]
    have hbf : b ≤ |f| := by
      rw [hbd, Mathri.TMD.log2fCellB, ← hfd]
      split_ifs <;> nlinarith only [hf0]
    have hb150 : |f| + b ≤ 151 := by
      rw [hbd, Mathri.TMD.log2fCellB, ← hfd]
      split_ifs <;> nlinarith only [hf0, h150]
    exact isRound_of_margin m fy hb hbf hb150 h1 h2
  | some n =>
    rw [hl] at hax'
    obtain ⟨hv1, hv2⟩ := hax'
    by_cases hh : ExecFloat.Binary.toNatBits x ∈ hard.map Prod.fst
    · -- evaluated in each mode
      obtain ⟨p, hp, hpx⟩ := List.mem_map.1 hh
      rw [hyd, lcp_hardEq (h.hardEval m) hp hpx]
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
      obtain ⟨k, j, z, hj, hz1, hz2, hzx, -, hQ⟩ := lcpKerM_Q m h.tab h.inst hx hpos
      obtain ⟨fy, -⟩ := lcpKerM_err m h.tab h.inst (cpAcc_of_ok h.poly) hx hpos
      obtain ⟨hy0, hysg, hy1, hy2, hymax⟩ :=
        lcpNearOK_spec h.nearOK hl hs hj hz1 hz2 hzx (lcpE_none hQ)
      exact F32.isRound_of_cell_signed m n fy hy0 (hysg.trans (hsg _ hpos).symm) hymax hy1 hy2
        hv1 hv2

/-- **`mathri_log2f_cr` rounds `log2 x` correctly in every mode**, under `Mathri.TMD.log2f_cell`
for the list `near`. -/
theorem lcpFn_spec {W : L2Words} {C : CPWords} {c : CPC} {E near : List (ℕ × ℕ)}
    {red : List (ℕ × (ℤ × ℕ))} {hard : List (ℕ × ℕ)} {H : ExHash} (h : LCPOK W C c E near red hard)
    (hH : E = [] ∨ cpHashOK H E = true) (hax : Mathri.TMD.Log2fCell near) (name : String) (m : Mode) :
    Log2Spec32RM m ((lcpFn W C E H name).runM m) := by
  have hrun : (lcpFn W C E H name).runM m = lcpShell m E (lcpKerM m W C) :=
    funext (lcpFn_runM m W C hH name)
  rw [hrun]
  refine ⟨fun x hx hpos => lcpShell_pos m E _ hx hpos Real.logb_one
    (fun hx1 => lcp_main h hax m hx hpos hx1), lcpShell_ends m E _⟩

end Mathri.Log2
