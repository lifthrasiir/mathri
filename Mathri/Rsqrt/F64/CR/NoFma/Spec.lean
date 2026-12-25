/-
**`mathri_rsqrt_cr` without FMA rounds `1/√x` correctly in every mode** (`fastNFn_spec`), with no axiom: in
round-to-nearest the fast path where its test passes (`rn_of_err` on `y`, `addExp_rn`), and the integer
program (`rsF_isRound`) everywhere else.
-/
module

public import Mathri.Rsqrt.F64.CR.NoFma.Fast
public import Mathri.Rsqrt.F64.CR.Spec
import Mathri.Rsqrt.F64.NoFma.KerErr
import Mathri.Rsqrt.F64.CR.FastErr
import Mathri.Rsqrt.F64.CR.FastSpec
import Mathri.Rsqrt.F64.Shell
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- Off the range the program is the integer program. -/
private theorem rsFastNF_eq (m : Mode) {x : Binary64} (h : ¬ nRange (bits64 x)) :
    rsFastNF m x = rsF m x := by
  unfold rsFastNF; rw [ite_eq_right h, ite_self]

/-- **The program on finite positive inputs**, finite. -/
theorem rsFastNF_isRound (m : Mode) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (rsFastNF m x) ∧ IsRound m (rsqrtR (val x)) (rsFastNF m x) := by
  unfold rsFastNF
  split_ifs with hm hr hc
  · exact rsF_isRound m hx hpos
  · subst hm
    obtain ⟨-, -, j, hj, hk, fy, y1, y2, e⟩ := range_spec hr
    obtain ⟨fp, ft, e1, e2, e3⟩ := nfma_err fy y1 y2.le
    obtain ⟨u1, u2⟩ := rsqrtR_unit y1 y2.le
    obtain ⟨f, v⟩ := rn_of_err fp ft ((show (2 : ℝ) ^ (-500 : ℤ) ≤ 2 / 3 by norm_num).trans u1)
      (u2.trans (show (3 / 2 : ℝ) ≤ 2 ^ (450 : ℤ) by norm_num)) e1 e2 e3 hc
    obtain ⟨f', v'⟩ := addExp_rn hj hk f v u1 u2
    rw [← e] at v'
    exact ⟨f', isRound_of_rn f' v'
      ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (rsqrt_range hx hpos).1)⟩
  · exact rsF_isRound m hx hpos
  · exact rsF_isRound m hx hpos

/-- The ends are those of the integer program. -/
theorem rsFastNF_ends (m : Mode) : RsqrtEnds64 (rsFastNF m) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := rsF_ends m
  refine ⟨?_, ?_, ?_, fun x hx hneg => ?_, ?_, fun x hx => ?_⟩
  · rw [rsFastNF_eq m (by unfold nRange zero64; decide)]; exact e1
  · rw [rsFastNF_eq m (by unfold nRange Mathri.Rsqrt.nzero64; decide)]; exact e2
  · rw [rsFastNF_eq m (by unfold nRange inf64; decide)]; exact e3
  · rw [rsFastNF_eq m (fun h => absurd (range_spec h).2.1 (not_lt.2 hneg.le))]; exact e4 x hx hneg
  · rw [rsFastNF_eq m (by unfold nRange ninf64; decide)]; exact e5
  · rw [rsFastNF_eq m (fun h => sp64_nan_not_fin hx (range_spec h).1)]; exact e6 x hx

/-- **`mathri_rsqrt_cr` without FMA in every mode.** -/
theorem fastNFn_spec (m : Mode) : RsqrtSpec64RM m (fastNFn.runM m) := by
  rw [show fastNFn.runM m = rsFastNF m from funext (fastNFn_runM m)]
  exact ⟨fun x hx hpos => (rsFastNF_isRound m hx hpos).2, rsFastNF_ends m⟩

/-- **`mathri_rsqrt_cr` without FMA in round-to-nearest**, as the family promises. -/
theorem fastNFn_cr : RsqrtSpec64CR fastNFn.run := by
  have e : fastNFn.run = rsFastNF .nearest :=
    funext fun x => (Fn1D.runM_nearest _ x).symm.trans (fastNFn_runM .nearest x)
  rw [e]
  refine ⟨fun x hx hpos => ?_, rsFastNF_ends .nearest⟩
  obtain ⟨f, h⟩ := rsFastNF_isRound .nearest hx hpos
  exact ⟨f, rn_of_isRound f h⟩

end Mathri.Rsqrt.F64
