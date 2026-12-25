/-
The fast path of `mathri_rsqrt_in` with FMA, in round-to-nearest, on `2^-900 ≤ x < 2^1000`: the kernel
of `mathri_rsqrt_cr` (`Mathri.Rsqrt.F64.fastLetsIR`) and the neighbour test (`Mathri.F64.NbrS`).

    p, tl                                 p + tl within 2^-101/√x of 1/√x (`fast_err`)
    w = half a unit of p, less a 2^-43rd part
    lo = p + (tl - w);  hi = p + (tl + w)
    [lo, hi] if they are neighbours in one binade, else slow(x)

`slow` is a whole `rsqrt_in`, called cold: on the exact results (`x = 4^k`, where `lo = hi`), on about
one other input in `2^42`, next to a power of two, and on the other `x`.
-/
module

public import Mathri.Rsqrt.F64.CR.Fast
public import Mathri.Rsqrt.F64.Spec
public import Mathri.F64.NbrIR
public import Mathri.Promise.DualIn
import Mathri.Rsqrt.F64.CR.FastErr
import Mathri.Rsqrt.F64.CR.FastSpec
import Mathri.Rsqrt.F64.Shell
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `53·2^52 + δ·2^53` for `δ = 2^-43`. -/
def wNbrR : BitVec 64 := 0x0350000000000400#64

/-- The Lean model. -/
def fastInF (slow : Binary64 → Binary64 × Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if fRange x then nbrSelS (nbrAB wNbrR (fP x) (fP x) (fTl x)) (slow x) else slow x

/-- The program. -/
def fastInFn (slow : Fn1DI) (slowName name : String) : Fn1DI := ⟨name,
  -- w: [w, x]
  .let_ (.bits64 (v# 0))
  (.ite (.expect (.ult (.isub (v# 0) (.word 0x07b0000000000000#64)) (.word 0x76c0000000000000#64)) true)
    (fastLetsIR (nbrABIR wNbrR (.succ (.succ .zero)) (.succ (.succ .zero)) .zero
      (slow.cold slowName (v# 9))))
    (slow.cold slowName (v# 1)))⟩

theorem fastInFn_run (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (fastInFn slow slowName name).run x = fastInF slow.run x := by
  unfold fastInFn fastLetsIR fastInF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases h : fRange x
  · rw [ite_eq_left h, ite_eq_left (show _ < _ from h),
      nbrABIR_eval (z := slow.run x) wNbrR _ _ _ _ (fun a b c => rfl)]
    rfl
  · rw [ite_eq_right h, ite_eq_right (show ¬ _ < _ from h)]; rfl

/-- **The fast path encloses strictly**, given a slow path that does. -/
theorem fastInFn_spec {slow : Fn1DI} (hS : RsqrtSpec64In slow.run) (slowName name : String) :
    RsqrtSpec64In (fastInFn slow slowName name).run := by
  rw [show (fastInFn slow slowName name).run = fastInF slow.run from
    funext (fastInFn_run slow slowName name)]
  obtain ⟨hin, e1, e2, e3, e4, e5, e6⟩ := hS
  have hp : ∀ {x : Binary64}, fRange x → Fin64 x ∧ 0 < val x := fun h =>
    ⟨(fRange_spec h).1, (two_zpow_pos _).trans_le (fRange_spec h).2.1⟩
  have hslow : ∀ {x : Binary64}, ¬ fRange x → fastInF slow.run x = slow.run x := fun h => by
    unfold fastInF; rw [ite_eq_right h]
  refine ⟨fun x hx hpos => ?_, ?_, ?_, ?_, fun x hx hneg => ?_, ?_, fun x hx => ?_⟩
  · by_cases h : fRange x
    · unfold fastInF
      rw [ite_eq_left h]
      obtain ⟨-, h1, h2⟩ := fRange_spec h
      obtain ⟨fp, ft, e, bt, bp⟩ := fast_err hx h1 h2
      obtain ⟨r1, r2⟩ := rsqrt_range hx hpos
      set Y := rsqrtR (val x)
      have hY0 : 0 < Y := (two_zpow_pos _).trans_le r1
      have bp' := abs_le.1 bp
      have p1 : Y * (1 - 1 / 2 ^ 40) ≤ val (fP x) := by linarith only [bp'.1, hY0]
      have p2 : val (fP x) ≤ Y * (1 + 1 / 2 ^ 40) := by linarith only [bp'.2, hY0]
      have p0 : 0 < val (fP x) := lt_of_lt_of_le (by linarith only [hY0]) p1
      have hap : |val (fP x)| = val (fP x) := abs_of_pos p0
      refine nbrSelS_enclX (nbr_ab (D := 1024) (ε := 1 / 2 ^ 100) (κ := 1 / 2 ^ 51) (by decide)
        (by norm_num) (by norm_num) fp fp ft ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_) (hin x hx hpos)
      · rw [hap]
        have k : (2 : ℝ) ^ (-900 : ℤ) * 2 ≤ 2 ^ (-512 : ℤ) := by norm_num
        linarith only [k, r1, p1, hY0]
      · linarith only [abs_nonneg (val (fP x))]
      · rw [hap]
        have k : (2 : ℝ) ^ (537 : ℤ) * 2 ≤ 2 ^ (1001 : ℤ) := by norm_num
        linarith only [k, r2, p2, hY0]
      · rw [hap]; linarith only [bt, p1, hY0]
      · rw [hap]; linarith only [e, p1, hY0]
      · exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    · rw [hslow h]; exact hin x hx hpos
  · rw [hslow (by unfold fRange zero64; decide)]; exact e1
  · rw [hslow (by unfold fRange nzero64; decide)]; exact e2
  · rw [hslow (by unfold fRange inf64; decide)]; exact e3
  · rw [hslow (fun h => absurd (hp h).2 (not_lt.2 hneg.le))]; exact e4 x hx hneg
  · rw [hslow (by unfold fRange ninf64; decide)]; exact e5
  · rw [hslow (fun h => sp64_nan_not_fin hx (hp h).1)]; exact e6 x hx

end Mathri.Rsqrt.F64
