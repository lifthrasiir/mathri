/-
The binary64 `exp2_in` with a fast path: the kernel of the first stage of `mathri_exp2_cr`
(`Mathri.Exp2.quickKerIR`) and the neighbour test (`Mathri.F64.Nbr`), as `Mathri.Exp.quickEInFn`:

    if 2^-54 ≤ |x| < 959
      t, q                                    t + t·q within 3.86·2^-63·t of 2^x (`quickTQ_spec`)
      w = a little less than half a unit of t
      lo = t + fma(t, q, -w);  hi = t + fma(t, q, w)
      [lo, hi] if they are adjacent in one binade, else slow(x)
    else slow(x)

`slow` is a whole `exp2_in`, called cold, on about 1% of the inputs. The fast path needs no axiom.
-/
module

public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.Exp2.F64.CR.Quick
public import Mathri.Exp2.Spec
public import Mathri.F64.NbrIR
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.Real.Exp2
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `53·2^52 + δ·2^53` for `δ = 5/512`. -/
def wNbr2 : BitVec 64 := 0x0350500000000000#64

/-- The Lean model. -/
def quickInF (W : QuickWords) (T : List (BitVec 64)) (slow rest : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wQuickLo wNbrHi
    (fun x => nbrSel (nbrTQ wNbr2 (quickTQ W T x).1 (quickTQ W T x).2) (slow x)) rest

/-- The program. -/
def quickInFn (W : QuickWords) (T : List (BitVec 64)) (slow : Fn1DI) (slowName : String) (rest : Fn1DI) (name : String) : Fn1DI :=
  ⟨name, quickShellIR wQuickLo wNbrHi
    (quickKerIR W T
      (nbrTQIR wNbr2 (.succ (.succ (.succ (.succ .zero)))) .zero (slow.cold slowName (v# 12))))
    rest.body⟩

theorem quickInFn_run (W : QuickWords) (T : List (BitVec 64)) (slow : Fn1DI) (slowName : String) (rest : Fn1DI) (name : String) (x : Binary64) :
    (quickInFn W T slow slowName rest name).run x = quickInF W T slow.run rest.run x := by
  unfold quickInFn quickShellIR quickKerIR quickTabIR quickQIR quickInF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · rw [nbrTQIR_eval (z := slow.run x) wNbr2 _ _ _ (fun a b c => rfl)]
    rfl
  · rfl

private theorem wordAbs_quick : wordAbs wNbrHi.toNat = 959 := by
  change wordAbs 0x408df80000000000 = 959
  unfold wordAbs; norm_num

private theorem low {X : ℝ} (h : |X| < 959) : (2 : ℝ) ^ (-959 : ℤ) ≤ (2 : ℝ) ^ X := by
  rw [← Mathri.Real.two_rpow_int]
  exact Mathri.Real.two_rpow_le (by push_cast; linarith only [(abs_lt.1 h).1])

/-- **`exp2_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quickInFn_spec {W : QuickWords} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ} (hI : QuickInst W T c1 c2 c3 c4) {slow : Fn1DI}
    {rest : Fn1DI} (hS : Exp2Spec64In slow.run)
    (hR : Exp2Spec64In rest.run) (slowName name : String) :
    Exp2Spec64In (quickInFn W T slow slowName rest name).run := by
  rw [show (quickInFn W T slow slowName rest name).run = quickInF W T slow.run rest.run from
    funext (quickInFn_run W T slow slowName rest name)]
  have hin := hS.1
  obtain ⟨hin', hnan, hinf, hninf⟩ := hR
  have hslow : ∀ x : Binary64, ¬ Fin64 x → quickInF W T slow.run rest.run x = rest.run x :=
    fun x hx => quickShell_slow (by decide) (by decide) (by decide) wordAbs_quick _ _
      fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold quickInF
    rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quick
      (fun x => nbrSel (nbrTQ wNbr2 (quickTQ W T x).1 (quickTQ W T x).2) (slow.run x)) rest.run x with
      ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, h1, h2, hq, hV⟩ := quickTQ_spec hI hx (hxa.trans (by norm_num))
      have h1 := quick_low ((two_zpow_pos _).trans_le h1) hq hV (by norm_num) (low hxa)
      exact nbrSel_enclX (nbr_tqW (D := 5 * 2 ^ 44) (by decide) (by norm_num) (by norm_num) ft fq h1 h2
        (by norm_num) hq hV (by norm_num)) (hin x hx)
    · rw [he]; exact hin' x hx
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf

end Mathri.Exp2
