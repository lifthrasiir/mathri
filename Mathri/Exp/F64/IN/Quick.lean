/-
The binary64 `exp_in` with a fast path: the kernel of the first stage of `mathri_exp_cr`
(`Mathri.Exp.quickEKerIR`) and the neighbour test (`Mathri.F64.Nbr`).

    if 2^-54 ≤ |x| < 620
      t, q                                    t + t·q within 3.64·2^-63·t of e^x (`quickETQ_spec`)
      w = a little less than half a unit of t
      lo = t + fma(t, q, -w);  hi = t + fma(t, q, w)
      [lo, hi] if they are adjacent in one binade, else slow(x)
    else slow(x)

`slow` is a whole `exp_in`, called cold, on about 1% of the inputs. The fast path needs no axiom.
-/
module

public import Mathri.Exp.F64.CR.QuickFn
public import Mathri.Exp.Spec
public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.F64.NbrIR
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Interval
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- `53·2^52 + δ·2^53` for `δ = 5/512`. -/
def wNbrE : BitVec 64 := 0x0350500000000000#64

/-- The Lean model. -/
def quickEInF (T : List (BitVec 64)) (slow : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wQuickLo wQuickHiE
    (fun x => nbrSel (nbrTQ wNbrE (quickETQ T x).1 (quickETQ T x).2) (slow x)) slow

/-- The program. -/
def quickEInFn (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, quickShellIR wQuickLo wQuickHiE
    (quickEKerIR T
      (nbrTQIR wNbrE (.succ (.succ (.succ .zero))) .zero (slow.cold slowName (v# 12))))
    (slow.cold slowName (v# 0))⟩

theorem quickEInFn_run (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (quickEInFn T slow slowName name).run x = quickEInF T slow.run x := by
  unfold quickEInFn quickShellIR quickEKerIR quickTabIR quickEInF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · rw [nbrTQIR_eval (z := slow.run x) wNbrE _ _ _ (fun a b c => rfl)]
    rfl
  · rfl

private theorem wordAbs_quickE : wordAbs wQuickHiE.toNat = 620 := by
  change wordAbs 0x4083600000000000 = 620
  unfold wordAbs; norm_num

/-- **`exp_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quickEInFn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {slow : Fn1DI}
    (hS : ExpSpec64In slow.run) (slowName name : String) :
    ExpSpec64In (quickEInFn T slow slowName name).run := by
  rw [show (quickEInFn T slow slowName name).run = quickEInF T slow.run from
    funext (quickEInFn_run T slow slowName name)]
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, ¬ Fin64 x → quickEInF T slow.run x = slow.run x :=
    fun x hx => quickShell_slow (by decide) (by decide) (by decide) wordAbs_quickE _ _
      fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold quickEInF
    rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quickE
      (fun x => nbrSel (nbrTQ wNbrE (quickETQ T x).1 (quickETQ T x).2) (slow.run x)) slow.run x with
      ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, h1, h2, hq, hV⟩ := quickETQ_spec hT hx hxa
      exact nbrSel_enclX (nbr_tq (D := 5 * 2 ^ 44) (by decide) (by norm_num) (by norm_num) ft fq h1 h2
        (by norm_num) hq hV (by norm_num)) (hin x hx)
    · rw [he]; exact hin x hx
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf

end Mathri.Exp
