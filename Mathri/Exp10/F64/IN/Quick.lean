/-
The binary64 `exp10_in` with a fast path: the kernel of the first stage of `mathri_exp10_cr`
(`Mathri.Exp10.quick10KerIR`) and the neighbour test (`Mathri.F64.Nbr`), as `Mathri.Exp.quickEInFn`:

    if 2^-54 ≤ |x| < 270
      t, q                                    t + t·q within 5.02·2^-63·t of 10^x (`quick10TQ_spec`)
      w = a little less than half a unit of t
      lo = t + fma(t, q, -w);  hi = t + fma(t, q, w)
      [lo, hi] if they are adjacent in one binade, else slow(x)
    else slow(x)

`slow` is a whole `exp10_in`, called cold, on about 1.3% of the inputs. The fast path needs no axiom.
-/
module

public import Mathri.Exp10.F64.CR.QuickFn
public import Mathri.Exp10.Spec
public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.F64.NbrIR
import Mathri.Exp10.F64.CR.Quick
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Interval
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- `53·2^52 + δ·2^53` for `δ = 13/1024`. -/
def wNbr10 : BitVec 64 := 0x0350680000000000#64


/-- The Lean model. -/
def quick10InF (T : List (BitVec 64)) (slow : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wQuickLo wQuickHi10
    (fun x => nbrSel (nbrTQ wNbr10 (quick10TQ T x).1 (quick10TQ T x).2) (slow x)) slow

/-- The program. -/
def quick10InFn (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, quickShellIR wQuickLo wQuickHi10
    (quick10KerIR T
      (nbrTQIR wNbr10 (.succ (.succ (.succ (.succ .zero)))) .zero (slow.cold slowName (v# 13))))
    (slow.cold slowName (v# 0))⟩

theorem quick10InFn_run (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (quick10InFn T slow slowName name).run x = quick10InF T slow.run x := by
  unfold quick10InFn quickShellIR quick10KerIR quickTabIR quickQIR quick10InF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · rw [nbrTQIR_eval (z := slow.run x) wNbr10 _ _ _ (fun a b c => rfl)]
    rfl
  · rfl

private theorem wordAbs_quick : wordAbs wQuickHi10.toNat = 270 := by
  change wordAbs 0x4070e00000000000 = 270
  unfold wordAbs; norm_num

/-- **`exp10_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quick10InFn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {slow : Fn1DI}
    (hS : Exp10Spec64In slow.run) (slowName name : String) :
    Exp10Spec64In (quick10InFn T slow slowName name).run := by
  rw [show (quick10InFn T slow slowName name).run = quick10InF T slow.run from
    funext (quick10InFn_run T slow slowName name)]
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, ¬ Fin64 x → quick10InF T slow.run x = slow.run x :=
    fun x hx => quickShell_slow (by decide) (by decide) (by decide) wordAbs_quick _ _
      fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold quick10InF
    rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quick
      (fun x => nbrSel (nbrTQ wNbr10 (quick10TQ T x).1 (quick10TQ T x).2) (slow.run x)) slow.run x with
      ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, h1, h2, hq, hV⟩ := quick10TQ_spec hT hx hxa
      exact nbrSel_enclX (nbr_tq (D := 13 * 2 ^ 43) (by decide) (by norm_num) (by norm_num) ft fq h1 h2
        (by norm_num) hq hV (by norm_num)) (hin x hx)
    · rw [he]; exact hin x hx
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf

end Mathri.Exp10
