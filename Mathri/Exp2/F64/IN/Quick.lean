/-
The binary64 `exp2_in` with a fast path: the kernel of the first stage of `mathri_exp2_cr`
(`Mathri.Exp2.quickKerIR`) and the neighbour test (`Mathri.F64.Nbr`), as `Mathri.Exp.quickEInFn`:

    if 2^-54 ≤ |x| < 900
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

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `53·2^52 + δ·2^53` for `δ = 5/512`. -/
def wNbr2 : BitVec 64 := 0x0350500000000000#64


/-- The Lean model. -/
def quickInF (W : QuickWords) (T : List (BitVec 64)) (slow : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wQuickLo wQuickHi
    (fun x => nbrSel (nbrTQ wNbr2 (quickTQ W T x).1 (quickTQ W T x).2) (slow x)) slow

/-- The program. -/
def quickInFn (W : QuickWords) (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, quickShellIR wQuickLo wQuickHi
    (quickKerIR W T
      (nbrTQIR wNbr2 (.succ (.succ (.succ (.succ .zero)))) .zero (slow.cold slowName (v# 12))))
    (slow.cold slowName (v# 0))⟩

theorem quickInFn_run (W : QuickWords) (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (quickInFn W T slow slowName name).run x = quickInF W T slow.run x := by
  unfold quickInFn quickShellIR quickKerIR quickTabIR quickQIR quickInF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · rw [nbrTQIR_eval (z := slow.run x) wNbr2 _ _ _ (fun a b c => rfl)]
    rfl
  · rfl

private theorem wordAbs_quick : wordAbs wQuickHi.toNat = 900 := by
  change wordAbs 0x408c200000000000 = 900
  unfold wordAbs; norm_num

/-- **`exp2_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quickInFn_spec {W : QuickWords} {T : List (BitVec 64)} {c1 c2 c3 c4 : ℚ} (hI : QuickInst W T c1 c2 c3 c4) {slow : Fn1DI}
    (hS : Exp2Spec64In slow.run) (slowName name : String) :
    Exp2Spec64In (quickInFn W T slow slowName name).run := by
  rw [show (quickInFn W T slow slowName name).run = quickInF W T slow.run from
    funext (quickInFn_run W T slow slowName name)]
  obtain ⟨hin, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, ¬ Fin64 x → quickInF W T slow.run x = slow.run x :=
    fun x hx => quickShell_slow (by decide) (by decide) (by decide) wordAbs_quick _ _
      fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold quickInF
    rcases quickShell_or (lo := wQuickLo) (by decide) (by decide) (by decide) wordAbs_quick
      (fun x => nbrSel (nbrTQ wNbr2 (quickTQ W T x).1 (quickTQ W T x).2) (slow.run x)) slow.run x with
      ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, h1, h2, hq, hV⟩ := quickTQ_spec hI hx hxa
      exact nbrSel_enclX (nbr_tq (D := 5 * 2 ^ 44) (by decide) (by norm_num) (by norm_num) ft fq h1 h2
        (by norm_num) hq hV (by norm_num)) (hin x hx)
    · rw [he]; exact hin x hx
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf

end Mathri.Exp2
