/-
The binary64 `exp2_in` with a fast path: the kernel of the first stage of `mathri_exp2_cr`
(`Mathri.Exp2.quickKerIR`) and the neighbour test (`Mathri.F64.Nbr`):

    if 1.44·2^-53 ≤ |x| < 958
      t, q                                    t + t·q within 3.86·2^-63·t of 2^x (`quickTQ_spec`)
      w = a little less than half a unit      of t, or for r < 0 of the number before t (`nbrHalfR`)
      lo = t + fma(t, q, -w);  hi = t + fma(t, q, w)
      [lo, hi] if they are adjacent in one binade, else slow(x)
    else rest(x)

`slow` is a whole `exp2_in`, called cold, on about 1% of the inputs, and `rest` the same with a branch
for a tiny `x` and a huge one (`Mathri.Exp2.outerIn`). The fast path needs no axiom. Below `-958`, `w` would not be normal.
`exp_in`, `exp10_in` and the FMA-free versions run to the ends of the normal range on `t` scaled to
`[1, 2)` (`Mathri.Exp2.F64.Scaled`); here, on a kernel of fewer operations, the scaling costs scalar
code more than a tenth of its throughput.
-/
module

public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.Exp2.F64.CR.Quick
public import Mathri.Exp2.Spec
public import Mathri.Exp2.F64.TinyRest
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

/-- The word of `958`. -/
def wInHi : BitVec 64 := 0x408df00000000000#64

/-- The Lean model. -/
def quickInF (W : QuickWords) (T : List (BitVec 64)) (slow rest : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wTinyI2 wInHi
    (fun x => nbrSel (nbrTQR wNbr2 (quickTQ W T x).1 (x - (x + d64 wSH43 - d64 wSH43)) (quickTQ W T x).2) (slow x)) rest

/-- The program. -/
def quickInFn (W : QuickWords) (T : List (BitVec 64)) (slow : Fn1DI) (slowName : String) (rest : Fn1DI) (name : String) : Fn1DI :=
  ⟨name, quickShellIR wTinyI2 wInHi
    (quickKerIR W T
      (nbrTQRIR wNbr2 (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) .zero (slow.cold slowName (v# 12))))
    rest.body⟩

theorem quickInFn_run (W : QuickWords) (T : List (BitVec 64)) (slow : Fn1DI) (slowName : String) (rest : Fn1DI) (name : String) (x : Binary64) :
    (quickInFn W T slow slowName rest name).run x = quickInF W T slow.run rest.run x := by
  unfold quickInFn quickShellIR quickKerIR quickTabIR quickQIR quickInF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · rw [nbrTQRIR_eval (z := slow.run x) wNbr2 _ _ _ _ (fun a b c => rfl)]
    rfl
  · rfl

private theorem wordAbs_quick : wordAbs wInHi.toNat = 958 := by
  change wordAbs 0x408df00000000000 = 958
  unfold wordAbs; norm_num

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
    rcases quickShell_or (lo := wTinyI2) (by decide) (by decide) (by decide) wordAbs_quick
      (fun x => nbrSel (nbrTQR wNbr2 (quickTQ W T x).1 (x - (x + d64 wSH43 - d64 wSH43)) (quickTQ W T x).2) (slow.run x)) rest.run x with
      ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, h1, -, hq, hV⟩ := quickTQ_spec hI hx (hxa.trans (by norm_num))
      obtain ⟨x1, x2⟩ := abs_lt.1 hxa
      obtain ⟨h1, h2⟩ := quick_low (m := -959) (M := 1001) ((two_zpow_pos _).trans_le h1) hq hV
        (by norm_num)
        (by rw [← Mathri.Real.two_rpow_int]
            exact Mathri.Real.two_rpow_le (by push_cast; linarith only [x1]))
        (by rw [← Mathri.Real.two_rpow_int]
            exact Mathri.Real.two_rpow_le (by push_cast; linarith only [x2]))
      exact nbrSel_enclX (nbr_tqR (D := 5 * 2 ^ 44) (by decide) (by norm_num) (by norm_num) _ ft fq h1 h2
        (by norm_num) hq hV (by norm_num)) (hin x hx)
    · rw [he]; exact hin' x hx
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf

end Mathri.Exp2
