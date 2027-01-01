/-
The binary64 `exp10_in` with a fast path: the kernel of the first stage of `mathri_exp10_cr`
(`Mathri.Exp10.quick10KerIR`) and the neighbour test (`Mathri.F64.Nbr`), as `Mathri.Exp.quickEInFn`:

    if 1.73·2^-55 ≤ |x| < 304
      t, q                                    t + t·q within 5.02·2^-63·t of 10^x (`quick10TQ_spec`)
      h = t scaled to [1, 2)                  and the test on it (`Mathri.Exp2.F64.Scaled`):
      w = a little less than half a unit      of h, or for r < 0 of the number before h
      lo = h + fma(h, q, -w);  hi = h + fma(h, q, w)
      [lo, hi], scaled back, if they are adjacent in one binade, else slow(x)
    else rest(x)

`slow` is a whole `exp10_in`, called cold, on about 1.3% of the inputs. `rest` is the same with a branch for a tiny
`x` and a huge one (`Mathri.Exp2.outerIn`). The fast path needs no axiom.
-/
module

public import Mathri.Exp10.F64.CR.QuickFn
public import Mathri.Exp10.Spec
public import Mathri.Exp10.F64.TinyRest
public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.Exp2.F64.Scaled
import Mathri.Exp10.F64.CR.Quick
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.Real.Exp
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- `53·2^52 + δ·2^53` for `δ = 13/1024`. -/
def wNbr10 : BitVec 64 := 0x0350680000000000#64

/-- The reduced argument. -/
def quick10R (x : Binary64) : Binary64 :=
  let k := ExecFloat.Binary.fma x (d64 wQInv10) (d64 Mathri.Exp.wSH52) - d64 Mathri.Exp.wSH52
  ExecFloat.Binary.fma (-k) (d64 wQL2L10) (ExecFloat.Binary.fma (-k) (d64 wQL2H10) x)

/-- The Lean model. -/
def quick10InF (T : List (BitVec 64)) (slow rest : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wTinyI10 wPnHi10
    (fun x => sclIn true wNbr10 (quick10TQ T x).1 (quick10R x) (quick10TQ T x).2 (slow x)) rest

/-- The program. -/
def quick10InFn (T : List (BitVec 64)) (slow : Fn1DI) (slowName : String) (rest : Fn1DI) (name : String) : Fn1DI :=
  ⟨name, quickShellIR wTinyI10 wPnHi10
    (quick10KerIR T
      (sclInIR true wNbr10 (.succ (.succ (.succ (.succ .zero)))) (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) .zero (slow.cold slowName (v# 16))))
    rest.body⟩

theorem quick10InFn_run (T : List (BitVec 64)) (slow : Fn1DI) (slowName : String) (rest : Fn1DI) (name : String) (x : Binary64) :
    (quick10InFn T slow slowName rest name).run x = quick10InF T slow.run rest.run x := by
  unfold quick10InFn quickShellIR quick10KerIR quickTabIR quickQIR quick10InF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · refine pair_run (sclInIR_eval' (z := slow.run x) true wNbr10 _ _ _ _ (fun a b c d g h => rfl)
      (t' := (quick10TQ T x).1)
      (r' := quick10R x)
      (q' := (quick10TQ T x).2) ?_ ?_ ?_) <;> rfl
  · rfl

private theorem wordAbs_quick : wordAbs wPnHi10.toNat = 304 := by
  change wordAbs 0x4073000000000000 = 304
  unfold wordAbs; norm_num

/-- **`exp10_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quick10InFn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {slow : Fn1DI}
    {rest : Fn1DI} (hS : Exp10Spec64In slow.run)
    (hR : Exp10Spec64In rest.run) (slowName name : String) :
    Exp10Spec64In (quick10InFn T slow slowName rest name).run := by
  rw [show (quick10InFn T slow slowName rest name).run = quick10InF T slow.run rest.run from
    funext (quick10InFn_run T slow slowName rest name)]
  have hin := hS.1
  obtain ⟨hin', hnan, hinf, hninf⟩ := hR
  have hslow : ∀ x : Binary64, ¬ Fin64 x → quick10InF T slow.run rest.run x = rest.run x :=
    fun x hx => quickShell_slow (by decide) (by decide) (by decide) wordAbs_quick _ _
      fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold quick10InF
    rcases quickShell_or (lo := wTinyI10) (by decide) (by decide) (by decide) wordAbs_quick
      (fun x => sclIn true wNbr10 (quick10TQ T x).1 (quick10R x) (quick10TQ T x).2 (slow.run x)) rest.run x with
      ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, h1, h2, hq, hV⟩ := quick10TQ_spec hT hx hxa
      exact sclIn_spec true (D := 13 * 2 ^ 43) (by decide) (by norm_num) (by norm_num) _ ft fq
        ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h1)
        (h2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) (hq.trans (by norm_num)) hV
        (by norm_num) (hin x hx)
    · rw [he]; exact hin' x hx
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf

end Mathri.Exp10
