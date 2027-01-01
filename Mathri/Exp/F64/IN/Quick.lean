/-
The binary64 `exp_in` with a fast path: the kernel of the first stage of `mathri_exp_cr`
(`Mathri.Exp.quickEKerIR`) and the neighbour test (`Mathri.F64.Nbr`).

    if 2^-53 ≤ |x| < 700
      t, q                                    t + t·q within 3.64·2^-63·t of e^x (`quickETQ_spec`)
      h = t scaled to [1, 2)                  and the test on it (`Mathri.Exp2.F64.Scaled`):
      w = a little less than half a unit      of h, or for r < 0 of the number before h
      lo = h + fma(h, q, -w);  hi = h + fma(h, q, w)
      [lo, hi], scaled back, if they are adjacent in one binade, else slow(x)
    else rest(x)

`slow` is a whole `exp_in`, called cold, on about 1% of the inputs. `rest` is the same with a branch for a tiny
`x` and a huge one (`Mathri.Exp2.outerIn`). The fast path needs no axiom.
-/
module

public import Mathri.Exp.F64.CR.QuickFn
public import Mathri.Exp.Spec
public import Mathri.Exp.F64.TinyRest
public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.Exp2.F64.Scaled
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- `53·2^52 + δ·2^53` for `δ = 5/512`. -/
def wNbrE : BitVec 64 := 0x0350500000000000#64

/-- The reduced argument. -/
def quickER (x : Binary64) : Binary64 :=
  let k := ExecFloat.Binary.fma x (d64 wQInv) (d64 wSH52) - d64 wSH52
  ExecFloat.Binary.fma (-k) (d64 wQL2L) (ExecFloat.Binary.fma (-k) (d64 wQL2H) x)

/-- The Lean model. -/
def quickEInF (T : List (BitVec 64)) (slow rest : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wTinyIE wPnHiE
    (fun x => sclIn true wNbrE (quickETQ T x).1 (quickER x) (quickETQ T x).2 (slow x)) rest

/-- The program. -/
def quickEInFn (T : List (BitVec 64)) (slow : Fn1DI) (slowName : String) (rest : Fn1DI) (name : String) : Fn1DI :=
  ⟨name, quickShellIR wTinyIE wPnHiE
    (quickEKerIR T
      (sclInIR true wNbrE (.succ (.succ (.succ .zero))) (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))) .zero (slow.cold slowName (v# 15))))
    rest.body⟩

theorem quickEInFn_run (T : List (BitVec 64)) (slow : Fn1DI) (slowName : String) (rest : Fn1DI) (name : String) (x : Binary64) :
    (quickEInFn T slow slowName rest name).run x = quickEInF T slow.run rest.run x := by
  unfold quickEInFn quickShellIR quickEKerIR quickTabIR quickEInF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · refine pair_run (sclInIR_eval' (z := slow.run x) true wNbrE _ _ _ _ (fun a b c d g h => rfl)
      (t' := (quickETQ T x).1)
      (r' := quickER x)
      (q' := (quickETQ T x).2) ?_ ?_ ?_) <;> rfl
  · rfl

private theorem wordAbs_quickE : wordAbs wPnHiE.toNat = 700 := by
  change wordAbs 0x4085e00000000000 = 700
  unfold wordAbs; norm_num

/-- **`exp_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem quickEInFn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {slow : Fn1DI}
    {rest : Fn1DI} (hS : ExpSpec64In slow.run)
    (hR : ExpSpec64In rest.run) (slowName name : String) :
    ExpSpec64In (quickEInFn T slow slowName rest name).run := by
  rw [show (quickEInFn T slow slowName rest name).run = quickEInF T slow.run rest.run from
    funext (quickEInFn_run T slow slowName rest name)]
  have hin := hS.1
  obtain ⟨hin', hnan, hinf, hninf⟩ := hR
  have hslow : ∀ x : Binary64, ¬ Fin64 x → quickEInF T slow.run rest.run x = rest.run x :=
    fun x hx => quickShell_slow (by decide) (by decide) (by decide) wordAbs_quickE _ _
      fun h => absurd h hx
  refine ⟨fun x hx => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold quickEInF
    rcases quickShell_or (lo := wTinyIE) (by decide) (by decide) (by decide) wordAbs_quickE
      (fun x => sclIn true wNbrE (quickETQ T x).1 (quickER x) (quickETQ T x).2 (slow.run x)) rest.run x with
      ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, h1, h2, hq, hV⟩ := quickETQ_spec hT hx hxa
      exact sclIn_spec true (D := 5 * 2 ^ 44) (by decide) (by norm_num) (by norm_num) _ ft fq
        ((zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans h1)
        (h2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))) (hq.trans (by norm_num)) hV
        (by norm_num) (hin x hx)
    · rw [he]; exact hin' x hx
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf

end Mathri.Exp
