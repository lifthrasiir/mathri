/-
The binary64 `sinh_in` and `cosh_in` with a fast path: the kernel of the first stages of
`mathri_sinh_cr` and `mathri_cosh_cr` (`Mathri.Sinh.quickHKerIR`), `h + l` within
`4.83·2^-63·S` of the result, `S ≈ cosh x`, and the neighbour test:

    if lo ≤ |x| < 3.4                          lo = 1/16 (sinh), 2^-26 (cosh)
      cosh:  w = half a unit of S, less 6/512 of it                       (`Mathri.F64.nbr_ab`)
      sinh:  w = half a unit of h, less S·0x1.64p-61                      (`Mathri.F64.nbr_abg`)
      lo = h + (l - w);  hi = h + (l + w)
      [lo, hi] if they are adjacent in one binade, else slow(x)
    else slow(x)

For `sinh` the error is up to 16 times as large against the result, near `1/16`, as at the other
end, so its share of the unit is computed for each input. `slow` is a whole interval program, called
cold. The fast path needs no axiom.
-/
module

public import Mathri.Promise.Far
public import Mathri.F64.NbrG
public import Mathri.F64.NbrIR
public import Mathri.Sinh.F64.CR.HypQuickFn
public import Mathri.Sinh.F64.IN.Promise
public import Mathri.Sinh.Spec
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Sinh.F64.CR.HypQuick
import Mathri.Sinh.F64.CR.HypQuickRel

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `53·2^52 + δ·2^53` for `δ = 6/512`. -/
def wNbrC : BitVec 64 := 0x0350600000000000#64

/-- The Lean model of `sinh_in`. -/
def sinhInQF (T : List (BitVec 64)) (slow : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wQuickLoS wQuickHiH
    (fun x => nbrSelS (nbrABG (quickSh T x) (quickSh T x) (quickSl T x) (quickHS T x * d64 wQuickG))
      (slow x)) slow

/-- The Lean model of `cosh_in`. -/
def coshInQF (T : List (BitVec 64)) (slow : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wQuickLoC wQuickHiH
    (fun x => nbrSelS (nbrAB wNbrC (quickHS T x) (quickHS T x) (quickCl T x)) (slow x)) slow

/-- `sinh_in`. -/
def sinhInQFn (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, quickShellIR wQuickLoS wQuickHiH
    (quickHKerIR true T
      -- g: [g, l, h, S, …, x]
      (.let_ (.mul64 (v# 2) (.f64 wQuickG))
        (nbrABGIR (.succ (.succ .zero)) (.succ (.succ .zero)) (.succ .zero) .zero
          (slow.cold slowName (v# 23)))))
    (slow.far slowName (v# 0))⟩

/-- `cosh_in`. -/
def coshInQFn (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, quickShellIR wQuickLoC wQuickHiH
    (quickHKerIR false T
      (nbrABIR wNbrC (.succ .zero) (.succ .zero) .zero (slow.cold slowName (v# 22))))
    (slow.far slowName (v# 0))⟩

theorem sinhInQFn_run (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (sinhInQFn T slow slowName name).run x = sinhInQF T slow.run x := by
  unfold sinhInQFn quickShellIR quickHKerIR quickTabIR sinhInQF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, ite_true]
  split_ifs
  · rw [nbrABGIR_eval (z := slow.run x) _ _ _ _ _ (fun a b c => rfl)]
    rfl
  · rfl

theorem coshInQFn_run (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (coshInQFn T slow slowName name).run x = coshInQF T slow.run x := by
  unfold coshInQFn quickShellIR quickHKerIR quickTabIR coshInQF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, Bool.false_eq_true, ite_false]
  split_ifs
  · rw [nbrABIR_eval (z := slow.run x) wNbrC _ _ _ _ (fun a b c => rfl)]
    rfl
  · rfl

private theorem two_1001 : (32 : ℝ) ≤ 2 ^ (1001 : ℤ) := by
  have h : (2 : ℝ) ^ (5 : ℤ) ≤ 2 ^ (1001 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact le_trans (by norm_num) h

private theorem two_m900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 100 := by
  have h : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-7 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact h.trans (by norm_num)

private theorem sinhIn_fast {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxl : 1 / 16 ≤ |val x|)
    (hxa : |val x| ≤ 34 / 10) :
    let p := nbrABG (quickSh T x) (quickSh T x) (quickSl T x) (quickHS T x * d64 wQuickG)
    nbrOKS p.1 p.2 → EnclX p.1 p.2 (Real.sinh (val x)) := by
  intro p
  obtain ⟨fS, fh, fl, h1, h2, hh, hl, hV⟩ := quickSinhV hT hs hx hxa
  obtain ⟨-, hr⟩ := quickSinhV_rel hT hs hx hxa hxl
  obtain ⟨fG, vG⟩ := of_decodes (w := wQuickG) (q := 89 / 2 ^ 67) (by decide +kernel)
  push_cast at vG
  have aS : |val (quickHS T x)| ≤ 32 := by rw [abs_of_nonneg (by linarith only [h1])]; exact h2
  have aG : |val (d64 wQuickG)| ≤ 1 / 2 ^ 60 := by rw [vG]; norm_num [abs_of_pos]
  obtain ⟨fg, eg, -⟩ := rn_mul fS fG aS aG (by norm_num)
  have eg' := weaken_η eg
  rw [vG, abs_of_nonneg (a := val (quickHS T x) * (89 / 2 ^ 67))
    (mul_nonneg (by linarith only [h1]) (by norm_num))] at eg'
  obtain ⟨g1, g2⟩ := abs_le.1 eg'
  have t0 := two_m900
  refine nbr_abg (B := 68 / 10 ^ 5 * val (quickHS T x)) fh fh fl fg ?_ ?_ ((hh.trans h2).trans two_1001)
    hl ?_ ?_ hV ?_
  · exact t0.trans (by linarith only [hr, h1])
  · linarith only [abs_nonneg (val (quickSh T x))]
  · linarith only [hr, abs_nonneg (val (quickSh T x))]
  · norm_num at g2 ⊢; linarith only [g2, h1, hr]
  · norm_num at g1 ⊢; linarith only [g1, h1, hh]

private theorem coshIn_fast {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 34 / 10) :
    let p := nbrAB wNbrC (quickHS T x) (quickHS T x) (quickCl T x)
    nbrOKS p.1 p.2 → EnclX p.1 p.2 (Real.cosh (val x)) := by
  intro p
  obtain ⟨fS, fl, h1, h2, hl, hV⟩ := quickCoshV hT hs hx hxa
  have aS : |val (quickHS T x)| = val (quickHS T x) := abs_of_nonneg (by linarith only [h1])
  have t0 := two_m900
  refine nbr_ab (D := 6 * 2 ^ 44) (ε := 4825 / 1000 / 2 ^ 63) (κ := 68 / 10 ^ 5) (by decide)
    (by norm_num) (by norm_num) fS fS fl ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_
  · rw [aS]; exact t0.trans (by linarith only [h1])
  · linarith only [abs_nonneg (val (quickHS T x))]
  · rw [aS]; exact h2.trans two_1001
  · rw [aS]; exact hl
  · rw [aS]; exact hV
  · rw [aS]; norm_num; linarith only [h1]

/-- **`sinh_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem sinhInQFn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1DI} (hS : SinhSpec64In slow.run)
    (slowName name : String) : SinhSpec64In (sinhInQFn T slow slowName name).run := by
  rw [funext (sinhInQFn_run T slow slowName name)]
  obtain ⟨hin, hinf, hninf, hnan, h0⟩ := hS
  obtain ⟨wL, -, wH⟩ := wordAbs_hyp
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16) →
      sinhInQF T slow.run x = slow.run x :=
    fun x hx => (quickShell_ge (by decide) (by decide) (by decide) wL wH _ _ x).resolve_left
      fun h => absurd h.2.1 (not_le.2 (hx h.1))
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · unfold sinhInQF
    rcases quickShell_ge (lo := wQuickLoS) (by decide) (by decide) (by decide) wL wH
      (fun x => nbrSelS (nbrABG (quickSh T x) (quickSh T x) (quickSl T x)
        (quickHS T x * d64 wQuickG)) (slow.run x)) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]
      exact nbrSelS_enclX (sinhIn_fast hT hs hx hxl (hxa.le.trans (by norm_num))) (hin x hx)
    · rw [he]; exact hin x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => by rw [h, abs_zero]; norm_num)]; exact h0 x hx h

/-- **`cosh_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem coshInQFn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1DI} (hS : CoshSpec64In slow.run)
    (slowName name : String) : CoshSpec64In (coshInQFn T slow slowName name).run := by
  rw [funext (coshInQFn_run T slow slowName name)]
  obtain ⟨hin, hinf, hninf, hnan⟩ := hS
  obtain ⟨-, wL, wH⟩ := wordAbs_hyp
  have hslow : ∀ x : Binary64, ¬ Fin64 x → coshInQF T slow.run x = slow.run x :=
    fun x hx => (quickShell_ge (by decide) (by decide) (by decide) wL wH _ _ x).resolve_left
      fun h => hx h.1
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · unfold coshInQF
    rcases quickShell_ge (lo := wQuickLoC) (by decide) (by decide) (by decide) wL wH
      (fun x => nbrSelS (nbrAB wNbrC (quickHS T x) (quickHS T x) (quickCl T x)) (slow.run x))
      slow.run x with ⟨-, -, hxa, he⟩ | he
    · rw [he]
      exact nbrSelS_enclX (coshIn_fast hT hs hx (hxa.le.trans (by norm_num))) (hin x hx)
    · rw [he]; exact hin x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx

end Mathri.Sinh
