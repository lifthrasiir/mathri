/-
The binary64 `tanh_in` with a fast path: the kernel of the first stage of `mathri_tanh_cr`
(`Mathri.Sinh.tqKerIR`), `Ts + l` within `1.45·2^-53·|l| + 2^-101` of `tanh x`, and the neighbour
test with that error (`Mathri.F64.nbr_abg`):

    if 1/16 ≤ |x| < 4
      E = fma(|l|, 0x1.4p-52, 2^-99)
      w = half a unit of Ts, less E
      lo = Ts + (l - w);  hi = Ts + (l + w)
      [lo, hi] if they are adjacent in one binade, else slow(x)
    else slow(x)

`slow` is a whole `tanh_in`, called cold. The fast path needs no axiom.
-/
module

public import Mathri.Promise.Far
public import Mathri.F64.NbrG
public import Mathri.Sinh.F64.CR.TanhQuickFn
public import Mathri.Sinh.F64.IN.Promise
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Interval
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Sinh.F64.CR.TanhQuick
import Mathri.Sinh.F64.CR.TanhQuickTest
import Mathri.Sinh.F64.P0.TanhQuick

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `2.5·2^-53` and `2^-99`. -/
def tqWG : Nat := 0x3cb4000000000000
def tqWH : Nat := 0x39c0000000000000

/-- The error bound. -/
def tqEF (l : Binary64) : Binary64 := ExecFloat.Binary.fma (tqAbs l) (d64 tqWG) (d64 tqWH)

/-- The ends. -/
def tanhInE (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  nbrABG (a64Sgn (tqTabF T x 0#64) x) (a64Sgn (tqTabF T x 0#64) x) (tqLF T x) (tqEF (tqLF T x))

/-- The Lean model. -/
def tanhInQF (T : List (BitVec 64)) (slow : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wQuickLoT wQuickHiT (fun x => nbrSelS (tanhInE T x) (slow x)) slow

/-- The program. -/
def tanhInQFn (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, quickShellIR wQuickLoT wQuickHiT
    (tqKerIR T
      -- E: [E, Ts, l, …, x]
      (.let_ (.fma64 (tqAbsIR (v# 1)) (.f64 tqWG) (.f64 tqWH))
        (nbrABGIR (.succ .zero) (.succ .zero) (.succ (.succ .zero)) .zero
          (slow.cold slowName (v# 19)))))
    (slow.far slowName (v# 0))⟩

theorem tanhInQFn_run (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (tanhInQFn T slow slowName name).run x = tanhInQF T slow.run x := by
  unfold tanhInQFn quickShellIR tqKerIR tanhInQF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  split_ifs
  · rw [nbrABGIR_eval (z := slow.run x) _ _ _ _ _ (fun a b c => rfl)]
    rfl
  · rfl

private theorem tanhIn_fast {T : List (BitVec 64)} (hT : tqTabOK T = true) {x : Binary64}
    (hx : Fin64 x) (hxl : 1 / 16 ≤ |val x|) (hxa : |val x| < 4) :
    nbrOKS (tanhInE T x).1 (tanhInE T x).2 →
      EnclX (tanhInE T x).1 (tanhInE T x).2 (Real.tanh (val x)) := by
  obtain ⟨fT, fl, t0, t1, l1, hV, l2⟩ := tqV hT hx hxl hxa
  obtain ⟨fG, vG⟩ := of_decodes (w := tqWG) (q := 5 / 2 ^ 54) (by decide +kernel)
  obtain ⟨fH, vH⟩ := of_decodes (w := tqWH) (q := 1 / 2 ^ 99) (by decide +kernel)
  push_cast at vG vH
  unfold tanhInE
  set a := a64Sgn (tqTabF T x 0#64) x
  set l := tqLF T x
  obtain ⟨fal, val_al⟩ := tqAbs_spec fl
  have aG : |val (d64 tqWG)| ≤ 1 / 2 ^ 51 := by rw [vG]; norm_num [abs_of_pos]
  have aH : |val (d64 tqWH)| ≤ 1 / 2 ^ 99 := by rw [vH]; norm_num [abs_of_pos]
  have al : |val (tqAbs l)| ≤ 34 / 1000 := by rw [val_al, abs_abs]; exact l1
  obtain ⟨fE, eE, -⟩ := rn_fma fal fG fH al aG aH (by norm_num)
  have eE' := weaken_η eE
  rw [vG, vH, val_al, abs_of_nonneg (a := |val l| * (5 / 2 ^ 54) + 1 / 2 ^ 99) (by positivity)] at eE'
  change |val (tqEF l) - _| ≤ _ at eE'
  obtain ⟨g1, g2⟩ := abs_le.1 eE'
  have h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 100 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-900 : ℤ) ≤ -7)).trans (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ (1001 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have h3 := abs_nonneg (val l)
  refine nbr_abg (B := |val l|) fT fT fl fE (h1.trans (by linarith only [t0])) (by linarith only [t0])
    (t1.trans h2) le_rfl (by linarith only [l2, t0]) ?_ hV ?_
  · norm_num at g2 ⊢; linarith only [g2, l2, t0, h3]
  · norm_num at g1 ⊢; linarith only [g1, t1, h3]

/-- **`tanh_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem tanhInQFn_spec {T : List (BitVec 64)} (hT : tqTabOK T = true) {slow : Fn1DI}
    (hS : TanhSpec64In slow.run) (slowName name : String) :
    TanhSpec64In (tanhInQFn T slow slowName name).run := by
  rw [funext (tanhInQFn_run T slow slowName name)]
  obtain ⟨hin, hinf, hninf, hnan, h0⟩ := hS
  obtain ⟨wL, wH⟩ := wordAbs_tq
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16) →
      tanhInQF T slow.run x = slow.run x :=
    fun x hx => (quickShell_ge (by decide) (by decide) (by decide) wL wH _ _ x).resolve_left
      fun h => absurd h.2.1 (not_le.2 (hx h.1))
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · unfold tanhInQF
    rcases quickShell_ge (lo := wQuickLoT) (by decide) (by decide) (by decide) wL wH
      (fun x => nbrSelS (tanhInE T x) (slow.run x)) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact nbrSelS_enclX (tanhIn_fast hT hx hxl hxa) (hin x hx)
    · rw [he]; exact hin x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => by rw [h, abs_zero]; norm_num)]; exact h0 x hx h

end Mathri.Sinh
