/-
A first stage without FMA for the correctly rounded binary64 `tanh`, on the kernel of `p0` and `_in`
(`Mathri.Sinh.tqKerNIR`):

    if 1/16 ≤ |x| < 20
      Ts + l ≈ tanh x               within 2.7·2^-53·|l| + H', H' = 2^-100 below 4, 11·2^-64 from 4 up
      E = |l|·0x1.6p-52 + (|x| < 4 ? 2^-98 : 0x1.7p-61)
      y = Ts + l;  d = (Ts - y) + l                                       exact
      if |y| - (|d| + E) = |y| then y else slow(x)
    else slow(x)

`slow` is a whole correctly rounded program, called cold when the test fails. No axiom of its own.
-/
module

public import Mathri.Promise.Far
public import Mathri.Sinh.F64.IN.TanhQuick
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Err
import Mathri.Sinh.F64.CR.TanhQuickTest

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2.75·2^-53`. -/
def tqNWE : Nat := 0x3cb6000000000000

/-- The half width of the rounding test. -/
def tqNE (x l : Binary64) : Binary64 := tqAbs l * d64 tqNWE + tqHF false x

/-- The Lean model. -/
def tqNF (T : List (BitVec 64)) (slow : Binary64 → Binary64) : Binary64 → Binary64 :=
  quickShellF wQuickLoT wWideHiT
    (fun x => tqEndE (tqNE x (tqLN T x)) (a64Sgn (tqTabF T x 0#64) x) (tqLN T x) (slow x)) slow

/-- The program. -/
def tqNFn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoT wWideHiT (tqKerNIR T
    -- y: [y, Ts, l, …, x]
    (.let_ "y" (.add64 (v# 0) (v# 1))
    -- d: [d, y, Ts, l, …, x]
    (.note (.rem "rounding test: d = error of y (exact), E the error bound; else the slow path") <|
    .let_ "d" (.add64 (.sub64 (v# 1) (v# 0)) (v# 2))
    -- E: [E, d, y, Ts, l, …, x]
    (.let_ "E" (.add64 (.mul64 (tqAbsIR (v# 3)) (.f64 tqNWE)) (tqHIR false (v# 17)))
    -- ay: [ay, E, d, y, Ts, l, …, x]
    (.let_ "ay" (tqAbsIR (v# 2))
      (.ite (.eq (.bits64 (.sub64 (v# 0) (.add64 (tqAbsIR (v# 2)) (v# 1)))) (.bits64 (v# 0)))
        (v# 3)
        (slow.cold slowName (v# 19))))))))
    (slow.far slowName (v# 0))⟩

theorem tqNFn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (tqNFn T slow slowName name).run x = tqNF T slow.run x := by
  unfold tqNFn tqKerNIR quickShellIR tqNF quickShellF Fn1D.cold Fn1D.far Fn1D.run Exp.eval
  simp only [Exp.evalP, tqHIR_eval, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq]
  rfl

/-- **The first stage** on its range. -/
theorem tqNFast_spec {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true)
    {x z : Binary64} (hx : Fin64 x) (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 20)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt (Real.tanh (val x))) :
    Fin64 (tqEndE (tqNE x (tqLN T x)) (a64Sgn (tqTabF T x 0#64) x) (tqLN T x) z) ∧
      val (tqEndE (tqNE x (tqLN T x)) (a64Sgn (tqTabF T x 0#64) x) (tqLN T x) z) =
        Model.roundAt fmt (Real.tanh (val x)) := by
  obtain ⟨H, ε, fH, vH, fT, fl, t0, t1, l1, hV, -, hH, hH1, hHT⟩ := tanhIn_ker false hT hTB hx h1 h2
  change Fin64 (tqLN T x) at fl
  change |val (tqLN T x)| ≤ _ at l1
  change |val (a64Sgn (tqTabF T x 0#64) x) + val (tqLN T x) - Real.tanh (val x)| ≤
    1 / 9007199254740992 * (27 / 10) * |val (tqLN T x)| + ε at hV
  obtain ⟨fG, vG⟩ := of_decodes (w := tqNWE) (q := 11 / 2 ^ 55) (by decide +kernel)
  push_cast at vG
  obtain ⟨fal, val_al⟩ := tqAbs_spec fl
  unfold tqNE
  set l := tqLN T x
  set Ts := a64Sgn (tqTabF T x 0#64) x
  have al : |val (tqAbs l)| ≤ 35 / 1000 := by rw [val_al, abs_abs]; exact l1
  have hH0 : 0 ≤ H := le_trans (by positivity) hH1
  have h3 := abs_nonneg (val l)
  have bG : |val (d64 tqNWE)| ≤ 11 / 2 ^ 55 := by rw [vG, abs_of_pos (by positivity)]
  have bH : H ≤ 1 / 2 ^ 60 := by norm_num at hHT ⊢; linarith only [hHT, t1]
  have aH : |val (tqHF false x)| ≤ 1 / 2 ^ 60 := by rw [vH, abs_of_nonneg hH0]; exact bH
  obtain ⟨fp, -, -⟩ := rn_mul fal fG al bG (by norm_num)
  have ep := rnd_lt 56 (by norm_num) ((pm al bG).trans (by norm_num))
  rw [← mul_val fp, vG, val_al] at ep
  have hp : |val (tqAbs l * d64 tqNWE)| ≤ 82 / 100 / 2 ^ 56 := by
    have := abs_le_of_sub ep
    rw [abs_of_nonneg (a := |val l| * (11 / 2 ^ 55)) (by positivity)] at this
    norm_num at this ⊢; linarith only [this, l1]
  obtain ⟨fE, -, -⟩ := rn_add fp fH hp aH (by norm_num)
  have eE := rnd_lt 56 (by norm_num) (show |val (tqAbs l * d64 tqNWE) + val (tqHF false x)| ≤ 1 / 2 ^ 56 from
    (abs_add_le _ _).trans ((add_le_add hp aH).trans (by norm_num)))
  rw [← add_val fE, vH] at eE
  refine tqEndE_spec fT fl fE t0 t1 l1 ?_ ?_ hz
  · have h1 := abs_le_of_sub eE
    have h2 := abs_add_le (val (tqAbs l * d64 tqNWE)) H
    rw [abs_of_nonneg hH0] at h2
    norm_num at h1 h2 hp bH ⊢; linarith only [h1, h2, hp, bH]
  · have h1 := (abs_le.1 eE).1
    have h2 := (abs_le.1 ep).1
    norm_num at hV h1 h2 hH hH1 ⊢; linarith only [hV, h1, h2, h3, hH, hH1]

/-- **`tanh` in two stages is correctly rounded**, given a correctly rounded second stage. -/
theorem tqNFn_spec {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true) {slow : Fn1D}
    (hS : TanhSpec64CR slow.run) (slowName name : String) :
    TanhSpec64CR (tqNFn T slow slowName name).run := by
  rw [funext (tqNFn_run T slow slowName name)]
  obtain ⟨hcr, hinf, hninf, hnan, h0⟩ := hS
  have wL : wordAbs wQuickLoT.toNat = 1 / 16 := by
    rw [show wQuickLoT.toNat = 0x3fb0000000000000 from rfl]; unfold wordAbs; norm_num
  have wH : wordAbs wWideHiT.toNat = 20 := by
    rw [show wWideHiT.toNat = 0x4034000000000000 from rfl]; unfold wordAbs; norm_num
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16 ∨ 20 ≤ |val x|) →
      tqNF T slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · unfold tqNF
    rcases quickShell_ge (lo := wQuickLoT) (by decide) (by decide) (by decide) wL wH
      (fun x => tqEndE (tqNE x (tqLN T x)) (a64Sgn (tqTabF T x 0#64) x) (tqLN T x) (slow.run x))
      slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact tqNFast_spec hT hTB hx hxl hxa (hcr x hx)
    · rw [he]; exact hcr x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

end Mathri.Sinh
