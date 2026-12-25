/-
The binary64 `tanh_in` with a fast path: the kernel of the first stage of `mathri_tanh_cr`
(`Mathri.Sinh.tqKerIR`) on the whole table, `Ts + l` within `1.45·2^-53·|l| + 2^-101` of `tanh x`
(`10·2^-64` for `2^-101` from 4 up), and the neighbour test with that error (`Mathri.F64.nbr_abg`):

    if 1/16 ≤ |x| < 20
      E = fma(|l|, 0x1.4p-52, |x| < 4 ? 2^-99 : 0x1.5p-61)   without FMA 0x1.ep-52, 2^-98, 0x1.7p-61
      w = half a unit of Ts, less E
      lo = Ts + (l - w);  hi = Ts + (l + w)
      [lo, hi] if they are adjacent in one binade, else slow(x)
    else slow(x)

`slow` is a whole `tanh_in`. The fast path needs no axiom.
-/
module

public import Mathri.Promise.Far
public import Mathri.F64.NbrG
public import Mathri.Sinh.F64.TanhSel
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
import Mathri.Sinh.F64.CR.TanhQuickB
import Mathri.Sinh.F64.CR.TanhQuickTest
import Mathri.Sinh.F64.P0.TanhQuick

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `2.5·2^-53`, `2^-99` and `10.5·2^-64`; without FMA `3.75·2^-53`, `2^-98` and `11.5·2^-64`. -/
def tqWG (f : Bool) : Nat := if f then 0x3cb4000000000000 else 0x3cbe000000000000
def tqWH (f : Bool) : Nat := if f then 0x39c0000000000000 else 0x39d0000000000000
def tqWI (f : Bool) : Nat := if f then 0x3c25000000000000 else 0x3c27000000000000

/-- `H`. -/
def tqHF (f : Bool) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wQuickHiT.toNat then d64 (tqWH f) else d64 (tqWI f)

/-- The error bound. -/
def tqEF (f : Bool) (x l : Binary64) : Binary64 :=
  if f then ExecFloat.Binary.fma (tqAbs l) (d64 (tqWG f)) (tqHF f x)
  else tqAbs l * d64 (tqWG f) + tqHF f x

/-- The ends. -/
def tanhInE (f : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  nbrABG (a64Sgn (tqTabF T x 0#64) x) (a64Sgn (tqTabF T x 0#64) x) (tqL f T x) (tqEF f x (tqL f T x))

/-- The Lean model. -/
def tanhInQF (f : Bool) (T : List (BitVec 64)) (slow : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wQuickLoT wWideHiT (fun x => nbrSelS (tanhInE f T x) (slow x)) slow

/-- `H` in MathriIR. -/
def tqHIR (f : Bool) {Γ : List Ty} (x : Exp Γ .f64) : Exp Γ .f64 :=
  .ite (.ult (.and (.bits64 x) (.word 0x7fffffffffffffff#64)) (.word wQuickHiT)) (.f64 (tqWH f)) (.f64 (tqWI f))

/-- The program. -/
def tanhInQFn (f : Bool) (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, quickShellIR wQuickLoT wWideHiT
    (tqIR f T
      -- E: [E, Ts, l, …, x]
      (.note (.rem "E: the error bound of Ts + l; the ends, unless Ts + l is too near a double") <|
      .let_ "E" (if f then .fma64 (tqAbsIR (v# 1)) (.f64 (tqWG f)) (tqHIR f (v# 15))
          else .add64 (.mul64 (tqAbsIR (v# 1)) (.f64 (tqWG f))) (tqHIR f (v# 15)))
        (nbrABGIR (.succ .zero) (.succ .zero) (.succ (.succ .zero)) .zero
          (slow.cold slowName (v# 19)))))
    (slow.far slowName (v# 0))⟩

theorem tqHIR_eval (f : Bool) {Γ : List Ty} (x : Exp Γ .f64) (pool) (ρ : Env Γ) :
    (tqHIR f x).evalP pool ρ = tqHF f (x.evalP pool ρ) := by
  unfold tqHIR tqHF
  simp only [Exp.evalP]
  by_cases h : (absW (x.evalP pool ρ)).toNat < wQuickHiT.toNat
  · rw [ite_eq_left h]; exact ite_eq_left (decide_eq_true h)
  · rw [ite_eq_right h]; exact ite_eq_right (fun h' => h (of_decide_eq_true h'))

private theorem tanhInQFn_run_true (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (tanhInQFn true T slow slowName name).run x = tanhInQF true T slow.run x := by
  unfold tanhInQFn quickShellIR tqIR tqKerIR tqKerNIR tanhInQF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, tqHIR_eval, Env.get, decide_eq_true_eq, ite_true]
  by_cases h : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
      wQuickLoT).toNat < (wWideHiT - wQuickLoT).toNat
  · simp only [h, ite_true]
    rw [nbrABGIR_eval (z := slow.run x) _ _ _ _ _ (fun a b c => rfl)]
    simp only [Env.get]
    rfl
  · simp only [h, ite_false]
    rfl

private theorem tanhInQFn_run_false (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (tanhInQFn false T slow slowName name).run x = tanhInQF false T slow.run x := by
  unfold tanhInQFn quickShellIR tqIR tqKerIR tqKerNIR tanhInQF quickShellF Fn1DI.run Exp.eval
  simp only [Exp.evalP, tqHIR_eval, Env.get, decide_eq_true_eq, Bool.false_eq_true, ite_false]
  by_cases h : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64) -
      wQuickLoT).toNat < (wWideHiT - wQuickLoT).toNat
  · simp only [h, ite_true]
    rw [nbrABGIR_eval (z := slow.run x) _ _ _ _ _ (fun a b c => rfl)]
    simp only [Env.get]
    rfl
  · simp only [h, ite_false]
    rfl

theorem tanhInQFn_run (f : Bool) (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (tanhInQFn f T slow slowName name).run x = tanhInQF f T slow.run x := by
  cases f
  · exact tanhInQFn_run_false T slow slowName name x
  · exact tanhInQFn_run_true T slow slowName name x

/-- The kernel on both ranges, with the constant `H` of the bound and the error `ε` past `|l|`. -/
theorem tanhIn_ker (f : Bool) {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true)
    {x : Binary64} (hx : Fin64 x) (hxl : 1 / 16 ≤ |val x|) (hxa : |val x| < 20) : ∃ H ε : ℝ,
    Fin64 (tqHF f x) ∧ val (tqHF f x) = H ∧
    Fin64 (a64Sgn (tqTabF T x 0#64) x) ∧ Fin64 (tqL f T x) ∧
    1 / 20 ≤ |val (a64Sgn (tqTabF T x 0#64) x)| ∧ |val (a64Sgn (tqTabF T x 0#64) x)| ≤ 1 ∧
    |val (tqL f T x)| ≤ 35 / 1000 ∧
    |val (a64Sgn (tqTabF T x 0#64) x) + val (tqL f T x) - Real.tanh (val x)| ≤
      1 / 9007199254740992 * tqC f * |val (tqL f T x)| + ε ∧
    |val (tqL f T x)| ≤ |val (a64Sgn (tqTabF T x 0#64) x)| / 49 ∧ ε + 1 / 2 ^ 100 ≤ H * (99 / 100) ∧
    1 / 2 ^ 99 ≤ H ∧ H ≤ |val (a64Sgn (tqTabF T x 0#64) x)| / 2 ^ 60 := by
  have w4 : wQuickHiT.toNat = 0x4010000000000000 := rfl
  have hc := (word_cmp hx (c := wQuickHiT.toNat) (by rw [w4]; norm_num))
  unfold tqHF
  rw [sp64_absW]
  rcases lt_or_ge |val x| 4 with h | h
  · have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wQuickHiT.toNat := by
      by_contra hn
      have := word_ge hx (by rw [w4]; norm_num) hn
      rw [wordAbs_tq.2] at this; exact absurd h (not_lt.2 this)
    obtain ⟨fT, fl, t0, t1, l1, hV, l2⟩ := tqV4 f hT hx hxl h
    simp only [hw, ite_true]
    cases f with
    | true =>
      obtain ⟨fH, vH⟩ := of_decodes (w := tqWH true) (q := 1 / 2 ^ 99) (by decide +kernel)
      push_cast at vH
      exact ⟨_, _, fH, vH, fT, fl, t0, t1, l1, hV, l2, by unfold tqH4; norm_num, by norm_num,
        by norm_num; linarith only [t0]⟩
    | false =>
      obtain ⟨fH, vH⟩ := of_decodes (w := tqWH false) (q := 1 / 2 ^ 98) (by decide +kernel)
      push_cast at vH
      exact ⟨_, _, fH, vH, fT, fl, t0, t1, l1, hV, l2, by unfold tqH4; norm_num, by norm_num,
        by norm_num; linarith only [t0]⟩
  · have hw : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < wQuickHiT.toNat := by
      intro hn
      have := hc.1 hn
      rw [wordAbs_tq.2] at this; exact absurd this (not_lt.2 h)
    obtain ⟨fT, fl, t0, t1, l1, hV⟩ := tqV20 f hT hTB hx h hxa
    simp only [hw, ite_false]
    cases f with
    | true =>
      obtain ⟨fI, vI⟩ := of_decodes (w := tqWI true) (q := 21 / 2 ^ 65) (by decide +kernel)
      push_cast at vI
      exact ⟨_, _, fI, vI, fT, fl, by linarith only [t0], t1, l1.trans (by norm_num), hV,
        l1.trans (by linarith only [t0]), by unfold tqH20; norm_num, by norm_num,
        by norm_num; linarith only [t0]⟩
    | false =>
      obtain ⟨fI, vI⟩ := of_decodes (w := tqWI false) (q := 23 / 2 ^ 65) (by decide +kernel)
      push_cast at vI
      exact ⟨_, _, fI, vI, fT, fl, by linarith only [t0], t1, l1.trans (by norm_num), hV,
        l1.trans (by linarith only [t0]), by unfold tqH20; norm_num, by norm_num,
        by norm_num; linarith only [t0]⟩

private theorem tanhIn_fast (f : Bool) {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true)
    {x : Binary64} (hx : Fin64 x) (hxl : 1 / 16 ≤ |val x|) (hxa : |val x| < 20) :
    nbrOKS (tanhInE f T x).1 (tanhInE f T x).2 →
      EnclX (tanhInE f T x).1 (tanhInE f T x).2 (Real.tanh (val x)) := by
  obtain ⟨H, ε, fH, vH, fT, fl, t0, t1, l1, hV, l2, hH, hH1, hHT⟩ :=
    tanhIn_ker f hT hTB hx hxl hxa
  have hH0 : 0 ≤ H := le_trans (by positivity) hH1
  unfold tanhInE
  set a := a64Sgn (tqTabF T x 0#64) x
  set l := tqL f T x
  obtain ⟨fal, val_al⟩ := tqAbs_spec fl
  have aH : |val (tqHF f x)| ≤ 1 := by
    rw [vH, abs_of_nonneg hH0]; norm_num at hHT ⊢; linarith only [hHT, t1]
  have al : |val (tqAbs l)| ≤ 35 / 1000 := by rw [val_al, abs_abs]; exact l1
  have h3 := abs_nonneg (val l)
  -- `E`
  obtain ⟨γ, hγ, fE, eE⟩ : ∃ γ : ℝ, ((tqC f = 145 / 100 ∧ γ = 5 / 2) ∨ (tqC f = 27 / 10 ∧ γ = 15 / 4)) ∧
      Fin64 (tqEF f x l) ∧ |val (tqEF f x l) - (|val l| * (γ / 2 ^ 53) + H)| ≤
        1 / 2 ^ 52 * (|val l| * (γ / 2 ^ 53) + H) + 1 / 2 ^ 198 := by
    cases f with
    | true =>
      obtain ⟨fG, vG⟩ := of_decodes (w := tqWG true) (q := 5 / 2 ^ 54) (by decide +kernel)
      push_cast at vG
      obtain ⟨fE, eE, -⟩ := rn_fma fal fG fH al (by rw [vG]; norm_num [abs_of_pos] : _ ≤ (1 : ℝ)) aH (by norm_num)
      have eE' := weaken_η eE
      rw [vG, vH, val_al, abs_of_nonneg (a := |val l| * (5 / 2 ^ 54) + H) (by positivity)] at eE'
      refine ⟨5 / 2, .inl ⟨rfl, rfl⟩, fE, ?_⟩
      rw [show (5 / 2 : ℝ) / 2 ^ 53 = 5 / 2 ^ 54 by norm_num]
      refine le_trans eE' ?_
      norm_num; linarith only [h3, hH0]
    | false =>
      obtain ⟨fG, vG⟩ := of_decodes (w := tqWG false) (q := 15 / 2 ^ 55) (by decide +kernel)
      push_cast at vG
      obtain ⟨fp, ep, -⟩ := rn_mul fal fG al (by rw [vG]; norm_num [abs_of_pos] : _ ≤ (1 : ℝ)) (by norm_num)
      have ep' := weaken_η ep
      rw [vG, val_al, abs_of_nonneg (a := |val l| * (15 / 2 ^ 55)) (by positivity)] at ep'
      have hp : |val (tqAbs l * d64 (tqWG false))| ≤ 1 := by
        have := abs_le_of_sub ep'
        rw [abs_of_nonneg (a := |val l| * (15 / 2 ^ 55)) (by positivity)] at this
        norm_num at this ⊢; linarith only [this, l1]
      obtain ⟨fE, eE, -⟩ := rn_add fp fH hp aH (by norm_num)
      have eE' := weaken_η eE
      refine ⟨15 / 4, .inr ⟨rfl, rfl⟩, fE, ?_⟩
      change |val (tqAbs l * d64 (tqWG false) + tqHF false x) - _| ≤ _
      rw [show (15 / 4 : ℝ) / 2 ^ 53 = 15 / 2 ^ 55 by norm_num]
      rw [vH] at eE'
      have b1 := abs_add_le (val (tqAbs l * d64 (tqWG false) + tqHF false x) -
        (val (tqAbs l * d64 (tqWG false)) + H)) (val (tqAbs l * d64 (tqWG false)) - |val l| * (15 / 2 ^ 55))
      rw [show val (tqAbs l * d64 (tqWG false) + tqHF false x) - (val (tqAbs l * d64 (tqWG false)) + H) +
        (val (tqAbs l * d64 (tqWG false)) - |val l| * (15 / 2 ^ 55)) =
        val (tqAbs l * d64 (tqWG false) + tqHF false x) - (|val l| * (15 / 2 ^ 55) + H) by ring] at b1
      have b2 := abs_add_le (val (tqAbs l * d64 (tqWG false))) H
      have b3 := abs_le_of_sub ep'
      rw [abs_of_nonneg (a := |val l| * (15 / 2 ^ 55)) (by positivity)] at b3
      rw [abs_of_nonneg hH0] at b2
      norm_num at b1 b3 ep' eE' hH1 ⊢; linarith only [b1, b2, b3, ep', eE', h3, l1, hH0, hH1]
  obtain ⟨g1, g2⟩ := abs_le.1 eE
  have h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 100 :=
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-900 : ℤ) ≤ -7)).trans (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ (1001 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  refine nbr_abg (B := |val l|) fT fT fl fE (h1.trans (by linarith only [t0])) (by linarith only [t0])
    (t1.trans h2) le_rfl (by linarith only [l2, t0]) ?_ hV ?_
  · rcases hγ with ⟨-, hγ⟩ | ⟨-, hγ⟩ <;> rw [hγ] at g2 <;> norm_num at g2 hHT ⊢ <;>
      linarith only [g2, l2, t0, h3, hHT, hH0]
  · rcases hγ with ⟨hc, hγ⟩ | ⟨hc, hγ⟩ <;> rw [hc] <;> rw [hγ] at g1 <;> norm_num at g1 hH hH1 ⊢ <;>
      linarith only [g1, t1, h3, hH, hH1]

/-- **`tanh_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem tanhInQFn_spec (f : Bool) {T : List (BitVec 64)} (hT : tqTabOK T = true) (hTB : tqTabBOK T = true) {slow : Fn1DI}
    (hS : TanhSpec64In slow.run) (slowName name : String) :
    TanhSpec64In (tanhInQFn f T slow slowName name).run := by
  rw [funext (tanhInQFn_run f T slow slowName name)]
  obtain ⟨hin, hinf, hninf, hnan, h0⟩ := hS
  obtain ⟨wL, wH⟩ := wordAbs_tqW
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16) →
      tanhInQF f T slow.run x = slow.run x :=
    fun x hx => (quickShell_ge (by decide) (by decide) (by decide) wL wH _ _ x).resolve_left
      fun h => absurd h.2.1 (not_le.2 (hx h.1))
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · unfold tanhInQF
    rcases quickShell_ge (lo := wQuickLoT) (by decide) (by decide) (by decide) wL wH
      (fun x => nbrSelS (tanhInE f T x) (slow.run x)) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact nbrSelS_enclX (tanhIn_fast f hT hTB hx hxl hxa) (hin x hx)
    · rw [he]; exact hin x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => by rw [h, abs_zero]; norm_num)]; exact h0 x hx h

end Mathri.Sinh
