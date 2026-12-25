/-
The binary64 `sinh_in` and `cosh_in` with a fast path: the kernel of the first stages of
`mathri_sinh_cr` and `mathri_cosh_cr` on the whole range (`Mathri.Sinh.wideKerIR`), `h + l` within
`4.83·2^-63·cosh x` (without FMA 5.56) of `sinh |x|` or `cosh x`, and the neighbour test:

    sinh, 1/16 ≤ |x| < 620:    h, l with the sign of x
                               w = half a unit of h, less S·G, S ≈ cosh x  (`Mathri.F64.nbr_abg`)
                               G = 0x1.64p-61 (without FMA 0x1.ap-61)
    cosh, 2^-26 ≤ |x| < 620:   w = half a unit of S, less 6/512 of it (without FMA 7/512)  (`Mathri.F64.nbr_ab`)
          |x| < 2^-26:         [1, 1⁺], and [1, 1] at ±0
      lo = h + (l - w);  hi = h + (l + w)
      [lo, hi] if they are adjacent in one binade, else slow(x)
    slow(x) elsewhere

For `sinh` the error is up to 16 times as large against the result, near `1/16`, as at the other
end, so its share of the unit is computed for each input. `slow` is a whole interval program. The
fast path needs no axiom.
-/
module

public import Mathri.Promise.Far
public import Mathri.F64.NbrG
public import Mathri.F64.NbrIR
public import Mathri.F64.EndsSIR
public import Mathri.F64.Word
public import Mathri.Sinh.F64.P0.Hyp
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
import Mathri.F64.Class
import Mathri.F64.EFT
import Mathri.Sinh.F64.CR.HypQuick
import Mathri.Sinh.F64.CR.HypQuickRel
import Mathri.Sinh.F64.IN.Tiny
import Mathri.Sinh.F64.Wide

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats

set_option exponentiation.threshold 2000

/-- `53·2^52 + δ·2^53` for `δ = 6/512`, without FMA `7/512`. -/
def wNbrC (f : Bool) : BitVec 64 := if f then 0x0350600000000000#64 else 0x0350700000000000#64

/-- The ends of `sinh` by the kernel. -/
def sinhInEnds (f : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  nbrABG (a64Sgn (wSh f T (absF64 x)) x) (a64Sgn (wSh f T (absF64 x)) x)
    (a64Sgn (wSl f T (absF64 x)) x) (wHS f T (absF64 x) * d64 (wGW f))

/-- The ends of `cosh` by the kernel. -/
def coshInEnds (f : Bool) (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 :=
  nbrAB (wNbrC f) (wHS f T (absF64 x)) (wHS f T (absF64 x)) (wCl f T (absF64 x))

/-- The Lean model of `sinh_in`. -/
def sinhInQF (f : Bool) (T : List (BitVec 64)) (slow : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wQuickLoS wWideHi (fun x => nbrSelS (sinhInEnds f T x) (slow x)) slow

/-- `[1, 1⁺]`, or `[1, 1]` at `±0`. -/
def coshLowEnds (x : Binary64) : Binary64 × Binary64 :=
  endsSF (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) (absW x)

/-- The test for the tiny arguments of `cosh`. -/
def coshLowF {α : Type} (tiny slow : Binary64 → α) (x : Binary64) : α :=
  if (absW x).toNat < wQuickLoC.toNat then tiny x else slow x

/-- The Lean model of `cosh_in`. -/
def coshInQF (f : Bool) (T : List (BitVec 64)) (slow : Binary64 → Binary64 × Binary64) :
    Binary64 → Binary64 × Binary64 :=
  quickShellF wQuickLoC wWideHi (fun x => nbrSelS (coshInEnds f T x) (slow x))
    (coshLowF coshLowEnds slow)

/-- `sinh_in`. -/
def sinhInQFn (f : Bool) (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, quickShellIR wQuickLoS wWideHi
    (.let_ "l" (absIR64 (v# 0)) (wKerIR f true T
      -- h': [h', l, h, S, …, x]
      (.note (.rem "the sign of x to h and l; then the ends, unless h + l is too near a double") <|
      .let_ "hp" (.ofBits64 (.xor (.bits64 (v# 1)) (.and (.bits64 (v# 20)) (.word wSgn64))))
      -- l': [l', h', l, h, S, …, x]
      (.let_ "lp" (.ofBits64 (.xor (.bits64 (v# 1)) (.and (.bits64 (v# 21)) (.word wSgn64))))
      -- g: [g, l', h', l, h, S, …, x]
      (.let_ "g" (.mul64 (v# 4) (.f64 (wGW f)))
        (nbrABGIR (.succ (.succ .zero)) (.succ (.succ .zero)) (.succ .zero) .zero
          (slow.cold slowName (v# 26))))))))
    (slow.far slowName (v# 0))⟩

/-- `cosh_in`. -/
def coshInQFn (f : Bool) (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) : Fn1DI :=
  ⟨name, quickShellIR wQuickLoC wWideHi
    (.note (.rem "the ends of h + l, unless it is too near a double") <| .let_ "a" (absIR64 (v# 0)) (wKerIR f false T
      (nbrABIR (wNbrC f) (.succ .zero) (.succ .zero) .zero (slow.cold slowName (v# 23)))))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wQuickLoC))
      (.note (.rem "tiny |x|: cosh x lies just above 1") <| .let_ "one" (.ofBits64 (.word 0x3ff0000000000000#64))
        (.let_ "ax" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) endsSIR))
      (slow.far slowName (v# 0)))⟩

theorem sinhInQFn_run (f : Bool) (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (sinhInQFn f T slow slowName name).run x = sinhInQF f T slow.run x := by
  unfold sinhInQFn quickShellIR wKerIR wideKerIR wideKerNIR quickTabIR sinhInQF quickShellF Fn1DI.run
    Exp.eval
  cases f <;>
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, ite_true, Bool.false_eq_true, ite_false]
    split_ifs
    · rw [nbrABGIR_eval (z := slow.run x) _ _ _ _ _ (fun a b c => rfl)]
      rfl
    · rfl

theorem coshInQFn_run (f : Bool) (T : List (BitVec 64)) (slow : Fn1DI) (slowName name : String) (x : Binary64) :
    (coshInQFn f T slow slowName name).run x = coshInQF f T slow.run x := by
  unfold coshInQFn quickShellIR wKerIR wideKerIR wideKerNIR quickTabIR coshInQF coshLowF quickShellF
    Fn1DI.run Exp.eval
  cases f <;>
  · simp only [Exp.evalP, Env.get, decide_eq_true_eq, Bool.false_eq_true, ite_false, ite_true]
    split_ifs
    · rw [nbrABIR_eval (z := slow.run x) _ _ _ _ _ (fun a b c => rfl)]
      rfl
    · rw [endsSIR_eval]; rfl
    · rfl

private theorem two_1001 : (2 : ℝ) ^ 984 ≤ 2 ^ (1001 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem two_1023 : (2 : ℝ) ^ 984 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem two_m900 : (2 : ℝ) ^ (-900 : ℤ) ≤ 1 / 100 := by
  have h : (2 : ℝ) ^ (-900 : ℤ) ≤ 2 ^ (-7 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  exact h.trans (by norm_num)

private theorem p984 : (2 : ℝ) ^ 984 = 2 * 2 ^ 983 := by rw [← pow_succ']

/-- `S` against `cosh x`. -/
private theorem wideS {S l C : ℝ} (hl : |l| ≤ 70 / 10 ^ 5 * C) (hV : |S + l - C| ≤ 556 / 100 / 2 ^ 63 * C) :
    9992 / 10 ^ 4 * C ≤ S ∧ S ≤ 10008 / 10 ^ 4 * C := by
  obtain ⟨a1, a2⟩ := abs_le.1 hl
  obtain ⟨b1, b2⟩ := abs_le.1 hV
  norm_num at a1 a2 b1 b2 ⊢
  constructor <;> linarith only [a1, a2, b1, b2]

private theorem sinhIn_fast (f : Bool) {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxl : 1 / 16 ≤ |val x|)
    (hxa : |val x| ≤ 620) :
    nbrOKS (sinhInEnds f T x).1 (sinhInEnds f T x).2 →
      EnclX (sinhInEnds f T x).1 (sinhInEnds f T x).2 (Real.sinh (val x)) := by
  obtain ⟨fa, va⟩ := wideAbs_spec hx
  change Fin64 (absF64 x) at fa
  change val (absF64 x) = |val x| at va
  have a0 : 0 ≤ val (absF64 x) := by rw [va]; exact abs_nonneg _
  have a1 : val (absF64 x) ≤ 620 := by rw [va]; exact hxa
  obtain ⟨fh, fl, ah, al, hV⟩ := wSinhV f hT hs fa a0 a1
  obtain ⟨fS, -, -, cl, cV⟩ := wCoshV f hT hs fa a0 a1
  rw [va, Real.cosh_abs] at ah al hV cl cV
  replace cV := cV.trans (wErr_mul f _)
  have hV5 := hV.trans (wErr_mul f _)
  have hC := Real.one_le_cosh (val x)
  have hb := cosh_wide hxa
  have hc := cosh_le_sinh hxl
  obtain ⟨S1, S2⟩ := wideS cl cV
  set C := Real.cosh (val x)
  unfold sinhInEnds
  set S := wHS f T (absF64 x)
  set h := wSh f T (absF64 x)
  set l := wSl f T (absF64 x)
  -- the bound of the error
  obtain ⟨γ, fG, vG, hγ⟩ : ∃ γ : ℝ, Fin64 (d64 (wGW f)) ∧ val (d64 (wGW f)) = γ / 2 ^ 67 ∧
      ((wErr f = 483 / 100 ∧ γ = 89) ∨ (wErr f = 556 / 100 ∧ γ = 104)) := by
    cases f with
    | true =>
      obtain ⟨a, b⟩ := of_decodes (w := wQuickG) (q := 89 / 2 ^ 67) (by decide +kernel)
      exact ⟨89, a, b.trans (by push_cast; rfl), .inl ⟨rfl, rfl⟩⟩
    | false =>
      obtain ⟨a, b⟩ := of_decodes (w := 0x3c2a000000000000) (q := 104 / 2 ^ 67) (by decide +kernel)
      exact ⟨104, a, b.trans (by push_cast; rfl), .inr ⟨rfl, rfl⟩⟩
  have hγ0 : 0 ≤ γ := by rcases hγ with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h] <;> norm_num
  have hγ1 : γ ≤ 104 := by rcases hγ with ⟨-, h⟩ | ⟨-, h⟩ <;> rw [h]; norm_num
  have hSp : 0 ≤ val S := by linarith only [S1, hC]
  have hS0 : 0 ≤ val S * (γ / 2 ^ 67) := mul_nonneg hSp (by positivity)
  have hS104 : val S * (γ / 2 ^ 67) ≤ val S * (104 / 2 ^ 67) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hγ1 (by positivity)) hSp
  have fg : Fin64 (S * d64 (wGW f)) := mul_fin fS fG (by
    rw [vG, abs_of_nonneg hS0]
    refine hS104.trans (le_trans ?_ two_1023)
    rw [p984]; norm_num at S2 ⊢; linarith only [S2, hb, hC])
  have eg := weaken_η (roundAt_err (val S * val (d64 (wGW f))))
  rw [← mul_val fg, vG, abs_of_nonneg hS0] at eg
  obtain ⟨g1, g2⟩ := abs_le.1 eg
  -- the values with the sign of `x`
  obtain ⟨fh', hh'⟩ := sgn_val hx fh
  obtain ⟨fl', hl'⟩ := sgn_val hx fl
  obtain ⟨σ, hσ, e1, e2, e3⟩ : ∃ σ : ℝ, |σ| = 1 ∧ val (a64Sgn h x) = σ * val h ∧
      val (a64Sgn l x) = σ * val l ∧ Real.sinh (val x) = σ * Real.sinh |val x| := by
    rcases hh' with ⟨p, q⟩ | ⟨p, q⟩ <;> rcases hl' with ⟨p', q'⟩ | ⟨p', q'⟩
    · exact ⟨1, abs_one, by rw [q, one_mul], by rw [q', one_mul], by rw [abs_of_nonneg p, one_mul]⟩
    · exact absurd (le_antisymm p' p) (fun h0 => by rw [h0, abs_zero] at hxl; norm_num at hxl)
    · exact absurd (le_antisymm p p') (fun h0 => by rw [h0, abs_zero] at hxl; norm_num at hxl)
    · exact ⟨-1, by rw [abs_neg, abs_one], by rw [q]; ring, by rw [q']; ring, by
        rw [abs_of_nonpos p, Real.sinh_neg]; ring⟩
  have s1 : ∀ t : ℝ, |σ * t| = |t| := fun t => by rw [abs_mul, hσ, one_mul]
  have hh : C ≤ 1631 / 100 * |val h| := by
    have t1 := abs_sub_abs_le_abs_sub (Real.sinh |val x|) (val h)
    have t2 := abs_sub (val l) (val h + val l - Real.sinh |val x|)
    rw [show val l - (val h + val l - Real.sinh |val x|) = Real.sinh |val x| - val h by ring] at t2
    rw [← Real.abs_sinh, abs_abs] at t1
    rw [← Real.abs_sinh] at hV5 t2
    norm_num at al hV5 ⊢; linarith only [t1, t2, al, hV5, hc, hC]
  have t0 := two_m900
  refine nbr_abg (e := wErr f / 2 ^ 63 * C) (B := 70 / 10 ^ 5 * C) fh' fh' fl' fg ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [e1, s1]; exact t0.trans (by linarith only [hh, hC])
  · linarith only [abs_nonneg (val (a64Sgn h x))]
  · rw [e1, s1]; refine le_trans ?_ two_1001; rw [p984]; linarith only [ah, hb, hC]
  · rw [e2, s1]; exact al
  · rw [e1, s1]; linarith only [hh, hC]
  · rw [e1, s1]; norm_num at g2 hS104 ⊢; linarith only [g2, hS104, S2, hC, hh]
  · rw [e1, e2, e3, show σ * val h + σ * val l - σ * Real.sinh |val x| =
      σ * (val h + val l - Real.sinh |val x|) by ring, s1]; exact hV
  · rw [e1, s1]
    rcases hγ with ⟨hf, hg⟩ | ⟨hf, hg⟩ <;> rw [hf] <;> rw [hg] at g1 <;> norm_num at g1 ⊢ <;>
      linarith only [g1, S1, hC, ah]

private theorem coshIn_fast (f : Bool) {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 620) :
    nbrOKS (coshInEnds f T x).1 (coshInEnds f T x).2 →
      EnclX (coshInEnds f T x).1 (coshInEnds f T x).2 (Real.cosh (val x)) := by
  obtain ⟨fa, va⟩ := wideAbs_spec hx
  change Fin64 (absF64 x) at fa
  change val (absF64 x) = |val x| at va
  obtain ⟨fS, fl, -, al, hV⟩ := wCoshV f hT hs fa (by rw [va]; exact abs_nonneg _) (by rw [va]; exact hxa)
  rw [va, Real.cosh_abs] at al hV
  have hV5 := hV.trans (wErr_mul f _)
  have hC := Real.one_le_cosh (val x)
  have hb := cosh_wide hxa
  obtain ⟨S1, S2⟩ := wideS al hV5
  unfold coshInEnds
  set C := Real.cosh (val x)
  set S := wHS f T (absF64 x)
  have aS : |val S| = val S := abs_of_nonneg (by linarith only [S1, hC])
  have t0 := two_m900
  cases f with
  | true =>
    refine nbr_ab (D := 6 * 2 ^ 44) (ε := 484 / 100 / 2 ^ 63) (κ := 71 / 10 ^ 5) (by decide)
      (by norm_num) (by norm_num) fS fS fl ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_
    · rw [aS]; exact t0.trans (by linarith only [S1, hC])
    · linarith only [abs_nonneg (val S)]
    · rw [aS]; refine le_trans ?_ two_1001; rw [p984]; linarith only [S2, hb, hC]
    · rw [aS]; exact al.trans (by linarith only [S1, hC])
    · rw [aS]; exact hV.trans (by unfold wErr; norm_num; linarith only [S1, hC])
    · rw [aS]; norm_num; linarith only [S1, hC]
  | false =>
    refine nbr_ab (D := 7 * 2 ^ 44) (ε := 557 / 100 / 2 ^ 63) (κ := 71 / 10 ^ 5) (by decide)
      (by norm_num) (by norm_num) fS fS fl ?_ ?_ ?_ (by norm_num) ?_ ?_ ?_
    · rw [aS]; exact t0.trans (by linarith only [S1, hC])
    · linarith only [abs_nonneg (val S)]
    · rw [aS]; refine le_trans ?_ two_1001; rw [p984]; linarith only [S2, hb, hC]
    · rw [aS]; exact al.trans (by linarith only [S1, hC])
    · rw [aS]; exact hV.trans (by unfold wErr; norm_num; linarith only [S1, hC])
    · rw [aS]; norm_num; linarith only [S1, hC]

/-- **`sinh_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem sinhInQFn_spec (f : Bool) {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1DI} (hS : SinhSpec64In slow.run)
    (slowName name : String) : SinhSpec64In (sinhInQFn f T slow slowName name).run := by
  rw [funext (sinhInQFn_run f T slow slowName name)]
  obtain ⟨hin, hinf, hninf, hnan, h0⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16) →
      sinhInQF f T slow.run x = slow.run x :=
    fun x hx => (quickShell_ge (by decide) (by decide) (by decide) wordAbs_loS wordAbs_wide _ _
      x).resolve_left fun h => absurd h.2.1 (not_le.2 (hx h.1))
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · unfold sinhInQF
    rcases quickShell_ge (lo := wQuickLoS) (by decide) (by decide) (by decide) wordAbs_loS wordAbs_wide
      (fun x => nbrSelS (sinhInEnds f T x) (slow.run x)) slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact nbrSelS_enclX (sinhIn_fast f hT hs hx hxl hxa.le) (hin x hx)
    · rw [he]; exact hin x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => by rw [h, abs_zero]; norm_num)]; exact h0 x hx h

private theorem wordAbs_loC : wordAbs wQuickLoC.toNat = 1 / 2 ^ 26 := by
  change wordAbs 0x3e50000000000000 = 1 / 2 ^ 26; unfold wordAbs; norm_num

private theorem coshLow_ge {α : Type} (tiny slow : Binary64 → α) (x : Binary64) :
    Fin64 x ∧ |val x| < 1 / 2 ^ 26 ∧ coshLowF tiny slow x = tiny x ∨ coshLowF tiny slow x = slow x := by
  unfold coshLowF
  split_ifs with hw
  · rw [sp64_absW] at hw
    have e : wQuickLoC.toNat = 0x3e50000000000000 := rfl
    have hx : Fin64 x := fin_of_magword (by omega)
    have := (word_cmp hx (c := wQuickLoC.toNat) (by rw [e]; norm_num)).1 hw
    rw [wordAbs_loC] at this
    exact .inl ⟨hx, this, rfl⟩
  · exact .inr rfl

/-- **`cosh_in` with the fast path encloses strictly**, given a slow path that does. -/
theorem coshInQFn_spec (f : Bool) {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1DI} (hS : CoshSpec64In slow.run)
    (slowName name : String) : CoshSpec64In (coshInQFn f T slow slowName name).run := by
  rw [funext (coshInQFn_run f T slow slowName name)]
  obtain ⟨hin, hinf, hninf, hnan⟩ := hS
  have hslow : ∀ x : Binary64, ¬ Fin64 x → coshInQF f T slow.run x = slow.run x := fun x hx =>
    ((quickShell_ge (by decide) (by decide) (by decide) wordAbs_loC wordAbs_wide _ _
      x).resolve_left fun h => hx h.1).trans
      ((coshLow_ge coshLowEnds slow.run x).resolve_left fun h => hx h.1)
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · unfold coshInQF
    rcases quickShell_ge (lo := wQuickLoC) (by decide) (by decide) (by decide) wordAbs_loC wordAbs_wide
      (fun x => nbrSelS (coshInEnds f T x) (slow.run x)) (coshLowF coshLowEnds slow.run) x with
      ⟨-, -, hxa, he⟩ | he
    · rw [he]; exact nbrSelS_enclX (coshIn_fast f hT hs hx hxa.le) (hin x hx)
    · rw [he]
      rcases coshLow_ge coshLowEnds slow.run x with ⟨-, h, e⟩ | e
      · rw [e]; exact cosh_tiny_encl hx h
      · rw [e]; exact hin x hx
  · rw [hslow inf64 (by decide)]; exact hinf
  · rw [hslow ninf64 (by decide)]; exact hninf
  · rw [hslow x (not_fin_of_nan hx)]; exact hnan x hx

end Mathri.Sinh
