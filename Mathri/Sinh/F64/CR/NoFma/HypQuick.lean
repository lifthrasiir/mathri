/-
A first stage without FMA for the correctly rounded binary64 `sinh` and `cosh`, on the kernel of `p0`
and `_in` (`Mathri.Sinh.wideKerNIR`):

    sinh:  if 1/16 ≤ |x| < 620:  a = |x|, else slow(x)
    cosh:  if 2^-26 ≤ |x| < 620:  a = |x|, else slow(x)
      h + l ≈ sinh a or cosh a;  S ≈ cosh a       within 5.56·2^-63·cosh a
      g = S·0x1.ap-61
      if h + (l - g) = h + (l + g) then h + l (sinh: with the sign of x) else slow(x)

`slow` is a whole correctly rounded program, called cold when the test fails. No axiom of its own.
-/
module

public import Mathri.Sinh.F64.P0.Hyp
public import Mathri.Sinh.Spec
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.Class
import Mathri.F64.Err
import Mathri.Sinh.F64.CR.HypQuick
import Mathri.Sinh.F64.CR.HypQuickRel
import Mathri.Sinh.F64.Wide

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The models and the programs -/

/-- `y`, for `RN(h + l)`, when that passes the rounding test, else `z`. -/
def nfEndF (S h l y z : Binary64) : Binary64 :=
  let g := S * d64 (wGW false)
  if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l - g))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l + g))) then y else z

/-- `sinh`'s first stage. -/
def nfSinhF (T : List (BitVec 64)) (x z : Binary64) : Binary64 :=
  nfEndF (nfHS T (absF64 x)) (nfSh T (absF64 x)) (nfSl T (absF64 x))
    (a64Sgn (nfSh T (absF64 x) + nfSl T (absF64 x)) x) z

/-- `cosh`'s first stage. -/
def nfCoshF (T : List (BitVec 64)) (x z : Binary64) : Binary64 :=
  nfEndF (nfHS T (absF64 x)) (nfHS T (absF64 x)) (nfCl T (absF64 x))
    (nfHS T (absF64 x) + nfCl T (absF64 x)) z

/-- The test and the result, after the kernel. -/
def nfEndIR (sinh : Bool) (slow : Fn1D) (slowName : String) : Exp WideCtx .f64 :=
  -- g: [g, l, h, S, …, a, x]
  .note (.rem "rounding test on h + l, half width g; else the slow path") <|
  .let_ "g" (.mul64 (v# 2) (.f64 (wGW false)))
    (.ite (.eq (.bits64 (.add64 (v# 2) (.sub64 (v# 1) (v# 0))))
        (.bits64 (.add64 (v# 2) (.add64 (v# 1) (v# 0)))))
      (if sinh then .ofBits64 (.xor (.bits64 (.add64 (v# 2) (v# 1))) (.and (.bits64 (v# 21)) (.word wSgn64)))
        else .add64 (v# 2) (v# 1))
      (slow.cold slowName (v# 21)))

/-- `sinh`. -/
def nfSinhQFn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoS wWideHi
    (.let_ "a" (absIR64 (v# 0)) (wideKerNIR true T (nfEndIR true slow slowName)))
    (slow.far slowName (v# 0))⟩

/-- `cosh`. -/
def nfCoshQFn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wQuickLoC wWideHi
    (.let_ "a" (absIR64 (v# 0)) (wideKerNIR false T (nfEndIR false slow slowName)))
    (slow.far slowName (v# 0))⟩

theorem nfSinhQFn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (nfSinhQFn T slow slowName name).run x =
      quickShellF wQuickLoS wWideHi (fun x => nfSinhF T x (slow.run x)) slow.run x := by
  unfold nfSinhQFn nfEndIR wideKerNIR quickShellIR quickTabIR quickShellF Fn1D.far Fn1D.cold Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, ite_true]
  rfl

theorem nfCoshQFn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (nfCoshQFn T slow slowName name).run x =
      quickShellF wQuickLoC wWideHi (fun x => nfCoshF T x (slow.run x)) slow.run x := by
  unfold nfCoshQFn nfEndIR wideKerNIR quickShellIR quickTabIR quickShellF Fn1D.far Fn1D.cold Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, Bool.false_eq_true,
    ite_false]
  rfl

/-! ## The rounding test -/

private theorem p984 : (2 : ℝ) ^ 984 = 2 * 2 ^ 983 := by rw [← pow_succ']

private theorem two_1023 : (2 : ℝ) ^ 984 ≤ 2 ^ (1023 : ℤ) := by
  rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

private theorem rerr (v : ℝ) :
    |Model.roundAt fmt v - v| ≤ 1 / 9007199254740992 * |v| + 1 / 2 ^ 200 := weaken_η (roundAt_err v)

/-- The bounds of the test on real numbers: `m` and `p` are the rounded `l ∓ g`. -/
private theorem nfTest_real {C S h l g m p Y : ℝ} (hC : 1 ≤ C)
    (hS1 : 9992 / 10 ^ 4 * C ≤ S) (hS2 : S ≤ 10008 / 10 ^ 4 * C) (hl : |l| ≤ 70 / 10 ^ 5 * C)
    (hV : |h + l - Y| ≤ 5561 / 1000 / 2 ^ 63 * C)
    (eg : |g - S * (13 / 2 ^ 64)| ≤ 1 / 9007199254740992 * |S * (13 / 2 ^ 64)| + 1 / 2 ^ 200)
    (em : |m - (l - g)| ≤ 1 / 9007199254740992 * |l - g| + 1 / 2 ^ 200)
    (ep : |p - (l + g)| ≤ 1 / 9007199254740992 * |l + g| + 1 / 2 ^ 200) :
    (h + m ≤ h + l ∧ h + l ≤ h + p) ∧ (h + m ≤ Y ∧ Y ≤ h + p) ∧
      |g| ≤ 1 / 2 ^ 60 * C ∧ |m| ≤ 1 / 1000 * C ∧ |p| ≤ 1 / 1000 * C := by
  rw [abs_of_nonneg (a := S * (13 / 2 ^ 64)) (mul_nonneg (by linarith only [hS1, hC]) (by norm_num))] at eg
  obtain ⟨g1, g2⟩ := abs_le.1 eg
  have hg1 : 6494 / 1000 / 2 ^ 63 * C ≤ g := by norm_num at g1 ⊢; linarith only [g1, hS1, hC]
  have hg2 : g ≤ 6506 / 1000 / 2 ^ 63 * C := by norm_num at g2 ⊢; linarith only [g2, hS2, hC]
  have ag : |g| = g := abs_of_nonneg (le_trans (by positivity) hg1)
  have b1 := abs_sub l g
  have b2 := abs_add_le l g
  rw [ag] at b1 b2
  have hm : |m - (l - g)| ≤ 72 / 100 / 2 ^ 63 * C := by
    norm_num at em hg2 hl ⊢; linarith only [em, b1, hg2, hl, hC]
  have hp : |p - (l + g)| ≤ 72 / 100 / 2 ^ 63 * C := by
    norm_num at ep hg2 hl ⊢; linarith only [ep, b2, hg2, hl, hC]
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨V1, V2⟩ := abs_le.1 hV
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · norm_num at m2 hg1 ⊢; linarith only [m2, hg1, hC]
  · norm_num at p1 hg1 ⊢; linarith only [p1, hg1, hC]
  · norm_num at m2 hg1 V2 ⊢; linarith only [m2, hg1, V2, hC]
  · norm_num at p1 hg1 V1 ⊢; linarith only [p1, hg1, V1, hC]
  · rw [ag]; norm_num at hg2 ⊢; linarith only [hg2, hC]
  · have := abs_le_of_sub hm; norm_num at this hg2 hl ⊢; linarith only [this, b1, hg2, hl, hC]
  · have := abs_le_of_sub hp; norm_num at this hg2 hl ⊢; linarith only [this, b2, hg2, hl, hC]

/-- **The rounding test**: `h + l` rounds as `Y` when it passes. -/
private theorem nfTest_spec {S h l : Binary64} {C Y : ℝ} (fS : Fin64 S) (fh : Fin64 h) (fl : Fin64 l)
    (hC : 1 ≤ C) (hb : C ≤ 2 ^ 983) (hS1 : 9992 / 10 ^ 4 * C ≤ val S) (hS2 : val S ≤ 10008 / 10 ^ 4 * C)
    (ah : |val h| ≤ 1001 / 1000 * C) (hl : |val l| ≤ 70 / 10 ^ 5 * C)
    (hV : |val h + val l - Y| ≤ 5561 / 1000 / 2 ^ 63 * C)
    (hc : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l - S * d64 (wGW false)))) =
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h + (l + S * d64 (wGW false))))) :
    Fin64 (h + l) ∧ val (h + l) = Model.roundAt fmt Y := by
  obtain ⟨fG, vG⟩ : Fin64 (d64 (wGW false)) ∧ val (d64 (wGW false)) = 13 / 2 ^ 64 := by
    obtain ⟨a, b⟩ := of_decodes (w := 0x3c2a000000000000) (q := 13 / 2 ^ 64) (by decide +kernel)
    exact ⟨a, b.trans (by push_cast; rfl)⟩
  have big : ∀ {t : ℝ}, |t| ≤ 11 / 10 * C → |t| ≤ 2 ^ (1023 : ℤ) := fun {t} ht =>
    ht.trans (le_trans (by rw [p984]; linarith only [hb, hC]) two_1023)
  have aS : |val S| = val S := abs_of_nonneg (by linarith only [hS1, hC])
  have fg : Fin64 (S * d64 (wGW false)) := mul_fin fS fG (big (by
    rw [vG, abs_mul, aS, abs_of_pos (by norm_num)]; norm_num; linarith only [hS2, hC]))
  have eg := rerr (val S * val (d64 (wGW false)))
  rw [← mul_val fg, vG] at eg
  set g := S * d64 (wGW false)
  -- the size of `g`, before the sums
  have ag : |val g| ≤ 1 / 100 * C := by
    have := abs_le_of_sub eg
    rw [abs_mul, aS, abs_of_pos (by norm_num : (0 : ℝ) < 13 / 2 ^ 64)] at this
    norm_num at this ⊢; linarith only [this, hS2, hC]
  have fm : Fin64 (l - g) := sub_fin fl fg (big ((abs_sub _ _).trans (by linarith only [hl, ag, hC])))
  have fp : Fin64 (l + g) := add_fin fl fg (big ((abs_add_le _ _).trans (by linarith only [hl, ag, hC])))
  have em := rerr (val l - val g)
  rw [← sub_val fm] at em
  have ep := rerr (val l + val g)
  rw [← add_val fp] at ep
  obtain ⟨⟨a1, a2⟩, ⟨a3, a4⟩, -, -, a7⟩ := nfTest_real hC hS1 hS2 hl hV eg em ep
  have fy : Fin64 (h + l) := add_fin fh fl (big ((abs_add_le _ _).trans (by linarith only [ah, hl, hC])))
  have fb : Fin64 (h + (l + g)) := add_fin fh fp (big ((abs_add_le _ _).trans (by linarith only [ah, a7, hC])))
  refine ⟨fy, ?_⟩
  rw [add_val fy]
  exact quickSqueeze fb (fun f => add_val f) (add_val fb) hc a1 a2 a3 a4

/-- `S` against `cosh a`. -/
private theorem nfS_near {S l C : ℝ} (hl : |l| ≤ 70 / 10 ^ 5 * C) (hV : |S + l - C| ≤ 556 / 100 / 2 ^ 63 * C) :
    9992 / 10 ^ 4 * C ≤ S ∧ S ≤ 10008 / 10 ^ 4 * C := by
  obtain ⟨a1, a2⟩ := abs_le.1 hl
  obtain ⟨b1, b2⟩ := abs_le.1 hV
  norm_num at a1 a2 b1 b2 ⊢
  constructor <;> linarith only [a1, a2, b1, b2]

theorem nfSinhF_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x z : Binary64} (hx : Fin64 x) (h2 : |val x| ≤ 620)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt (Real.sinh (val x))) :
    Fin64 (nfSinhF T x z) ∧ val (nfSinhF T x z) = Model.roundAt fmt (Real.sinh (val x)) := by
  obtain ⟨fa, va⟩ := wideAbs_spec hx
  change Fin64 (absF64 x) at fa
  change val (absF64 x) = |val x| at va
  have a0 : 0 ≤ val (absF64 x) := by rw [va]; exact abs_nonneg _
  have a1 : val (absF64 x) ≤ 620 := by rw [va]; exact h2
  obtain ⟨fh, fl, ah, al, hV⟩ := nfSinhV hT hs fa a0 a1
  obtain ⟨fS, -, -, cl, cV⟩ := nfCoshV hT hs fa a0 a1
  rw [va, Real.cosh_abs] at ah al hV cl cV
  have hC := Real.one_le_cosh (val x)
  obtain ⟨S1, S2⟩ := nfS_near cl cV
  unfold nfSinhF nfEndF
  dsimp only
  split_ifs with hc
  · obtain ⟨fy, e⟩ := nfTest_spec fS fh fl hC (cosh_wide h2) S1 S2 ah al
      (hV.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hC]))) hc
    obtain ⟨fs, h⟩ := sgn_val hx fy
    refine ⟨fs, ?_⟩
    rcases h with ⟨h0, h⟩ | ⟨h0, h⟩ <;> rw [h, e]
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, Real.sinh_neg, Model.roundAt_neg_nearest, neg_neg]
  · exact hz

theorem nfCoshF_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x z : Binary64} (hx : Fin64 x) (h2 : |val x| ≤ 620)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt (Real.cosh (val x))) :
    Fin64 (nfCoshF T x z) ∧ val (nfCoshF T x z) = Model.roundAt fmt (Real.cosh (val x)) := by
  obtain ⟨fa, va⟩ := wideAbs_spec hx
  change Fin64 (absF64 x) at fa
  change val (absF64 x) = |val x| at va
  obtain ⟨fS, fl, ah, al, hV⟩ := nfCoshV hT hs fa (by rw [va]; exact abs_nonneg _) (by rw [va]; exact h2)
  rw [va, Real.cosh_abs] at ah al hV
  have hC := Real.one_le_cosh (val x)
  obtain ⟨S1, S2⟩ := nfS_near al hV
  unfold nfCoshF nfEndF
  dsimp only
  split_ifs with hc
  · exact nfTest_spec fS fS fl hC (cosh_wide h2) S1 S2 ah al
      (hV.trans (mul_le_mul_of_nonneg_right (by norm_num) (by linarith only [hC]))) hc
  · exact hz

/-! ## The whole functions -/

/-- **`sinh` in two stages is correctly rounded**, given a correctly rounded second stage. -/
theorem nfSinhQFn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1D} (hS : SinhSpec64CR slow.run)
    (slowName name : String) : SinhSpec64CR (nfSinhQFn T slow slowName name).run := by
  rw [funext (nfSinhQFn_run T slow slowName name)]
  obtain ⟨hcr, hhi, hlo, hinf, hninf, hnan, h0⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16 ∨ 620 ≤ |val x|) →
      quickShellF wQuickLoS wWideHi (fun x => nfSinhF T x (slow.run x)) slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wordAbs_loS wordAbs_wide _ _ hx
  refine ⟨fun x hx hb => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, fun x hx => ?_,
    fun x hx h => ?_⟩
  · rcases quickShell_ge (lo := wQuickLoS) (by decide) (by decide) (by decide) wordAbs_loS wordAbs_wide
      (fun x => nfSinhF T x (slow.run x)) slow.run x with ⟨-, -, hxa, he⟩ | he
    · rw [he]; exact nfSinhF_spec hT hs hx hxa.le (hcr x hx hb)
    · rw [he]; exact hcr x hx hb
  · rw [hslow x (fun _ => .inr (wide_big (h.trans (Real.sinh_lt_cosh _).le)))]; exact hhi x hx h
  · rw [hslow x (fun _ => .inr (by
      have h' : (2 : ℝ) ^ 1024 ≤ Real.sinh (-val x) := by rw [Real.sinh_neg]; linarith only [h]
      have := wide_big (h'.trans (Real.sinh_lt_cosh _).le)
      rwa [abs_neg] at this))]
    exact hlo x hx h
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

/-- **`cosh` in two stages is correctly rounded**, given a correctly rounded second stage. -/
theorem nfCoshQFn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {slow : Fn1D} (hS : CoshSpec64CR slow.run)
    (slowName name : String) : CoshSpec64CR (nfCoshQFn T slow slowName name).run := by
  rw [funext (nfCoshQFn_run T slow slowName name)]
  obtain ⟨hcr, hhi, hnan, hinf, hninf⟩ := hS
  obtain ⟨-, wL, -⟩ := wordAbs_hyp
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 2 ^ 26 ∨ 620 ≤ |val x|) →
      quickShellF wQuickLoC wWideHi (fun x => nfCoshF T x (slow.run x)) slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wordAbs_wide _ _ hx
  refine ⟨fun x hx hb => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases quickShell_ge (lo := wQuickLoC) (by decide) (by decide) (by decide) wL wordAbs_wide
      (fun x => nfCoshF T x (slow.run x)) slow.run x with ⟨-, -, hxa, he⟩ | he
    · rw [he]; exact nfCoshF_spec hT hs hx hxa.le (hcr x hx hb)
    · rw [he]; exact hcr x hx hb
  · rw [hslow x (fun _ => .inr (wide_big h))]; exact hhi x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

end Mathri.Sinh
