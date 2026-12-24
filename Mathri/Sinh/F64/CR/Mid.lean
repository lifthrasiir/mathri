/-
Proof of the second stages of the correctly rounded binary64 `sinh` and `cosh`
(`Mathri.Sinh.midSinhFn`, `midCoshFn`): they return the correctly rounded value whenever their rounding
test passes, with no axiom (`midSinhFn_spec`, `midCoshFn_spec`, given a correctly rounded program
behind them). With `G = P + M`, about `cosh x`, `D + d` and `C + c` are within `0.65·2^-70·G` of
`sinh |x|` and `cosh |x|` (`midPair_spec`, also `tanh`'s), and the half width of the test is `2·2^-70·G`.
-/
module

public import Mathri.Exp2.F64.P0.Table
public import Mathri.Pow.F64.CR.DdTable
public import Mathri.Sinh.F64.CR.MidFn
public import Mathri.Sinh.Spec
import Mathri.Exp.F64.CR.Mid
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word
import Mathri.Pow.F64.CR.DdMul
import Mathri.Sinh.F64.CR.HypQuick
import Mathri.Sinh.F64.CR.TanhQuickTest

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.Pow.F64.Dd (ddExpOK f2sum)
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The sum and the difference -/

/-- One of the two sums `A + B`, `|B| ≤ A`, with the low parts: `S + T` for `S = RN(A + B)`. -/
private theorem midSum {A B l : Binary64} {l0 G : ℝ} (fA : Fin64 A) (fB : Fin64 B) (fl : Fin64 l)
    (hB : |val B| ≤ val A) (hA : 1 / 4 ≤ val A) (hA2 : val A ≤ 2 ^ 20) (hG : val A ≤ G) (hG2 : G ≤ 2 ^ 20)
    (hl : |l0| ≤ G / 2 ^ 28) (hll : |val l - l0| ≤ 1 / 9007199254740992 * |l0| + 1 / 2 ^ 200) :
    Fin64 (A + B) ∧ Fin64 ((B - ((A + B) - A)) + l) ∧
      |val (A + B) - (val A + val B)| ≤ G / 2 ^ 51 ∧
      |val ((B - ((A + B) - A)) + l)| ≤ G / 2 ^ 27 ∧
      |val (A + B) + val ((B - ((A + B) - A)) + l) - (val A + val B + l0)| ≤ G / 2 ^ 75 := by
  have hA0 : 0 < val A := by linarith only [hA]
  have aA : |val A| = val A := abs_of_pos hA0
  obtain ⟨fS, vS, fe, ve⟩ := f2sum fA fB (by rw [aA]; exact hB)
    (by rw [aA]; exact le_trans (one_div_le_one_div_of_le (by norm_num) (by norm_num)) hA)
    (by rw [aA]; exact hA2)
  have eS := weaken_η (roundAt_err (val A + val B))
  rw [← vS] at eS
  have sAB := abs_add_le (val A) (val B)
  rw [aA] at sAB
  set S := A + B
  set e := B - (S - A)
  have be : |val e| ≤ G / 2 ^ 51 := by
    rw [ve, abs_sub_comm]; refine eS.trans ?_
    norm_num; linarith only [sAB, hB, hG, hA]
  have bl := abs_le_of_sub hll
  have G0 : 1 / 4 ≤ G := hA.trans hG
  have bl' : |val l| ≤ G / 2 ^ 28 * (1001 / 1000) := by
    norm_num at bl hl ⊢; linarith only [bl, hl, G0]
  obtain ⟨fT, -, -⟩ := rn_add fe fl (A := 1) (B := 1) (by norm_num at be hG2 ⊢; linarith only [be, hG2])
    (by norm_num at bl' hG2 ⊢; linarith only [bl', hG2]) (by norm_num)
  have eT := weaken_η (roundAt_err (val e + val l))
  rw [← add_val fT] at eT
  have sT := abs_add_le (val e) (val l)
  have bT := abs_le_of_sub eT
  refine ⟨fS, fT, ?_, ?_, ?_⟩
  · refine eS.trans ?_; norm_num; linarith only [sAB, hB, hG, hA]
  · norm_num at bT sT be bl' ⊢; linarith only [bT, sT, be, bl', G0]
  · have d : val S + val (e + l) - (val A + val B + l0) =
        (val (e + l) - (val e + val l)) + (val l - l0) := by rw [ve]; ring
    have a := abs_add_le (val (e + l) - (val e + val l)) (val l - l0)
    rw [← d] at a
    norm_num at a eT sT be bl' hll hl ⊢; linarith only [a, eT, sT, be, bl', hll, hl, G0]

/-- What the two sums give at `a = |x|`. -/
structure MidPair (D d C c : Binary64) (a G : ℝ) : Prop where
  fD : Fin64 D
  fd : Fin64 d
  fC : Fin64 C
  fc : Fin64 c
  g0 : 99 / 100 ≤ G
  g1 : G ≤ 60
  D0 : 0 ≤ val D
  D1 : val D ≤ G
  hC : |val C - G| ≤ G / 2 ^ 51
  hd : |val d| ≤ G / 2 ^ 27
  hc : |val c| ≤ G / 2 ^ 27
  s : |val D + val d - Real.sinh a| ≤ 65 / 100 / 2 ^ 70 * G
  k : |val C + val c - Real.cosh a| ≤ 65 / 100 / 2 ^ 70 * G

/-- The real-number part: the order of the two exponentials and the bounds on their sum. -/
private theorem midPair_real {P p M m a : ℝ} (a0 : 1 / 2 ^ 26 ≤ a) (a1 : a ≤ 4)
    (hp : |p| ≤ P / 2 ^ 28) (hm : |m| ≤ M / 2 ^ 28)
    (eP : |P + p - 1 / 2 * Real.exp a| ≤ 6 / 10 / 2 ^ 70 * P)
    (eM : |M + m - 1 / 2 * Real.exp (-a)| ≤ 6 / 10 / 2 ^ 70 * M) :
    M ≤ P ∧ 1 / 4 ≤ P ∧ 99 / 100 ≤ P + M ∧ P + M ≤ 60 := by
  have h1 := Real.add_one_le_exp a
  have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.2 (by
    have : (0 : ℝ) < 1 / 2 ^ 26 := by positivity
    linarith only [this, a0])
  have h3 : Real.exp a ≤ 55 := by
    refine (Real.exp_le_exp.2 a1).trans ?_
    have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4
    rw [← Real.exp_nat_mul, show ((4 : ℕ) : ℝ) * 1 = 4 by norm_num] at this
    exact this.trans (by norm_num)
  have h4 : 1 ≤ Real.cosh a := Real.one_le_cosh a
  rw [Real.cosh_eq] at h4
  obtain ⟨p1, p2⟩ := abs_le.1 hp
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  obtain ⟨u1, u2⟩ := abs_le.1 eP
  obtain ⟨v1, v2⟩ := abs_le.1 eM
  have hB0 := Real.exp_pos (-a)
  clear hp hm eP eM
  generalize Real.exp a = A at *
  generalize Real.exp (-a) = B at *
  norm_num at a0 p1 p2 m1 m2 u1 u2 v1 v2 ⊢
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith only [h1, h2, a0, p2, m1, u1, v2]
  · linarith only [h1, a0, p2, u1]
  · linarith only [h4, p2, m2, u1, v1]
  · linarith only [h2, h3, p1, m1, u2, v2]

/-- **`sinh` and `cosh` as pairs.** -/
theorem midPair_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {x : Binary64} (hx : Fin64 x) (h1 : 1 / 2 ^ 26 ≤ |val x|) (h2 : |val x| ≤ 4) :
    ∃ G : ℝ, MidPair (midD (midPos E x) (midNeg E x)) (midDl (midPos E x) (midNeg E x))
      (midC (midPos E x) (midNeg E x)) (midCl (midPos E x) (midNeg E x)) |val x| G := by
  obtain ⟨fa, va⟩ := tqAbs_spec hx
  have fna := neg_fin fa
  have vna := val_neg fa
  have hl : 1 / 2 ^ 27 ≤ |val (tqAbs x)| := by
    rw [va, abs_abs]; exact le_trans (by norm_num) h1
  have hh : |val (tqAbs x)| ≤ 8 := by rw [va, abs_abs]; linarith only [h2]
  obtain ⟨fP, fp, P0, P1, bp, eP⟩ := midExp_spec hE hE' midC_half fa hl hh
  obtain ⟨fM, fm, M0, M1, bm, eM⟩ := midExp_spec hE hE' midC_half fna (by rw [vna, abs_neg]; exact hl)
    (by rw [vna, abs_neg]; exact hh)
  rw [va] at eP
  rw [vna, va] at eM
  unfold midDl midCl midD midC midPos midNeg
  generalize (midExp E wMidH (tqAbs x)).1 = P at *
  generalize (midExp E wMidH (tqAbs x)).2 = p at *
  generalize (midExp E wMidH (-tqAbs x)).1 = M at *
  generalize (midExp E wMidH (-tqAbs x)).2 = m at *
  set a := |val x|
  obtain ⟨hMP, hP, hG1, hG2⟩ := midPair_real h1 h2 bp bm eP eM
  have fnM := neg_fin fM
  have vnM := val_neg fM
  have bp1 : |val p| ≤ 1 := by norm_num at bp ⊢; linarith only [bp, hG2, M0]
  have bm1 : |val m| ≤ 1 := by norm_num at bm ⊢; linarith only [bm, hG2, P0]
  obtain ⟨f1, -, -⟩ := rn_sub fp fm bp1 bm1 (by norm_num)
  obtain ⟨f2, -, -⟩ := rn_add fp fm bp1 bm1 (by norm_num)
  have e1 := weaken_η (roundAt_err (val p - val m))
  have e2 := weaken_η (roundAt_err (val p + val m))
  rw [← sub_val f1] at e1
  rw [← add_val f2] at e2
  have b1 : |val p - val m| ≤ (val P + val M) / 2 ^ 28 :=
    (abs_sub _ _).trans (by linarith only [bp, bm])
  have b2 : |val p + val m| ≤ (val P + val M) / 2 ^ 28 :=
    (abs_add_le _ _).trans (by linarith only [bp, bm])
  obtain ⟨fD, fd, -, bd, sD⟩ := midSum fP fnM f1 (G := val P + val M)
    (by rw [vnM, abs_neg, abs_of_pos M0]; exact hMP) hP P1 (by linarith only [M0])
    (hG2.trans (by norm_num)) b1 e1
  obtain ⟨fC, fc, eC, bc, sC⟩ := midSum fP fM f2 (G := val P + val M)
    (by rw [abs_of_pos M0]; exact hMP) hP P1 (by linarith only [M0])
    (hG2.trans (by norm_num)) b2 e2
  have vD := add_val fD
  rw [vnM] at vD sD
  refine ⟨val P + val M, ⟨fD, fd, fC, fc, hG1, hG2, ?_, ?_, eC, bd, bc, ?_, ?_⟩⟩
  · rw [vD, ← roundAt_of_onGrid onGrid_zero]
    exact Model.roundAt_mono fmt (by linarith only [hMP])
  · rw [vD]
    refine (Model.roundAt_mono fmt (by linarith only [M0] : val P + -val M ≤ val P)).trans ?_
    rw [roundAt_of_onGrid (onGrid_val fP)]; linarith only [M0]
  · rw [Real.sinh_eq]
    obtain ⟨u1, u2⟩ := abs_le.1 eP
    obtain ⟨v1, v2⟩ := abs_le.1 eM
    obtain ⟨w1, w2⟩ := abs_le.1 sD
    rw [abs_le]; norm_num at *
    constructor <;> linarith only [u1, u2, v1, v2, w1, w2, P0, M0]
  · rw [Real.cosh_eq]
    obtain ⟨u1, u2⟩ := abs_le.1 eP
    obtain ⟨v1, v2⟩ := abs_le.1 eM
    obtain ⟨w1, w2⟩ := abs_le.1 sC
    rw [abs_le]; norm_num at *
    constructor <;> linarith only [u1, u2, v1, v2, w1, w2, P0, M0]

/-! ## The tests of `sinh` and `cosh` -/

/-- The width of the test, `C·2^-69`. -/
private theorem midG_spec {D d C c : Binary64} {a G : ℝ} (H : MidPair D d C c a G) :
    Fin64 (C * d64 wMidG) ∧ 199 / 100 / 2 ^ 70 * G ≤ val (C * d64 wMidG) ∧
      val (C * d64 wMidG) ≤ 1 / 2 ^ 60 := by
  obtain ⟨fG, vG⟩ := wMidG_spec
  obtain ⟨c1, c2⟩ := abs_le.1 H.hC
  have g0 := H.g0
  have g1 := H.g1
  have C0 : 0 < val C := by norm_num at c1 ⊢; linarith only [c1, g0]
  obtain ⟨fg, -, -⟩ := rn_mul H.fC fG (A := 61) (B := 1)
    (by rw [abs_of_pos C0]; norm_num at c2 ⊢; linarith only [c2, g1])
    (by rw [vG, abs_of_pos (by positivity)]; norm_num) (by norm_num)
  have eg := weaken_η (roundAt_err (val C * val (d64 wMidG)))
  rw [← mul_val fg, vG, abs_of_pos (mul_pos C0 (by positivity : (0 : ℝ) < 1 / 2 ^ 69))] at eg
  obtain ⟨w1, w2⟩ := abs_le.1 eg
  refine ⟨fg, ?_, ?_⟩
  · norm_num at w1 c1 ⊢; linarith only [w1, c1, g0]
  · norm_num at w2 c2 ⊢; linarith only [w2, c2, g1]

private theorem midSinh_test {D d C c : Binary64} {a G : ℝ} (H : MidPair D d C c a G)
    (ht : midTest D d (C * d64 wMidG)) : Fin64 (D + (d - C * d64 wMidG)) ∧
      val (D + (d - C * d64 wMidG)) = Model.roundAt fmt (Real.sinh a) := by
  obtain ⟨fg, w1, w2⟩ := midG_spec H
  have g0 := H.g0
  have g1 := H.g1
  have hd := H.hd
  have hs := H.s
  have w0 : 0 ≤ val (C * d64 wMidG) := le_trans (by positivity) w1
  refine midTest_spec H.fD H.fd fg ?_ ?_ ?_ ?_ ht
  · rw [abs_of_nonneg H.D0]; have := H.D1; norm_num; linarith only [this, g1]
  · norm_num at hd ⊢; linarith only [hd, g1]
  · rw [abs_of_nonneg w0]; exact w2.trans (by norm_num)
  · rw [abs_of_nonneg w0]; norm_num at hd hs w1 w2 ⊢; linarith only [hd, hs, w1, g0]

private theorem midCosh_test {D d C c : Binary64} {a G : ℝ} (H : MidPair D d C c a G)
    (ht : midTest C c (C * d64 wMidG)) : Fin64 (C + (c - C * d64 wMidG)) ∧
      val (C + (c - C * d64 wMidG)) = Model.roundAt fmt (Real.cosh a) := by
  obtain ⟨fg, w1, w2⟩ := midG_spec H
  have g0 := H.g0
  have g1 := H.g1
  have hc := H.hc
  have hk := H.k
  have w0 : 0 ≤ val (C * d64 wMidG) := le_trans (by positivity) w1
  refine midTest_spec H.fC H.fc fg ?_ ?_ ?_ ?_ ht
  · have := abs_le_of_sub H.hC
    rw [abs_of_nonneg (by linarith only [g0] : 0 ≤ G)] at this
    norm_num at this ⊢; linarith only [this, g1]
  · norm_num at hc ⊢; linarith only [hc, g1]
  · rw [abs_of_nonneg w0]; exact w2.trans (by norm_num)
  · rw [abs_of_nonneg w0]; norm_num at hc hk w1 w2 ⊢; linarith only [hc, hk, w1, g0]

/-! ## The sign -/

/-- The sign of `x` on `RN(f |x|)`, for an odd `f`. -/
theorem midSgn {f : ℝ → ℝ} (hf : ∀ t, f (-t) = -f t) {x y : Binary64} (hx : Fin64 x)
    (h : Fin64 y ∧ val y = Model.roundAt fmt (f |val x|)) :
    Fin64 (a64Sgn y x) ∧ val (a64Sgn y x) = Model.roundAt fmt (f (val x)) := by
  obtain ⟨fy, vy⟩ := h
  obtain ⟨s1, s2, -, -⟩ := val_word_sign x hx
  rw [sp64_sgn]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · simp only [hs, ite_true]
    rw [abs_of_nonneg (s1 hs)] at vy
    exact ⟨fy, vy⟩
  · simp only [hs, ite_false]
    rw [abs_of_nonpos (s2 (not_lt.1 hs)), hf, Model.roundAt_neg_nearest] at vy
    exact ⟨neg_fin fy, by rw [val_neg fy, vy, neg_neg]⟩

/-! ## The functions -/

/-- **`sinh`'s second stage is correctly rounded**, given a correctly rounded program behind it. -/
theorem midSinhFn_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {slow : Fn1D} (hS : SinhSpec64CR slow.run) (slowName name : String) :
    SinhSpec64CR (midSinhFn E slow slowName name).run := by
  rw [show (midSinhFn E slow slowName name).run = midSinhF E slow.run from
    funext (midSinhFn_run E slow slowName name)]
  obtain ⟨hcr, hhi, hlo, hinf, hninf, hnan, h0⟩ := hS
  obtain ⟨wL, -, wH⟩ := wordAbs_hyp
  have hslow : ∀ x : Binary64,
      (Fin64 x → |val x| < 1 / 16 ∨ 7656119366529843 / 2251799813685248 ≤ |val x|) →
      midSinhF E slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx hb => ?_, fun x hx h => ?_, fun x hx h => ?_, ?_, ?_, fun x hx => ?_,
    fun x hx h => ?_⟩
  · unfold midSinhF
    rcases quickShell_ge (lo := wQuickLoS) (by decide) (by decide) (by decide) wL wH _ slow.run x with
      ⟨-, hxl, hxa, he⟩ | he
    · rw [he]
      dsimp only
      obtain ⟨G, H⟩ := midPair_spec hE hE' hx (le_trans (by norm_num) hxl) (hxa.le.trans (by norm_num))
      split_ifs with ht
      · exact midSgn Real.sinh_neg hx (midSinh_test H ht)
      · exact hcr x hx hb
    · rw [he]; exact hcr x hx hb
  · rw [hslow x (fun _ => .inr (hyp_big (h.trans (Real.sinh_lt_cosh _).le)))]; exact hhi x hx h
  · rw [hslow x (fun _ => .inr (by
      have h' : (2 : ℝ) ^ 1024 ≤ Real.sinh (-val x) := by rw [Real.sinh_neg]; linarith only [h]
      have := hyp_big (h'.trans (Real.sinh_lt_cosh _).le)
      rwa [abs_neg] at this))]
    exact hlo x hx h
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

/-- **`cosh`'s second stage is correctly rounded**, given a correctly rounded program behind it. -/
theorem midCoshFn_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {slow : Fn1D} (hS : CoshSpec64CR slow.run) (slowName name : String) :
    CoshSpec64CR (midCoshFn E slow slowName name).run := by
  rw [show (midCoshFn E slow slowName name).run = midCoshF E slow.run from
    funext (midCoshFn_run E slow slowName name)]
  obtain ⟨hcr, hhi, hnan, hinf, hninf⟩ := hS
  obtain ⟨-, wL, wH⟩ := wordAbs_hyp
  have hslow : ∀ x : Binary64,
      (Fin64 x → |val x| < 1 / 2 ^ 26 ∨ 7656119366529843 / 2251799813685248 ≤ |val x|) →
      midCoshF E slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx hb => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold midCoshF
    rcases quickShell_ge (lo := wQuickLoC) (by decide) (by decide) (by decide) wL wH _ slow.run x with
      ⟨-, hxl, hxa, he⟩ | he
    · rw [he]
      dsimp only
      obtain ⟨G, H⟩ := midPair_spec hE hE' hx hxl (hxa.le.trans (by norm_num))
      split_ifs with ht
      · rw [← Real.cosh_abs]; exact midCosh_test H ht
      · exact hcr x hx hb
    · rw [he]; exact hcr x hx hb
  · rw [hslow x (fun _ => .inr (hyp_big h))]; exact hhi x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

end Mathri.Sinh
