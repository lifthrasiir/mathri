/-
Proof of the second stage of the correctly rounded binary64 `tanh` (`Mathri.Sinh.midTanhFn`): it returns
`RN(tanh x)` whenever its rounding test passes, with no axiom (`midTanhFn_spec`, given a correctly
rounded program behind it). From the pairs `D + d` and `C + c` of `midPair_spec`, `q + l` is within
`1.42·2^-70` of `tanh |x|` (`midQ_real`); the half width of the test is `2·2^-70`.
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
import Mathri.Sinh.F64.CR.Mid

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.Pow.F64.Dd (ddExpOK)
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The quotient on the reals: `q + l` against `s/k`, from `N = D + d ≈ s`, `K = C + c ≈ k`. -/
private theorem midQ_real {D d C c q r1 r2 r K l s k G : ℝ} (g0 : 99 / 100 ≤ G)
    (D0 : 0 ≤ D) (D1 : D ≤ G) (hC : |C - G| ≤ G / 2 ^ 51) (hd : |d| ≤ G / 2 ^ 27) (hc : |c| ≤ G / 2 ^ 27)
    (hs : |D + d - s| ≤ 65 / 100 / 2 ^ 70 * G) (hk : |C + c - k| ≤ 65 / 100 / 2 ^ 70 * G)
    (k0 : 0 < k) (sk : |s / k| ≤ 1)
    (eq : |q - D / C| ≤ 1 / 9007199254740992 * |D / C| + 1 / 2 ^ 200)
    (e1 : |r1 - (-q * C + D)| ≤ 1 / 9007199254740992 * |-q * C + D| + 1 / 2 ^ 200)
    (e2 : |r2 - (-q * c + d)| ≤ 1 / 9007199254740992 * |-q * c + d| + 1 / 2 ^ 200)
    (er : |r - (r1 + r2)| ≤ 1 / 9007199254740992 * |r1 + r2| + 1 / 2 ^ 200)
    (eK : |K - (C + c)| ≤ 1 / 9007199254740992 * |C + c| + 1 / 2 ^ 200)
    (el : |l - r / K| ≤ 1 / 9007199254740992 * |r / K| + 1 / 2 ^ 200) :
    |q| ≤ 2 ∧ |l| ≤ 1 / 2 ^ 20 ∧ |q + l - s / k| ≤ 142 / 100 / 2 ^ 70 := by
  obtain ⟨c1, c2⟩ := abs_le.1 hC
  have C1 : 999 / 1000 * G ≤ C := by norm_num at c1 ⊢; linarith only [c1, g0]
  have C0 : 0 < C := by linarith only [C1, g0]
  have qd0 : 0 ≤ D / C := div_nonneg D0 C0.le
  have qd1 : D / C ≤ 1002 / 1000 := by
    rw [div_le_iff₀ C0]; linarith only [C1, D1, g0]
  rw [abs_of_nonneg qd0] at eq
  have hq : |q| ≤ 1003 / 1000 := by
    have := abs_le_of_sub (y := D / C) (a := 1 / 9007199254740992 * (D / C) + 1 / 2 ^ 200) eq
    rw [abs_of_nonneg qd0] at this
    norm_num at this ⊢; linarith only [this, qd1]
  -- the two remainders
  have C2 : |C| ≤ 1001 / 1000 * G := by
    rw [abs_of_pos C0]; norm_num at c2 ⊢; linarith only [c2, g0]
  have b1 : |-q * C + D| ≤ G / 2 ^ 52 := by
    have e : -q * C + D = -(q - D / C) * C := by field_simp; ring
    rw [e, neg_mul, abs_neg]
    have := pm (eq.trans (by norm_num; linarith only [qd1] :
      1 / 9007199254740992 * (D / C) + 1 / 2 ^ 200 ≤ 101 / 100 / 9007199254740992)) C2
    norm_num at this ⊢; linarith only [this, g0]
  have b2 : |-q * c + d| ≤ G / 2 ^ 25 := by
    have m := pm hq hc
    have := abs_add_le (-q * c) d
    rw [neg_mul, abs_neg] at this
    norm_num at this m hd ⊢; linarith only [this, m, hd, g0]
  have b12 := abs_add_le (-q * C + D) (-q * c + d)
  set R := (-q * C + D) + (-q * c + d) with hR
  have er' : |r - R| ≤ G / 2 ^ 76 := by
    have a1 := abs_add_le (r - (r1 + r2)) ((r1 - (-q * C + D)) + (r2 - (-q * c + d)))
    have a2 := abs_add_le (r1 - (-q * C + D)) (r2 - (-q * c + d))
    have a3 := abs_add_le r1 r2
    have a4 := abs_le_of_sub e1
    have a5 := abs_le_of_sub e2
    rw [show r - (r1 + r2) + (r1 - (-q * C + D) + (r2 - (-q * c + d))) = r - R by rw [hR]; ring] at a1
    norm_num at a1 a2 a3 a4 a5 er e1 e2 b1 b2 ⊢
    linarith only [a1, a2, a3, a4, a5, er, e1, e2, b1, b2, g0]
  have bR : |R| ≤ G / 2 ^ 24 := by norm_num at b12 b1 b2 ⊢; linarith only [b12, b1, b2, g0]
  have br := abs_le_of_sub er'
  -- the denominator
  obtain ⟨d1, d2⟩ := abs_le.1 hc
  have M1 : 99 / 100 * G ≤ C + c := by norm_num at d1 ⊢; linarith only [C1, d1, g0]
  have M0 : 0 < C + c := by linarith only [M1, g0]
  have M2 : C + c ≤ 101 / 100 * G := by
    norm_num at d2 c2 ⊢; linarith only [c2, d2, g0]
  rw [abs_of_pos M0] at eK
  have eK' : |K - (C + c)| ≤ G / 2 ^ 52 := by
    refine eK.trans ?_; norm_num; linarith only [M2, g0]
  obtain ⟨k1, k2⟩ := abs_le.1 eK'
  have K1 : 98 / 100 * G ≤ K := by norm_num at k1 ⊢; linarith only [k1, M1, g0]
  have K0 : 0 < K := by linarith only [K1, g0]
  have brK : |r / K| ≤ 1 / 2 ^ 24 * (105 / 100) := by
    rw [abs_div, abs_of_pos K0, div_le_iff₀ K0]
    norm_num at br bR ⊢; linarith only [br, bR, K1, g0]
  have hl : |l| ≤ 1 / 2 ^ 23 := by
    have := abs_le_of_sub el; norm_num at this brK ⊢; linarith only [this, brK]
  -- `r/K` against `R/(C + c)`
  have t1 : |r / K - R / (C + c)| ≤ 1 / 2 ^ 74 := by
    have e : r / K - R / (C + c) = ((r - R) - R / (C + c) * (K - (C + c))) / K := by
      field_simp; ring
    have bRM : |R / (C + c)| ≤ 1 / 2 ^ 23 := by
      rw [abs_div, abs_of_pos M0, div_le_iff₀ M0]
      norm_num at bR ⊢; linarith only [bR, M1, g0]
    rw [e, abs_div, abs_of_pos K0, div_le_iff₀ K0]
    have m := pm bRM eK'
    have := abs_sub (r - R) (R / (C + c) * (K - (C + c)))
    norm_num at this m er' ⊢; linarith only [this, m, er', K1, g0]
  -- `N/M` against `s/k`
  have t2 : |(D + d) / (C + c) - s / k| ≤ 133 / 100 / 2 ^ 70 := by
    have e : (D + d) / (C + c) - s / k = ((D + d - s) - s / k * (C + c - k)) / (C + c) := by
      field_simp; ring
    rw [e, abs_div, abs_of_pos M0, div_le_iff₀ M0]
    have m := pm sk hk
    have := abs_sub (D + d - s) (s / k * (C + c - k))
    norm_num at this m hs ⊢; linarith only [this, m, hs, M1, g0]
  have e : q + l - s / k = (l - r / K) + (r / K - R / (C + c)) + ((D + d) / (C + c) - s / k) := by
    rw [hR]; field_simp; ring
  have a1 := abs_add_le ((l - r / K) + (r / K - R / (C + c))) ((D + d) / (C + c) - s / k)
  have a2 := abs_add_le (l - r / K) (r / K - R / (C + c))
  rw [← e] at a1
  refine ⟨by linarith only [hq], hl.trans (by norm_num), ?_⟩
  norm_num at a1 a2 el brK t1 t2 ⊢; linarith only [a1, a2, el, brK, t1, t2]

private theorem midTanh_test {D d C c : Binary64} {a G : ℝ} (H : MidPair D d C c a G)
    {q l : Binary64} (dq : q = D / C)
    (dl : l = (ExecFloat.Binary.fma (-q) C D + ExecFloat.Binary.fma (-q) c d) / (C + c))
    (ht : midTest q l (d64 wMidG)) : Fin64 (q + (l - d64 wMidG)) ∧
      val (q + (l - d64 wMidG)) = Model.roundAt fmt (Real.tanh a) := by
  obtain ⟨fG, vG⟩ := wMidG_spec
  have g0 := H.g0
  have g1 := H.g1
  obtain ⟨c1, c2⟩ := abs_le.1 H.hC
  have bD : |val D| ≤ 60 := by rw [abs_of_nonneg H.D0]; exact H.D1.trans g1
  have C1 : 98 / 100 ≤ val C := by norm_num at c1 ⊢; linarith only [c1, g0]
  have bC : |val C| ≤ 61 := by
    rw [abs_of_nonneg (by linarith only [C1])]; norm_num at c2 ⊢; linarith only [c2, g1]
  have bd : |val d| ≤ 1 / 2 ^ 20 := by have := H.hd; norm_num at this ⊢; linarith only [this, g1]
  have bc : |val c| ≤ 1 / 2 ^ 20 := by have := H.hc; norm_num at this ⊢; linarith only [this, g1]
  obtain ⟨fq, -, aq⟩ := rn_div H.fD H.fC bD (by linarith only [C1]) (by norm_num)
  have eq := weaken_η (roundAt_err (val D / val C))
  rw [← div_val H.fC fq] at eq
  rw [← dq] at fq aq eq
  have fnq := neg_fin fq
  have vnq := val_neg fq
  have anq : |val (-q)| ≤ 2 * (2 * 60) + 1 := by rw [vnq, abs_neg]; exact aq
  obtain ⟨f1, -, a1⟩ := rn_fma fnq H.fC H.fD anq bC bD (by norm_num)
  obtain ⟨f2, -, a2⟩ := rn_fma fnq H.fc H.fd anq bc bd (by norm_num)
  obtain ⟨f3, -, a3⟩ := rn_add f1 f2 a1 a2 (by norm_num)
  obtain ⟨f4, -, -⟩ := rn_add H.fC H.fc bC bc (by norm_num)
  have e1 := weaken_η (roundAt_err (val (-q) * val C + val D))
  have e2 := weaken_η (roundAt_err (val (-q) * val c + val d))
  have e3 := weaken_η (roundAt_err (val (ExecFloat.Binary.fma (-q) C D) + val (ExecFloat.Binary.fma (-q) c d)))
  have e4 := weaken_η (roundAt_err (val C + val c))
  rw [← fma_val f1, vnq] at e1
  rw [← fma_val f2, vnq] at e2
  rw [← add_val f3] at e3
  rw [← add_val f4] at e4
  have K1 : 1 / 2 ≤ val (C + c) := by
    obtain ⟨u1, -⟩ := abs_le.1 e4
    obtain ⟨b1, b2⟩ := abs_le.1 bc
    have s := abs_add_le (val C) (val c)
    norm_num at u1 b1 ⊢; linarith only [u1, b1, C1, s, bC, bc]
  obtain ⟨f5, -, -⟩ := rn_div f3 f4 a3 K1 (by norm_num)
  have e5 := weaken_η (roundAt_err (val (ExecFloat.Binary.fma (-q) C D + ExecFloat.Binary.fma (-q) c d) /
    val (C + c)))
  rw [← div_val f4 f5] at e5
  rw [← dl] at f5 e5
  have ht0 := Real.tanh_eq_sinh_div_cosh a
  have hth : |Real.sinh a / Real.cosh a| ≤ 1 := by rw [← ht0]; exact (Real.abs_tanh_lt_one a).le
  obtain ⟨r1, r2, r3⟩ := midQ_real g0 H.D0 H.D1 H.hC H.hd H.hc H.s H.k (Real.cosh_pos a) hth
    eq e1 e2 e3 e4 e5
  rw [← ht0] at r3
  refine midTest_spec fq f5 fG (r1.trans (by norm_num)) (r2.trans (by norm_num)) ?_ ?_ ht
  · rw [vG, abs_of_pos (by positivity)]; norm_num
  · rw [vG, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 69)]
    norm_num at r2 r3 ⊢; linarith only [r2, r3]

/-- **`tanh`'s second stage is correctly rounded**, given a correctly rounded program behind it. -/
theorem midTanhFn_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {slow : Fn1D} (hS : TanhSpec64CR slow.run) (slowName name : String) :
    TanhSpec64CR (midTanhFn E slow slowName name).run := by
  rw [show (midTanhFn E slow slowName name).run = midTanhF E slow.run from
    funext (midTanhFn_run E slow slowName name)]
  obtain ⟨hcr, hinf, hninf, hnan, h0⟩ := hS
  have wL : wordAbs wQuickLoT.toNat = 1 / 16 := by
    rw [show wQuickLoT.toNat = 0x3fb0000000000000 from rfl]; unfold wordAbs; norm_num
  have wH : wordAbs wQuickHiT.toNat = 4 := by
    rw [show wQuickHiT.toNat = 0x4010000000000000 from rfl]; unfold wordAbs; norm_num
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16 ∨ 4 ≤ |val x|) →
      midTanhF E slow.run x = slow.run x :=
    fun x hx => quickShell_out (by decide) (by decide) (by decide) wL wH _ _ hx
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx => ?_, fun x hx h => ?_⟩
  · unfold midTanhF
    rcases quickShell_ge (lo := wQuickLoT) (by decide) (by decide) (by decide) wL wH _ slow.run x with
      ⟨-, hxl, hxa, he⟩ | he
    · rw [he]
      dsimp only
      obtain ⟨G, H⟩ := midPair_spec hE hE' hx (le_trans (by norm_num) hxl) hxa.le
      split_ifs with ht
      · exact midSgn Real.tanh_neg hx (midTanh_test H rfl rfl ht)
      · exact hcr x hx
    · rw [he]; exact hcr x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

end Mathri.Sinh
