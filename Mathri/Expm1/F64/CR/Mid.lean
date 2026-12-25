/-
Proof of the second stage of the correctly rounded binary64 `expm1` (`Mathri.Expm1.midMFn`): it returns
`RN(e^x - 1)` whenever its rounding test passes, with no axiom (`midMFn_spec`, given a correctly rounded
program behind it). `H + L` is within `0.6·2^-70·H` of `e^x` (`Mathri.Exp.midExp_spec`), `H - 1` is a sum
with its error, and the test's half width is `2·2^-70·H`.
-/
module

public import Mathri.Expm1.F64.CR.MidFn
public import Mathri.Expm1.Spec
public import Mathri.Exp2.F64.P0.Table
public import Mathri.Pow.F64.CR.DdTable
import Mathri.Exp.F64.CR.Mid
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Bits
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.Pow.F64.CR.DdMul

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp Mathri.Exp2 FloatLib.Floats
open Mathri.Pow.F64.Dd (ddExpOK f2sum)
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem wM1_spec : Fin64 (d64 wMidM1) ∧ val (d64 wMidM1) = -1 := by
  have := of_decodes (w := wMidM1) (q := -1) (by decide +kernel)
  push_cast at this; exact this

/-- The end, for operands `A + B = H - 1` in order. -/
private theorem midMEnd_spec {A B H L z : Binary64} {Y : ℝ} (fA : Fin64 A) (fB : Fin64 B)
    (fH : Fin64 H) (fL : Fin64 L) (hAB : |val B| ≤ |val A|) (hA : 1 / 2 ≤ |val A|)
    (hA2 : |val A| ≤ 2 ^ 20) (hs : val A + val B = val H - 1) (h1 : 1 / 2 ^ 13 ≤ val H)
    (h2 : val H ≤ 2 ^ 20) (hL : |val L| ≤ val H / 2 ^ 28)
    (hE : |val H + val L - (Y + 1)| ≤ 6 / 10 / 2 ^ 70 * val H)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt Y) :
    Fin64 (midMEndF A B H L z) ∧ val (midMEndF A B H L z) = Model.roundAt fmt Y := by
  unfold midMEndF
  dsimp only
  split_ifs with ht
  · obtain ⟨fG, vG⟩ := wMidG_spec
    obtain ⟨fS, vS, fe, ve⟩ := f2sum fA fB hAB (le_trans (one_div_le_one_div_of_le (by norm_num)
      (by norm_num)) hA) hA2
    have eS := weaken_η (roundAt_err (val A + val B))
    rw [← vS, hs] at eS
    rw [hs] at ve
    set S := A + B
    set e := B - (S - A)
    have hH0 : 0 < val H := lt_of_lt_of_le (by positivity) h1
    have hs1 : |val H - 1| ≤ val H + 1 := by rw [abs_le]; constructor <;> linarith only [hH0]
    have be : |val e| ≤ 1 / 9007199254740992 * (val H + 1) + 1 / 2 ^ 200 := by
      rw [ve, abs_sub_comm]
      refine eS.trans ?_
      linarith only [hs1]
    have bS : |val S| ≤ 2 ^ 22 := by
      have := abs_le_of_sub eS
      norm_num at this h2 ⊢; linarith only [this, hs1, h2]
    have be1 : |val e| ≤ 1 := by norm_num at be h2 ⊢; linarith only [be, h2]
    have bL1 : |val L| ≤ 1 := by norm_num at hL h2 ⊢; linarith only [hL, h2]
    obtain ⟨fT, -, -⟩ := rn_add fe fL be1 bL1 (by norm_num)
    have eT := weaken_η (roundAt_err (val e + val L))
    rw [← add_val fT] at eT
    have sT := abs_add_le (val e) (val L)
    have bT := abs_le_of_sub eT
    obtain ⟨fg, -, -⟩ := rn_mul fH fG (A := 2 ^ 20) (B := 1) (by rw [abs_of_pos hH0]; exact h2)
      (by rw [vG, abs_of_pos (by positivity)]; norm_num) (by norm_num)
    have eg := weaken_η (roundAt_err (val H * val (d64 wMidG)))
    rw [← mul_val fg, vG, abs_of_pos (mul_pos hH0 (by positivity : (0 : ℝ) < 1 / 2 ^ 69))] at eg
    set T := e + L
    set g := H * d64 wMidG
    have eg' := abs_le.1 eg
    have g0 : 0 ≤ val g := by norm_num at eg' h1 ⊢; linarith only [eg'.1, h1]
    refine midTest_spec fS fT fg bS ?_ ?_ ?_ ht
    · norm_num at bT sT be hL h2 ⊢; linarith only [bT, sT, be, hL, h2]
    · rw [abs_of_nonneg g0]; norm_num at eg' h2 ⊢; linarith only [eg'.2, h2]
    · have d : val S + val T - Y = (val T - (val e + val L)) + (val H + val L - (Y + 1)) := by
        rw [ve]; ring
      have a := abs_add_le (val T - (val e + val L)) (val H + val L - (Y + 1))
      rw [← d] at a
      rw [abs_of_nonneg g0]
      norm_num at a hE eT bT sT be hL eg' h1 ⊢
      linarith only [a, hE, eT, bT, sT, be, hL, eg'.1, eg'.2, h1]
  · exact hz

/-- The second stage on its range. -/
private theorem midM_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {x z : Binary64} (hx : Fin64 x) (h1 : 1 / 16 ≤ |val x|) (h2 : |val x| < 8)
    (hz : Fin64 z ∧ val z = Model.roundAt fmt (Real.exp (val x) - 1)) :
    Fin64 (midMEndF
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then (midExp E wMid1 x).1 else d64 wMidM1)
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then d64 wMidM1 else (midExp E wMid1 x).1)
      (midExp E wMid1 x).1 (midExp E wMid1 x).2 z) ∧
    val (midMEndF
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then (midExp E wMid1 x).1 else d64 wMidM1)
      (if (bits64 x).toNat < (0x8000000000000000#64).toNat then d64 wMidM1 else (midExp E wMid1 x).1)
      (midExp E wMid1 x).1 (midExp E wMid1 x).2 z) = Model.roundAt fmt (Real.exp (val x) - 1) := by
  obtain ⟨fH, fL, H0, H1, bL, K⟩ := midExp_spec hE hE' midC_one hx (le_trans (by norm_num) h1) h2.le
  obtain ⟨fm, vm⟩ := wM1_spec
  generalize (midExp E wMid1 x).1 = H at *
  generalize (midExp E wMid1 x).2 = L at *
  rw [one_mul] at K
  have K' := abs_le.1 K
  have bL' := abs_le.1 bL
  -- `H` from below
  have e8 : (1 : ℝ) / 3000 ≤ Real.exp (val x) := by
    have h8 : Real.exp 8 ≤ 3000 := by
      have := pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 8
      rw [← Real.exp_nat_mul] at this
      rw [show ((8 : ℕ) : ℝ) * 1 = 8 by norm_num] at this
      exact this.trans (by norm_num)
    have h9 : Real.exp (-8) ≤ Real.exp (val x) := Real.exp_le_exp.2 (abs_lt.1 h2).1.le
    rw [Real.exp_neg] at h9
    refine le_trans ?_ h9
    rw [one_div]; exact inv_anti₀ (Real.exp_pos 8) h8
  have Hlo : 1 / 2 ^ 13 ≤ val H := by
    norm_num at K' bL' ⊢; linarith only [K'.1, bL'.2, e8, H0]
  have hYe : Real.exp (val x) - 1 + 1 = Real.exp (val x) := by ring
  have hw : (bits64 x).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]
  have hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
    by_contra hc
    have := abs_val_lt_of_word (not_le.1 hc)
    have h3 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-4 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    have h4 := this.trans_le h3
    rw [show (2 : ℝ) ^ (-4 : ℤ) = 1 / 16 by norm_num] at h4
    linarith only [h4, h1]
  obtain ⟨s1, s2⟩ := sign_word hx hn
  rw [hw, show (0x8000000000000000#64).toNat = 2 ^ 63 from rfl]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · simp only [hs, ite_true]
    have hx0 := s1 hs
    rw [abs_of_pos hx0] at h1
    have h17 := Real.add_one_le_exp (val x)
    have H1' : 1 ≤ val H := by
      norm_num at K' bL' ⊢; linarith only [K'.1, bL'.2, h17, h1, H0]
    refine midMEnd_spec fH fm fH fL ?_ ?_ ?_ (by rw [vm]; ring) Hlo H1 bL (by rw [hYe]; exact K) hz
    · rw [vm, abs_neg, abs_one, abs_of_pos H0]; exact H1'
    · rw [abs_of_pos H0]; linarith only [H1']
    · rw [abs_of_pos H0]; exact H1
  · simp only [hs, ite_false]
    have hx0 := s2 (not_lt.1 hs)
    rw [abs_of_neg hx0] at h1
    have h17 : Real.exp (val x) ≤ 16 / 17 := by
      have := Real.add_one_le_exp (-val x)
      rw [Real.exp_neg] at this
      have h3 : 17 / 16 ≤ (Real.exp (val x))⁻¹ := by linarith only [this, h1]
      rw [show (16 : ℝ) / 17 = (17 / 16)⁻¹ by norm_num]
      exact le_inv_of_le_inv₀ (by norm_num) h3
    have H1' : val H ≤ 1 := by
      norm_num at K' bL' ⊢; linarith only [K'.2, bL'.1, h17, H0]
    refine midMEnd_spec fm fH fH fL ?_ ?_ ?_ (by rw [vm]; ring) Hlo H1 bL (by rw [hYe]; exact K) hz
    · rw [vm, abs_neg, abs_one, abs_of_pos H0]; exact H1'
    · rw [vm, abs_neg, abs_one]; norm_num
    · rw [vm, abs_neg, abs_one]; norm_num

private theorem wordAbs_midM : wordAbs wMidLoM.toNat = 1 / 16 ∧ wordAbs wMidHiM.toNat = 8 := by
  change wordAbs 0x3fb0000000000000 = 1 / 16 ∧ wordAbs 0x4020000000000000 = 8
  unfold wordAbs; norm_num

/-- **The second stage is correctly rounded**, given a correctly rounded program behind it. -/
theorem midMFn_spec {E : List (BitVec 64)} (hE : p0TabOK E = true) (hE' : ddExpOK E = true)
    {slow : Fn1D} (hS : Expm1Spec64CR slow.run) (slowName name : String) :
    Expm1Spec64CR (midMFn E slow slowName name).run := by
  rw [show (midMFn E slow slowName name).run = midMF E slow.run from
    funext (midMFn_run E slow slowName name)]
  obtain ⟨hcr, hhi, hnan, hinf, hninf, h0⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → |val x| < 1 / 16 ∨ 8 ≤ |val x|) →
      midMF E slow.run x = slow.run x := fun x hx =>
    quickShell_out (by decide) (by decide) (by decide) wordAbs_midM.1 wordAbs_midM.2 _ _ hx
  have hL : 6931 / 10000 < Real.log 2 := by have := Real.log_two_gt_d9; linarith only [this]
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_, fun x hx h => ?_⟩
  · unfold midMF
    rcases quickShell_ge (lo := wMidLoM) (by decide) (by decide) (by decide) wordAbs_midM.1
      wordAbs_midM.2 _ slow.run x with ⟨-, hxl, hxa, he⟩ | he
    · rw [he]; exact midM_spec hE hE' hx hxl hxa (hcr x hx h1024)
    · rw [he]; exact hcr x hx h1024
  · rw [hslow x (fun _ => .inr (le_abs.2 (.inl (by linarith only [h, hL]))))]; exact hhi x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf
  · rw [hslow x (fun _ => .inl (by rw [h, abs_zero]; norm_num))]; exact h0 x hx h

end Mathri.Expm1
