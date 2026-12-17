/-
**The accurate paths of the correctly rounded binary64 `2^x - 1` keep their promise** (axiom
`Mathri.TMD.exp2m1_tmd`) away from the tiny inputs: on a finite `x`, the series for
`2^-53 ≤ |x| < 23/256` (`e2AccSPath_spec`), and `expm1`'s differences of `2^X` on `exp2`'s exact
`Y = (x + 2048)·2^128` for `23/256 ≤ x ≤ 1024 - 2^-45` (`e2AccPPath_spec`) and
`-54 < x ≤ -23/256` (`e2AccNPath_spec`), are finite and hold `RN(2^x - 1)`.

The series runs on `a = ⌊|x|·⌊log 2·2^192⌋/2^192⌋·2^-190`, within `2^-136·|x|` of `|x|·log 2`
(`e2_close`).
-/
module

public import Mathri.Exp2m1.F64.CR.AccEval
public import Mathri.Exp2m1.F64.CR.TMD
public import Mathri.Expm1.F64.Fn
import Mathri.Exp2m1.F64.CR.AccS
import Mathri.Exp2m1.F64.CR.ExpPath
import Mathri.Expm1.F64.CR.AccP
import Mathri.Expm1.F64.CR.AccN
import Mathri.Exp2.F64.CR.AccRed
import Mathri.Atan.F64.CR.AccSpecWord
import Mathri.Atan.F64.CR.AccOut
import Mathri.Real.Exp2
import Mathri.F64.Exact
import Mathri.F64.Word
import Mathri.F64.Bits
import Mathri.IR.LinWord

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 Mathri.Exp2 Mathri.Expm1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR.Lin (ow ow_toNat)
open Mathri.Atan (aF arcA arcS arcOut)

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The axiom, with its width written out. -/
theorem e2_tmd {x : Binary64} (hx : Fin64 x) (hlo : -54 < val x) (hhi : val x < 1024)
    (h54 : val x ≠ 54) :
    Model.roundAt fmt ((2 : ℝ) ^ val x - 1 - |(2 : ℝ) ^ val x - 1| / 2 ^ 118) =
      Model.roundAt fmt ((2 : ℝ) ^ val x - 1 + |(2 : ℝ) ^ val x - 1| / 2 ^ 118) :=
  Mathri.TMD.exp2m1_tmd x hx hlo hhi h54

/-- `σ·RN(v)` is `RN(E)` when `σE = |E|` and `v` is within the axiom's width of `|E|` (a copy of
`expm1`'s private `em_round_sgn`). -/
theorem e2_round_sgn {E v : ℝ} (s : Bool) (hs : (if s then -1 else 1) * E = |E|)
    (htmd : Model.roundAt fmt (E - |E| / 2 ^ 118) = Model.roundAt fmt (E + |E| / 2 ^ 118))
    (hv : abs (v - |E|) ≤ |E| / 2 ^ 118) :
    (if s then -1 else 1) * Model.roundAt fmt v = Model.roundAt fmt E := by
  have hB : 0 ≤ |E| / 2 ^ 118 := by positivity
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at hs ⊢
    rw [← hs] at htmd hv
    exact round_eq_of_tmd64 (by rw [hs]; positivity) htmd hv
  · simp only [↓reduceIte, neg_one_mul] at hs ⊢
    rw [← Model.roundAt_neg_nearest]
    refine round_eq_of_tmd64 hB htmd ?_
    rw [show -v - E = -(v - -E) by ring, abs_neg, hs]; exact hv

/-- **The accurate path on `[23/256, 1024 - 2^-45]`.** -/
theorem e2AccPPath_spec {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true)
    {x : Binary64} (hx : Fin64 x) (ha : 23 / 256 ≤ val x) (hhi : val x ≤ 1024 - 1 / 2 ^ 45)
    (h54 : val x ≠ 54) :
    Fin64 (accPF D (wordOf x)) ∧ val (accPF D (wordOf x)) = Model.roundAt fmt ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨hE1, hE2, hY⟩ := a64Red_spec hx (by linarith only [ha]) (by linarith only [hhi])
    (by rw [abs_of_pos (by linarith only [ha])]; linarith only [ha])
  have hX2 := two_rpow_17 ha
  have htmd := e2_tmd hx (by linarith only [ha]) (by linarith only [hhi]) h54
  rw [abs_of_pos (by linarith only [hX2])] at htmd
  obtain ⟨hip1, -, hYl, hD1, hD2, hfin, hval⟩ := emAccP_spec hD (le_of_eq hY)
    (by rw [hY]; linarith only) (by linarith only [ha]) hhi hX2 htmd
  have hw : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := ow_toNat (toNatBits_lt64 x)
  have hok : E2POK D (a64Red (wordOf x).toNat) := by rw [hw]; exact ⟨hYl, hip1, hD1, hD2⟩
  rw [accPF_eval hL (by rw [hw]; exact hE1) (by rw [hw]; exact hE2) hok, hw]
  exact ⟨hfin, hval⟩

/-- **The accurate path on `(-54, -23/256]`.** -/
theorem e2AccNPath_spec {D : A64Data} (hD : A64DataOK D = true) (hL : A64LinOK D = true)
    {x : Binary64} (hx : Fin64 x) (ha : val x ≤ -(23 / 256)) (hlo : -54 < val x) :
    Fin64 (accNF D (wordOf x)) ∧ val (accNF D (wordOf x)) = Model.roundAt fmt ((2 : ℝ) ^ val x - 1) := by
  obtain ⟨hE1, hE2, hY⟩ := a64Red_spec hx (by linarith only [hlo]) (by linarith only [ha])
    (by rw [abs_of_neg (by linarith only [ha])]; linarith only [ha])
  have hX2 := two_rpow_16 ha
  have htmd := e2_tmd hx hlo (by linarith only [ha]) (by intro h; linarith only [h, ha])
  rw [abs_of_neg (by linarith only [hX2]), neg_sub] at htmd
  obtain ⟨hip1, hip2, hYl, hV1, hV2, hfin, hval⟩ := emAccN_spec hD (le_of_eq hY)
    (by rw [hY]; linarith only) (by linarith only [hlo]) (by linarith only [ha])
    (by linarith only [hX2]) htmd
  have hw : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := ow_toNat (toNatBits_lt64 x)
  have hok : E2NOK D (a64Red (wordOf x).toNat) := by rw [hw]; exact ⟨hYl, hip1, hip2, hV1, hV2⟩
  rw [accNF_eval hL (by rw [hw]; exact hE1) (by rw [hw]; exact hE2) hok, hw]
  exact ⟨hfin, hval⟩

/-- `|e^(σa) - 1|` moves by at most `2^-128·|e^(σb) - 1|` when `a` moves by `2^-130·b`, so a
`2^-120` approximation of the first is a `2^-118` approximation of the second. -/
theorem e2_close {a b V σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (hb0 : 0 < b) (hb1 : b ≤ 1 / 16)
    (hab : |a - b| ≤ b / 2 ^ 130)
    (hV : abs (V - |Real.exp (σ * a) - 1|) ≤ |Real.exp (σ * a) - 1| / 2 ^ 120) :
    abs (V - |Real.exp (σ * b) - 1|) ≤ |Real.exp (σ * b) - 1| / 2 ^ 118 := by
  have hσa : |σ| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hab1 : |σ * a - σ * b| ≤ b / 2 ^ 130 := by rw [← mul_sub, abs_mul, hσa, one_mul]; exact hab
  have hb' : |σ * b| = b := by rw [abs_mul, hσa, one_mul, abs_of_pos hb0]
  -- `e^(σb) ≤ 9/8`
  have heb : Real.exp (σ * b) ≤ 9 / 8 := by
    have h := Real.abs_exp_sub_one_le (x := σ * b) (by rw [hb']; linarith only [hb1])
    rw [hb'] at h; have := (abs_le.1 h).2; linarith only [this, hb1]
  -- `|e^(σb) - 1| ≥ 15b/16`
  have hEb : b * (15 / 16) ≤ |Real.exp (σ * b) - 1| := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := σ * b) (by rw [hb']; linarith only [hb1])
    have h2 := abs_sub_abs_le_abs_sub (σ * b) (Real.exp (σ * b) - 1)
    rw [hb', abs_sub_comm (σ * b)] at h2
    have h3 : (σ * b) ^ 2 = b * b := by rw [← sq_abs, hb', sq]
    have h4 : b * b ≤ b * (1 / 16) := mul_le_mul_of_nonneg_left hb1 hb0.le
    rw [h3] at h
    linarith only [h, h2, h4]
  -- `|e^(σa) - e^(σb)| ≤ 9/4·2^-130·b`
  have hd : |(Real.exp (σ * a) - 1) - (Real.exp (σ * b) - 1)| ≤ 9 / 4 * (b / 2 ^ 130) := by
    have e : (Real.exp (σ * a) - 1) - (Real.exp (σ * b) - 1) =
        Real.exp (σ * b) * (Real.exp (σ * a - σ * b) - 1) := by
      rw [mul_sub, ← Real.exp_add]; ring_nf
    rw [e, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb2 : b / 2 ^ 130 ≤ b := by
      have : (0 : ℝ) < 2 ^ 130 := by positivity
      rw [div_le_iff₀ this]; nlinarith only [hb0]
    have h := Real.abs_exp_sub_one_le (x := σ * a - σ * b) (by linarith only [hab1, hb1, hb2])
    have := mul_le_mul heb (h.trans (by linarith only [hab1] : 2 * |σ * a - σ * b| ≤ 2 * (b / 2 ^ 130)))
      (abs_nonneg _) (by norm_num)
    linarith only [this]
  have h2 := abs_abs_sub_abs_le_abs_sub (Real.exp (σ * a) - 1) (Real.exp (σ * b) - 1)
  have h3 := abs_sub_le V (|Real.exp (σ * a) - 1|) (|Real.exp (σ * b) - 1|)
  have h4 : |Real.exp (σ * a) - 1| ≤ |Real.exp (σ * b) - 1| + 9 / 4 * (b / 2 ^ 130) := by
    have := abs_sub_abs_le_abs_sub (Real.exp (σ * a) - 1) (Real.exp (σ * b) - 1)
    linarith only [this, hd]
  linarith only [h3, hV, h4, hd, h2, hEb, hb0]

/-- `a = e2A(w)·2^-190` within `2^-130·|x|·log 2` of `|x|·log 2`. -/
theorem e2A_real {w : ℕ} {t : ℝ} (hA : (arcA w : ℝ) = t * 2 ^ 190) (ht : 1 / 2 ^ 53 ≤ t) :
    |(e2A w : ℝ) / 2 ^ 190 - t * Real.log 2| ≤ t * Real.log 2 / 2 ^ 130 ∧
      (e2A w : ℝ) / 2 ^ 190 ≤ t * Real.log 2 := by
  obtain ⟨hL1, hL2⟩ := Mathri.Real.ln2_256
  have hl0 := Real.log_two_gt_d9
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ht
  -- `wL192`
  have n1 : wL192 * 2 ^ 64 ≤ Mathri.Real.ln2N256 := Nat.div_mul_le_self _ _
  have n2 : Mathri.Real.ln2N256 < (wL192 + 1) * 2 ^ 64 := by
    unfold wL192; rw [Nat.add_mul, one_mul]
    have := Nat.mod_add_div Mathri.Real.ln2N256 (2 ^ 64)
    have := Nat.mod_lt Mathri.Real.ln2N256 (show 0 < 2 ^ 64 by norm_num)
    rw [Nat.mul_comm]; omega
  have r1 : (wL192 : ℝ) * 2 ^ 64 ≤ Mathri.Real.ln2N256 := by exact_mod_cast n1
  have r2 : (Mathri.Real.ln2N256 : ℝ) < (wL192 + 1) * 2 ^ 64 := by exact_mod_cast n2
  have w1 : (wL192 : ℝ) ≤ Real.log 2 * 2 ^ 192 := by nlinarith only [r1, hL1]
  have w2 : Real.log 2 * 2 ^ 192 < wL192 + 2 := by nlinarith only [r2, hL2]
  -- `e2A`
  have m1 : e2A w * 2 ^ 192 ≤ arcA w * wL192 := Nat.div_mul_le_self _ _
  have m2 : arcA w * wL192 < (e2A w + 1) * 2 ^ 192 := by
    unfold e2A; rw [Nat.add_mul, one_mul]
    have := Nat.mod_add_div (arcA w * wL192) (2 ^ 192)
    have := Nat.mod_lt (arcA w * wL192) (show 0 < 2 ^ 192 by norm_num)
    rw [Nat.mul_comm (arcA w * wL192 / 2 ^ 192)]; omega
  have q1 : (e2A w : ℝ) * 2 ^ 192 ≤ arcA w * wL192 := by exact_mod_cast m1
  have q2 : (arcA w : ℝ) * wL192 < (e2A w + 1) * 2 ^ 192 := by exact_mod_cast m2
  rw [hA] at q1 q2
  have hle : (e2A w : ℝ) / 2 ^ 190 ≤ t * Real.log 2 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith only [q1, w1, ht0]
  have hge : t * Real.log 2 - t * (2 / 2 ^ 192) - 1 / 2 ^ 190 ≤ (e2A w : ℝ) / 2 ^ 190 := by
    rw [le_div_iff₀ (by positivity)]; nlinarith only [q2, w2, ht0]
  refine ⟨?_, hle⟩
  rw [abs_sub_comm, abs_of_nonneg (by linarith only [hle])]
  have : (1 : ℝ) / 2 ^ 190 ≤ t / 2 ^ 137 := by
    rw [show (1 : ℝ) / 2 ^ 190 = 1 / 2 ^ 53 / 2 ^ 137 by norm_num]
    exact div_le_div_of_nonneg_right ht (by norm_num)
  nlinarith only [hge, this, ht0, hl0]

/-- **The accurate path on `2^-53 ≤ |x| < 23/256`.** -/
theorem e2AccSPath_spec {x : Binary64} (hx : Fin64 x) (ha0 : 1 / 2 ^ 53 ≤ |val x|)
    (ha1 : |val x| < 23 / 256) :
    Fin64 (accSF (wordOf x)) ∧ val (accSF (wordOf x)) = Model.roundAt fmt ((2 : ℝ) ^ val x - 1) := by
  have hl0 := Real.log_two_gt_d9
  have hl1 := Real.log_two_lt_d9
  obtain ⟨-, -, -, -, hA, hsgn⟩ := Mathri.Atan.arc_word hx (by linarith only [ha0])
  set w := ExecFloat.Binary.toNatBits x with hwd
  set t := |val x| with htd
  have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) ha0
  obtain ⟨hab, hle⟩ := e2A_real hA ha0
  set a := (e2A w : ℝ) / 2 ^ 190 with had
  set b := t * Real.log 2 with hbd
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 / 16 := by nlinarith only [ha1, hl1, ht0]
  have hb2 : 1 / 2 ^ 53 * 0.6931471803 ≤ b := by nlinarith only [ha0, hl0, ht0]
  have ha0' : 1 / 2 ^ 54 ≤ a := by
    have := (abs_le.1 hab).1
    have : b / 2 ^ 130 ≤ b / 2 := by gcongr; norm_num
    linarith only [‹-(b / 2 ^ 130) ≤ a - b›, this, hb2]
  have ha1' : a < 1 / 16 := by
    have : t * Real.log 2 < 1 / 16 := by nlinarith only [ha1, hl1, ht0]
    linarith only [hle, this]
  have hAa : (e2A w : ℝ) = a * 2 ^ 190 := by rw [had]; field_simp
  obtain ⟨hX, hY, hV1, hV2, herr⟩ := smV_real (sg := arcS w) hAa ha0' ha1'
  set σ : ℝ := if arcS w then -1 else 1 with hσd
  have hσ : σ = 1 ∨ σ = -1 := by
    rw [hσd]; cases arcS w
    · exact Or.inl rfl
    · exact Or.inr rfl
  have herr' := e2_close hσ hb0 hb1 hab herr
  have hE : (2 : ℝ) ^ val x = Real.exp (σ * b) := by
    rw [Real.rpow_def_of_pos (by norm_num), hsgn, hbd]; ring_nf
  -- the conditions of the program
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 x
  have ha192 : arcA w < 2 ^ 192 := by
    have : (arcA w : ℝ) < 2 ^ 192 := by rw [hA]; nlinarith only [ha1, ht0]
    exact_mod_cast this
  have ha8 : e2A w * 8 ≤ aF := by
    have : (e2A w : ℝ) * 8 ≤ 2 ^ 190 := by rw [hAa]; nlinarith only [ha1']
    have : ((e2A w * 8 : ℕ) : ℝ) ≤ ((aF : ℕ) : ℝ) := by
      rw [Nat.cast_mul]; simp only [aF, Nat.cast_pow, Nat.cast_ofNat]; linarith only [this]
    exact_mod_cast this
  have hok : E2SOK w := ⟨hw64, ha192, ha8, hX, hY, hV1, hV2⟩
  have hev : accSF (wordOf x) = ExecFloat.Binary.ofNatBits (e2AccSW w) := accSF_eval hok
  obtain ⟨fo, vo⟩ := Mathri.Atan.arcOut_spec hV1 hV2 (arcS w)
  rw [hev]
  refine ⟨fo, ?_⟩
  rw [show e2AccSW w = arcOut (smV (arcS w) (e2A w)) (arcS w) from rfl, vo, hE]
  have hs : (if arcS w then -1 else 1) * (Real.exp (σ * b) - 1) = |Real.exp (σ * b) - 1| := by
    cases h : arcS w
    · have : σ = 1 := by rw [hσd, h]; rfl
      rw [this, one_mul, abs_of_nonneg (by have := Real.add_one_le_exp b; linarith only [this, hb0])]
      simp
    · have : σ = -1 := by rw [hσd, h]; rfl
      rw [this, abs_of_neg (by
        have := Real.exp_lt_one_iff.2 (show -1 * b < 0 by linarith only [hb0]); linarith only [this])]
      simp
  have htmd := e2_tmd hx (by linarith only [neg_abs_le (val x), ha1])
    (by linarith only [le_abs_self (val x), ha1]) (by intro h; rw [htd, h] at ha1; norm_num at ha1)
  rw [hE] at htmd
  exact e2_round_sgn (arcS w) hs htmd herr'

end Mathri.Exp2m1
