/-
`mathri_expx2f_cr` and `mathri_expx2f_in` (`Mathri.Special.Expx2.shape` around the kernel `expx2K`) in every
rounding mode, from the axiom `Mathri.TMD.expx2f_cell` and the checks of the exceptions
(`Mathri.Special.Expx2.CROK`): for `2^-13 ≤ |x| < 0x1.2d6acp3` the kernel within `5·2^-54·e^(x²)` or the
exception, in the cell of `e^(x²)`; for `0 < |x| < 2^-13`, `1 + 2^-40` in the cell above `1` with
it; from `0x1.2d6acp3` on `e^(x²) ≥ 2^128`.
-/
module

public import Mathri.Special.Expx2.F32.Fn
public import Mathri.Special.Expx2.F32.CR.TMD
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Ops
import Mathri.F32.Decode
import Mathri.F64.Mode
import Mathri.F64.ModeRound
import Mathri.Real.Log2
import Mathri.F32.Cmp

@[expose] public section

namespace Mathri.Special.Expx2

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Ndtr
open Mathri.F32 (inf32 ninf32)
open Mathri.Exp2.F64.AnyMode.Data (T512)
open Mathri.Erfc (erfcZ)

set_option exponentiation.threshold 2000

/-- The words of the kernel's range: those the exceptions may have. -/
def inRange (w : ℕ) : Bool := decide (wLo ≤ w) && decide (w < wHi)

/-- The checks of the exceptions `X` against the axiom's list. -/
structure CROK (X near : List (ℕ × ℕ)) : Prop where
  exc : excOK X near = true
  cov : cover near X = true
  rng : excIn X inRange = true

private theorem wa_lo : F32.wordAbs32 0x39000000 = 1 / 2 ^ 13 := by unfold F32.wordAbs32; norm_num
private theorem wa_hi : F32.wordAbs32 0x4116b560 = 9876832 / 2 ^ 20 := by unfold F32.wordAbs32; norm_num

private theorem wa_hi' : F32.wordAbs32 0x4116b55f = 9876831 / 2 ^ 20 := by
  unfold F32.wordAbs32; norm_num

private theorem two_eq : (2 : ℝ) ^ 128 = Real.exp (128 * Real.log 2) := by
  rw [show (128 : ℝ) * Real.log 2 = ((128 : ℕ) : ℝ) * Real.log 2 by norm_num, Real.exp_nat_mul,
    Real.exp_log (by norm_num)]

/-- From `128·log 2` up the result is at least `2^128`. -/
private theorem two_le {v : ℝ} (h : 128 * Real.log 2 ≤ v ^ 2) : 2 ^ 128 ≤ expx2 v := by
  rw [two_eq]; exact Real.exp_le_exp.2 h

private theorem sq_hi {v : ℝ} (h : 9876832 / 2 ^ 20 ≤ v) : 128 * Real.log 2 ≤ v ^ 2 := by
  have h1 := pow_le_pow_left₀ (by norm_num) h 2
  have h2 := Mathri.Real.ln2_mem.2
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h2
  norm_num at h1 h2 ⊢
  linarith only [h1, h2]

theorem expx2_pos (x : ℝ) : 0 < expx2 x := Real.exp_pos _

/-- Below `0x1.2d6acp3` the result and a little more are below the largest binary32. -/
private theorem le_max {v : ℝ} (h0 : 0 ≤ v) (h : v ≤ 9876831 / 2 ^ 20) :
    expx2 v + 1 / 2 ^ 30 * expx2 v ≤ F32.maxR := by
  have h1 := pow_le_pow_left₀ h0 h 2
  have h2 := Mathri.Real.ln2_mem.1
  unfold Mathri.Real.ln2Lo at h2
  push_cast at h2
  have h3 : v ^ 2 ≤ 128 * Real.log 2 - 1 / 2 ^ 19 := by
    norm_num at h1 h2 ⊢
    linarith only [h1, h2]
  have h4 : expx2 v ≤ 2 ^ 128 * Real.exp (-(1 / 2 ^ 19)) := by
    rw [two_eq, ← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith only [h3])
  have h5 : Real.exp (-(1 / 2 ^ 19)) ≤ 1 - 1 / 2 ^ 20 := by
    have := Real.add_one_le_exp (1 / 2 ^ 19 : ℝ)
    rw [Real.exp_neg]
    refine (inv_anti₀ (by norm_num) this).trans (by norm_num)
  have h6 := mul_le_mul_of_nonneg_left h5 (by positivity : (0 : ℝ) ≤ 2 ^ 128)
  rw [F32.maxR, F32.posMax_eq]
  norm_num at h4 h6 ⊢
  linarith only [h4, h6]

/-- **The kernel's promise.** -/
theorem kerOK {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : NearCell expx2 Mathri.TMD.expx2fDom 50 near) : KerOK shape expx2K X expx2 := by
  intro m x hx hge h0
  have hw := F32.bits32_lt x
  have hp : 0 < F32.val x := lt_of_le_of_ne (hge rfl) (Ne.symm h0)
  have hnz := word_ne0 hx h0
  by_cases hr : inRange (ExecFloat.Binary.toNatBits x) = true
  · refine .inl ?_
    unfold inRange wLo wHi at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    have h1 := le_word hx hp (by norm_num) wa_lo hr.1
    have h2 := lt_word hx hp (by norm_num) wa_hi hr.2
    have hk : expx2K m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) =
        Mathri.Exp.expE T512 m (sqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) := by
      unfold expx2K wLo wHi
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, ite_eq_right (by omega), ite_eq_left hr.2]
    rw [hk]
    have hle := word_le hx hp (c := 0x4116b55f) (by norm_num) wa_hi' (by omega)
    obtain ⟨yf, ye⟩ := expSq_spec m hx (by rw [abs_of_pos hp]; linarith only [h2])
    have hF := expx2_pos (F32.val x)
    have hM := le_max hp.le hle
    have e : Real.exp (F32.val x ^ 2) = expx2 (F32.val x) := rfl
    rw [e] at ye
    refine good_of_near hax h.exc h.cov hx ⟨h1, h2⟩ hF yf
      (ye.trans (mul_le_mul_of_nonneg_right (by norm_num) hF.le)) ?_
    have ye' := (abs_le.1 ye).2
    linarith only [ye', hM, hF]
  · have hr' : inRange (ExecFloat.Binary.toNatBits x) = false := by simpa using hr
    rw [erfcZ_none h.rng hw hr']
    unfold inRange wLo wHi at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    unfold expx2K wLo wHi
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    by_cases hlo : ExecFloat.Binary.toNatBits x < 0x39000000
    · refine .inl ?_
      have hv := lt_word hx hp (by norm_num) wa_lo hlo
      have hv2 : F32.val x ^ 2 < 1 / 2 ^ 26 := by
        have := mul_self_lt_mul_self hp.le hv
        rw [pow_two]; linarith only [this]
      have hv0 : 0 < F32.val x ^ 2 := by positivity
      rw [ite_eq_left hlo]
      have hz' : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = 0#32 := by
        intro hz
        have := congrArg BitVec.toNat hz
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw] at this
        simp at this; omega
      rw [ite_eq_right hz']
      have hb := Real.abs_exp_sub_one_le (x := F32.val x ^ 2)
        (by rw [abs_of_pos hv0]; linarith only [hv2])
      rw [abs_of_pos hv0] at hb
      have g1 : F32.g25 (127 * 2 ^ 24) = 1 := by unfold F32.g25; norm_num
      have g2 : F32.g25 (127 * 2 ^ 24 + 1) = 1 + 1 / 2 ^ 24 := by unfold F32.g25; norm_num
      exact inCell_word (q := 1 + 1 / 2 ^ 40) (by unfold Erfc.wOneP; decide +kernel) _
        (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num)
        (by rw [g1]; exact Real.one_lt_exp_iff.2 hv0)
        (by rw [g2]; unfold expx2; linarith only [(abs_le.1 hb).2, hv2])
    · have hv := le_word hx hp (by norm_num) wa_hi (by omega)
      rw [ite_eq_right hlo, ite_eq_right (by omega)]
      exact .inr ⟨rfl, rfl, two_le (sq_hi hv)⟩

private theorem one_spec : Fin64 (f64w Erfc.wOne) ∧ val (f64w Erfc.wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := Erfc.wOne) (q := 1) (by unfold Erfc.wOne; decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

theorem expx2_zero : expx2 0 = 1 := by simp [expx2]

/-- **At `±0`**: `1` exactly. -/
theorem zeroOK {X near : List (ℕ × ℕ)} (h : CROK X near) : ZeroOK shape expx2K X expx2 := by
  constructor
  · intro m x hx hs h0
    have hz : ExecFloat.Binary.toNatBits x = 0 := by
      have := F32.word_zero hx h0
      rwa [Nat.mod_eq_of_lt (hs rfl)] at this
    rw [erfcZ_none h.rng (F32.bits32_lt x) (by rw [hz]; rfl), expx2_zero]
    have hk : expx2K m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = f64w Erfc.wOne := by
      unfold expx2K
      rw [hz, ite_eq_left (by decide), ite_eq_left rfl]
    rw [hk, ← one_spec.2]
    refine rndM_isRound m one_spec.1 (by rw [one_spec.2]; norm_num) ?_
      (by rw [one_spec.2]; norm_num) rfl
    rw [one_spec.2, F32.maxR, F32.posMax_eq]
    norm_num
  · show F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000) ∧
      F32.val (ExecFloat.Binary.ofNatBits 0x3f800000) = expx2 0
    obtain ⟨f, v⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
    exact ⟨f, by rw [v, expx2_zero]; norm_num⟩

theorem expx2_abs (x : ℝ) : expx2 |x| = expx2 x := by unfold expx2; rw [sq_abs]

/-! ## The programs -/

/-- **`mathri_expx2f_cr` in every mode**, from the checks and the axiom's statement. -/
theorem cr_spec {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : NearCell expx2 Mathri.TMD.expx2fDom 50 near) {H : ExHash} (hH : cpHashOK H X = true)
    (name : String) (m : Mode) : Spec32RM m ((⟨name, crIR shape X H expx2IR⟩ : Fn1).runM m) := by
  rw [show (⟨name, crIR shape X H expx2IR⟩ : Fn1).runM m = crF shape expx2K X m from
    funext (crIR_runM shape hH expx2IR_evalM name m)]
  exact ⟨crF_isRound (fun _ => expx2_abs) (kerOK h hax) (zeroOK h) m,
    crF_special shape expx2K X m (fun _ => rfl)⟩

/-- **`mathri_expx2f_in` in every mode**, from the checks and the axiom's statement. -/
theorem in_spec {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : NearCell expx2 Mathri.TMD.expx2fDom 50 near) {H : ExHash} (hH : cpHashOK H X = true)
    (name : String) (m : Mode) : Spec32In ((⟨name, inIR shape X H expx2IR⟩ : Fn1I).runM m) := by
  rw [show (⟨name, inIR shape X H expx2IR⟩ : Fn1I).runM m =
      fun x => ((inF shape expx2K X m x).1, (inF shape expx2K X m x).2.1) from
    funext (inIR_runM shape hH expx2IR_evalM name m)]
  obtain ⟨s1, s2, s3⟩ := inF_special shape expx2K X m (fun _ => rfl)
  exact ⟨inF_enclX (fun _ => expx2_abs) (kerOK h hax) (zeroOK h) m, s1,
    by simp only [s2]; rfl, by simp only [s3]; rfl⟩

/-- **Round to nearest**: `Spec32CR`. -/
theorem spec32CR_of_RM {f : Binary32 → Binary32} (h : Spec32RM .nearest f) : Spec32CR f := by
  have hhi : ∀ x : Binary32, F32.Fin32 x → F32.val x ^ 2 < 128 * Real.log 2 →
      |F32.val x| ≤ 9876831 / 2 ^ 20 := by
    intro x hx hv
    by_contra hc
    have hw : 0x4116b560 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
      by_contra hw
      have hcmp := F32.word_cmp32 hx (c := 0x4116b55f) (by norm_num)
      rw [wa_hi'] at hcmp
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x4116b55f with h' | h'
      · exact hc (hcmp.1 h').le
      · exact hc (hcmp.2.1 (by omega)).le
    have := Erfc.le_abs_word hx (by norm_num) wa_hi hw
    have h2 := sq_hi this
    rw [sq_abs] at h2
    linarith only [h2, hv]
  refine ⟨fun x hx hv => rn_of_isRound (expx2_pos _).le ?_ (h.1 x hx), fun x hx hv => ?_, h.2⟩
  · have hl := le_max (abs_nonneg _) (hhi x hx hv)
    rw [expx2_abs] at hl
    have hp := expx2_pos (F32.val x)
    linarith only [hl, hp]
  · exact rn_ovf (two_le hv) (h.1 x hx)

end Mathri.Special.Expx2
