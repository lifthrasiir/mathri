/-
`mathri_expmx2f_cr` and `mathri_expmx2f_in` (`Mathri.Special.Expmx2.shape` around the kernel `expmx2K`) in
every rounding mode, from the axiom `Mathri.TMD.expmx2f_cell` and the checks of the exceptions
(`Mathri.Special.Expmx2.CROK`): for `2^-13 ≤ |x| < 10.25` the kernel within `5·2^-54·e^(-x²)` or the
exception, in the cell of `e^(-x²)`; for `0 < |x| < 2^-13`, `1 - 2^-40` in the cell below `1` with
it; from `10.25` on `e^(-x²) < 2^-150`, with `2^-200`.
-/
module

public import Mathri.Special.Expmx2.F32.Fn
public import Mathri.Special.Expmx2.F32.CR.TMD
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Ops
import Mathri.F32.Decode
import Mathri.F64.Mode
import Mathri.F64.ModeRound
import Mathri.Real.Log2

@[expose] public section

namespace Mathri.Special.Expmx2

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
private theorem wa_hi : F32.wordAbs32 0x41240000 = 41 / 4 := by unfold F32.wordAbs32; norm_num

theorem expmx2_pos (x : ℝ) : 0 < expmx2 x := Real.exp_pos _

theorem expmx2_le_one (x : ℝ) : expmx2 x ≤ 1 := Real.exp_le_one_iff.2 (by
  have : 0 ≤ x ^ 2 := by positivity
  linarith only [this])

/-- From `10.25` on, `e^(-x²) < 2^-150`. -/
private theorem tiny {v : ℝ} (h : 41 / 4 ≤ v) : expmx2 v < 1 / 2 ^ 150 := by
  have h1 := pow_le_pow_left₀ (by norm_num) h 2
  have h2 := Mathri.Real.ln2_mem.2
  unfold Mathri.Real.ln2Hi at h2
  push_cast at h2
  have e : (1 : ℝ) / 2 ^ 150 = Real.exp (-(((150 : ℕ) : ℝ) * Real.log 2)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log (by norm_num), one_div]
  rw [e]
  refine Real.exp_lt_exp.2 ?_
  norm_num at h1 h2 ⊢
  linarith only [h1, h2]

/-- **The kernel's promise.** -/
theorem kerOK {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : NearCell expmx2 Mathri.TMD.expmx2fDom 50 near) : KerOK shape expmx2K X expmx2 := by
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
    have hk : expmx2K m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) =
        Mathri.Exp.expE T512 m (-(sqM m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)))) := by
      unfold expmx2K wLo wHi
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, ite_eq_right (by omega), ite_eq_left hr.2]
    rw [hk]
    obtain ⟨yf, ye⟩ := expNegSq_spec m hx (by rw [abs_of_pos hp]; linarith only [h2])
    have hF := expmx2_pos (F32.val x)
    have h1' := expmx2_le_one (F32.val x)
    have e : Real.exp (-F32.val x ^ 2) = expmx2 (F32.val x) := rfl
    rw [e] at ye
    refine good_of_near hax h.exc h.cov hx ⟨h1, h2⟩ hF yf
      (ye.trans (mul_le_mul_of_nonneg_right (by norm_num) hF.le)) ?_
    have ye' := (abs_le.1 ye).2
    rw [F32.maxR, F32.posMax_eq]
    have h3 : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith only [ye', h1', hF, h3]
  · have hr' : inRange (ExecFloat.Binary.toNatBits x) = false := by simpa using hr
    rw [erfcZ_none h.rng hw hr']
    unfold inRange wLo wHi at hr
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hr
    unfold expmx2K wLo wHi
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
      have hb := Real.add_one_le_exp (-F32.val x ^ 2)
      have g1 : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
      have g2 : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by unfold F32.g25; norm_num
      exact inCell_word (q := 1 - 1 / 2 ^ 40) (by unfold Erf.wOneM; decide +kernel) _
        (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num)
        (by rw [g1]; unfold expmx2; linarith only [hb, hv2])
        (by rw [g2]; exact Real.exp_lt_one_iff.2 (by linarith only [hv0]))
    · have hv := le_word hx hp (by norm_num) wa_hi (by omega)
      rw [ite_eq_right hlo, ite_eq_right (by omega)]
      refine .inl ?_
      have g1 : F32.g25 0 = 0 := by unfold F32.g25; norm_num
      have g2 : F32.g25 (0 + 1) = 1 / 2 ^ 150 := by unfold F32.g25; norm_num
      exact inCell_word (q := 1 / 2 ^ 200) (by unfold Erfc.wTiny64; decide +kernel) 0
        (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num)
        (by rw [g1]; exact expmx2_pos _) (by rw [g2]; exact tiny hv)

private theorem one_spec : Fin64 (f64w Erfc.wOne) ∧ val (f64w Erfc.wOne) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := Erfc.wOne) (q := 1) (by unfold Erfc.wOne; decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; norm_num⟩

theorem expmx2_zero : expmx2 0 = 1 := by simp [expmx2]

/-- **At `±0`**: `1` exactly. -/
theorem zeroOK {X near : List (ℕ × ℕ)} (h : CROK X near) : ZeroOK shape expmx2K X expmx2 := by
  constructor
  · intro m x hx hs h0
    have hz : ExecFloat.Binary.toNatBits x = 0 := by
      have := F32.word_zero hx h0
      rwa [Nat.mod_eq_of_lt (hs rfl)] at this
    rw [erfcZ_none h.rng (F32.bits32_lt x) (by rw [hz]; rfl), expmx2_zero]
    have hk : expmx2K m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = f64w Erfc.wOne := by
      unfold expmx2K
      rw [hz, ite_eq_left (by decide), ite_eq_left rfl]
    rw [hk, ← one_spec.2]
    refine rndM_isRound m one_spec.1 (by rw [one_spec.2]; norm_num) ?_
      (by rw [one_spec.2]; norm_num) rfl
    rw [one_spec.2, F32.maxR, F32.posMax_eq]
    norm_num
  · show F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000) ∧
      F32.val (ExecFloat.Binary.ofNatBits 0x3f800000) = expmx2 0
    obtain ⟨f, v⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
    exact ⟨f, by rw [v, expmx2_zero]; norm_num⟩

theorem expmx2_abs (x : ℝ) : expmx2 |x| = expmx2 x := by unfold expmx2; rw [sq_abs]

/-! ## The programs -/

/-- **`mathri_expmx2f_cr` in every mode**, from the checks and the axiom's statement. -/
theorem cr_spec {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : NearCell expmx2 Mathri.TMD.expmx2fDom 50 near) {H : ExHash} (hH : cpHashOK H X = true)
    (name : String) (m : Mode) : Spec32RM m ((⟨name, crIR shape X H expmx2IR⟩ : Fn1).runM m) := by
  rw [show (⟨name, crIR shape X H expmx2IR⟩ : Fn1).runM m = crF shape expmx2K X m from
    funext (crIR_runM shape hH expmx2IR_evalM name m)]
  exact ⟨crF_isRound (fun _ => expmx2_abs) (kerOK h hax) (zeroOK h) m,
    crF_special shape expmx2K X m (fun _ => rfl)⟩

/-- **`mathri_expmx2f_in` in every mode**, from the checks and the axiom's statement. -/
theorem in_spec {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : NearCell expmx2 Mathri.TMD.expmx2fDom 50 near) {H : ExHash} (hH : cpHashOK H X = true)
    (name : String) (m : Mode) : Spec32In ((⟨name, inIR shape X H expmx2IR⟩ : Fn1I).runM m) := by
  rw [show (⟨name, inIR shape X H expmx2IR⟩ : Fn1I).runM m =
      fun x => ((inF shape expmx2K X m x).1, (inF shape expmx2K X m x).2.1) from
    funext (inIR_runM shape hH expmx2IR_evalM name m)]
  obtain ⟨s1, s2, s3⟩ := inF_special shape expmx2K X m (fun _ => rfl)
  exact ⟨inF_enclX (fun _ => expmx2_abs) (kerOK h hax) (zeroOK h) m, s1,
    by simp only [s2]; rfl, by simp only [s3]; rfl⟩

/-- **Round to nearest**: `Spec32CR`. -/
theorem spec32CR_of_RM {f : Binary32 → Binary32} (h : Spec32RM .nearest f) : Spec32CR f := by
  refine ⟨fun x hx => rn_of_isRound (expmx2_pos _).le ?_ (h.1 x hx), h.2⟩
  have := expmx2_le_one (F32.val x)
  rw [F32.maxR, F32.posMax_eq]
  have h2 : (1 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
  linarith only [this, h2]

end Mathri.Special.Expmx2
