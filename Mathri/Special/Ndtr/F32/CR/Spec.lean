/-
`mathri_ndtrf_cr` and `mathri_ndtrf_in` (`Mathri.Special.Ndtr.shape` around the kernel `ndtrK`) in every
rounding mode, from the axiom `Mathri.TMD.ndtrf_cell` and the checks of the exceptions
(`Mathri.Special.Ndtr.CROK`):

* for `2^-26 ≤ |x|` and `-0x1.c76074p3 < x < 0x1.64p2`, the kernel within `2^-48·Φ(x)`
  (`ndtrK_spec`) or the exception, in the cell of `Φ(x)` (`Mathri.Special.Ndtr.good_of_near`);
* for `0 < |x| < 2^-26`, `1/2 ± 2^-41` lies in the cell above or below `1/2` with `Φ(x)`;
* below, `Φ(x) < 2^-150` with `2^-200`; above, `1 - 2^-25 < Φ(x) < 1` with `1 - 2^-40`.
-/
module

public import Mathri.Special.Ndtr.F32.Kernel
public import Mathri.Special.Ndtr.F32.CR.TMD
public import Mathri.Special.Ndtr.Spec
import Mathri.Erfc.F32.Range
import Mathri.Erf.F32.Range
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Special.Ndtr

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Numerics
open Mathri.F32 (inf32 ninf32)
open Mathri.Erfc (erfcZ)

set_option exponentiation.threshold 2000

/-- The words of the kernel's range: those the exceptions may have. -/
def inRange (w : ℕ) : Bool :=
  decide (wLo ≤ w % 2 ^ 31) && (decide (w < wPos) || (decide (2 ^ 31 ≤ w) && decide (w % 2 ^ 31 < wNeg)))

/-- The checks of the exceptions `X` against the axiom's list. -/
structure CROK (X near : List (ℕ × ℕ)) : Prop where
  exc : excOK X near = true
  cov : cover near X = true
  rng : excIn X inRange = true

private theorem wa_neg : F32.wordAbs32 0x4163b03a = 14921786 / 2 ^ 20 := by
  unfold F32.wordAbs32; norm_num
private theorem wa_pos : F32.wordAbs32 0x40b20000 = 89 / 16 := by unfold F32.wordAbs32; norm_num

private theorem sqrt2_le : √(2 : ℝ) ≤ 14142136 / 10 ^ 7 :=
  Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩

private theorem sqrt2_pos : 0 < √(2 : ℝ) := Real.sqrt_pos.2 (by norm_num)

/-- **Near `0`.** -/
private theorem near0 {v : ℝ} (hs : |v| < 1 / 2 ^ 26) :
    (0 < v → 1 / 2 < ndtr v ∧ ndtr v < 1 / 2 + 1 / 2 ^ 25) ∧
      (v < 0 → 1 / 2 - 1 / 2 ^ 26 < ndtr v ∧ ndtr v < 1 / 2) := by
  have hs1 : 1 ≤ √(2 : ℝ) := Real.one_le_sqrt.2 (by norm_num)
  have ht : |v / √2| < 1 / 2 ^ 26 := by
    rw [abs_div, abs_of_pos sqrt2_pos]
    exact lt_of_le_of_lt (div_le_self (abs_nonneg _) hs1) hs
  obtain ⟨h1, h2⟩ := abs_lt.1 (Erfc.abs_erf_near0 ht)
  rw [ndtr_eq_erf]
  refine ⟨fun hp => ?_, fun hn => ?_⟩
  · have := erf_pos (div_pos hp sqrt2_pos)
    constructor <;> linarith only [this, h2]
  · have := erf_neg_iff.2 (div_neg_of_neg_of_pos hn sqrt2_pos)
    constructor <;> linarith only [this, h1]

/-- **The kernel's promise.** -/
theorem kerOK {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : NearCell ndtr Mathri.TMD.ndtrfDom 48 near) : KerOK shape ndtrK X ndtr := by
  intro m x hx _ h0
  have hw := F32.bits32_lt x
  have hsg := F32.val_word_sign x hx
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun hz => h0 (hsg.2.2.2 hz)
  refine .inl ?_
  by_cases hr : inRange (ExecFloat.Binary.toNatBits x) = true
  · -- the kernel
    unfold inRange wLo wPos wNeg at hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
    obtain ⟨hlo, hin⟩ := hr
    have ha := Erfc.le_abs_word hx (by norm_num) Erfc.wa_near0 hlo
    have hd : Mathri.TMD.ndtrfDom (F32.val x) := by
      refine ⟨ha, ?_, ?_⟩
      · rcases hin with hp | ⟨-, hn⟩
        · have := hsg.1 (by omega); linarith only [this]
        · exact (abs_lt.1 (Erfc.abs_lt_word hx (by norm_num) wa_neg hn)).1
      · rcases hin with hp | ⟨hn, -⟩
        · exact (abs_lt.1 (Erfc.abs_lt_word hx (by norm_num) wa_pos (by omega))).2
        · have := hsg.2.1 hn; linarith only [this]
    obtain ⟨yf, ye⟩ := ndtrK_spec m hx h0 hlo (by unfold wPos wNeg; omega)
    have h1 := ndtr_lt_one (F32.val x)
    have hp := ndtr_pos (F32.val x)
    refine good_of_near hax h.exc h.cov hx hd hp yf ye ?_
    have := (abs_le.1 ye).2
    rw [F32.maxR, F32.posMax_eq]
    have h2 : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith only [this, h1, hp, h2]
  · -- the constants
    have hr' : inRange (ExecFloat.Binary.toNatBits x) = false := by simpa using hr
    rw [erfcZ_none h.rng hw hr']
    unfold inRange wLo wPos wNeg at hr
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hr
    have hz' : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) = 0#32 := by
      intro hz
      have := congrArg BitVec.toNat hz
      rw [BitVec.toNat_ofNat] at this
      simp at this; omega
    unfold ndtrK
    dsimp only
    rw [Erfc.mask_eq _ hw]
    have hP : (BitVec.ofNat 32 wPos).toNat = 0x40b20000 := rfl
    have hN : (BitVec.ofNat 32 wNeg).toNat = 0x4163b03a := rfl
    have hM : wMid = 0x3f1e6455 := rfl
    have hL : wLo = 0x32800000 := rfl
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
      Nat.mod_eq_of_lt (by omega : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 32), hz', ite_false]
    by_cases hn0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32800000
    · have hs := Erfc.abs_lt_word hx (by norm_num) Erfc.wa_near0 hn0
      obtain ⟨np, nn⟩ := near0 hs
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]
      by_cases hp : ExecFloat.Binary.toNatBits x < 0x80000000
      · rw [ite_eq_left hp]
        obtain ⟨b1, b2⟩ := np (lt_of_le_of_ne (hsg.1 hp) (Ne.symm h0))
        have g1 : F32.g25 (126 * 2 ^ 24) = 1 / 2 := by unfold F32.g25; norm_num
        have g2 : F32.g25 (126 * 2 ^ 24 + 1) = 1 / 2 + 1 / 2 ^ 25 := by unfold F32.g25; norm_num
        exact inCell_word (q := 1 / 2 + 1 / 2 ^ 41) (by unfold wHalfP; decide +kernel) _
          (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num) (by rw [g1]; exact b1)
          (by rw [g2]; exact b2)
      · rw [ite_eq_right hp]
        obtain ⟨b1, b2⟩ := nn (lt_of_le_of_ne (hsg.2.1 (by omega)) h0)
        have g1 : F32.g25 (126 * 2 ^ 24 - 1) = 1 / 2 - 1 / 2 ^ 26 := by unfold F32.g25; norm_num
        have g2 : F32.g25 (126 * 2 ^ 24 - 1 + 1) = 1 / 2 := by unfold F32.g25; norm_num
        exact inCell_word (q := 1 / 2 - 1 / 2 ^ 41) (by unfold wHalfM; decide +kernel) _
          (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num) (by rw [g1]; exact b1)
          (by rw [g2]; exact b2)
    · by_cases hp : ExecFloat.Binary.toNatBits x < 0x80000000
      · have hb : 0x40b20000 ≤ ExecFloat.Binary.toNatBits x := by omega
        rw [ite_eq_right (by omega), ite_eq_left hp, ite_eq_right (by rw [hP]; omega),
          ite_eq_left hp]
        have hv := Erfc.le_abs_word hx (by norm_num) wa_pos (by omega)
        rw [abs_of_nonneg (hsg.1 hp)] at hv
        have ht : 2009 / 512 ≤ F32.val x / √2 := by
          rw [le_div_iff₀ sqrt2_pos]
          have := mul_le_mul_of_nonneg_left sqrt2_le (by norm_num : (0 : ℝ) ≤ 2009 / 512)
          linarith only [this, hv]
        obtain ⟨b1, b2⟩ := Erf.erf_big32 ht
        have g1 : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
        have g2 : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by unfold F32.g25; norm_num
        exact inCell_word (q := 1 - 1 / 2 ^ 40) (by unfold Erf.wOneM; decide +kernel) _
          (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num)
          (by rw [g1, ndtr_eq_erf]; linarith only [b1])
          (by rw [g2, ndtr_eq_erf]; linarith only [b2])
      · have hb : 0x4163b03a ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
        rw [ite_eq_right (by omega), ite_eq_right hp, ite_eq_right (by rw [hN]; omega),
          ite_eq_right hp]
        have hv := Erfc.le_abs_word hx (by norm_num) wa_neg hb
        rw [abs_of_nonpos (hsg.2.1 (by omega))] at hv
        have ht : 161 / 16 ≤ -(F32.val x / √2) := by
          rw [← neg_div, le_div_iff₀ sqrt2_pos]
          have h2 : √(2 : ℝ) ≤ 14921786 / 2 ^ 20 * (16 / 161) :=
            Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
          have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 161 / 16)
          linarith only [this, hv]
        obtain ⟨b1, b2⟩ := Erfc.erfc_tiny32 ht
        have g1 : F32.g25 0 = 0 := by unfold F32.g25; norm_num
        have g2 : F32.g25 (0 + 1) = 1 / 2 ^ 150 := by unfold F32.g25; norm_num
        exact inCell_word (q := 1 / 2 ^ 200) (by unfold Erfc.wTiny64; decide +kernel) 0
          (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num)
          (by rw [g1]; exact ndtr_pos _) (by rw [g2, ndtr_eq_erfc]; linarith only [b1, b2])

/-- **At `±0`**: `1/2` exactly. -/
theorem zeroOK {X near : List (ℕ × ℕ)} (h : CROK X near) : ZeroOK shape ndtrK X ndtr := by
  constructor
  · intro m x hx _ h0
    have hz := F32.word_zero hx h0
    have hr : inRange (ExecFloat.Binary.toNatBits x) = false := by
      unfold inRange wLo; simp only [hz]; rfl
    rw [erfcZ_none h.rng (F32.bits32_lt x) hr, ndtr_zero]
    have hk : ndtrK m (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) = f64w wHalf := by
      unfold ndtrK
      dsimp only
      rw [Erfc.mask_eq _ (F32.bits32_lt x), hz, ite_eq_left (by decide), ite_eq_left (by decide),
        ite_eq_left rfl]
    rw [hk, ← half_spec.2]
    refine rndM_isRound m half_spec.1 (by rw [half_spec.2]; norm_num) ?_
      (by rw [half_spec.2]; norm_num) rfl
    rw [half_spec.2, F32.maxR, F32.posMax_eq]
    norm_num
  · show F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f000000) ∧
      F32.val (ExecFloat.Binary.ofNatBits 0x3f000000) = ndtr 0
    obtain ⟨f, v⟩ := F32.of_decodes (w := 0x3f000000) (q := 1 / 2) (by decide +kernel)
    exact ⟨f, by rw [v, ndtr_zero]; norm_num⟩

/-! ## The programs -/

/-- **`mathri_ndtrf_cr` in every mode**, from the checks and the axiom's statement. -/
theorem cr_spec {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : NearCell ndtr Mathri.TMD.ndtrfDom 48 near) {H : ExHash} (hH : cpHashOK H X = true)
    (name : String) (m : Mode) : Spec32RM m ((⟨name, crIR shape X H ndtrIR⟩ : Fn1).runM m) := by
  rw [show (⟨name, crIR shape X H ndtrIR⟩ : Fn1).runM m = crF shape ndtrK X m from
    funext (crIR_runM shape hH ndtrIR_evalM name m)]
  exact ⟨crF_isRound (fun h => absurd h (by decide)) (kerOK h hax) (zeroOK h) m,
    crF_special shape ndtrK X m (fun h => absurd h (by decide))⟩

/-- **`mathri_ndtrf_in` in every mode**, from the checks and the axiom's statement. -/
theorem in_spec {X near : List (ℕ × ℕ)} (h : CROK X near)
    (hax : NearCell ndtr Mathri.TMD.ndtrfDom 48 near) {H : ExHash} (hH : cpHashOK H X = true)
    (name : String) (m : Mode) : Spec32In ((⟨name, inIR shape X H ndtrIR⟩ : Fn1I).runM m) := by
  rw [show (⟨name, inIR shape X H ndtrIR⟩ : Fn1I).runM m =
      fun x => ((inF shape ndtrK X m x).1, (inF shape ndtrK X m x).2.1) from
    funext (inIR_runM shape hH ndtrIR_evalM name m)]
  obtain ⟨s1, s2, s3⟩ := inF_special shape ndtrK X m (fun h => absurd h (by decide))
  exact ⟨inF_enclX (fun h => absurd h (by decide)) (kerOK h hax) (zeroOK h) m, s1,
    by simp only [s2]; rfl, by simp only [s3]; rfl⟩

/-- **Round to nearest**: `Spec32CR`. -/
theorem spec32CR_of_RM {f : Binary32 → Binary32} (h : Spec32RM .nearest f) : Spec32CR f := by
  refine ⟨fun x hx => rn_of_isRound (ndtr_pos _).le ?_ (h.1 x hx), h.2⟩
  have := ndtr_lt_one (F32.val x)
  rw [F32.maxR, F32.posMax_eq]
  have h2 : (1 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
  linarith only [this, h2]

end Mathri.Special.Ndtr
