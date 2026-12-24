/-
The correctly rounded binary64 `atan2pi` (`Mathri.Atanpi.atan2pG` around
`a2GenK a2pK (a2pTinyCR …) (a2pTail64CR …)`, and its failures):

* `atan2piCR_exact`, with no axiom: a run that does not fail is `RN(atan2pi(y, x))`. In the
  general case (`Mathri.Atan2.a2Gen_cases`) the tiny branch is `RN(arctan(Q)/π)`
  (`a2pTinyCR_rn`); the clamps `1/2`, `1` are `RN(1/2 ∓ t/π)`, `RN(1 - t/π)` for
  `0 ≤ t ≤ 2^-55` (`a2pClamp_rn`); the tail is `a2pTail64CR_rn`.
* `atan2piCR_noFail`, on the axiom `Mathri.TMD.atan2pi_tmd`: no run fails (`a2pTinyCR_ne`,
  `a2pTail64CR_nf`).
* `atan2piCR_sound`: both, with the special values (`atan2pG_ends`).
-/
module

public import Mathri.Atanpi.F64.CR.Atan2TinyRN
public import Mathri.Atanpi.F64.CR.Atan2TailSpec
public import Mathri.Atanpi.F64.CR.Atan2Fails
public import Mathri.Atanpi.Atan2Spec64
public import Mathri.Atan2.F64.CR.Spec
import Mathri.Atanpi.F64.Atan2ShellSpec
import Mathri.Atanpi.F64.CR.TMD
import Mathri.Atan2.F64.Spec
import Mathri.Exp2.F64.CR.AccOut
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atanpi

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Atan (A64CRWords A64K2OK a64Pool wPI2h wPIh)
open Mathri.Atan2 (A2AccData A2AccInst A2LinOK a2WordF a2AccM a2G a2F a2GenK a2Gen_cases
  a2GenK_map atan2Fails a2F_nonneg)
open Mathri.Pow (paUnd)

set_option exponentiation.threshold 2000

/-! ## The clamps -/

set_option maxRecDepth 8000 in
private theorem half64 : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 :=
  of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel) |>.imp id
    (fun h => by rw [h]; push_cast; ring)

/-- `z` within less than `2^K/2` of `M·2^K`, `|M| ≤ 2^53`, `2^(K+52) ≤ z`, rounds to it. -/
private theorem round_near {z : ℝ} {M K : ℤ} (hK : -1074 ≤ K) (hM : |M| ≤ 2 ^ 53)
    (hz : (2 : ℝ) ^ (K + 52) ≤ z) (h : |z - M * 2 ^ K| < 2 ^ K / 2) :
    Model.roundAt fmt z = M * 2 ^ K :=
  Mathri.Pow.roundAt_eq_of_near64 (Mathri.Exp2.roundAt_mul_of_step hK (Or.inr hz))
    (onGrid_of_int_le _ _ hM hK) h

/-- **The clamps round to nearest**: `1/2` or `1` is `RN(a2G xpos inv t / π)`, `0 ≤ t ≤ 2^-55`. -/
theorem a2pClamp_rn (xpos inv : Bool) (himp : xpos = true → inv = true) {t : ℝ} (h0 : 0 ≤ t)
    (h1 : t ≤ 1 / 2 ^ 55) :
    Fin64 (a2pK (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh)) ∧
      val (a2pK (if xpos then d64 wPI2h else if inv then d64 wPI2h else d64 wPIh)) =
        Model.roundAt fmt (a2G xpos inv t / Real.pi) := by
  have hpi := Real.pi_gt_three
  have htp : t / Real.pi ≤ t / 3 := div_le_div_of_nonneg_left h0 (by norm_num) hpi.le
  have htp0 : 0 ≤ t / Real.pi := div_nonneg h0 Real.pi_pos.le
  have hu : t / Real.pi < 1 / 2 ^ 56 := by linarith only [htp, h1]
  obtain ⟨fh, vh⟩ := half64
  obtain ⟨f1, v1⟩ := wOne64_spec
  have e2 : (Real.pi / 2 - t) / Real.pi = 1 / 2 - t / Real.pi := by field_simp
  have e3 : (Real.pi / 2 + t) / Real.pi = 1 / 2 + t / Real.pi := by field_simp
  have e4 : (Real.pi - t) / Real.pi = 1 - t / Real.pi := by field_simp
  unfold a2G
  cases xpos <;> cases inv
  · simp only [Bool.false_eq_true, ite_false, a2pK_pi]
    refine ⟨f1, ?_⟩
    rw [v1, e4, round_near (M := 2 ^ 53) (K := -53) (by norm_num) (by norm_num)]
    · norm_num
    · norm_num; linarith only [hu]
    · rw [abs_lt]; norm_num; constructor <;> linarith only [hu, htp0]
  · simp only [Bool.false_eq_true, ite_false, ite_true, a2pK_pi2]
    refine ⟨fh, ?_⟩
    rw [vh, e3, round_near (M := 2 ^ 52) (K := -53) (by norm_num) (by norm_num)]
    · norm_num
    · norm_num; linarith only [htp0]
    · rw [abs_lt]; norm_num; constructor <;> linarith only [hu, htp0]
  · exact absurd (himp rfl) (by simp)
  · simp only [ite_true, a2pK_pi2]
    refine ⟨fh, ?_⟩
    rw [vh, e2, round_near (M := 2 ^ 53) (K := -54) (by norm_num) (by norm_num)]
    · norm_num
    · norm_num; linarith only [hu]
    · rw [abs_lt]; norm_num; constructor <;> linarith only [hu, htp0]

/-! ## The general case -/

/-- The tiny branch's failures. -/
def a2pTinyFails (wF : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64) (a b : Binary64) : Bool :=
  !decide ((a2pTinyW wF a b).toNat < (BitVec.ofNat 64 paUnd).toNat)

private theorem paUnd_w : (BitVec.ofNat 64 paUnd).toNat = paUnd := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold paUnd; norm_num)]

section
variable {W : A64CRWords} (hK : A64K2OK W) {D : A2AccData} (hI : A2AccInst D) (hL : A2LinOK D = true)
include hK hI hL

/-- **The general case**: where it does not fail, `RN(a2F/π)`; where everything within `2^-224`
of `a2F/π` rounds alike, it does not fail. -/
private theorem a2pGenCR {y x : Binary64} (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0)
    (hx0 : val x ≠ 0) :
    (a2GenK (fun _ => false) (a2pTinyFails (a2WordF a64Pool (a2tWIR gTOut D)))
        (a2pTailFails fm W (a2WordF a64Pool (a2pAccWIR D)))
        (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = false →
      Fin64 (a2GenK a2pK (a2pTinyCR (a2WordF a64Pool (a2tWIR gTOut D)))
        (a2pTail64CR fm W (a2AccM (a2WordF a64Pool (a2pAccWIR D))))
        (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64)) ∧
      val (a2GenK a2pK (a2pTinyCR (a2WordF a64Pool (a2tWIR gTOut D)))
        (a2pTail64CR fm W (a2AccM (a2WordF a64Pool (a2pAccWIR D))))
        (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64)) =
        Model.roundAt fmt (a2F (val y) (val x) / Real.pi)) ∧
    (Model.roundAt fmt (a2F (val y) (val x) / Real.pi - a2F (val y) (val x) / Real.pi / 2 ^ 224) =
        Model.roundAt fmt (a2F (val y) (val x) / Real.pi + a2F (val y) (val x) / Real.pi / 2 ^ 224) →
      a2GenK (fun _ => false) (a2pTinyFails (a2WordF a64Pool (a2tWIR gTOut D)))
        (a2pTailFails fm W (a2WordF a64Pool (a2pAccWIR D)))
        (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = false) := by
  set wT := a2WordF a64Pool (a2tWIR gTOut D)
  set wF := a2WordF a64Pool (a2pAccWIR D)
  set tl := a2pTail64CR fm W (a2AccM wF)
  set tlF := a2pTailFails fm W wF
  obtain ⟨a, b, xpos, inv, fa, fb, ha, hab, -, hQm, hF, hout⟩ :=
    a2Gen_cases (fun z => (a2pK z, false)) (fun a b => (a2pTinyCR wT a b, a2pTinyFails wT a b))
      (fun A B xp iv => (tl A B xp iv, tlF A B xp iv)) hy hx hy0 hx0
  set P := a2GenK (fun z => (a2pK z, false)) (fun a b => (a2pTinyCR wT a b, a2pTinyFails wT a b))
      (fun A B xp iv => (tl A B xp iv, tlF A B xp iv)) (bits64 x)
      (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64)
  have e1 : a2GenK a2pK (a2pTinyCR wT) tl (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64)
      (bits64 y &&& 0x7fffffffffffffff#64) = P.1 := by
    rw [a2GenK_map Prod.fst]
  have e2 : a2GenK (fun _ => false) (a2pTinyFails wT) tlF (bits64 x)
      (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = P.2 := by
    rw [a2GenK_map Prod.snd]
  rw [e1, e2, hF]
  have hb : 0 < val b := ha.trans_le hab
  have hQ0 : 0 ≤ val a / val b := div_nonneg ha.le hb.le
  have hG0 : 0 ≤ a2G xpos inv (Real.arctan (val a / val b)) / Real.pi :=
    div_nonneg (hF ▸ a2F_nonneg _ _) Real.pi_pos.le
  rcases hout with ⟨rfl, rfl, hQ, hb967, hr⟩ | ⟨himp, hQ, hr⟩ |
      ⟨A, B, fA, fB, hB1, hB2, hAB, hQ, hq, hr⟩
  · rw [hr]
    have eG : a2G true false (Real.arctan (val a / val b)) = Real.arctan (val a / val b) := by
      simp [a2G]
    rw [eG]
    dsimp only
    refine ⟨fun hf => ?_, fun hT => ?_⟩
    · have hlt : (a2pTinyW wT a b).toNat < paUnd := by
        unfold a2pTinyFails at hf; rw [paUnd_w] at hf; simpa using hf
      obtain ⟨h1, h2⟩ := (a2pTinyCR_rn a64Pool hI hL fa fb ha hb967 hQ hlt).1 (by
        have h3 : |Real.arctan (val a / val b) / Real.pi| ≤ 1 := by
          rw [abs_le]; constructor
          · have h4 : 0 ≤ Real.arctan (val a / val b) / Real.pi :=
              div_nonneg (Real.arctan_nonneg.2 hQ0) Real.pi_pos.le
            linarith only [h4]
          · rw [div_le_one Real.pi_pos]
            exact (Real.arctan_lt_pi_div_two _).le.trans (by linarith only [Real.pi_pos])
        exact lt_of_le_of_lt h3 (by rw [Mathri.F64.ovf64_def]; norm_num))
      exact ⟨h1, h2⟩
    · have hA0 : 0 ≤ Real.arctan (val a / val b) / Real.pi :=
        div_nonneg (Real.arctan_nonneg.2 hQ0) Real.pi_pos.le
      have hlt := a2pTinyCR_ne a64Pool hI hL fa fb ha hb967 hQ (by rw [abs_of_nonneg hA0]; exact hT)
      unfold a2pTinyFails; rw [paUnd_w]; simpa using hlt
  · rw [hr]
    exact ⟨fun _ => a2pClamp_rn xpos inv himp (Real.arctan_nonneg.2 hQ0)
      ((Real.arctan_le_self hQ0).trans hQ), fun _ => rfl⟩
  · rw [hr]
    dsimp only
    rw [← hq] at hG0 ⊢
    refine ⟨fun hf => a2pTail64CR_rn hK hI hL fA fB hB1 hB2 hAB hQ.le xpos inv hf, fun hT => ?_⟩
    refine a2pTail64CR_nf hI hL fA fB hB1 hAB hQ.le xpos inv ?_
    rw [abs_of_nonneg hG0]
    exact hT

end

/-! ## The whole function -/

/-- The shell rounds to nearest where its general case gives `RN(a2F/π)`. -/
theorem shellP_rn (gen : BitVec 64 → BitVec 64 → BitVec 64 → Binary64) {y x : Binary64}
    (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) {r : Binary64} (hrf : Fin64 r)
    (hrv : val r = Model.roundAt fmt (a2F (val y) (val x) / Real.pi))
    (hr : gen (bits64 x) (bits64 x &&& 0x7fffffffffffffff#64) (bits64 y &&& 0x7fffffffffffffff#64) = r) :
    Fin64 (atan2pG gen y x) ∧
      val (atan2pG gen y x) = Model.roundAt fmt (atan2piR (val y) (val x)) := by
  rw [atan2pG_gen gen hy hx hy0 hx0 hr]
  unfold atan2piR
  rw [Mathri.Atan2.atan2R_sgn64 hy hy0 hx0]
  obtain ⟨f, -, v⟩ := Mathri.Atan2.w64_abs hrf
  have h0 : 0 ≤ val r := by
    rw [hrv]
    have := Model.roundAt_mono fmt (div_nonneg (a2F_nonneg (val y) (val x)) Real.pi_pos.le)
    rwa [roundAt_of_onGrid (by simpa using onGrid_of_int 0 0 (by norm_num) (by norm_num))] at this
  rw [abs_of_nonneg h0] at v
  split_ifs
  · exact ⟨f, by rw [v, hrv, one_mul]⟩
  · refine ⟨neg_fin f, ?_⟩
    rw [val_neg f, v, hrv, neg_one_mul, neg_div, Model.roundAt_neg_nearest]

section
variable {W : A64CRWords} (hK : A64K2OK W) {D : A2AccData} (hI : A2AccInst D) (hL : A2LinOK D = true)
include hK hI hL

/-- **A run that does not fail is correctly rounded**, with no axiom. -/
theorem atan2piCR_exact {y x : Binary64}
    (hf : atan2Fails (a2GenK (fun _ => false) (a2pTinyFails (a2WordF a64Pool (a2tWIR gTOut D)))
      (a2pTailFails fm W (a2WordF a64Pool (a2pAccWIR D)))) y x = false)
    (hy : Fin64 y) (hx : Fin64 x) (hy0 : val y ≠ 0) (hx0 : val x ≠ 0) :
    Fin64 (atan2pG (a2GenK a2pK (a2pTinyCR (a2WordF a64Pool (a2tWIR gTOut D)))
        (a2pTail64CR fm W (a2AccM (a2WordF a64Pool (a2pAccWIR D))))) y x) ∧
      val (atan2pG (a2GenK a2pK (a2pTinyCR (a2WordF a64Pool (a2tWIR gTOut D)))
        (a2pTail64CR fm W (a2AccM (a2WordF a64Pool (a2pAccWIR D))))) y x) =
        Model.roundAt fmt (atan2piR (val y) (val x)) := by
  rw [Mathri.Atan2.atan2Fails_gen _ hy hx hy0 hx0] at hf
  obtain ⟨f, v⟩ := (a2pGenCR hK hI hL hy hx hy0 hx0).1 hf
  exact shellP_rn _ hy hx hy0 hx0 f v rfl

/-- **No run fails**, on the axiom `Mathri.TMD.atan2pi_tmd`. -/
theorem atan2piCR_noFail (y x : Binary64) :
    atan2Fails (a2GenK (fun _ => false) (a2pTinyFails (a2WordF a64Pool (a2tWIR gTOut D)))
      (a2pTailFails fm W (a2WordF a64Pool (a2pAccWIR D)))) y x = false := by
  cases hf : atan2Fails (a2GenK (fun _ => false) (a2pTinyFails (a2WordF a64Pool (a2tWIR gTOut D)))
      (a2pTailFails fm W (a2WordF a64Pool (a2pAccWIR D)))) y x
  · rfl
  obtain ⟨hy, hx, hy0, hx0, hg⟩ := Mathri.Atan2.atan2Fails_true hf
  rw [(a2pGenCR hK hI hL hy hx hy0 hx0).2 ?_] at hg
  · exact absurd hg (by decide)
  have hT := Mathri.TMD.atan2pi_tmd y x hy hx hy0 hx0
  rw [Mathri.Atan2.atan2R_sgn64 hy hy0 hx0] at hT
  have hF : 0 ≤ a2F (val y) (val x) / Real.pi := div_nonneg (a2F_nonneg _ _) Real.pi_pos.le
  split_ifs at hT
  · simpa only [one_mul, abs_of_nonneg hF] using hT
  · rw [neg_one_mul, neg_div, abs_neg, abs_of_nonneg hF,
      show -(a2F (val y) (val x) / Real.pi) - a2F (val y) (val x) / Real.pi / 2 ^ 224 =
        -(a2F (val y) (val x) / Real.pi + a2F (val y) (val x) / Real.pi / 2 ^ 224) by ring,
      show -(a2F (val y) (val x) / Real.pi) + a2F (val y) (val x) / Real.pi / 2 ^ 224 =
        -(a2F (val y) (val x) / Real.pi - a2F (val y) (val x) / Real.pi / 2 ^ 224) by ring,
      Model.roundAt_neg_nearest, Model.roundAt_neg_nearest] at hT
    exact (neg_inj.1 hT).symm

/-- **Correct rounding**, on the axiom. -/
theorem atan2piCR_sound :
    Atan2piSpec64CR (atan2pG (a2GenK a2pK (a2pTinyCR (a2WordF a64Pool (a2tWIR gTOut D)))
      (a2pTail64CR fm W (a2AccM (a2WordF a64Pool (a2pAccWIR D)))))) :=
  ⟨fun y x hy hx hy0 hx0 => atan2piCR_exact hK hI hL (atan2piCR_noFail hK hI hL y x) hy hx hy0 hx0,
    atan2pG_ends _⟩

end

end Mathri.Atanpi
