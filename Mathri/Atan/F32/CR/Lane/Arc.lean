/-
`mathri_asinf_cr` and `mathri_acosf_cr` on the one path of `Mathri.Atan.F32.CR.Lane.Fn` keep their promises in every
rounding mode, from the cell axioms and the evaluation of the listed inputs (`asin_spec`, `acos_spec`).
-/
module

public import Mathri.Atan.F32.CR.Lane.Spec
public import Mathri.Atan.F32.CR.CellPoly.TMD
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.Atan.F32.CR.CellPoly.SqAcc
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Sign
import Mathri.F64.Bits
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan.Lane

open Mathri.IR Mathri.F64 Mathri.Atan.ArcRow Mathri.CellPoly Mathri.Log2 FloatLib.Floats _root_.Real
open Mathri.Atan.F64.P0.SqData
open Mathri.Sinh (hb)
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## The constants -/

/-- A coefficient. -/
private theorem co_bound {w : ℕ} {q : ℚ} (h : Fin64 (d64 w) ∧ val (d64 w) = (q : ℝ)) (hq : |q| ≤ 17 / 100) :
    Fin64 (f64w w) ∧ |val (f64w w)| ≤ 17 / 100 * 1 := by
  refine ⟨h.1, ?_⟩
  rw [show val (f64w w) = q from h.2, mul_one]
  have := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at this; exact this

private theorem ok_of {C : Coef} (e : C = { coefA with H := C.H, ex := C.ex })
    (hH : Fin64 (f64w C.H) ∧ |val (f64w C.H) - 1 * (π / 2)| ≤ 1 * (3 / 4 / 2 ^ 52)) : C.OK 1 := by
  have k := of_decodes (w := coefA.K) (q := 1) (by decide +kernel)
  have h2 := of_decodes (w := coefA.H2) (q := 884279719003555 / 281474976710656) (by decide +kernel)
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  rw [e]
  refine ⟨by norm_num, le_rfl, ⟨k.1, ?_⟩, hH, ⟨h2.1, ?_⟩, ?_, ?_, fun S h0 _ => ?_⟩
  · rw [show val (f64w coefA.K) = _ from k.2]; norm_num
  · rw [show val (f64w coefA.H2) = _ from h2.2, one_mul, one_mul, abs_le]; push_cast
    constructor <;> linarith only [p1, p2]
  · intro c hc
    simp only [coefA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact co_bound c13_spec (by norm_num [abs_le])
    · exact co_bound c11_spec (by norm_num [abs_le])
    · exact co_bound c9_spec (by norm_num [abs_le])
    · exact co_bound c7_spec (by norm_num [abs_le])
    · exact co_bound c5_spec (by norm_num [abs_le])
    · exact co_bound c3_spec (by norm_num [abs_le])
    · exact co_bound c1_spec (by norm_num [abs_le])
  · intro c hc
    simp only [coefA, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact co_bound c12_spec (by norm_num [abs_le])
    · exact co_bound c10_spec (by norm_num [abs_le])
    · exact co_bound c8_spec (by norm_num [abs_le])
    · exact co_bound c6_spec (by norm_num [abs_le])
    · exact co_bound c4_spec (by norm_num [abs_le])
    · exact co_bound c2_spec (by norm_num [abs_le])
    · exact co_bound c0_spec (by norm_num [abs_le])
  · have v : ∀ w, val (f64w w) = val (d64 w) := fun _ => rfl
    have e : S * (S * hr (S * S) coefA.e (val (f64w coefA.e0)) + hr (S * S) coefA.o (val (f64w coefA.o0))) -
        1 * (S * hb sqP S) = 0 := by
      simp only [coefA, hr, v, c0_spec.2, c1_spec.2, c2_spec.2, c3_spec.2, c4_spec.2, c5_spec.2, c6_spec.2, c7_spec.2,
        c8_spec.2, c9_spec.2, c10_spec.2, c11_spec.2, c12_spec.2, c13_spec.2, hb, sqP, sqT]
      push_cast; ring
    rw [show (_ : ℝ) = 0 from e, abs_zero]; positivity

theorem coefA_ok : coefA.OK 1 := by
  have h := of_decodes (w := coefA.H) (q := 884279719003555 / 562949953421312) (by decide +kernel)
  refine ok_of rfl ⟨h.1, ?_⟩
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  rw [show val (f64w coefA.H) = _ from h.2, one_mul, one_mul, abs_le]; push_cast
  constructor <;> linarith only [p1, p2]

theorem coefAc_ok : coefAc.OK 1 := by
  have h := of_decodes (w := coefAc.H) (q := 7074237752028441 / 4503599627370496) (by decide +kernel)
  refine ok_of rfl ⟨h.1, ?_⟩
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  rw [show val (f64w coefAc.H) = _ from h.2, one_mul, one_mul, abs_le]; push_cast
  constructor <;> linarith only [p1, p2]

/-! ## `asinf` -/

/-- `π/2` and `π` in their cells. -/
private theorem pi_cells : (F32.g25 2140282805 < π / 2 ∧ π / 2 < F32.g25 (2140282805 + 1)) ∧
    F32.g25 2157060021 < π ∧ π < F32.g25 (2157060021 + 1) := by
  have g1 : F32.g25 2140282805 = 26353589 / 16777216 := by rw [← g25Q_eq]; norm_num [g25Q]
  have g2 : F32.g25 (2140282805 + 1) = 13176795 / 8388608 := by rw [← g25Q_eq]; norm_num [g25Q]
  have g3 : F32.g25 2157060021 = 26353589 / 8388608 := by rw [← g25Q_eq]; norm_num [g25Q]
  have g4 : F32.g25 (2157060021 + 1) = 13176795 / 4194304 := by rw [← g25Q_eq]; norm_num [g25Q]
  have p1 := pi_gt_d20
  have p2 := pi_lt_d20
  rw [g1, g2, g3, g4]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [p1, p2]

private theorem asin_one (m : Mode) :
    rndInCell m 2140282805 false (asinL m coefA (ExecFloat.Binary.ofNatBits 0x3f800000)) = true ∧
      rndInCell m 2140282805 true (asinL m coefA (ExecFloat.Binary.ofNatBits 0xbf800000)) = true := by
  cases m <;> decide +kernel

theorem val_one : F32.val (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) = 1 ∧
    F32.val (ExecFloat.Binary.ofNatBits 0xbf800000 : Binary32) = -1 := by
  have a := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  have b := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
  exact ⟨by rw [a.2]; norm_num, by rw [b.2]; norm_num⟩

/-- **`mathri_asinf_cr` on one path is correctly rounded in the mode `m`.** -/
theorem asin_spec (m : Mode) (hN : nearOdd m (asinL m coefA) Mathri.TMD.asinfCellNear = true) :
    AsinSpec32RM m (laneTinyF m (asinL m coefA)) := by
  have l : (0x39800000#32).toNat = 0x39800000 := rfl
  have tiny : ∀ {x : Binary32}, F32.Fin32 x → |F32.val x| ≤ 1 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 → laneTinyF m (asinL m coefA) x = asinTiny m x := by
    intro x hx h1 h
    unfold laneTinyF; rw [ite_eq_right (in_word hx h1), F32.ax_toNat, l, ite_eq_left h]
  have main : ∀ {x : Binary32}, F32.Fin32 x → |F32.val x| ≤ 1 →
      ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000 →
        laneTinyF m (asinL m coefA) x = rndM m (asinL m coefA x) := by
    intro x hx h1 h
    unfold laneTinyF; rw [ite_eq_right (in_word hx h1), F32.ax_toNat, l, ite_eq_right h]
  refine ⟨fun x hx h1 h0 => ?_, fun x h => ?_, fun x hx h0 => ?_⟩
  · by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x39800000
    · rw [tiny hx h1 ht]; exact asinTiny_isRound m hx h0 ht
    rw [main hx h1 ht]
    obtain ⟨⟨c1, c2⟩, -⟩ := pi_cells
    have hp : 0 < π / 2 := by positivity
    rcases one_cases hx h1 with hlt | rfl | rfl
    · have hl : 1 / 4096 ≤ |F32.val x| := by
        have := (arc_abs_bounds hx).1 (by omega); norm_num at this ⊢; exact this
      have hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by
        by_contra hc
        obtain ⟨-, -, b3, b4⟩ := arc_abs_bounds hx
        rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h | h
        · exact absurd hlt (not_lt.2 (b4 h).le)
        · exact absurd hlt (b3 h.symm).not_lt
      have hA := asq_le_arcsin (abs_nonneg (F32.val x)) hlt.le
      have hsg := F32.val_word_sign x hx
      have hneg : arcsin (F32.val x) < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
        constructor
        · intro h'; by_contra hc; exact absurd (arcsin_nonneg.2 (hsg.1 (by omega))) (not_le.2 h')
        · intro h'; exact Real.arcsin_lt_zero.2 (lt_of_le_of_ne (hsg.2.1 h') h0)
      obtain ⟨f, v⟩ := arcAbs hx
      have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits
          (F32.wordOf x &&& 0x7fffffff#32).toNat : Binary32) = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
        rw [F32.ax_toNat, F32.bits_lt32 _ (by omega)]
      have hax := Mathri.TMD.asinf_cell _ f (by rw [v]; norm_num at hl ⊢; exact hl) (by rw [v]; exact hlt)
      rw [hb, v] at hax
      unfold Mathri.TMD.asinfCellB at hax
      refine odd_round (M := 49) (by norm_num) (abs_pos.1 (by rw [abs_arcsin]; linarith only [hA, hl])) ?_ hN hneg
        (by rw [abs_arcsin]; exact hax) fun hn => ?_
      · have := Real.arcsin_le_pi_div_two |F32.val x|
        rw [abs_arcsin]; linarith only [this, Real.pi_le_four]
      · have := asinL_acc m coefA_ok hx h0 hlt rfl
        rwa [one_mul] at this
    · rw [val_one.1, arcsin_one]
      exact rndInCell_spec (asin_one m).1 (iff_of_false (not_lt.2 hp.le) (by simp)) (by rw [abs_of_pos hp]; exact c1)
        (by rw [abs_of_pos hp]; exact c2)
    · rw [val_one.2, arcsin_neg_one]
      exact rndInCell_spec (asin_one m).2 (iff_of_true (by linarith only [hp]) rfl)
        (by rw [abs_neg, abs_of_pos hp]; exact c1) (by rw [abs_neg, abs_of_pos hp]; exact c2)
  · unfold laneTinyF; rw [ite_eq_left (out_word h)]; decide +kernel
  · rw [tiny hx (by rw [h0, abs_zero]; norm_num) (by have := F32.word_zero hx h0; omega)]
    rcases zero_cases hx h0 with rfl | rfl <;> cases m <;> decide +kernel

/-! ## `acosf` -/

private theorem acos_ends (m : Mode) :
    rndInCell m 2140282805 false (acosL m coefAc (ExecFloat.Binary.ofNatBits 0)) = true ∧
      rndInCell m 2140282805 false (acosL m coefAc (ExecFloat.Binary.ofNatBits 0x80000000)) = true ∧
      rndInCell m 2157060021 false (acosL m coefAc (ExecFloat.Binary.ofNatBits 0xbf800000)) = true ∧
      rndM m (acosL m coefAc (ExecFloat.Binary.ofNatBits 0x3f800000)) = ExecFloat.Binary.ofNatBits 0 := by
  cases m <;> decide +kernel

private theorem coefAc_ex : ExNeg coefAc Mathri.TMD.acosfCellNear := by
  intro p hp
  obtain rfl : p = (0xbf880d99a0000000#64, 0x3ff95216c8000000) := (Option.some.inj hp).symm
  have a := of_decodes (w := 0xbf880d99a0000000) (q := -12610765 / 2 ^ 30) (by decide +kernel)
  have w : F32.wordAbs32 0x3c406ccd = 12610765 / 2 ^ 30 := by unfold F32.wordAbs32; norm_num
  refine ⟨0x3c406ccd, by norm_num, ?_, by rw [w]; norm_num, by decide +kernel⟩
  rw [w]; refine (show _ = _ from a.2).trans ?_; push_cast; ring

/-- **`mathri_acosf_cr` on one path is correctly rounded in the mode `m`.** -/
theorem acos_spec (m : Mode) (hN : nearPos m (acosL m coefAc) Mathri.TMD.acosfCellNear = true) :
    AcosSpec32RM m (laneF m (acosL m coefAc)) := by
  refine ⟨fun x hx h1 => ?_, laneF_nan m _⟩
  rw [laneF_in m _ hx h1]
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := pi_cells
  obtain ⟨e1, e2, e3, e4⟩ := acos_ends m
  have hp : 0 < π / 2 := by positivity
  by_cases h0 : F32.val x = 0
  · rw [h0, arccos_zero]
    have hc : rndInCell m 2140282805 false (acosL m coefAc x) = true := by
      rcases zero_cases hx h0 with rfl | rfl
      · exact e1
      · exact e2
    exact rndInCell_spec hc (iff_of_false (not_lt.2 hp.le) (by simp)) (by rw [abs_of_pos hp]; exact c1)
      (by rw [abs_of_pos hp]; exact c2)
  rcases one_cases hx h1 with hlt | rfl | rfl
  · have hax := Mathri.TMD.acosf_cell x hx h0 hlt
    unfold Mathri.TMD.acosfCellB at hax
    have hF0 : 0 < arccos (F32.val x) := Real.arccos_pos.2 (abs_lt.1 hlt).2
    refine pos_round (M := 49) (by norm_num) hF0.ne' ?_ hF0 hN hax fun hn => ?_
    · rw [abs_of_pos hF0]; exact (Real.arccos_le_pi _).trans Real.pi_le_four
    · have := acosA_acc m coefAc_ok hx h0 hlt
      rw [one_mul] at this
      unfold acosL
      rw [exF_neg m coefAc_ex hx hn]; exact this
  · rw [val_one.1, arccos_one, e4]; exact isRound_zero m
  · rw [val_one.2, arccos_neg_one]
    exact rndInCell_spec e3 (iff_of_false (not_lt.2 pi_pos.le) (by simp)) (by rw [abs_of_pos pi_pos]; exact c3)
      (by rw [abs_of_pos pi_pos]; exact c4)

end Mathri.Atan.Lane
