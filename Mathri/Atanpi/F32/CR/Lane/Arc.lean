/-
`mathri_asinpif_cr` and `mathri_acospif_cr` on the one path of `Mathri.Atan.F32.CR.Lane.Fn` keep their promises in
every rounding mode, from the cell axioms and the evaluation of the listed inputs (`asinpi_spec`, `acospi_spec`).
-/
module

public import Mathri.Atan.F32.CR.Lane.Spec
public import Mathri.Atanpi.F32.CR.ArcRow.SmallSpec
public import Mathri.Atanpi.F32.CR.Lane.Data
import Mathri.Atan.F32.CR.CellPoly.ArcTiny
import Mathri.Atan.F32.CR.Lane.Arc
import Mathri.Atanpi.F64.MulReal
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Grid
import Mathri.F32.Sign
import Mathri.F64.Bits
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atanpi.Lane

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atan.Lane Mathri.Atan.ArcRow Mathri.CellPoly Mathri.Log2
open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange _root_.Real
open Mathri.Atanpi.F64.P0.AsinPoly
open Mathri.Atan.F64.P0.SqData (sqP)
open Mathri.Sinh (hb)
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

/-! ## The constants -/

private theorem pm' {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg b) ((abs_nonneg a).trans ha)

private theorem co_bound {w : ℕ} {q : ℚ} (h : Fin64 (d64 w) ∧ val (d64 w) = (q : ℝ)) (hq : |q| ≤ 54 / 1000) :
    Fin64 (f64w w) ∧ |val (f64w w)| ≤ 17 / 100 * (1 / π) := by
  refine ⟨h.1, ?_⟩
  obtain ⟨-, i0, -⟩ := ip_close
  rw [show val (f64w w) = q from h.2]
  have := (Rat.cast_le (K := ℝ)).2 hq
  push_cast at this; linarith only [this, i0]

theorem coefP_ok : coefP.OK (1 / π) := by
  have k := of_decodes (w := coefP.K) (q := 5734161139222659 / 2 ^ 54) (by decide +kernel)
  have h1 := of_decodes (w := coefP.H) (q := 1 / 2) (by decide +kernel)
  have h2 := of_decodes (w := coefP.H2) (q := 1) (by decide +kernel)
  obtain ⟨i, i0, i1⟩ := ip_close
  have hpi := pi_ne_zero
  refine ⟨by linarith only [i0], by linarith only [i1], ⟨k.1, ?_⟩, ⟨h1.1, ?_⟩, ⟨h2.1, ?_⟩, ?_, ?_, fun S h0 h1 => ?_⟩
  · rw [show val (f64w coefP.K) = _ from k.2]; push_cast
    obtain ⟨a, b⟩ := abs_le.1 i
    rw [abs_le]; constructor <;> linarith only [a, b, i0, i1]
  · rw [show val (f64w coefP.H) = _ from h1.2, show 1 / π * (π / 2) = 1 / 2 by field_simp]; push_cast
    rw [sub_self, abs_zero]; positivity
  · rw [show val (f64w coefP.H2) = _ from h2.2, show 1 / π * π = 1 by field_simp]; push_cast
    rw [sub_self, abs_zero]; positivity
  · intro c hc
    simp only [coefP, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact co_bound d14_spec (by norm_num [abs_le])
    · exact co_bound d12_spec (by norm_num [abs_le])
    · exact co_bound d10_spec (by norm_num [abs_le])
    · exact co_bound d8_spec (by norm_num [abs_le])
    · exact co_bound d6_spec (by norm_num [abs_le])
    · exact co_bound d4_spec (by norm_num [abs_le])
    · exact co_bound d2_spec (by norm_num [abs_le])
  · intro c hc
    simp only [coefP, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact co_bound d13_spec (by norm_num [abs_le])
    · exact co_bound d11_spec (by norm_num [abs_le])
    · exact co_bound d9_spec (by norm_num [abs_le])
    · exact co_bound d7_spec (by norm_num [abs_le])
    · exact co_bound d5_spec (by norm_num [abs_le])
    · exact co_bound d3_spec (by norm_num [abs_le])
    · exact co_bound d1_spec (by norm_num [abs_le])
  · have v : ∀ w, val (f64w w) = val (d64 w) := fun _ => rfl
    have e : S * (S * hr (S * S) coefP.e (val (f64w coefP.e0)) + hr (S * S) coefP.o (val (f64w coefP.o0))) =
        S * hb csT S := by
      simp only [coefP, hr, v, d1_spec.2, d2_spec.2, d3_spec.2, d4_spec.2, d5_spec.2, d6_spec.2, d7_spec.2,
        d8_spec.2, d9_spec.2, d10_spec.2, d11_spec.2, d12_spec.2, d13_spec.2, d14_spec.2, hb, csT]
      push_cast; ring
    rw [e]
    have a := near h0 h1
    have b := pm' piQ_near (sqP_le h0 h1)
    have aS : |S| ≤ 1 / 4 := by rw [abs_of_nonneg h0]; exact h1
    have c : |hb csT S - 1 / π * hb sqP S| ≤ 1 / 2 ^ 58 := by
      rw [show hb csT S - 1 / π * hb sqP S = (hb csT S - piQ * hb sqP S) + (piQ - 1 / π) * hb sqP S by ring]
      refine (abs_add_le _ _).trans ((add_le_add a b).trans ?_); norm_num
    rw [show S * hb csT S - 1 / π * (S * hb sqP S) = S * (hb csT S - 1 / π * hb sqP S) by ring]
    have := pm' aS c
    linarith only [this, i0]

theorem coefPc_ok : coefPc.OK (1 / π) := by
  obtain ⟨a, b, c, d, e, f, g, h⟩ := coefP_ok; exact ⟨a, b, c, d, e, f, g, h⟩

private theorem coefP_ex : ExAbs coefP Mathri.TMD.asinpifCellNear := by
  intro p hp
  obtain rfl : p = (0x3f253e2760000000#64, 0x3f0b0c1288000000) := (Option.some.inj hp).symm
  have a := of_decodes (w := 0x3f253e2760000000) (q := 11137339 / 2 ^ 36) (by decide +kernel)
  refine ⟨0x3929f13b, by norm_num, ?_, by decide +kernel⟩
  refine (show _ = _ from a.2).trans ?_; unfold F32.wordAbs32; push_cast; norm_num

private theorem coefPc_ex : ExNeg coefPc Mathri.TMD.acospifCellNear := by
  intro p hp
  obtain rfl : p = (0xbf2ed6d280000000#64, 0x3fe0009d08000000) := (Option.some.inj hp).symm
  have a := of_decodes (w := 0xbf2ed6d280000000) (q := -16168596 / 2 ^ 36) (by decide +kernel)
  have w : F32.wordAbs32 0x3976b694 = 16168596 / 2 ^ 36 := by unfold F32.wordAbs32; norm_num
  refine ⟨0x3976b694, by norm_num, ?_, by rw [w]; norm_num, by decide +kernel⟩
  rw [w]; refine (show _ = _ from a.2).trans ?_; push_cast; ring

/-! ## `asinpif` -/

private theorem val_half : (F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f000000 : Binary32) ∧
    F32.val (ExecFloat.Binary.ofNatBits 0x3f000000 : Binary32) = 1 / 2) ∧
    (F32.Fin32 (ExecFloat.Binary.ofNatBits 0xbf000000 : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits 0xbf000000 : Binary32) = -(1 / 2)) ∧
    F32.Fin32 (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32) := by
  have a := F32.of_decodes (w := 0x3f000000) (q := 1 / 2) (by decide +kernel)
  have b := F32.of_decodes (w := 0xbf000000) (q := -1 / 2) (by decide +kernel)
  have c := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  exact ⟨⟨a.1, by rw [a.2]; norm_num⟩, ⟨b.1, by rw [b.2]; norm_num⟩, c.1⟩

/-- An input below `1`. -/
private theorem lt_word {x : Binary32} (hx : F32.Fin32 x) (h : |F32.val x| < 1) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3f800000 := by
  by_contra hc
  obtain ⟨-, -, b3, b4⟩ := arc_abs_bounds hx
  rcases Nat.lt_or_eq_of_le (not_lt.1 hc) with h' | h'
  · exact absurd h (not_lt.2 (b4 h').le)
  · exact absurd h (b3 h'.symm).not_lt

private theorem asinpi_ends (m : Mode) :
    laneF m (asinL m coefP) (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 ∧
      laneF m (asinL m coefP) (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0x80000000 ∧
      laneF m (asinL m coefP) (ExecFloat.Binary.ofNatBits 0x3f800000) = ExecFloat.Binary.ofNatBits 0x3f000000 ∧
      laneF m (asinL m coefP) (ExecFloat.Binary.ofNatBits 0xbf800000) = ExecFloat.Binary.ofNatBits 0xbf000000 := by
  cases m <;> decide +kernel

/-- **`mathri_asinpif_cr` on one path is correctly rounded in the mode `m`.** -/
theorem asinpi_spec (m : Mode) (hN : nearOdd m (asinL m coefP) Mathri.TMD.asinpifCellNear = true) :
    AsinpiSpec32RM m (laneF m (asinL m coefP)) := by
  obtain ⟨z0, z1, o0, o1⟩ := asinpi_ends m
  obtain ⟨⟨fh, vh⟩, ⟨fn, vn⟩, -⟩ := val_half
  refine ⟨fun x hx h1 h0 => ?_, laneF_nan m _, fun x hx h0 => ?_, o0, o1⟩
  · rcases one_cases hx h1 with hlt | rfl | rfl
    · rw [laneF_in m _ hx h1]
      have hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
        by_contra hc; exact h0 ((F32.val_word_sign x hx).2.2.2 (by omega))
      have hax := asp_ax Mathri.TMD.asinpif_cell hx hw0 (lt_word hx hlt)
      rw [← asinpiR_abs] at hax
      have hs := asp_sign hx h0
      have hF0 : asinpiR (F32.val x) ≠ 0 := by
        have a := Real.arcsin_eq_zero_iff.not.2 h0
        unfold asinpiR; exact div_ne_zero a pi_ne_zero
      refine odd_round (M := 48) (by norm_num) hF0 ((asinpiR_le_half _).trans (by norm_num)) hN hs hax fun hn => ?_
      obtain ⟨f, e⟩ := asinL_acc m coefP_ok hx h0 hlt (exF_abs m coefP_ex hx hn _)
      rw [show 1 / π * arcsin (F32.val x) = asinpiR (F32.val x) by unfold asinpiR; ring] at e
      exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩
    · rw [o0, val_one.1, asinpiR_one]
      exact isRound_self m fh (by norm_num) (by norm_num [abs_of_pos]) vh
    · rw [o1, val_one.2, asinpiR_neg, asinpiR_one]
      exact isRound_self m fn (by norm_num) (by rw [abs_neg]; norm_num [abs_of_pos]) vn
  · rcases zero_cases hx h0 with rfl | rfl
    · exact z0
    · exact z1

/-! ## `acospif` -/

private theorem acospi_ends (m : Mode) :
    rndM m (acosL m coefPc (ExecFloat.Binary.ofNatBits 0)) = ExecFloat.Binary.ofNatBits 0x3f000000 ∧
      rndM m (acosL m coefPc (ExecFloat.Binary.ofNatBits 0x80000000)) = ExecFloat.Binary.ofNatBits 0x3f000000 ∧
      rndM m (acosL m coefPc (ExecFloat.Binary.ofNatBits 0x3f800000)) = ExecFloat.Binary.ofNatBits 0 ∧
      rndM m (acosL m coefPc (ExecFloat.Binary.ofNatBits 0xbf800000)) = ExecFloat.Binary.ofNatBits 0x3f800000 := by
  cases m <;> decide +kernel

/-- **`mathri_acospif_cr` on one path is correctly rounded in the mode `m`.** -/
theorem acospi_spec (m : Mode) (hN : nearPos m (acosL m coefPc) Mathri.TMD.acospifCellNear = true) :
    AcospiSpec32RM m (laneF m (acosL m coefPc)) := by
  obtain ⟨z0, z1, o0, o1⟩ := acospi_ends m
  obtain ⟨⟨fh, vh⟩, -, fo⟩ := val_half
  refine ⟨fun x hx h1 => ?_, laneF_nan m _⟩
  rw [laneF_in m _ hx h1]
  by_cases h0 : F32.val x = 0
  · have e : acospiR (F32.val x) = 1 / 2 := by unfold acospiR; rw [h0, arccos_zero]; field_simp
    have r := isRound_self m fh (F := 1 / 2) (by norm_num) (by norm_num [abs_of_pos]) vh
    rw [e]
    rcases zero_cases hx h0 with rfl | rfl
    · rw [z0]; exact r
    · rw [z1]; exact r
  rcases one_cases hx h1 with hlt | rfl | rfl
  · have hF0 : 0 < acospiR (F32.val x) := div_pos (Real.arccos_pos.2 (abs_lt.1 hlt).2) pi_pos
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x33000000
    · have hw0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun e => h0 ((F32.val_word_sign x hx).2.2.2 e)
      have hs : |F32.val x| < 1 / 2 ^ 25 := by
        have c := (F32.word_cmp32 hx (c := 0x33000000) (by norm_num)).1 ht
        rwa [show F32.wordAbs32 0x33000000 = 1 / 2 ^ 25 by unfold F32.wordAbs32; norm_num] at c
      have hn : Mathri.TMD.acospifCellNear.lookup (ExecFloat.Binary.toNatBits x) = none := by
        cases hl : Mathri.TMD.acospifCellNear.lookup (ExecFloat.Binary.toNatBits x) with
        | none => rfl
        | some n =>
          have a : (Mathri.TMD.acospifCellNear.all fun p => decide (0x33000000 ≤ p.1 % 2 ^ 31)) = true := by
            decide +kernel
          have := of_decide_eq_true (List.all_eq_true.1 a _ (mem_of_lookup hl))
          exact absurd ht (not_lt.2 this)
      obtain ⟨fy, G, vy, hG⟩ := acosA_small m coefPc_ok hx (by linarith only [hs])
      obtain ⟨-, i0, i1⟩ := ip_close
      have h := of_decodes (w := coefPc.H) (q := 1 / 2) (by decide +kernel)
      rw [show val (f64w coefPc.H) = _ from h.2] at vy
      push_cast at vy
      obtain ⟨g1, g2⟩ := abs_le.1 (hG.trans (show 1 / π * (1 / 10 * |F32.val x| + 1 / 2 ^ 50) ≤ 1 / 2 ^ 20 by
        have := mul_le_mul i1 (show 1 / 10 * |F32.val x| + 1 / 2 ^ 50 ≤ 1 / 2 ^ 21 by linarith only [hs])
          (by positivity) (by norm_num)
        linarith only [this]))
      unfold acosL
      rw [exF_neg m coefPc_ex hx hn]
      refine acospi_tiny m hx hw0 ht fy vy ?_ (by linarith only [g1, i0])
      rw [abs_le]; constructor <;> linarith only [g1, g2, i0, i1]
    · have hax := aqp_ax Mathri.TMD.acospif_cell hx (by omega) (lt_word hx hlt)
      refine pos_round (M := 48) (by norm_num) hF0.ne' ?_ hF0 hN hax fun hn => ?_
      · rw [abs_of_pos hF0]; unfold acospiR; rw [div_le_iff₀ pi_pos]
        linarith only [Real.arccos_le_pi (F32.val x), pi_pos]
      · obtain ⟨f, e⟩ := acosA_acc m coefPc_ok hx h0 hlt
        rw [show 1 / π * arccos (F32.val x) = acospiR (F32.val x) by unfold acospiR; ring] at e
        unfold acosL
        rw [exF_neg m coefPc_ex hx hn]
        exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))⟩
  · rw [val_one.1, o0, show acospiR 1 = 0 by unfold acospiR; rw [arccos_one, zero_div]]; exact isRound_zero m
  · rw [val_one.2, o1, show acospiR (-1) = 1 by unfold acospiR; rw [arccos_neg_one]; field_simp]
    exact isRound_self m fo one_ne_zero (by rw [abs_one]) val_one.1

end Mathri.Atanpi.Lane
