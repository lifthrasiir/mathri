/-
`mathri_exp2m1f_cr` (`Mathri.Exp2m1.crFn`) rounds `2^x - 1` correctly in every rounding mode,
under the axiom `Mathri.TMD.exp2m1f_cell` (`crFn_spec`):

* the kernel's inputs (`-25 ≤ x < 128` and `|x| < 2^-7`, `x ≠ 0`) that the axiom does not list:
  `Mathri.Exp2m1.ker_isRound`;
* the listed inputs are all exceptions (`nearInE`), whose binary64 lies in the listed cell of
  `|2^x - 1|`, with the sign of `x` (`excOK`);
* `x < -25`: `rnd(-1 + 2^-40)`, in the cell `(1 - 2^-25, 1)` of `|2^x - 1|`;
* `x = 128`: `rnd(2^128 - 2^102)`, in the cell of `2^128 - 1`, so that it overflows only where
  `2^128 - 1` does (`top_isRound`; the flags, not the value, need it);
* `x > 128`: `rnd(2^200)`, which overflows in the mode as `2^x - 1 ≥ 2^128 - 1` does;
* `±0`, `±∞` and NaN by evaluation.
-/
module

public import Mathri.Exp2m1.F32.CR.Ker
public import Mathri.Exp2m1.Spec
public import Mathri.Exp2m1.F32.Shell
public import Mathri.F32.CellPoly
import Mathri.F32.CellNeg
import Mathri.F32.Cell
import Mathri.F32.Cmp
import Mathri.F32.Decode
import Mathri.F32.Word
import Mathri.F64.ModeRound
import Mathri.Exp2.F32.Spec
import Mathri.Exp2.F32.CR.Spec
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Real
open Mathri.F32 (inf32 ninf32 zero32)

set_option exponentiation.threshold 2000

/-! ## The promise in every mode -/

/-- What `mathri_exp2m1f_cr` promises in the mode `m`: on every finite nonzero input the
rounding of `2^x - 1` in `m` (`F32.IsRound`, overflow included), and the special inputs. -/
def Exp2m1Spec32RM (m : Mode) (f : Binary32 → Binary32) : Prop :=
  (∀ x : Binary32, F32.Fin32 x → F32.val x ≠ 0 →
    F32.IsRound m ((2 : ℝ) ^ F32.val x - 1) (f x)) ∧
  (∀ x : Binary32, ExecFloat.Binary.isNaN x = true → ExecFloat.Binary.isNaN (f x) = true) ∧
  f inf32 = inf32 ∧ f ninf32 = none32 ∧ f zero32 = zero32 ∧ f nzero32 = nzero32

/-! ## The checks of the exceptions -/

/-- Every exception `(w, z)`: `w` a binary32 word, not `±0`, of a value `x` with `-25 < x < 128`,
`x ≠ 0`, no integer at or below `53`, listed in `near` with a cell `n` that holds `|z|`, `z ≠ 0` of
the sign of `x`, `|z|` at most the largest binary32. -/
def excOK (E near : List (ℕ × ℕ)) : Bool :=
  E.all fun p => decide (p.1 < 2 ^ 32) && decide (p.1 % 2 ^ 31 ≠ 0) &&
    match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits p.1 : Binary32), near.lookup p.1,
      ExecFloat.Binary.toRat? (f64w p.2) with
    | some qx, some n, some q =>
      decide (-25 < qx) && decide (qx < 128) && decide (qx ≠ 0) &&
        !(decide (qx.den = 1) && decide (qx ≤ 53)) && decide (q ≠ 0) &&
        (decide (q < 0) == decide (qx < 0)) && decide (g25Q n < |q|) &&
        decide (|q| < g25Q (n + 1)) && decide (|q| ≤ 16777215 * 2 ^ 104)
    | _, _, _ => false

/-- Every listed input is an exception. -/
def nearInE (near E : List (ℕ × ℕ)) : Bool :=
  near.all fun p => E.any fun q => q.1 == p.1

/-- The axiom at a listed input: the cell of `|2^x - 1|`. -/
theorem cell_of_lookup {near : List (ℕ × ℕ)} (hax : Mathri.TMD.Exp2m1fCell near)
    {x : Binary32} (hx : F32.Fin32 x) (hlo : -25 < F32.val x) (hhi : F32.val x < 128)
    (hx0 : F32.val x ≠ 0) (hni : ∀ k : ℤ, k ≤ 53 → F32.val x ≠ k) {n : ℕ}
    (hl : near.lookup (ExecFloat.Binary.toNatBits x) = some n) :
    F32.g25 n < |(2 : ℝ) ^ F32.val x - 1| ∧ |(2 : ℝ) ^ F32.val x - 1| < F32.g25 (n + 1) := by
  have h := hax x hx hlo hhi hx0 hni
  rw [hl] at h
  exact h

set_option maxHeartbeats 1000000 in
/-- **An exception**: its `rnd(z)` rounds `2^x - 1` like `2^x - 1`. -/
theorem exc_isRound {E near : List (ℕ × ℕ)} (hE : excOK E near = true)
    (hax : Mathri.TMD.Exp2m1fCell near) (m : Mode) {x : Binary32} {p : ℕ × ℕ} (hp : p ∈ E)
    (hpx : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = BitVec.ofNat 32 p.1) :
    F32.IsRound m ((2 : ℝ) ^ F32.val x - 1) (rndM m (f64w p.2)) := by
  unfold excOK at hE
  have h := List.all_eq_true.1 hE p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hp32, -⟩, hc⟩ := h
  have hxw : ExecFloat.Binary.toNatBits x = p.1 := by
    have := congrArg BitVec.toNat hpx
    rwa [F32.word32_toNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32] at this
  rw [← hxw, ExecFloat.Binary.ofNatBits_toNatBits] at hc
  cases hq : ExecFloat.Binary.toRat? x with
  | none => rw [hq] at hc; exact absurd hc (by simp)
  | some qx =>
  cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
  | none => rw [hq, hl] at hc; exact absurd hc (by simp)
  | some n =>
  cases hz : ExecFloat.Binary.toRat? (f64w p.2) with
  | none => rw [hq, hl, hz] at hc; exact absurd hc (by simp)
  | some q =>
  rw [hq, hl, hz] at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hq1, hq2⟩, hq0⟩, hqi⟩, hz0⟩, hsg⟩, hc1⟩, hc2⟩, hcm⟩ := hc
  have hx : F32.Fin32 x :=
    Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel x) hq
  have hxv : F32.val x = qx := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
  have hzf : Fin64 (f64w p.2) :=
    Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel (f64w p.2)) hz
  have hzv : val (f64w p.2) = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hz
  have hlo : -25 < F32.val x := by rw [hxv]; exact_mod_cast hq1
  have hhi : F32.val x < 128 := by rw [hxv]; exact_mod_cast hq2
  have hx0 : F32.val x ≠ 0 := by rw [hxv]; exact_mod_cast hq0
  have hni : ∀ k : ℤ, k ≤ 53 → F32.val x ≠ k := by
    intro k hk he
    rw [hxv] at he
    have : qx = k := by exact_mod_cast he
    subst this
    rcases hqi with h | h
    · exact h (by simp)
    · exact h (by exact_mod_cast hk)
  obtain ⟨hv1, hv2⟩ := cell_of_lookup hax hx hlo hhi hx0 hni hl
  have habs : |val (f64w p.2)| = |(q : ℝ)| := by rw [hzv]
  refine F32.isRound_of_cell_signed m n hzf (by rw [hzv]; exact_mod_cast hz0) ?_ ?_ ?_ ?_ hv1 hv2
  · rw [hzv, sub_one_neg_iff, hxv]
    have : (q < 0 ↔ qx < 0) := by
      constructor
      · intro h; by_contra h'; exact h' (hsg ▸ (decide_eq_true h) |> of_decide_eq_true)
      · intro h; by_contra h'; exact h' (hsg.symm ▸ (decide_eq_true h) |> of_decide_eq_true)
    exact_mod_cast this
  · rw [habs, F32.maxR, F32.posMax_eq]
    have := (Rat.cast_le (K := ℝ)).2 hcm
    push_cast at this
    rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact this
  · rw [habs, ← g25Q_eq]
    have := (Rat.cast_lt (K := ℝ)).2 hc1; push_cast at this; exact this
  · rw [habs, ← g25Q_eq]
    have := (Rat.cast_lt (K := ℝ)).2 hc2; push_cast at this; exact this

/-- **The kernel path with the exceptions**, for a finite `x ≠ 0` with `-25 ≤ x < 128`. -/
theorem fin_isRound {E near : List (ℕ × ℕ)} (hE : excOK E near = true)
    (hN : nearInE near E = true) (hax : Mathri.TMD.Exp2m1fCell near) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (hx0 : F32.val x ≠ 0) (hlo : -25 ≤ F32.val x) (hhi : F32.val x < 128) :
    F32.IsRound m ((2 : ℝ) ^ F32.val x - 1)
      (cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (kerM m x))) := by
  rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (kerM m x))
    with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none => exact ker_isRound hax m hx hx0 hlo hhi hl
    | some n =>
      have hmem := mem_of_lookup hl
      have := List.all_eq_true.1 hN _ hmem
      obtain ⟨q, hq, hqe⟩ := List.any_eq_true.1 this
      rw [beq_iff_eq] at hqe
      exact absurd (by rw [hqe]) (hnone q hq)
  · rw [hres]; exact exc_isRound hE hax m hpE hpu

/-- `x < -25`: `-1 + 2^-40` and `2^x - 1` lie in the cell `(1 - 2^-25, 1)` of their magnitudes. -/
theorem neg_isRound (m : Mode) {v : ℝ} (hv1 : -1 < v) (hv2 : v < -1 + 1 / 2 ^ 25) :
    F32.IsRound m v (rndM m (f64w wNeg)) := by
  obtain ⟨hf, hval⟩ := of_decodes (w := wNeg) (q := -1 + 1 / 2 ^ 40) (by decide +kernel)
  have g0 : F32.g25 (2 * 0x3f7fffff + 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
  have g1 : F32.g25 (2 * 0x3f7fffff + 1 + 1) = 1 := by unfold F32.g25; norm_num
  have hv' : val (f64w wNeg) = -1 + 1 / 2 ^ 40 := by rw [hval]; push_cast; ring
  refine F32.isRound_of_cell_signed m (2 * 0x3f7fffff + 1) hf (by rw [hv']; norm_num) ?_ ?_ ?_ ?_
    ?_ ?_
  · rw [hv']; constructor <;> intro _ <;> linarith
  · rw [hv', F32.maxR, F32.posMax_eq]; norm_num [abs_of_neg]
  · rw [g0, hv', abs_of_neg (by norm_num)]; norm_num
  · rw [g1, hv', abs_of_neg (by norm_num)]; norm_num
  · rw [g0, abs_of_neg (by linarith)]; linarith
  · rw [g1, abs_of_neg (by linarith)]; linarith

/-- `x ≥ 128`: `rnd(2^200)` overflows in the mode `m` as `2^x - 1 ≥ 2^128 - 1` does. -/
theorem big_isRound (m : Mode) {v : ℝ} (hv : 2 ^ 128 - 1 ≤ v) :
    F32.IsRound m v (rndM m (f64w wBig)) := by
  have hB : f64w wBig = f64w Mathri.Exp2.wCPBig := rfl
  rw [hB]
  rcases le_or_gt (2 ^ 128) v with h | h
  · exact Mathri.Exp2.e2CP_big m h
  -- `2^128 - 1 ≤ v < 2^128`: the cell between the last midpoint and `2^128`
  have g0 : F32.g25 (2 * 0x7f7fffff + 1) = 2 ^ 128 - 2 ^ 103 := by unfold F32.g25; norm_num
  have g1 : F32.g25 (2 * 0x7f7fffff + 1 + 1) = 2 ^ 128 := by unfold F32.g25; norm_num
  have hr := F32.roundAt_cell m (2 * 0x7f7fffff + 1) (z := v) (by rw [g0]; linarith)
    (by rw [g1]; exact h)
  have hmax : F32.maxR = 2 ^ 128 - 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := 16777215 * 2 ^ 104) (by decide +kernel)
  have hM : F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) = F32.maxR := by
    rw [hMv, hmax]; push_cast; norm_num
  unfold F32.IsRound
  by_cases hm : m = .down ∨ m = .towardZero
  · have hs : F32.g25 (F32.cellSel m (2 * 0x7f7fffff + 1)) = F32.maxR := by
      rw [hmax]; rcases hm with rfl | rfl <;> (simp only [F32.cellSel]; unfold F32.g25; norm_num)
    rw [hr, hs, abs_of_pos (by rw [hmax]; norm_num), ite_eq_left le_rfl]
    have hD : rndM m (f64w Mathri.Exp2.wCPBig) = ExecFloat.Binary.ofNatBits 0x7f7fffff := by
      rcases hm with rfl | rfl <;> float_decide [rndM, f64w, Mathri.Exp2.wCPBig]
    rw [hD]
    exact ⟨hMf, hM, fun h0 => by rw [hmax] at h0; norm_num at h0⟩
  · have hs : F32.g25 (F32.cellSel m (2 * 0x7f7fffff + 1)) = 2 ^ 128 := by
      cases m <;> simp only [F32.cellSel] <;> first | exact absurd (Or.inl rfl) hm | exact absurd (Or.inr rfl) hm |
        (unfold F32.g25; norm_num)
    rw [hr, hs, abs_of_pos (by norm_num), ite_eq_right (by rw [hmax]; norm_num), ite_eq_left (by norm_num),
      ite_eq_right hm]
    cases m <;> first | exact absurd (Or.inl rfl) hm | exact absurd (Or.inr rfl) hm |
      float_decide [rndM, f64w, Mathri.Exp2.wCPBig, F32.pinf]

/-- `x = 128`: `rnd(2^128 - 2^102)` rounds as `2^128 - 1` does, both in the cell
`(2^128 - 2^103, 2^128)`: the largest finite value downward and toward zero, `+∞` otherwise. -/
theorem top_isRound (m : Mode) : F32.IsRound m (2 ^ 128 - 1) (rndM m (f64w wTop)) := by
  have g0 : F32.g25 (2 * 0x7f7fffff + 1) = 2 ^ 128 - 2 ^ 103 := by unfold F32.g25; norm_num
  have g1 : F32.g25 (2 * 0x7f7fffff + 1 + 1) = 2 ^ 128 := by unfold F32.g25; norm_num
  have hr := F32.roundAt_cell m (2 * 0x7f7fffff + 1) (z := 2 ^ 128 - 1) (by rw [g0]; norm_num)
    (by rw [g1]; norm_num)
  have hmax : F32.maxR = 2 ^ 128 - 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  obtain ⟨hMf, hMv⟩ := F32.of_decodes (w := 0x7f7fffff) (q := 16777215 * 2 ^ 104) (by decide +kernel)
  have hM : F32.val (ExecFloat.Binary.ofNatBits 0x7f7fffff : Binary32) = F32.maxR := by
    rw [hMv, hmax]; push_cast; norm_num
  unfold F32.IsRound
  by_cases hm : m = .down ∨ m = .towardZero
  · have hs : F32.g25 (F32.cellSel m (2 * 0x7f7fffff + 1)) = F32.maxR := by
      rw [hmax]; rcases hm with rfl | rfl <;> (simp only [F32.cellSel]; unfold F32.g25; norm_num)
    rw [hr, hs, abs_of_pos (by rw [hmax]; norm_num), ite_eq_left le_rfl]
    have hD : rndM m (f64w wTop) = ExecFloat.Binary.ofNatBits 0x7f7fffff := by
      rcases hm with rfl | rfl <;> float_decide [rndM, f64w, wTop]
    rw [hD]
    exact ⟨hMf, hM, fun h0 => by rw [hmax] at h0; norm_num at h0⟩
  · have hs : F32.g25 (F32.cellSel m (2 * 0x7f7fffff + 1)) = 2 ^ 128 := by
      cases m <;> simp only [F32.cellSel] <;> first | exact absurd (Or.inl rfl) hm | exact absurd (Or.inr rfl) hm |
        (unfold F32.g25; norm_num)
    rw [hr, hs, abs_of_pos (by norm_num), ite_eq_right (by rw [hmax]; norm_num), ite_eq_left (by norm_num),
      ite_eq_right hm]
    cases m <;> first | exact absurd (Or.inl rfl) hm | exact absurd (Or.inr rfl) hm |
      float_decide [rndM, f64w, wTop, F32.pinf]

/-- `±0`: the tiny path gives `±0` in every mode. -/
theorem ker_zero (m : Mode) : rndM m (kerM m zero32) = zero32 ∧ rndM m (kerM m nzero32) = nzero32 := by
  cases m <;> constructor <;> float_decide [kerM, tinyM, mainM, p2M, extM, rndM, f64w, wC1H, wC1L,
    wC2, wC3, wC4, wC5, wC6, wC7, wTiny32, zero32, nzero32]

/-- `2^x - 1 ≥ 2^128 - 1` from `128` up. -/
theorem big_ge {X : ℝ} (h : 128 ≤ X) : 2 ^ 128 - 1 ≤ (2 : ℝ) ^ X - 1 := by
  have : (2 : ℝ) ^ ((128 : ℤ) : ℝ) ≤ 2 ^ X := two_rpow_le (by push_cast; exact h)
  rw [two_rpow_int] at this
  norm_num at this ⊢; linarith

/-- From `128` up: `rnd(2^128 - 2^102)` at `128` (`top_isRound`), `rnd(2^200)` above. -/
theorem bigF_isRound (m : Mode) {x : Binary32} (h : 128 ≤ F32.val x) :
    F32.IsRound m ((2 : ℝ) ^ F32.val x - 1) (bigF m x) := by
  unfold bigF
  split
  · next hw =>
    have hb := F32.bits32_lt x
    have hv : x = ExecFloat.Binary.ofNatBits wHi := by
      have := congrArg BitVec.toNat hw
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb,
        show wHi % 2 ^ 32 = wHi from rfl] at this
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x, this]
    rw [hv, vHi.2, show ((2 : ℝ) ^ (128 : ℝ)) = 2 ^ 128 by norm_num]
    exact top_isRound m
  · exact big_isRound m (big_ge h)

set_option maxHeartbeats 1000000 in
/-- **`mathri_exp2m1f_cr` in every mode**, as a model, from the checks and the axiom's statement. -/
theorem crF_spec {E near : List (ℕ × ℕ)} (hE : excOK E near = true)
    (hN : nearInE near E = true) (hax : Mathri.TMD.Exp2m1fCell near) (m : Mode) :
    Exp2m1Spec32RM m (crF m E) := by
  have hz : ∀ p ∈ E, (0#32 : BitVec 32) ≠ BitVec.ofNat 32 p.1 ∧
      (0x80000000#32 : BitVec 32) ≠ BitVec.ofNat 32 p.1 := by
    intro p hp
    unfold excOK at hE
    have h := List.all_eq_true.1 hE p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h32, h31⟩, -⟩ := h
    constructor <;> intro he <;> have := congrArg BitVec.toNat he <;>
      simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h32] at this <;> omega
  have hzero : ∀ y : Binary32, (y = zero32 ∨ y = nzero32) →
      cpExc m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y)) (rndM m (kerM m y)) =
        rndM m (kerM m y) := by
    intro y hy
    rcases cpExc_cases m E (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y)) (rndM m (kerM m y))
      with ⟨hk, -⟩ | ⟨p, hp, hpu, -⟩
    · exact hk
    · exfalso
      rcases hy with rfl | rfl
      · exact (hz p hp).1 (by rw [← hpu]; decide)
      · exact (hz p hp).2 (by rw [← hpu]; decide)
  refine ⟨fun x hx hx0 => ?_, fun x hx => (shellF_special _ (bigF m x) _).1 x hx,
    (shellF_special _ (bigF m inf32) _).2.1, (shellF_special _ (bigF m ninf32) _).2.2, ?_, ?_⟩
  · unfold crF
    rcases lt_or_ge (F32.val x) 128 with hhi | hhi
    · rcases lt_or_ge (F32.val x) (-25) with hlo | hlo
      · rw [shellF_neg _ _ _ hx hlo]
        refine neg_isRound m ?_ ?_
        · have := two_rpow_pos (F32.val x); linarith
        · have : (2 : ℝ) ^ F32.val x < 2 ^ ((-25 : ℤ) : ℝ) := two_rpow_lt (by push_cast; exact hlo)
          rw [two_rpow_int] at this; norm_num at this ⊢; linarith
      · rw [shellF_mid _ _ _ hx hlo hhi]
        exact fin_isRound hE hN hax m hx hx0 hlo hhi
    · rw [shellF_big _ _ _ hx hhi]
      exact bigF_isRound m hhi
  · unfold crF; rw [(shellF_zero _ _ _).1]
    rw [hzero _ (Or.inl rfl)]; exact (ker_zero m).1
  · unfold crF; rw [(shellF_zero _ _ _).2]
    rw [hzero _ (Or.inr rfl)]; exact (ker_zero m).2

/-- **`mathri_exp2m1f_cr` in every mode**, from the checks and the axiom's statement. -/
theorem crFn_spec {E near : List (ℕ × ℕ)} (hE : excOK E near = true)
    (hN : nearInE near E = true) (hax : Mathri.TMD.Exp2m1fCell near) {H : ExHash}
    (hH : cpHashOK H E = true) (name : String) (m : Mode) :
    Exp2m1Spec32RM m ((crFn E H name).runM m) := by
  rw [show (crFn E H name).runM m = crF m E from funext (crFn_runM m hH name)]
  exact crF_spec hE hN hax m

/-- A finite binary32 of value `0` is `±0`. -/
theorem zero_cases {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    x = zero32 ∨ x = nzero32 := by
  have hw := F32.word_zero hx h0
  have hb := F32.bits32_lt x
  have : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000 := by omega
  rcases this with h | h
  · left; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl
  · right; rw [← ExecFloat.Binary.ofNatBits_toNatBits x, h]; rfl

/-- **Round-to-nearest**: a function that rounds `2^x - 1` in `.nearest` keeps the family's
promise `.cr` (`Exp2m1Spec32CR`): `+∞` from `128` up follows from the rounding. -/
theorem exp2m1Spec32CR_of_RM {f : Binary32 → Binary32} (h : Exp2m1Spec32RM .nearest f) :
    Exp2m1Spec32CR f := by
  obtain ⟨hR, hN, hI, hNI, hZ, hNZ⟩ := h
  have hM : Model.roundAt F32.fmt F32.maxR .nearest = F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    exact Model.roundAt_of_genericFormat F32.fmt
      ((F32.onGrid_iff _).2 ⟨16777215, 104, by norm_num, by norm_num, by norm_num⟩) _
  have hm1 : Model.roundAt F32.fmt (-1 : ℝ) .nearest = -1 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨-1, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have hz : Model.roundAt F32.fmt (0 : ℝ) .nearest = 0 :=
    Model.roundAt_of_genericFormat F32.fmt ((F32.onGrid_iff _).2 ⟨0, 0, by norm_num, by norm_num,
      by norm_num⟩) _
  have hmax : F32.maxR = 2 ^ 128 - 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num
  refine ⟨fun x hx hlt => ?_, ⟨fun x hx hge => ?_, hN, hI, hNI, hZ, hNZ⟩⟩
  · by_cases hx0 : F32.val x = 0
    · rcases zero_cases hx hx0 with rfl | rfl
      · rw [hZ, hx0, Real.rpow_zero, sub_self, hz]
        exact ⟨by unfold zero32; decide, rfl⟩
      · rw [hNZ, hx0, Real.rpow_zero, sub_self, hz]
        exact ⟨by unfold nzero32; decide, rfl⟩
    have hv := range47 (y := (2 : ℝ) ^ F32.val x - 1) (Mathri.Exp2.f32_lt_128 hx hlt)
      (by rw [sub_self, abs_zero]; positivity)
    have hlo : -1 ≤ (2 : ℝ) ^ F32.val x - 1 := by have := two_rpow_pos (F32.val x); linarith
    have h1 : Model.roundAt F32.fmt ((2 : ℝ) ^ F32.val x - 1) .nearest ≤ F32.maxR :=
      hM ▸ Model.roundAt_mono F32.fmt (le_of_abs_le hv) _
    have h0 : -1 ≤ Model.roundAt F32.fmt ((2 : ℝ) ^ F32.val x - 1) .nearest :=
      hm1 ▸ Model.roundAt_mono F32.fmt hlo _
    have hr := hR x hx hx0
    unfold F32.IsRound at hr
    rw [ite_eq_left (by rw [abs_le]; constructor <;> [rw [hmax] at h1 ⊢; skip] <;> linarith)] at hr
    exact ⟨hr.1, hr.2.1⟩
  · have hx0 : F32.val x ≠ 0 := by linarith
    have hv := big_ge hge
    have hr2 : Model.roundAt F32.fmt ((2 : ℝ) ^ 128 - 1) .nearest = 2 ^ 128 := by
      have g0 : F32.g25 (2 * 0x7f7fffff + 1) = 2 ^ 128 - 2 ^ 103 := by unfold F32.g25; norm_num
      have g1 : F32.g25 (2 * 0x7f7fffff + 1 + 1) = 2 ^ 128 := by unfold F32.g25; norm_num
      rw [F32.roundAt_cell .nearest (2 * 0x7f7fffff + 1) (by rw [g0]; norm_num)
        (by rw [g1]; norm_num)]
      simp only [F32.cellSel]; unfold F32.g25; norm_num
    have hr' : (2 : ℝ) ^ 128 ≤ Model.roundAt F32.fmt ((2 : ℝ) ^ F32.val x - 1) .nearest :=
      hr2 ▸ Model.roundAt_mono F32.fmt hv _
    have hr := hR x hx hx0
    unfold F32.IsRound at hr
    rw [ite_eq_right (by rw [abs_of_pos (by linarith only [hr'])]; rw [hmax]; linarith only [hr']),
      ite_eq_left (by linarith only [hr']), ite_eq_right (by decide)] at hr
    exact hr

end Mathri.Exp2m1
