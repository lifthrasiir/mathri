/-
The values that `Mathri.Atan.ArcRow.ker` computes from the words, for `2^-6 ≤ |x| < 1`: `|x|`, the
root, `u` and `d`, the row the program reads; and its accuracy from the checks of the rows
(`ker_acc`).
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Acc
public import Mathri.Atan.F32.CR.Row.Spec
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F64.EFT
import Mathri.F64.ModeSqrt
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F64.Normal
import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace Mathri.Atan.ArcRow

open Mathri.IR Mathri.F64 FloatLib.Floats _root_.Real
open Mathri.Atan.Row (cellH cellC abs32 mag64 mag64_val withSign withSign_val coefOK magn_word)

set_option exponentiation.threshold 2000

/-- The cell of the word `w`. -/
def cellOf (w : ℕ) : ℕ := w / 2 ^ 19 - 1936

/-- `|x|` in its cell. -/
theorem arg_spec {w : ℕ} (hw0 : 0x3c800000 ≤ w) (hw1 : w < 0x3f800000) :
    cellOf w < 96 ∧ ∃ x : ℝ, |x| ≤ 1 ∧
      (cellC (cellOf w) + cellH (cellOf w) * x) / 2048 = abs32 w ∧
      (∃ n : ℕ, abs32 w = n / 2 ^ 29 ∧ n < 2 ^ 29) ∧ 1 / 2 ^ 6 ≤ abs32 w ∧
      abs32 w ≤ 1 - 1 / 2 ^ 24 := by
  obtain ⟨E, hE⟩ : ∃ E, w / 2 ^ 23 = E + 121 := ⟨w / 2 ^ 23 - 121, by omega⟩
  obtain ⟨j, hj⟩ : ∃ j, w % 2 ^ 23 / 2 ^ 19 = j := ⟨_, rfl⟩
  obtain ⟨f, hf⟩ : ∃ f, w % 2 ^ 19 = f := ⟨_, rfl⟩
  have hE6 : E < 6 := by omega
  have hj16 : j < 16 := by omega
  have hf19 : f < 2 ^ 19 := by omega
  have hF : w % 2 ^ 23 = j * 2 ^ 19 + f := by omega
  have hcell : cellOf w = 16 * E + j := by unfold cellOf; omega
  have hdiv : (16 * E + j) / 16 = E := by omega
  have hmod : (16 * E + j) % 16 = j := by omega
  have va : abs32 w = 2 ^ E * (2 ^ 23 + (j * 2 ^ 19 + f)) / 2 ^ 29 := by
    unfold abs32
    rw [hE, hF, show (((E + 121 : ℕ) : ℤ) - 150) = (E : ℤ) - (29 : ℕ) by push_cast; ring,
      zpow_sub₀ two_ne_zero, zpow_natCast, zpow_natCast]
    push_cast; ring
  have hff : (f : ℝ) ≤ 2 ^ 19 := by exact_mod_cast hf19.le
  have hE5 : (2 : ℕ) ^ E ≤ 2 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hE0 : 1 ≤ (2 : ℕ) ^ E := Nat.one_le_two_pow
  have hn : 2 ^ E * (2 ^ 23 + (j * 2 ^ 19 + f)) ≤ 2 ^ 5 * (2 ^ 24 - 1) :=
    Nat.mul_le_mul hE5 (by omega)
  have hn' : ((2 ^ E * (2 ^ 23 + (j * 2 ^ 19 + f)) : ℕ) : ℝ) ≤ 2 ^ 5 * (2 ^ 24 - 1) := by
    have := (Nat.cast_le (α := ℝ)).2 hn; norm_num at this ⊢; exact this
  have hl : (1 * 2 ^ 23 : ℕ) ≤ 2 ^ E * (2 ^ 23 + (j * 2 ^ 19 + f)) := Nat.mul_le_mul hE0 (by omega)
  have hl' : ((1 * 2 ^ 23 : ℕ) : ℝ) ≤ ((2 ^ E * (2 ^ 23 + (j * 2 ^ 19 + f)) : ℕ) : ℝ) := by exact_mod_cast hl
  refine ⟨by omega, ((f : ℝ) - 2 ^ 18) / 2 ^ 18, ?_, ?_,
    ⟨2 ^ E * (2 ^ 23 + (j * 2 ^ 19 + f)), ?_, by omega⟩, ?_, ?_⟩
  · rw [abs_le]
    constructor
    · rw [le_div_iff₀ (by norm_num)]; linarith only [Nat.cast_nonneg (α := ℝ) f]
    · rw [div_le_iff₀ (by norm_num)]; linarith only [hff]
  · rw [hcell, va, cellC, cellH, hdiv, hmod]; push_cast; ring
  · rw [va]; push_cast; ring
  · rw [va, div_le_div_iff₀ (by norm_num) (by norm_num)]
    push_cast at hl'; norm_num at hl' ⊢; linarith only [hl']
  · rw [va, div_le_iff₀ (by norm_num)]
    push_cast at hn'; norm_num at hn' ⊢; linarith only [hn']

/-- **The magnitude and the root**, in any mode. -/
theorem root_spec (m : Mode) {w : ℕ} (hw0 : 0x3c800000 ≤ w) (hw1 : w < 0x3f800000) {W : BitVec 64}
    (hW : W.toNat % 2 ^ 63 = mag64 w) :
    Fin64 (magn W) ∧ val (magn W) = abs32 w ∧ Fin64 (root m W) ∧
      val (root m W) = Formats.BinaryInterchange.Model.roundAt fmt (√(1 - abs32 w)) m ∧
      (2 : ℝ) ^ (-1022 : ℤ) ≤ val (root m W) := by
  obtain ⟨-, -, -, -, ⟨n, hn, hn1⟩, hl, hu⟩ := arg_spec hw0 hw1
  obtain ⟨fm, vm⟩ := mag64_val (w := w) (by omega) (by omega)
  have em : magn W = ExecFloat.Binary.ofNatBits (mag64 w) := by
    unfold magn ofW; rw [magn_word, hW]
  rw [← em] at fm vm
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
  rw [Rat.cast_one] at v1
  have hd : val (SL.word 0x3ff0000000000000) - val (magn W) = ((2 ^ 29 - n : ℤ) : ℝ) * 2 ^ (-29 : ℤ) := by
    rw [vm, hn]
    change val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) - _ = _
    rw [v1]; push_cast
    rw [show (2 : ℝ) ^ (-29 : ℤ) = 1 / 2 ^ 29 by norm_num]; field_simp; norm_num
  have hsv : val (SL.word 0x3ff0000000000000) - val (magn W) = 1 - abs32 w := by
    rw [vm]; change val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) - _ = _; rw [v1]
  have hg : OnGrid (val (SL.word 0x3ff0000000000000) - val (magn W)) := by
    rw [hd]; exact onGrid_of_int _ _ (by rw [abs_of_nonneg (by omega)]; omega) (by norm_num)
  have h1023 : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨fs, vs⟩ := subM_exact m f1 fm (by
    change |val (SL.word 0x3ff0000000000000) - val (magn W)| ≤ _
    rw [hsv, abs_of_nonneg (by norm_num at hu; linarith only [hu])]
    have : 0 ≤ abs32 w := le_trans (by norm_num) hl
    linarith only [this, h1023]) hg
  replace vs := vs.trans hsv
  have h0 : 0 ≤ val (ExecFloat.Binary.sub (SL.word 0x3ff0000000000000) (magn W) m) := by
    rw [vs]; norm_num at hu; linarith only [hu]
  obtain ⟨fr, vr⟩ := sqrtM_spec m fs h0
  rw [vs] at vr
  have hlow : (1 : ℝ) / 2 ^ 12 ≤ √(1 - abs32 w) :=
    Real.le_sqrt_of_sq_le (by norm_num at hu ⊢; linarith only [hu])
  refine ⟨fm, vm, fr, vr, ?_⟩
  have hgr : OnGrid ((1 : ℝ) / 2 ^ 12) := ⟨1, -12, by norm_num, by norm_num, by norm_num⟩
  have hm := Formats.BinaryInterchange.Model.roundAt_mono fmt hlow m
  have hm' : (1 : ℝ) / 2 ^ 12 ≤ Formats.BinaryInterchange.Model.roundAt fmt (√(1 - abs32 w)) m :=
    (roundAtM_of_onGrid m hgr).symm.le.trans hm
  change _ ≤ val (ExecFloat.Binary.sqrt (ExecFloat.Binary.sub (SL.word 0x3ff0000000000000) (magn W) m) m)
  rw [vr]
  refine le_trans ?_ hm'
  calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-12 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ = 1 / 2 ^ 12 := by norm_num

/-- The mask with all bits picks `x`. -/
theorem pickU_ones (m : Mode) (W : BitVec 64) : pickU m 0xffffffffffffffff#64 W = ofW W := by
  unfold pickU
  have h1 : W &&& 0xffffffffffffffff#64 = W := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    exact (Nat.and_two_pow_sub_one_eq_mod _ 64).trans (Nat.mod_eq_of_lt W.isLt)
  have h2 : (0xffffffffffffffff#64 ^^^ 0xffffffffffffffff#64) = 0#64 := by decide
  rw [h1, h2, BitVec.and_zero, BitVec.or_zero]

/-- The mask of the sign picks the root with the sign of `x`. -/
theorem pickU_sign (m : Mode) (W : BitVec 64) (h : ExecFloat.Binary.toNatBits (root m W) < 2 ^ 63) :
    pickU m 0x8000000000000000#64 W = withSign W (root m W) := by
  unfold pickU withSign ofW
  have h2 : (0x8000000000000000#64 ^^^ 0xffffffffffffffff#64) = 0x7fffffffffffffff#64 := by decide
  have h3 : word64 (root m W) &&& 0x7fffffffffffffff#64 = word64 (root m W) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    refine (Nat.and_two_pow_sub_one_eq_mod _ 63).trans (Nat.mod_eq_of_lt ?_)
    rw [word64, BitVec.toNat_ofNat]; exact lt_of_le_of_lt (Nat.mod_le _ _) h
  rw [h2, h3, BitVec.or_comm]
  rfl

/-- The row the program reads. -/
theorem tabAt_eq (T : List (BitVec 64)) {aw : BitVec 32} (hw0 : 0x3c800000 ≤ aw.toNat)
    (hw1 : aw.toNat < 0x3f800000) {k : ℕ} (hk : k < 8) :
    tabAt T aw k = T.getD (8 * cellOf aw.toNat + k) 0 := by
  unfold tabAt cellOf
  congr 1
  have h1 : ((aw >>> 19) - 1936#32).toNat = aw.toNat / 2 ^ 19 - 1936 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    change (2 ^ 32 - 1936 + aw.toNat / 2 ^ 19) % 2 ^ 32 = _
    omega
  have h2 : (((aw >>> 19) - 1936#32) <<< 3).toNat = (aw.toNat / 2 ^ 19 - 1936) <<< 3 := by
    rw [BitVec.toNat_shiftLeft, h1, Nat.shiftLeft_eq]; omega
  rw [BitVec.toNat_or, h2, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
    ← Nat.shiftLeft_add_eq_or_of_lt (by omega : k < 2 ^ 3), Nat.shiftLeft_eq]
  ring

/-- `d`, as a word. -/
theorem signD_eq (D W : BitVec 64) (hD : D.toNat < 2 ^ 63) :
    signD D W = SL.word (if W.toNat < 2 ^ 63 then D.toNat else D.toNat + 2 ^ 63) := by
  unfold signD ofW SL.word
  congr 1
  have hs : W.toNat &&& 2 ^ 63 = if W.toNat < 2 ^ 63 then 0 else 2 ^ 63 := by
    rw [Nat.and_two_pow]
    split_ifs with hc
    · rw [Nat.testBit_eq_false_of_lt hc]; rfl
    · have : W.toNat.testBit 63 = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq]
        have := W.isLt
        simp only [decide_eq_true_eq]; omega
      rw [this]; rfl
  rw [BitVec.toNat_or, BitVec.toNat_and]
  change D.toNat ||| (W.toNat &&& 2 ^ 63) = _
  rw [hs]
  split_ifs
  · rw [Nat.or_zero]
  · rw [Nat.or_comm]
    have := Nat.shiftLeft_add_eq_or_of_lt hD 1
    rw [Nat.shiftLeft_eq, one_mul] at this
    rw [← this, Nat.add_comm]

/-- The value of a word with the sign bit. -/
theorem word_neg {D : ℕ} (h : coefOK 0 D = true) (hD : D < 2 ^ 63) :
    Fin64 (SL.word (D + 2 ^ 63)) ∧ val (SL.word (D + 2 ^ 63)) = -val (SL.word D) := by
  simp only [coefOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, h2⟩, h3⟩ := h
  have e : ∀ s : Bool, (if s then 2 ^ 63 else 0) + D / 2 ^ 52 % 2048 * 2 ^ 52 + D % 2 ^ 52 =
      D + (if s then 2 ^ 63 else 0) := fun s => by split_ifs <;> omega
  obtain ⟨f1, v1⟩ := val_ofNatBits_normal true (D / 2 ^ 52 % 2048) (D % 2 ^ 52) (by omega) h3
    (Nat.mod_lt _ (by norm_num))
  obtain ⟨-, v0⟩ := val_ofNatBits_normal false (D / 2 ^ 52 % 2048) (D % 2 ^ 52) (by omega) h3
    (Nat.mod_lt _ (by norm_num))
  rw [e] at f1 v1 v0
  simp only [ite_true, Bool.false_eq_true, ite_false, add_zero] at f1 v1 v0
  refine ⟨f1, ?_⟩
  unfold SL.word
  rw [v1, v0]; ring

/-- What `rowOKw` checks, one by one. -/
private theorem rowOKw_facts {φ : Fam} {H C : ℕ} {X : Cert} {ws : List ℕ} (h : rowOKw φ H C X ws = true) :
    (∀ k < 6, coefOK 0 (ws.getD k 0) = true) ∧ ∃ (P : SL.AV) (v Hi E : ℕ), polyAV C H ws = some P ∧
      slopeOK C v = true ∧
      Hi = (if slopeOK (C + H) (2 * v) then asinHi φ H X.θ (2 * v) else φ.hp + φ.eh) ∧
      ((ws.getD 6 0 = 0 ∧ ws.getD 7 0 = 2 ^ 64 - 1 ∧ approx1 φ C H X ws = some E ∧
          last1 φ H C P E (asinLo φ H X.θ v) Hi = true) ∨
        (ws.getD 6 0 ≠ 0 ∧ (ws.getD 7 0 = 2 ^ 63 ∧ ws.getD 6 0 < 2 ^ 63) ∧
          ∃ ds, approx2 φ C H X ws ds = some E ∧
            last2 φ H C X P E (asinLo φ H X.θ v) Hi (ws.getD 6 0) ds = true)) := by
  unfold rowOKw at h
  rw [Bool.and_eq_true] at h
  obtain ⟨hc, h⟩ := h
  refine ⟨fun k hk => List.all_eq_true.1 hc k (by interval_cases k <;> decide), ?_⟩
  cases hP : polyAV C H ws with
  | none => rw [hP] at h; exact absurd h (by simp)
  | some P =>
    rw [hP] at h
    dsimp only at h
    rw [Poly.forceN_eq] at h
    generalize (if ws.getD 6 0 = 0 then X.w else X.w * 2 ^ 110 / X.s) / 2 ^ 196 + 1 = v at h
    generalize hHi : (if slopeOK (C + H) (2 * v) = true then asinHi φ H X.θ (2 * v)
      else φ.hp + φ.eh) = Hi at h
    obtain ⟨hv, h⟩ := Bool.and_eq_true_iff.1 h
    by_cases hD : ws.getD 6 0 = 0
    · rw [ite_eq_left hD] at h
      obtain ⟨hM, h⟩ := Bool.and_eq_true_iff.1 h
      cases hE : approx1 φ C H X ws with
      | none => rw [hE] at h; exact absurd h (by simp)
      | some E =>
        rw [hE] at h
        dsimp only at h
        rw [Poly.forceN_eq] at h
        exact ⟨P, v, Hi, E, rfl, hv, hHi.symm, .inl ⟨hD, by simpa using hM, rfl, h⟩⟩
    · rw [ite_eq_right hD] at h
      obtain ⟨hM, h⟩ := Bool.and_eq_true_iff.1 h
      generalize hds : (if ws.getD 6 0 = φ.H then (φ.hp : ℤ) else Row.coefP 1 0 (ws.getD 6 0)) = ds at h
      cases hE : approx2 φ C H X ws ds with
      | none => rw [hE] at h; exact absurd h (by simp)
      | some E =>
        rw [hE] at h
        dsimp only at h
        rw [Poly.forceN_eq] at h
        exact ⟨P, v, Hi, E, rfl, hv, hHi.symm, .inr ⟨hD, by
          rw [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hM; exact hM, ds, hE, h⟩⟩

private theorem anchor_of_approx1 {φ : Fam} {C H : ℤ} {X : Cert} {ws : List ℕ} {E : ℕ}
    (h : approx1 φ C H X ws = some E) :
    ArcCell.anchorOK (C / 2048) (X.θ / 2 ^ 110) ((X.θ + 1) / 2 ^ 110) 40 = true := by
  simp only [approx1, Poly.force_eq] at h
  split_ifs at h with hh
  exact hh.2.2.2.2.2

private theorem anchor_of_approx2 {φ : Fam} {C H : ℤ} {X : Cert} {ws : List ℕ} {ds : ℤ} {E : ℕ}
    (h : approx2 φ C H X ws ds = some E) :
    ArcCell.anchorOK (C / 2048) (X.θ / 2 ^ 110) ((X.θ + 1) / 2 ^ 110) 40 = true := by
  simp only [approx2, Poly.force_eq] at h
  split_ifs at h with hh
  exact hh.2.2.2.2.2.2.2.2.2.2

private theorem normal_of_ge {y : ℝ} (h : 1 / 2 ^ 6 ≤ y) : (2 : ℝ) ^ (-1022 : ℤ) ≤ y := by
  refine le_trans ?_ h
  calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-6 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    _ = 1 / 2 ^ 6 := by norm_num

/-- **What the checks of the rows give** in every mode, at the word `w` of a magnitude in `[2^-6, 1)`, for the
sign `s` of `W`. -/
theorem ker_accM (m : Mode) {φ : Fam} {κ : ℝ} (hφ : φ.OK κ) {T : List (BitVec 64)} {Xs : List Cert}
    (h : ∀ i < 96, rowOK φ T Xs i = true) {aw : BitVec 32} (hw0 : 0x3c800000 ≤ aw.toNat)
    (hw1 : aw.toNat < 0x3f800000) {W : BitVec 64} (hW : W.toNat % 2 ^ 63 = mag64 aw.toNat) {X : ℝ}
    (hX : X = (if W.toNat < 2 ^ 63 then 1 else -1) * abs32 aw.toNat) :
    (Fin64 (kerM m T none aw W) ∧
      |val (kerM m T none aw W) - κ * arcsin X| ≤ 1 / 2 ^ φ.M * |κ * arcsin X|) ∧
    (Fin64 (kerM m T (some φ.H) aw W) ∧
      |val (kerM m T (some φ.H) aw W) - κ * arccos X| ≤ 1 / 2 ^ φ.M * |κ * arccos X|) := by
  obtain ⟨hi, x, hx, ha, ⟨n, hn, -⟩, hl, hu⟩ := arg_spec hw0 hw1
  obtain ⟨fm, vm, fr, vr, hr⟩ := root_spec m hw0 hw1 hW
  have hrow := h _ hi
  unfold rowOK at hrow
  simp only [Poly.forceN_eq, Row.forceWs_eq] at hrow
  generalize Xs.getD (cellOf aw.toNat) ⟨0, 0, 0⟩ = Z at hrow
  obtain ⟨θ, s0, w0⟩ := Z
  dsimp only at hrow
  set i := cellOf aw.toNat
  set a := abs32 aw.toNat with hda
  obtain ⟨hc, P, v, Hi, E, hP, hv, hHi, hform⟩ := rowOKw_facts hrow
  have ht : ∀ k < 8, (tabAt T aw k).toNat = (rowW T i).getD k 0 := fun k hk => by
    rw [tabAt_eq T hw0 hw1 hk]; interval_cases k <;> rfl
  -- the cell
  have hHC : cellH i ≤ cellC i := by
    unfold cellH cellC; exact Nat.le_mul_of_pos_right _ (by omega)
  have hC : cellC i ≤ 2048 := by
    unfold cellC
    calc 2 ^ (i / 16) * (33 + 2 * (i % 16)) ≤ 2 ^ 5 * 64 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) (by omega)
      _ = 2048 := by norm_num
  have ha0 : 0 ≤ a := le_trans (by norm_num) hl
  obtain ⟨x1, x2⟩ := abs_le.1 hx
  have hH0 : (0 : ℝ) ≤ cellH i := Nat.cast_nonneg _
  have m1 := mul_le_mul_of_nonneg_left x1 hH0
  have m2 := mul_le_mul_of_nonneg_left x2 hH0
  have ha2 : a * 2048 = cellC i + cellH i * x := by rw [← ha]; exact div_mul_cancel₀ _ (by norm_num)
  -- the polynomial
  have hp := polyAV_good m (n := n) hP (cfg_ok ha0 hu) fm
    (by rw [vm, abs_of_nonneg ha0, ha2]; linarith only [m2]) (by
      rw [vm, hn, Int.cast_natCast]; exact div_mul_cancel₀ _ (pow_ne_zero _ two_ne_zero))
  rw [vm] at hp
  have ep : poly m T aw W = (SL.runM m ops (magn W :: ([5, 4, 3, 2, 1, 0].map fun k =>
      SL.word ((rowW T i).getD k 0)))).getD 0 (SL.word 0) := by
    unfold poly
    simp only [List.map_cons, List.map_nil]
    rw [ht 0 (by norm_num), ht 1 (by norm_num), ht 2 (by norm_num), ht 3 (by norm_num),
      ht 4 (by norm_num), ht 5 (by norm_num)]
  rw [← ep] at hp
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = if W.toNat < 2 ^ 63 then 1 else -1 := ⟨_, rfl⟩
  have hs2 : (W.toNat < 2 ^ 63 ∧ s = 1) ∨ (¬ W.toNat < 2 ^ 63 ∧ s = -1) := by
    by_cases hc : W.toNat < 2 ^ 63
    · exact .inl ⟨hc, by rw [hs, ite_eq_left hc]⟩
    · exact .inr ⟨hc, by rw [hs, ite_eq_right hc]⟩
  have hs1 : s = 1 ∨ s = -1 := hs2.imp And.right And.right
  rw [← hs] at hX
  have k1 : kerM m T none aw W = ExecFloat.Binary.fma (-pickU m (tabAt T aw 7) W) (poly m T aw W)
      (signD (tabAt T aw 6) W) m := rfl
  have k2 : kerM m T (some φ.H) aw W = ExecFloat.Binary.fma (pickU m (tabAt T aw 7) W) (poly m T aw W)
      (ExecFloat.Binary.sub (SL.word φ.H) (signD (tabAt T aw 6) W) m) m := rfl
  rw [k1, k2, hX]
  have hκ := hφ.k0
  rcases hform with ⟨hD, hM, hE, hlast⟩ | ⟨hD, ⟨hM, hD63⟩, ds, hE, hlast⟩
  · -- the first form
    have hq := approx1_spec hE hc hκ hφ.nonneg hφ.le_one hx
    have hrg := range hφ hHC hv hHi (anchor_of_approx1 hE) hx ha
    rw [Int.cast_natCast, Int.cast_natCast, ha, ← SL.S_eq] at hq
    have eM : tabAt T aw 7 = 0xffffffffffffffff#64 := by
      apply BitVec.eq_of_toNat_eq; rw [ht 7 (by norm_num), hM]; rfl
    have eD : signD (tabAt T aw 6) W = SL.word (if W.toNat < 2 ^ 63 then 0 else 2 ^ 63) := by
      rw [signD_eq _ _ (by rw [ht 6 (by norm_num), hD]; norm_num), ht 6 (by norm_num), hD]; simp
    have hd0 : Fin64 (signD (tabAt T aw 6) W) ∧ val (signD (tabAt T aw 6) W) = 0 := by
      rw [eD]
      split_ifs
      · have := of_decodes (w := 0) (q := 0) (by decide +kernel)
        exact ⟨this.1, by rw [SL.word, this.2]; norm_num⟩
      · have := of_decodes (w := 2 ^ 63) (q := 0) (by decide +kernel)
        exact ⟨this.1, by rw [SL.word, this.2]; norm_num⟩
    -- `u = x`
    have hm2 : mag64 aw.toNat < 2 ^ 63 := by rw [← hW]; exact Nat.mod_lt _ (by norm_num)
    have hmag : 2 ^ 52 ≤ mag64 aw.toNat := by unfold mag64; omega
    have hu' : Fin64 (ofW W) ∧ val (ofW W) = s * a := by
      have hy : ofW W = withSign W (magn W) := by
        have hw : (word64 (magn W)).toNat = mag64 aw.toNat := by
          have em : magn W = ExecFloat.Binary.ofNatBits (mag64 aw.toNat) := by
            unfold magn ofW; rw [magn_word, hW]
          rw [word64, em, toNatBits_ofNatBits64 _ (by omega), BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega)]
        have hor : ((word64 (magn W)) ||| (W &&& 0x8000000000000000#64)) = W := by
          have e1 : word64 (magn W) = W &&& 0x7fffffffffffffff#64 := by
            apply BitVec.eq_of_toNat_eq; rw [hw, magn_word, hW]
          rw [e1, ← BitVec.and_or_distrib_left]
          have : (0x7fffffffffffffff#64 ||| 0x8000000000000000#64) = 0xffffffffffffffff#64 := by decide
          rw [this]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_and]
          exact (Nat.and_two_pow_sub_one_eq_mod _ 64).trans (Nat.mod_eq_of_lt W.isLt)
        exact congrArg (fun v : BitVec 64 => (ExecFloat.Binary.ofNatBits v.toNat : Binary64)) hor.symm
      obtain ⟨f, v⟩ := withSign_val fm (y := magn W) (by rw [vm]; exact normal_of_ge hl) W
      rw [hy]
      refine ⟨f, ?_⟩
      rw [v, vm]
      rcases hs2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1, h2, one_mul]
      · rw [ite_eq_right h1, h2]; ring
    rw [eM, pickU_ones]
    exact last1_spec m hφ hlast hs1 ha0 hu (by rw [ha2]; linarith only [m2]) hq hrg hp hu'.1 hu'.2 hd0.1 hd0.2
  · -- the second form
    have hq := approx2_spec hE hc hφ.k1 hκ hφ.nonneg hφ.le_one hx
      (by rw [Int.cast_natCast, Int.cast_natCast, ha]; exact hu)
    have hrg := range hφ hHC hv hHi (anchor_of_approx2 hE) hx ha
    rw [Int.cast_natCast, Int.cast_natCast, ha, ← SL.S_eq] at hq
    have eM : tabAt T aw 7 = 0x8000000000000000#64 := by
      apply BitVec.eq_of_toNat_eq; rw [ht 7 (by norm_num), hM]; rfl
    have hcD : coefOK 0 ((rowW T i).getD 6 0) = true := by
      obtain ⟨_, _, _, _, _, _, hh, _⟩ := last2_facts hlast; exact hh
    have hrn := normal_word fr (lt_of_lt_of_le (by positivity) hr) hr
    have eD := signD_eq (tabAt T aw 6) W (by rw [ht 6 (by norm_num)]; exact hD63)
    rw [ht 6 (by norm_num)] at eD
    obtain ⟨fn, vn⟩ := word_neg hcD hD63
    obtain ⟨fp, -⟩ := coef_val hcD
    obtain ⟨fu, vu⟩ := withSign_val fr hr W
    rw [eM, pickU_sign m W (by omega), eD]
    have vu' : val (withSign W (root m W)) = s * val (root m W) := by
      rw [vu]
      rcases hs2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [ite_eq_left h1, h2, one_mul]
      · rw [ite_eq_right h1, h2]; ring
    rcases hs2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [ite_eq_left h1]
      exact last2_spec m hφ hlast hs1 ha0 hu hC (by rw [ha2]; linarith only [m1]) hq hrg hp fu vu' vr
        ⟨fun _ => rfl, fun h3 => by rw [h2] at h3; norm_num at h3⟩ fp (by rw [h2, one_mul])
    · rw [ite_eq_right h1]
      exact last2_spec m hφ hlast hs1 ha0 hu hC (by rw [ha2]; linarith only [m1]) hq hrg hp fu vu' vr
        ⟨fun h3 => by rw [h2] at h3; norm_num at h3, fun _ => rfl⟩ fn (by rw [vn, h2]; ring)

/-- `ker_accM` in round-to-nearest. -/
theorem ker_acc {φ : Fam} {κ : ℝ} (hφ : φ.OK κ) {T : List (BitVec 64)} {Xs : List Cert}
    (h : ∀ i < 96, rowOK φ T Xs i = true) {aw : BitVec 32} (hw0 : 0x3c800000 ≤ aw.toNat)
    (hw1 : aw.toNat < 0x3f800000) {W : BitVec 64} (hW : W.toNat % 2 ^ 63 = mag64 aw.toNat) {X : ℝ}
    (hX : X = (if W.toNat < 2 ^ 63 then 1 else -1) * abs32 aw.toNat) :
    (Fin64 (ker T none aw W) ∧
      |val (ker T none aw W) - κ * arcsin X| ≤ 1 / 2 ^ φ.M * |κ * arcsin X|) ∧
    (Fin64 (ker T (some φ.H) aw W) ∧
      |val (ker T (some φ.H) aw W) - κ * arccos X| ≤ 1 / 2 ^ φ.M * |κ * arccos X|) :=
  ker_accM .nearest hφ h hw0 hw1 hW hX

end Mathri.Atan.ArcRow
