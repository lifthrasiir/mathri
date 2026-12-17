/-
`mathri_exp10m1f_cr` (`Mathri.Exp10m1.x1CRFn`) in every rounding mode, from the axiom
`Mathri.TMD.exp10m1f_cell` and the checks of an instance (`X1CROK`):

* below `-8`, `rnd(-(1 - 2^-40))`: `10^x - 1` and it lie in the cell `(1 - 2^-25, 1)`, negative;
* from `0x1.344136p5` on, `rnd(2^200)`: `10^x - 1 ≥ 2^128` (`Mathri.Exp2.e2CP_big`);
* in between, an exception's binary64 (`x1ExcOK`: in the listed cell, or `10^i - 1` exactly at the
  integers `i = 1 … 7`), and otherwise the rounded kernel, within the axiom's margin
  (`Mathri.Exp10m1.x1Ker_spec`), so in the cell of `10^x - 1` (`Mathri.F32.isRound_of_cell_signed`);
* `±0` give `±0` (checked by evaluation in each mode), NaN NaN, `+∞` `+∞`, `-∞` `-1`.
-/
module

public import Mathri.Exp10m1.F32.Kernel
public import Mathri.Exp10m1.F32.Range
public import Mathri.Exp10m1.F32.CR.TMD
public import Mathri.Exp10m1.Spec
public import Mathri.F32.CellPoly
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F64.ModeRound
import Mathri.Exp2.F32.CR.Spec
import Mathri.Exp2.F32.Spec

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode ExHash)
open Mathri.F32 (inf32 ninf32 zero32)

/-! ## The checks -/

/-- The words of the binary32 integers `1 … 7`. -/
def x1Ints : List (ℕ × ℕ) := [(0x3f800000, 1), (0x40000000, 2), (0x40400000, 3), (0x40800000, 4),
  (0x40a00000, 5), (0x40c00000, 6), (0x40e00000, 7)]

/-- A binary64 of the sign `neg` whose magnitude lies in the open cell `n`, at most the largest
binary32. -/
def x1InCell (neg : Bool) (n : ℕ) (z : Binary64) : Bool :=
  match ExecFloat.Binary.toRat? z with
  | some q => (decide (q < 0) == neg) && decide (g25Q n < |q|) && decide (|q| < g25Q (n + 1)) &&
      decide (|q| ≤ 16777215 * 2 ^ 104)
  | none => false

/-- Every exception `(w, z)` is a binary32 word, either an integer `i = 1 … 7` with `z = 10^i - 1`,
or listed in `near` with a cell `n` that holds `|z|`, `z` of the sign of `w`. -/
def x1ExcOK (X near : List (ℕ × ℕ)) : Bool :=
  X.all fun p => decide (p.1 < 2 ^ 32) &&
    match x1Ints.lookup p.1 with
    | some i => decodes p.2 (10 ^ i - 1)
    | none => match near.lookup p.1 with
      | some n => x1InCell (decide (2 ^ 31 ≤ p.1)) n (f64w p.2)
      | none => false

/-- Every listed input and every integer `1 … 7` is an exception. -/
def x1Cover (near X : List (ℕ × ℕ)) : Bool :=
  (near ++ x1Ints).all fun p => (X.map Prod.fst).contains p.1

/-- The checks of one instance of `mathri_exp10m1f_cr`, beside the axiom. -/
structure X1CROK (W : X1Words) (nLH : ℕ) (cS : List ℚ) (n : ℕ) (il : ℚ) (L : List (BitVec 64))
    (cQ : List ℚ) (X near : List (ℕ × ℕ)) : Prop where
  small : X1SmallInst W nLH cS
  red : X1RedInst W n il
  tab : X1TabInst W L cQ
  cover : x1Cover near X = true
  excOK : x1ExcOK X near = true
  zeros : ∀ m : Mode, x1CRF m W X (ExecFloat.Binary.ofNatBits 0) = ExecFloat.Binary.ofNatBits 0 ∧
    x1CRF m W X (ExecFloat.Binary.ofNatBits 0x80000000) = ExecFloat.Binary.ofNatBits 0x80000000

/-! ## Words and values -/

theorem x1InCell_spec {neg : Bool} {n : ℕ} {z : Binary64} (h : x1InCell neg n z = true) :
    Fin64 z ∧ (val z < 0 ↔ neg = true) ∧ F32.g25 n < |val z| ∧ |val z| < F32.g25 (n + 1) ∧
      |val z| ≤ F32.maxR := by
  unfold x1InCell at h
  generalize hq : ExecFloat.Binary.toRat? z = o at h
  cases o with
  | none => exact absurd h (by simp)
  | some q =>
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
    have hf : Fin64 z :=
      Model.Algebraic.isFinite_of_toRat?_eq_some (value := ExecFloat.Binary.toModel z) hq
    have hv : val z = q := ExecFloat.Binary.toReal_of_toRat?_eq_some hq
    refine ⟨hf, ?_, ?_, ?_, ?_⟩
    · rw [hv, ← h0]; simp
    · rw [hv, ← g25Q_eq]; exact_mod_cast h1
    · rw [hv, ← g25Q_eq]; exact_mod_cast h2
    · rw [hv, F32.maxR, F32.posMax_eq]
      have := (Rat.cast_le (K := ℝ)).2 h3
      push_cast at this
      rw [show (2 : ℝ) ^ (104 : ℤ) = 2 ^ (104 : ℕ) by norm_num]; exact this

/-- A finite binary32 equal to the positive normal value of the word `c` has the word `c`. -/
theorem bits_eq_of_val {x : Binary32} (hx : F32.Fin32 x) {c : ℕ} (hc1 : 2 ^ 23 ≤ c)
    (hc2 : c < 2 ^ 31) (hp : 0 < F32.val x) (hv : F32.val x = F32.wordAbs32 c) :
    ExecFloat.Binary.toNatBits x = c := by
  have hc := F32.word_cmp32 hx hc1
  have habs : |F32.val x| = F32.wordAbs32 c := by rw [abs_of_pos hp, hv]
  have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = c := by
    rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) c with h | h | h
    · linarith [hc.1 h]
    · exact h
    · linarith [hc.2.2 h]
  have hs : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
    by_contra h
    have := (F32.val_word_sign x hx).2.1 (by omega)
    linarith only [hp, this]
  omega

/-- An integer `1 … 7` is listed in `x1Ints` by its word. -/
theorem x1Ints_of_val {x : Binary32} (hx : F32.Fin32 x) {i : ℕ} (h1 : 1 ≤ i) (h7 : i ≤ 7)
    (hv : F32.val x = i) : x1Ints.lookup (ExecFloat.Binary.toNatBits x) = some i := by
  have hp : 0 < F32.val x := by rw [hv]; exact_mod_cast h1
  interval_cases i
  · rw [bits_eq_of_val hx (c := 0x3f800000) (by norm_num) (by norm_num) hp
      (by rw [hv]; unfold F32.wordAbs32; norm_num)]; rfl
  · rw [bits_eq_of_val hx (c := 0x40000000) (by norm_num) (by norm_num) hp
      (by rw [hv]; unfold F32.wordAbs32; norm_num)]; rfl
  · rw [bits_eq_of_val hx (c := 0x40400000) (by norm_num) (by norm_num) hp
      (by rw [hv]; unfold F32.wordAbs32; norm_num)]; rfl
  · rw [bits_eq_of_val hx (c := 0x40800000) (by norm_num) (by norm_num) hp
      (by rw [hv]; unfold F32.wordAbs32; norm_num)]; rfl
  · rw [bits_eq_of_val hx (c := 0x40a00000) (by norm_num) (by norm_num) hp
      (by rw [hv]; unfold F32.wordAbs32; norm_num)]; rfl
  · rw [bits_eq_of_val hx (c := 0x40c00000) (by norm_num) (by norm_num) hp
      (by rw [hv]; unfold F32.wordAbs32; norm_num)]; rfl
  · rw [bits_eq_of_val hx (c := 0x40e00000) (by norm_num) (by norm_num) hp
      (by rw [hv]; unfold F32.wordAbs32; norm_num)]; rfl

/-- The value of a word listed in `x1Ints`. -/
theorem x1Ints_val {w i : ℕ} (h : x1Ints.lookup w = some i) :
    F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = i ∧ 1 ≤ i ∧ i ≤ 7 := by
  have hm := mem_of_lookup h
  simp only [x1Ints, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  · exact ⟨by exact_mod_cast (Mathri.F32.of_decodes (w := 1065353216) (q := 1) (by decide +kernel)).2,
      by norm_num, by norm_num⟩
  · exact ⟨by exact_mod_cast (Mathri.F32.of_decodes (w := 1073741824) (q := 2) (by decide +kernel)).2,
      by norm_num, by norm_num⟩
  · exact ⟨by exact_mod_cast (Mathri.F32.of_decodes (w := 1077936128) (q := 3) (by decide +kernel)).2,
      by norm_num, by norm_num⟩
  · exact ⟨by exact_mod_cast (Mathri.F32.of_decodes (w := 1082130432) (q := 4) (by decide +kernel)).2,
      by norm_num, by norm_num⟩
  · exact ⟨by exact_mod_cast (Mathri.F32.of_decodes (w := 1084227584) (q := 5) (by decide +kernel)).2,
      by norm_num, by norm_num⟩
  · exact ⟨by exact_mod_cast (Mathri.F32.of_decodes (w := 1086324736) (q := 6) (by decide +kernel)).2,
      by norm_num, by norm_num⟩
  · exact ⟨by exact_mod_cast (Mathri.F32.of_decodes (w := 1088421888) (q := 7) (by decide +kernel)).2,
      by norm_num, by norm_num⟩

/-! ## The kernel path -/

/-- The sign of a finite binary32 from its word. -/
private theorem neg_iff_word {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.val x < 0 ↔ 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
  obtain ⟨h1, h2, -, -⟩ := F32.val_word_sign x hx
  constructor
  · intro h; by_contra h'; have := h1 (by omega); linarith only [h, this]
  · intro h; exact lt_of_le_of_ne (h2 h) h0

/-- **The kernel path**: for `x ≠ 0` with `-8 ≤ x < 0x1.344136p5`, the exceptions around the
rounded kernel give the rounding of `10^x - 1` in `m`. -/
theorem x1CR_main {W : X1Words} {nLH : ℕ} {cS : List ℚ} {n0 : ℕ} {il : ℚ} {L : List (BitVec 64)}
    {cQ : List ℚ} {X near : List (ℕ × ℕ)} (h : X1CROK W nLH cS n0 il L cQ X near)
    (hax : Mathri.TMD.Exp10m1fCell near) (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h0 : F32.val x ≠ 0) (hlo : -8 ≤ F32.val x) (hhi : F32.val x < 10100891 / 262144) :
    F32.IsRound m ((10 : ℝ) ^ F32.val x - 1)
      (cpExc m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (x1KerM m W x))) := by
  set F := (10 : ℝ) ^ F32.val x - 1 with hFd
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hF0 : F ≠ 0 := by
    intro hF
    rcases lt_or_gt_of_ne h0 with hn | hp
    · have := (e10_neg_iff (F32.val x)).2 hn; rw [← hFd] at this; linarith only [hF, this]
    · have := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 10) hp; linarith only [hF, this]
  have hsF : F < 0 ↔ F32.val x < 0 := e10_neg_iff _
  have hFmax : F ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := x1_below hx hhi
  have hF1 : -1 < F := by
    have := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 10) (F32.val x); linarith only [this]
  -- a word listed in `x1Ints` or `near` is an exception
  have hcov : ∀ v, (ExecFloat.Binary.toNatBits x, v) ∈ near ++ x1Ints →
      ∃ p ∈ X, p.1 = ExecFloat.Binary.toNatBits x := by
    intro v hv
    have := List.all_eq_true.1 h.cover _ hv
    obtain ⟨b, hb⟩ : ∃ b, (ExecFloat.Binary.toNatBits x, b) ∈ X := by simpa using this
    exact ⟨_, hb, rfl⟩
  rcases cpExc_cases m X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (rndM m (x1KerM m W x))
    with ⟨hk, hnone⟩ | ⟨p, hpE, hpu, hres⟩
  · rw [hk]
    have hnotX : ∀ p ∈ X, p.1 ≠ ExecFloat.Binary.toNatBits x := fun p hp hpx =>
      hnone p hp (by rw [hpx])
    -- not an integer `1 … 7`
    have hint : ∀ i : ℕ, 1 ≤ i → i ≤ 7 → F32.val x ≠ i := by
      intro i h1 h7 hv
      obtain ⟨p, hp, hpx⟩ := hcov i
        (List.mem_append_right _ (mem_of_lookup (x1Ints_of_val hx h1 h7 hv)))
      exact hnotX p hp hpx
    -- not listed
    have hl : near.lookup (ExecFloat.Binary.toNatBits x) = none := by
      cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none => rfl
      | some v =>
        obtain ⟨p, hp, hpx⟩ := hcov v (List.mem_append_left _ (mem_of_lookup hl))
        exact absurd hpx (hnotX p hp)
    have hc := hax x hx hlo hhi h0 hint
    rw [hl] at hc
    obtain ⟨n, h1, h2⟩ := hc
    unfold Mathri.TMD.exp10m1fCellB at h1 h2
    obtain ⟨hyf, hyF⟩ := x1Ker_spec m h.small h.red h.tab hx h0 hlo (by linarith only [hhi])
    rw [← hFd] at hyF h1 h2
    set y := x1KerM m W x
    have hB : x1B (F32.val x) = if |F32.val x| < 1 / 64 then 1 / 2 ^ 51 else 1 / 2 ^ 49 := rfl
    rw [← hB] at h1 h2
    have hB1 : x1B (F32.val x) ≤ 1 / 2 ^ 49 := by
      unfold x1B; split_ifs <;> norm_num
    have hB0 : 0 < x1B (F32.val x) := by unfold x1B; split_ifs <;> norm_num
    have hFa : 0 < |F| := abs_pos.2 hF0
    have hyF' : |val y - F| ≤ x1B (F32.val x) * |F| := hyF
    have hd : x1B (F32.val x) * |F| < |F| := by
      have : x1B (F32.val x) * |F| ≤ 1 / 2 ^ 49 * |F| := mul_le_mul_of_nonneg_right hB1 hFa.le
      linarith [show 1 / 2 ^ 49 * |F| < |F| by nlinarith]
    have hya : |F| - x1B (F32.val x) * |F| ≤ |val y| ∧ |val y| ≤ |F| + x1B (F32.val x) * |F| := by
      constructor
      · have := abs_sub_abs_le_abs_sub F (val y)
        have h2 : |F - val y| = |val y - F| := abs_sub_comm _ _
        linarith only [hyF', this, h2]
      · have := abs_sub_abs_le_abs_sub (val y) F; linarith only [hyF', this]
    have hys : val y < 0 ↔ F < 0 := by
      have := abs_le.1 hyF'
      constructor
      · intro hy; by_contra hF; push Not at hF
        rw [abs_of_nonneg hF] at this hd; linarith only [hd, this, hy]
      · intro hF; rw [abs_of_neg hF] at this hd; linarith only [hd, this]
    have hy0 : val y ≠ 0 := by
      intro hy; rw [hy, abs_zero] at hya; linarith [hya.1]
    have hmax : |val y| ≤ F32.maxR := by
      rw [F32.maxR, F32.posMax_eq]
      have : |F| ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := by
        rw [abs_le]; constructor <;> linarith only [hF1, hFmax]
      have : x1B (F32.val x) * |F| ≤ 1 / 2 ^ 49 * (2 ^ 128 * (1 - 1 / 2 ^ 21)) :=
        mul_le_mul hB1 this (abs_nonneg _) (by norm_num)
      have : (2 : ℝ) ^ 128 * (1 - 1 / 2 ^ 21) + 1 / 2 ^ 49 * (2 ^ 128 * (1 - 1 / 2 ^ 21)) ≤
          16777215 * 2 ^ (104 : ℤ) := by norm_num
      linarith [hya.2]
    exact F32.isRound_of_cell_signed m n hyf hy0 hys hmax (by linarith [hya.1])
      (by linarith [hya.2]) (by linarith only [h1, hya]) (by linarith only [h2, hya])
  · -- an exception
    rw [hres]
    have hp := List.all_eq_true.1 h.excOK p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hpu
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt hp32] at this
    rw [← hpx] at hpc
    cases hi : x1Ints.lookup (ExecFloat.Binary.toNatBits x) with
    | some i =>
      rw [hi] at hpc
      obtain ⟨zf, zv⟩ := of_decodes hpc
      obtain ⟨hv, hi1, hi7⟩ := x1Ints_val hi
      rw [ExecFloat.Binary.ofNatBits_toNatBits] at hv
      have hFi : F = ((10 ^ i - 1 : ℚ) : ℝ) := by
        rw [hFd, hv, Real.rpow_natCast]; push_cast; ring
      have hF0' : 0 < F := by
        rw [hFi]
        have : (1 : ℚ) < 10 ^ i := one_lt_pow₀ (by norm_num) (by omega)
        have := (Rat.cast_lt (K := ℝ)).2 (sub_pos.2 this); push_cast at this ⊢; linarith only [this]
      refine rndM_isRound m zf (by rw [zv, ← hFi]; exact hF0') ?_ hF0' (by rw [zv, ← hFi])
      rw [zv, ← hFi]
      calc F ≤ 2 ^ 128 * (1 - 1 / 2 ^ 21) := hFmax
        _ ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
    | none =>
      rw [hi] at hpc
      have hint : ∀ i : ℕ, 1 ≤ i → i ≤ 7 → F32.val x ≠ i := by
        intro i h1 h7 hv
        rw [x1Ints_of_val hx h1 h7 hv] at hi; exact absurd hi (by simp)
      cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none => rw [hl] at hpc; exact absurd hpc (by simp)
      | some n =>
        rw [hl] at hpc
        obtain ⟨zf, zs, z1, z2, zmax⟩ := x1InCell_spec hpc
        have hc := hax x hx hlo hhi h0 hint
        rw [hl] at hc
        obtain ⟨hv1, hv2⟩ := hc
        have hz0 : val (f64w p.2) ≠ 0 := by
          intro hz; rw [hz, abs_zero] at z1; exact absurd z1 (not_lt.2 (by unfold F32.g25; split_ifs <;> positivity))
        have hs : val (f64w p.2) < 0 ↔ F < 0 := by
          rw [zs, hsF, neg_iff_word hx h0]; simp
        exact F32.isRound_of_cell_signed m n zf hz0 hs zmax z1 z2 hv1 hv2

end Mathri.Exp10m1
