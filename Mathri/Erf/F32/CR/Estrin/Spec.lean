/-
`mathri_erff_cr` by 125 cells of width 1/16 (`Mathri.Erf.estFn`), from the axiom
`Mathri.TMD.erff_cell` and the checks of an instance (`EstErfOK`): in round-to-nearest-even

* in a cell, an input that the axiom lists gives the result of the program of every mode (checked
  one by one), any other a value within `2^-50·|erf x|` of `erf x` (`Mathri.Erf.cellOK_spec`,
  `Mathri.Erf.row0_spec`), so in the cell of `erf x`;
* elsewhere, and in the other modes, that program runs.
-/
module

public import Mathri.Erf.F32.CR.Estrin.Check
public import Mathri.Erf.F32.CR.Estrin.Fn
public import Mathri.Erf.F32.CR.Estrin.Row0
public import Mathri.Erf.F32.CR.Spec
import Mathri.F32.CellNeg
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.IR (Mode Fn1)
open Mathri.F32 (inf32 ninf32)

/-- The checks of an instance. -/
structure EstErfOK (f : Bool) (T : List (BitVec 64)) (near : List (ℕ × ℕ)) (g : Fn1) : Prop where
  cells : ∀ i < 125, i ≠ 62 → ∃ C, estCellOK T i C = true
  zero : ∃ w1 w3 w5 w7 N n m, rowOf T 62#32 = [wNZ, w1, wNT, w3, wNZ, w5, wNT, w7] ∧
    row0OK w1 w3 w5 w7 N n m = true
  same : (near.all fun p => estSameOK ⟨4, 62, 125, T, f⟩ g p.1 &&
    estSameOK ⟨4, 62, 125, T, f⟩ g (p.1 + 2 ^ 31)) = true
  zeros : (estSameOK ⟨4, 62, 125, T, f⟩ g 0 && estSameOK ⟨4, 62, 125, T, f⟩ g (2 ^ 31)) = true

private theorem erfLow_le {c a b : ℚ} {h : ℝ} (h1 : a ≤ h) (h2 : h ≤ b) :
    (erfLow c a b : ℝ) ≤ |erf (c + h)| := by
  unfold erfLow
  split_ifs with h0
  · have := ((Enclosure.converges_erf (c + a)).contains 80).1
    refine this.trans ((strictMono_erf.monotone ?_).trans (le_abs_self _))
    push_cast; linarith only [h1]
  · have := ((Enclosure.converges_erf (-(c + b))).contains 80).1
    rw [← abs_neg, ← erf_neg]
    refine this.trans ((strictMono_erf.monotone ?_).trans (le_abs_self _))
    push_cast; linarith only [h2]

/-- **The kernel** in a cell: relative accuracy `2^-50`. -/
theorem estKer_spec {f : Bool} {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : EstErfOK f T near g) {x : Binary32} (hi : (magI 4 62 x).toNat < 125)
    (h0 : F32.val x ≠ 0) :
    F32.Fin32 x ∧ |F32.val x| ≤ 125 / 32 ∧ Fin64 (estKer ⟨4, 62, 125, T, f⟩ x) ∧
      |val (estKer ⟨4, 62, 125, T, f⟩ x) - erf (F32.val x)| ≤ erfB * |erf (F32.val x)| := by
  obtain ⟨hx, -, -, hd, hrf, hrv⟩ := magic_red (Or.inr (Or.inl rfl)) (by norm_num) (by norm_num) hi
  set i := (magI 4 62 x).toNat with hid
  have hib : magI 4 62 x = BitVec.ofNat 32 i := by rw [hid, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hc : (((i : ℤ) - (62 : ℕ) : ℤ) : ℝ) / 2 ^ 4 = (estC i : ℝ) := by
    unfold estC; push_cast; norm_num
  rw [hc] at hd hrv
  obtain ⟨ef, ev⟩ := ext_spec hrf
  rw [hrv] at ev
  have hd' : |val (extF (x - magT 4 x))| ≤ 1 / 32 := by
    rw [ev]; refine hd.trans (by norm_num)
  have hX : |F32.val x| ≤ 125 / 32 := by
    have h1 : |(estC i : ℝ)| ≤ 62 / 16 := by
      rw [← hc, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 4)]
      have : |((i : ℤ) - (62 : ℕ) : ℤ)| ≤ 62 := by rw [abs_le]; constructor <;> push_cast <;> omega
      have h2 : |(((i : ℤ) - (62 : ℕ) : ℤ) : ℝ)| ≤ 62 := by
        rw [← Int.cast_abs]; exact_mod_cast this
      rw [show (2 : ℝ) ^ 4 = 16 by norm_num]; exact div_le_div_of_nonneg_right h2 (by norm_num)
    have h2 := abs_sub_abs_le_abs_sub (F32.val x) (estC i : ℝ)
    norm_num at hd; linarith only [h1, h2, hd]
  refine ⟨hx, hX, ?_⟩
  unfold estKer
  dsimp only
  rw [hib]
  by_cases h62 : i = 62
  · obtain ⟨w1, w3, w5, w7, N, n, m, hr, hok⟩ := h.zero
    have hz : (estC i : ℝ) = 0 := by rw [h62]; unfold estC; norm_num
    rw [hz, sub_zero] at ev
    rw [h62, show BitVec.ofNat 32 62 = 62#32 from rfl, hr, ← ev]
    refine row0_spec f hok ef ?_ hd'
    rw [ev]
    have := F32.min_le_abs_val hx h0
    refine le_trans (le_of_eq ?_) this
    rw [zpow_neg]; norm_cast; rw [one_div]
  · obtain ⟨C, hS⟩ := h.cells i hi h62
    obtain ⟨hS1, hS2⟩ := Bool.and_eq_true_iff.1 hS
    obtain ⟨yf, a, b, ha, hb, hy⟩ := cellOK_spec f hS1 hS2 ef (by push_cast; exact hd')
    have e : (estC i : ℝ) + val (extF (x - magT 4 x)) = F32.val x := by rw [ev]; ring
    have hl := erfLow_le (c := estC i) ha hb
    rw [e] at hy hl
    refine ⟨yf, ?_⟩
    push_cast at hy
    rw [zero_add, one_mul] at hy
    exact hy.trans (mul_le_mul_of_nonneg_left hl erfB_pos.le)

/-- A value near `F` rounds like it, when the cell of `F` in the 25-bit grid holds the margin. -/
private theorem isRound_rel {n : ℕ} {F : ℝ} {y : Binary64} (hF0 : 0 < |F|) (hF1 : |F| < 1)
    (h1 : F32.g25 n < |F| - 1 / 2 ^ 50 * |F|) (h2 : |F| + 1 / 2 ^ 50 * |F| < F32.g25 (n + 1))
    (hyf : Fin64 y) (hy : |val y - F| ≤ erfB * |F|) : F32.IsRound .nearest F (rndF y) := by
  have hb : (erfB : ℝ) = 1 / 2 ^ 50 := by unfold erfB; push_cast; ring
  rw [hb] at hy
  have hsm : 0 ≤ 1 / 2 ^ 50 * |F| := by positivity
  have hsm' : 1 / 2 ^ 50 * |F| < |F| := mul_lt_of_lt_one_left hF0 (by norm_num)
  have hya : |F| - 1 / 2 ^ 50 * |F| ≤ |val y| ∧ |val y| ≤ |F| + 1 / 2 ^ 50 * |F| := by
    constructor
    · have := abs_sub_abs_le_abs_sub F (val y)
      rw [abs_sub_comm] at this; linarith only [hy, this]
    · have := abs_sub_abs_le_abs_sub (val y) F; linarith only [hy, this]
  have hy0 : val y ≠ 0 := by
    intro h; rw [h, abs_zero] at hya; linarith only [hya.1, hsm']
  have hs : val y < 0 ↔ F < 0 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hy
    rcases abs_cases F with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e] at a1 a2 hsm'
    · constructor <;> intro h
      · linarith only [h, a1, hsm']
      · linarith only [h, h0]
    · constructor <;> intro h
      · exact h0
      · linarith only [a2, hsm']
  have hmax : |F| + |F| ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; have : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith only [this, hF1]
  exact F32.isRound_of_cell_signed .nearest n hyf hy0 hs
    (by linarith only [hya.2, hsm', hmax]) (by linarith only [hya.1, h1])
    (by linarith only [hya.2, h2]) (by linarith only [h1, hsm]) (by linarith only [h2, hsm])

/-- **`mathri_erff_cr` in every mode**, from the checks, the axiom's statement and the program `g`
of every mode. -/
theorem estErf_spec {f : Bool} {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : EstErfOK f T near g) (hax : Mathri.TMD.ErffCell near)
    (hg : ∀ m, ErfSpec32RM m (g.runM m)) (cold name : String) (m : Mode) :
    ErfSpec32RM m ((estFn ⟨4, 62, 125, T, f⟩ cold g name).runM m) := by
  rw [estFn_runM]
  split_ifs with hm
  swap
  · exact hg m
  subst hm
  have hgn := hg .nearest
  rw [show g.runM .nearest = g.run from funext g.runM_nearest] at hgn
  obtain ⟨g1, g2, g3, g4, g5⟩ := hgn
  have hrun := estRnFn_run ⟨4, 62, 125, T, f⟩ (by norm_num) cold g name
  -- off the cells
  have off : ∀ x : Binary32, ¬ F32.Fin32 x →
      (estRnFn ⟨4, 62, 125, T, f⟩ cold g name).run x = g.run x := fun x hx => by
    rw [hrun, ite_eq_right]
    intro hi
    exact hx (magic_red (Or.inr (Or.inl rfl)) (by norm_num) (by norm_num) hi).1
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rw [hrun]
    split_ifs with hi
    swap
    · exact g1 x hx h0
    obtain ⟨-, hX, yf, ye⟩ := estKer_spec h hi h0
    have hw := F32.bits32_lt x
    have hbig : ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig := by
      by_contra hc; push Not at hc
      have hcm := F32.word_cmp32 hx (c := wBig) (by unfold wBig; norm_num)
      have hv : F32.wordAbs32 wBig = 2009 / 512 := by unfold F32.wordAbs32 wBig; norm_num
      rw [hv] at hcm
      have : 2009 / 512 ≤ |F32.val x| := by
        rcases hc.eq_or_lt with hc | hc
        · exact (hcm.2.1 hc.symm).ge
        · exact (hcm.2.2 hc).le
      linarith only [this, hX]
    obtain ⟨hF0, hF1, -, hc⟩ := erf_cell_facts hax hx h0 hbig
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
    | none =>
      rw [hl] at hc
      obtain ⟨n, c1, c2⟩ := hc
      exact isRound_rel hF0 hF1 c1 c2 yf ye
    | some n =>
      have hs := List.all_eq_true.1 h.same _ (mem_of_lookup hl)
      simp only [Bool.and_eq_true] at hs
      have : estSameOK ⟨4, 62, 125, T, f⟩ g (ExecFloat.Binary.toNatBits x) = true := by
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with h' | h'
        · have := hs.1; rwa [Nat.mod_eq_of_lt h'] at this
        · have := hs.2
          rwa [show ExecFloat.Binary.toNatBits x % 2 ^ 31 + 2 ^ 31 =
            ExecFloat.Binary.toNatBits x by omega] at this
      rw [estSameOK_run this hi]
      exact g1 x hx h0
  · rw [off x (F32.nan_not_fin hx)]; exact g2 x hx
  · rw [off _ (by decide)]; exact g3
  · rw [off _ (by decide)]; exact g4
  · rw [hrun]
    split_ifs with hi
    swap
    · exact g5 x hx h0
    have hz := h.zeros
    simp only [Bool.and_eq_true] at hz
    have hwz := F32.word_zero hx h0
    have hb := F32.bits32_lt x
    have : estSameOK ⟨4, 62, 125, T, f⟩ g (ExecFloat.Binary.toNatBits x) = true := by
      rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨
        ExecFloat.Binary.toNatBits x = 2 ^ 31) with e | e <;> rw [e]
      · exact hz.1
      · exact hz.2
    rw [estSameOK_run this hi]
    exact g5 x hx h0

end Mathri.Erf
