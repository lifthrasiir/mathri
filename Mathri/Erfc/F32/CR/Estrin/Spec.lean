/-
`mathri_erfcf_cr` by 221 cells of width 1/32 (`Mathri.Erf.estFn`), from the axiom
`Mathri.TMD.erfcf_cell` and the checks of an instance (`EstErfcOK`): in round-to-nearest-even

* in a cell, for `|x| ≥ 2^-26`, an input that the axiom lists gives the result of the program of every
  mode (checked one by one), any other a value within `2^-49·erfc x` of `erfc x`
  (`Mathri.Erf.cellOK_spec`), so in the cell of `erfc x`;
* for `|x| < 2^-26` both `erfc x` and the value round to `1`;
* elsewhere (`x < -3.92` or `x ≥ 2.99`), and in the other modes, that program runs.
-/
module

public import Mathri.Erfc.F32.CR.Estrin.Check
public import Mathri.Erfc.F32.CR.Spec
import Mathri.F32.EFT
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Ops
import Mathri.F64.ModeRound

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics Mathri.Erf
open Mathri.IR (Mode Fn1)
open Mathri.F32 (inf32 ninf32)

/-- The checks of an instance. -/
structure EstErfcOK (f : Bool) (T : List (BitVec 64)) (near : List (ℕ × ℕ)) (g : Fn1) : Prop where
  cells : ∀ i < 221, ∃ C, estCellOK T i C = true
  same : (near.all fun p => estSameOK ⟨5, 125, 221, T, f⟩ g p.1) = true
  zeros : (estSameOK ⟨5, 125, 221, T, f⟩ g 0 && estSameOK ⟨5, 125, 221, T, f⟩ g (2 ^ 31)) = true

/-- **The kernel** in a cell: relative accuracy `2^-49`. -/
theorem estKer_spec {f : Bool} {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : EstErfcOK f T near g) {x : Binary32} (hi : (magI 5 125 x).toNat < 221) :
    F32.Fin32 x ∧ |F32.val x| ≤ 251 / 64 ∧ Fin64 (estKer ⟨5, 125, 221, T, f⟩ x) ∧
      |val (estKer ⟨5, 125, 221, T, f⟩ x) - erfc (F32.val x)| ≤ 1 / 2 ^ 49 * erfc (F32.val x) := by
  obtain ⟨hx, -, -, hd, hrf, hrv⟩ := magic_red (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num) hi
  set i := (magI 5 125 x).toNat with hid
  have hib : magI 5 125 x = BitVec.ofNat 32 i := by rw [hid, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hc : (((i : ℤ) - (125 : ℕ) : ℤ) : ℝ) / 2 ^ 5 = (estC i : ℝ) := by
    unfold estC; push_cast; norm_num
  rw [hc] at hd hrv
  obtain ⟨ef, ev⟩ := ext_spec hrf
  rw [hrv] at ev
  have hd' : |val (extF (x - magT 5 x))| ≤ ((1 / 64 : ℚ) : ℝ) := by
    rw [ev]; refine hd.trans (by norm_num)
  have hX : |F32.val x| ≤ 251 / 64 := by
    have h1 : |(estC i : ℝ)| ≤ 125 / 32 := by
      rw [← hc, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 5)]
      have : |((i : ℤ) - (125 : ℕ) : ℤ)| ≤ 125 := by rw [abs_le]; constructor <;> push_cast <;> omega
      have h2 : |(((i : ℤ) - (125 : ℕ) : ℤ) : ℝ)| ≤ 125 := by
        rw [← Int.cast_abs]; exact_mod_cast this
      rw [show (2 : ℝ) ^ 5 = 32 by norm_num]; exact div_le_div_of_nonneg_right h2 (by norm_num)
    have h2 := abs_sub_abs_le_abs_sub (F32.val x) (estC i : ℝ)
    norm_num at hd; linarith only [h1, h2, hd]
  refine ⟨hx, hX, ?_⟩
  unfold estKer
  dsimp only
  rw [hib]
  obtain ⟨C, hS⟩ := h.cells i hi
  obtain ⟨hS1, hS2⟩ := Bool.and_eq_true_iff.1 hS
  obtain ⟨yf, a, b, -, hb, hy⟩ := cellOK_spec f hS1 hS2 ef hd'
  have e : (estC i : ℝ) + val (extF (x - magT 5 x)) = F32.val x := by rw [ev]; ring
  have hl : (erfcLow (estC i) a b : ℝ) ≤ erfc (F32.val x) := by
    have h1 := ((Enclosure.converges_erf (estC i + b)).contains 90).2
    have h2 : erf (F32.val x) ≤ erf ((estC i + b : ℚ) : ℝ) :=
      strictMono_erf.monotone (by push_cast; rw [← e]; linarith only [hb])
    unfold erfcLow erfc; push_cast; linarith only [h1, h2]
  rw [e] at hy
  refine ⟨yf, ?_⟩
  have hB : (erfcB : ℝ) = 1 / 2 ^ 49 := by unfold erfcB; push_cast; ring
  rw [hB] at hy
  have h3 := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 49)
  have h4 : ((1 : ℚ) : ℝ) + ((-1 : ℚ) : ℝ) * erf (F32.val x) = erfc (F32.val x) := by
    unfold erfc; push_cast; ring
  rw [h4] at hy
  exact hy.trans h3

/-- Near `1` every value rounds to `1`. -/
private theorem round_one {z : ℝ} (hz : |z - 1| < 1 / 2 ^ 25) :
    Model.roundAt F32.fmt z .nearest = 1 := by
  have h1 : F32.OnGrid 1 := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩
  have hn := F32.round_nearest h1 z
  rw [abs_sub_comm 1 z] at hn
  have ha := abs_sub_le (Model.roundAt F32.fmt z .nearest) z 1
  have hd : |Model.roundAt F32.fmt z .nearest - 1| < 1 / 2 ^ 24 := by
    have e : (1 : ℝ) / 2 ^ 24 = 1 / 2 ^ 25 + 1 / 2 ^ 25 := by norm_num
    rw [e]; exact ha.trans_lt (add_lt_add (hn.trans_lt hz) hz)
  obtain ⟨d1, -⟩ := abs_lt.1 hd
  refine F32.grid_eq_of_close (F32.onGrid_roundAt z) h1 (-1) ?_ ?_ ?_
  · refine le_trans ?_ (le_abs_self _); norm_num at d1 ⊢; linarith only [d1]
  · norm_num
  · refine hd.trans_le (by norm_num)

private theorem abs_erf_tiny {x : ℝ} (hx : |x| < 1 / 2 ^ 26) : |erf x| < 3 / 5 / 2 ^ 25 := by
  have h := abs_erf_sub_erf_le x 0
  rw [erf_zero, sub_zero, sub_zero] at h
  have hpi : (177 / 100 : ℝ) < √Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; have := Real.pi_gt_d2; linarith only [this]
  have hk : 2 / √Real.pi < 2 / (177 / 100) := div_lt_div_of_pos_left (by norm_num) (by norm_num) hpi
  have hk0 : 0 ≤ 2 / √Real.pi := by positivity
  calc |erf x| ≤ 2 / √Real.pi * |x| := h
    _ ≤ 2 / √Real.pi * (1 / 2 ^ 26) := mul_le_mul_of_nonneg_left hx.le hk0
    _ < 2 / (177 / 100) * (1 / 2 ^ 26) := mul_lt_mul_of_pos_right hk (by norm_num)
    _ ≤ 3 / 5 / 2 ^ 25 := by norm_num

/-- **`mathri_erfcf_cr` in every mode**, from the checks, the axiom's statement and the program `g`
of every mode. -/
theorem estErfc_spec {f : Bool} {T : List (BitVec 64)} {near : List (ℕ × ℕ)} {g : Fn1}
    (h : EstErfcOK f T near g) (hax : Mathri.TMD.ErfcfCell near)
    (hg : ∀ m, ErfcSpec32RM m (g.runM m)) (cold name : String) (m : Mode) :
    ErfcSpec32RM m ((estFn ⟨5, 125, 221, T, f⟩ cold g name).runM m) := by
  rw [estFn_runM]
  split_ifs with hm
  swap
  · exact hg m
  subst hm
  have hgn := hg .nearest
  rw [show g.runM .nearest = g.run from funext g.runM_nearest] at hgn
  obtain ⟨g1, g2, g3, g4, g5⟩ := hgn
  have hrun := estRnFn_run ⟨5, 125, 221, T, f⟩ (by norm_num) cold g name
  -- off the cells
  have off : ∀ x : Binary32, ¬ F32.Fin32 x →
      (estRnFn ⟨5, 125, 221, T, f⟩ cold g name).run x = g.run x := fun x hx => by
    rw [hrun, ite_eq_right]
    intro hi
    exact hx (magic_red (Or.inr (Or.inr rfl)) (by norm_num) (by norm_num) hi).1
  -- next to zero the result is `1`
  have tiny : ∀ x : Binary32, (magI 5 125 x).toNat < 221 → |F32.val x| < 1 / 2 ^ 26 →
      F32.Fin32 (rndF (estKer ⟨5, 125, 221, T, f⟩ x)) ∧
        F32.val (rndF (estKer ⟨5, 125, 221, T, f⟩ x)) = 1 := fun x hi hs => by
    obtain ⟨-, -, yf, ye⟩ := estKer_spec h hi
    have h1 := abs_erf_tiny hs
    have h2 : |val (estKer ⟨5, 125, 221, T, f⟩ x) - 1| < 1 / 2 ^ 25 := by
      have h3 := abs_sub_le (val (estKer ⟨5, 125, 221, T, f⟩ x)) (erfc (F32.val x)) 1
      have h4 : |erfc (F32.val x) - 1| = |erf (F32.val x)| := by
        unfold erfc; rw [show 1 - erf (F32.val x) - 1 = -erf (F32.val x) by ring, abs_neg]
      rw [h4] at h3
      have h5 := mul_le_mul_of_nonneg_left (erfc_lt_two (F32.val x)).le
        (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 49)
      have h6 : (1 : ℝ) / 2 ^ 49 * 2 + 3 / 5 / 2 ^ 25 < 1 / 2 ^ 25 := by norm_num
      linarith only [h3, h5, h6, h1, ye]
    have hb : |val (estKer ⟨5, 125, 221, T, f⟩ x)| ≤ 2 ^ (127 : ℤ) := by
      have := abs_sub_abs_le_abs_sub (val (estKer ⟨5, 125, 221, T, f⟩ x)) 1
      rw [abs_one] at this
      have h7 : (1 : ℝ) / 2 ^ 25 + 1 ≤ 2 ^ (127 : ℤ) := by norm_num
      linarith only [this, h2, h7]
    obtain ⟨rf, rv⟩ := rnd_spec yf hb
    exact ⟨rf, rv.trans (round_one h2)⟩
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · rw [hrun]
    split_ifs with hi
    swap
    · exact g1 x hx h0
    by_cases hs : |F32.val x| < 1 / 2 ^ 26
    · obtain ⟨rf, rv⟩ := tiny x hi hs
      have h1 := abs_erf_tiny hs
      have h2 : |erfc (F32.val x) - 1| < 1 / 2 ^ 25 := by
        unfold erfc; rw [show 1 - erf (F32.val x) - 1 = -erf (F32.val x) by ring, abs_neg]
        exact h1.trans (by norm_num)
      refine F32.isRound_nearest_of_rn rf (by rw [rv, round_one h2]) ?_
      have := (abs_lt.1 h2).1
      refine lt_of_lt_of_le ?_ (le_abs_self _)
      have h8 : (2 : ℝ) ^ (-150 : ℤ) < 1 - 1 / 2 ^ 25 := by norm_num
      exact h8.trans (by linarith only [this])
    push Not at hs
    obtain ⟨-, hX, yf, ye⟩ := estKer_spec h hi
    obtain ⟨X1, X2⟩ := abs_le.1 hX
    have hc := hax x hx hs (by linarith only [X1]) (by linarith only [X2])
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none =>
      rw [hl] at hc
      obtain ⟨n, c1, c2⟩ := hc
      set F := erfc (F32.val x)
      have hF0 : 0 < F := erfc_pos _
      have hF2 : F < 2 := erfc_lt_two _
      obtain ⟨hy1, hy2⟩ := abs_le.1 ye
      have hsm : 0 ≤ 1 / 2 ^ 49 * F := by positivity
      have hsm' : 1 / 2 ^ 49 * F ≤ F := mul_le_of_le_one_left hF0.le (by norm_num)
      have hmaxF : F + F ≤ F32.maxR := by
        rw [F32.maxR, F32.posMax_eq]; have : (4 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
        linarith only [this, hF2]
      exact isRound_of_cell .nearest yf (by linarith only [hy2, hsm', hmaxF])
        (by linarith only [hy1, c1]) (by linarith only [hy2, c2]) (by linarith only [c1, hsm])
        (by linarith only [c2, hsm])
    | some n =>
      have hs := List.all_eq_true.1 h.same _ (mem_of_lookup hl)
      dsimp only at hs
      rw [estSameOK_run hs hi]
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
    have : estSameOK ⟨5, 125, 221, T, f⟩ g (ExecFloat.Binary.toNatBits x) = true := by
      rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨
        ExecFloat.Binary.toNatBits x = 2 ^ 31) with e | e <;> rw [e]
      · exact hz.1
      · exact hz.2
    rw [estSameOK_run this hi]
    exact g5 x hx h0

end Mathri.Erfc
