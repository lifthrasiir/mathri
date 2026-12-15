/-
The statement of the axiom `Mathri.TMD.acosf_cell`, proved in the kernel (`acosf_cell_proved`):
every finite binary32 `x` with `0 < |x| < 1` is checked directly (`CertAcos.cells`), has
`|x| ≤ 2^-26`, where `arccos x` lies next to `π/2` (`cell_small`), lies in a segment near `π/2`
(`CertAcos.segsP`, `CertAcos.segsN`), or is kept from the points of the 25-bit grid by the lanes of
`Mathri.Atan.F32.CR.CellPoly.CertAcos` (`cell_lanes_acos`).

The default build keeps the axiom. The optional target `MathriTMD` builds this module and checks it
against the axiom.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.TMD
import Mathri.Atan.F32.CR.CellPoly.TMDLanesAcos
import Mathri.Atan.F32.CR.CellPoly.CellTrigReal
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Hard
import Mathri.F32.Sign
import Mathri.Log.F32.CR.TMDCell
import Mathri.Log.F32.CR.TMDMid
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open Mathri.Log.F32.CR (wordQ wordOK val_wordOK word_of_val word_of_near)

namespace Mathri.Atan.F32.CR.CellPoly

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- An input checked directly: `arccos x` lies in the cell `c.n`, with the margin when `c.mg`. -/
private theorem cell_word (x : Binary32) {c : CCell} (hc : c ∈ CertAcos.cells)
    (hw : c.w = ExecFloat.Binary.toNatBits x) :
    g25 c.n < arccos (val x) ∧ arccos (val x) < g25 (c.n + 1) ∧
      (c.mg = true → g25 c.n < arccos (val x) - 1 / 2 ^ 49 * arccos (val x) ∧
        arccos (val x) + 1 / 2 ^ 49 * arccos (val x) < g25 (c.n + 1)) := by
  have hx : x = ExecFloat.Binary.ofNatBits c.w := by rw [hw, ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hx]
  exact ccellOK_sound (List.all_eq_true.1 CertAcos.cells_ok c hc)

/-- `|arcsin v| ≤ |v|·(1 + 2^-23)` for `|v| ≤ 2^-12`. -/
private theorem abs_arcsin_le {v : ℝ} (h : |v| ≤ 1 / 2 ^ 12) : |arcsin v| ≤ |v| * (1 + 1 / 2 ^ 23) := by
  have key : ∀ {v : ℝ}, 0 ≤ v → v ≤ 1 / 2 ^ 12 → 0 ≤ arcsin v ∧ arcsin v ≤ v * (1 + 1 / 2 ^ 23) := by
    intro v h0 h1
    set t := arcsin v with htd
    have hv1 : v ≤ 1 := h1.trans (by norm_num)
    have hst : sin t = v := sin_arcsin (by linarith only [h0]) hv1
    have ht0 : 0 ≤ t := arcsin_nonneg.2 h0
    have htp : t ≤ π / 2 := arcsin_le_pi_div_two v
    have hj := mul_le_sin ht0 htp
    rw [hst] at hj
    have hpi := pi_pos
    have hp4 := pi_le_four
    have ht2v : t ≤ 2 * v := by
      have : t ≤ π / 2 * v := by
        have e : π / 2 * (2 / π * t) = t := by field_simp
        calc t = π / 2 * (2 / π * t) := e.symm
          _ ≤ π / 2 * v := mul_le_mul_of_nonneg_left hj (by positivity)
      nlinarith only [this, h0, hp4]
    have hc := abs_sub_sin_le t
    rw [hst, abs_of_nonneg ht0] at hc
    have h3 : t - v ≤ t ^ 3 / 6 := (le_abs_self _).trans hc
    have hsq : t ^ 2 ≤ 1 / 2 ^ 22 := by
      have : t ^ 2 ≤ (2 * v) ^ 2 := pow_le_pow_left₀ ht0 ht2v 2
      have : (2 * v) ^ 2 ≤ (2 * (1 / 2 ^ 12)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      norm_num at this ⊢; linarith
    have ht3 : t ^ 3 / 6 ≤ t / 2 ^ 24 := by
      have e : t ^ 3 / 6 = t * t ^ 2 / 6 := by ring
      rw [e, div_le_div_iff₀ (by norm_num) (by norm_num)]
      nlinarith only [hsq, ht0]
    have h4 : t * (1 - 1 / 2 ^ 24) ≤ v := by linarith only [h3, ht3]
    have h5 : t ≤ t * (1 - 1 / 2 ^ 24) * (1 + 1 / 2 ^ 23) := by nlinarith only [ht0]
    exact ⟨ht0, by nlinarith only [h4, h5, ht0, h0]⟩
  rcases le_or_gt 0 v with h0 | h0
  · rw [abs_of_nonneg h0] at h ⊢
    obtain ⟨a1, a2⟩ := key h0 h
    rw [abs_of_nonneg a1]; exact a2
  · rw [abs_of_neg h0] at h ⊢
    obtain ⟨a1, a2⟩ := key (neg_nonneg.2 h0.le) h
    rw [arcsin_neg] at a1 a2
    rw [abs_of_nonpos (by linarith only [a1])]; linarith only [a2]

/-- **`|x| ≤ 2^-26`**: `arccos x ± b` lie in the cell `(26353589·2^-24, 26353590·2^-24)` around
`π/2`. -/
private theorem cell_small {x : ℝ} (hx : |x| ≤ 1 / 2 ^ 26) :
    g25 2140282805 < arccos x - acosfCellB x ∧ arccos x + acosfCellB x < g25 (2140282805 + 1) := by
  have ha := abs_arcsin_le (hx.trans (by norm_num))
  have hs := abs_le.1 (ha.trans (mul_le_mul_of_nonneg_right hx (by norm_num)))
  unfold acosfCellB
  rw [arccos_eq_pi_div_two_sub_arcsin]
  have g1 : g25 2140282805 = 26353589 / 2 ^ 24 := by unfold g25; norm_num
  have g2 : g25 (2140282805 + 1) = 26353590 / 2 ^ 24 := by unfold g25; norm_num
  rw [g1, g2]
  have h1 := pi_gt_d20
  have h2 := pi_lt_d20
  constructor <;> norm_num at hs ⊢ <;> linarith only [hs.1, hs.2, h1, h2]

/-- A word at or below `c` holds at most `wordAbs32 c`; at or above, at least. -/
private theorem val_word_le {x : Binary32} (hx : Fin32 x) {c : ℕ} (hc : 2 ^ 23 ≤ c)
    (hw2 : ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    (ExecFloat.Binary.toNatBits x ≤ c → val x ≤ wordAbs32 c) ∧
      (c ≤ ExecFloat.Binary.toNatBits x → wordAbs32 c ≤ val x) := by
  have hs := (val_word_sign x hx).1 hw2
  have h := word_cmp32 hx hc
  rw [Nat.mod_eq_of_lt hw2, abs_of_nonneg hs] at h
  constructor
  · intro hw
    rcases Nat.lt_or_eq_of_le hw with h' | h'
    · exact (h.1 h').le
    · exact (h.2.1 h').le
  · intro hw
    rcases Nat.lt_or_eq_of_le hw with h' | h'
    · exact (h.2.2 h').le
    · exact (h.2.1 h'.symm).ge

/-- `wordAbs32 c` is the value of the word `c`, for `wordOK c`, `2^23 ≤ c < 2^31`. -/
private theorem wordAbs_eq {c : ℕ} (h : wordOK c = true) (h1 : 2 ^ 23 ≤ c)
    (h2 : c < 2 ^ 31) : wordAbs32 c = val (ExecFloat.Binary.ofNatBits c : Binary32) := by
  have hf := (val_wordOK h).1
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits c : Binary32) = c :=
    toNatBits_ofNatBits32 c (by omega)
  have := val_word_le hf h1 (by rw [hb]; exact h2)
  rw [hb] at this
  exact le_antisymm (this.2 le_rfl) (this.1 le_rfl)

/-- `arcsin x ≤ π/2 - 2^-12` for `x ≤ 1 - 2^-24`, since `cos 2^-12 ≥ 1 - 2^-25`. -/
private theorem arcsin_le_top {x : ℝ} (hx : x ≤ 1 - 1 / 2 ^ 24) : arcsin x ≤ π / 2 - 1 / 2 ^ 12 := by
  have hc := one_sub_sq_div_two_le_cos (x := 1 / 2 ^ 12)
  have hpi := pi_gt_d2
  rw [← sin_pi_div_two_sub] at hc
  have hs : x ≤ sin (π / 2 - 1 / 2 ^ 12) := by norm_num at hc ⊢; linarith only [hc, hx]
  calc arcsin x ≤ arcsin (sin (π / 2 - 1 / 2 ^ 12)) := arcsin_le_arcsin hs
    _ = _ := arcsin_sin (by linarith only [hpi]) (by linarith only)

/-- `2^-12 ≤ arccos z ≤ π - 2^-12` for `|z| ≤ 1 - 2^-24`. -/
private theorem arccos_bounds {z : ℝ} (h1 : z ≤ 1 - 1 / 2 ^ 24) (h2 : -z ≤ 1 - 1 / 2 ^ 24) :
    1 / 2 ^ 12 ≤ arccos z ∧ arccos z ≤ π - 1 / 2 ^ 12 := by
  have a1 := arcsin_le_top h1
  have a2 := arcsin_le_top h2
  rw [arcsin_neg] at a2
  rw [arccos_eq_pi_div_two_sub_arcsin]
  constructor <;> linarith only [a1, a2]

/-- `y ≤ arcsin y` for `0 ≤ y ≤ 1`. -/
private theorem le_arcsin {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) : y ≤ arcsin y := by
  have := sin_le (arcsin_nonneg.2 h0)
  rwa [sin_arcsin (by linarith only [h0]) h1] at this

/-- A segment: `|x|` between its words, of its sign. -/
private theorem cell_seg {segs : List CSeg} (hs : ∀ s ∈ segs, csegOK s = true) {neg : Bool}
    (hn : ∀ s ∈ segs, s.neg = neg) {lo hi : ℕ} {listed : ℕ → Bool}
    (hc : segCover listed lo segs hi = true) (xa : Binary32) (hxa : Fin32 xa) {a : ℕ}
    (ha : ExecFloat.Binary.toNatBits xa = a) (h1 : lo ≤ a) (h2 : a ≤ hi) (hl : listed a = false) :
    ∃ n : ℕ, g25 n < arccos ((if neg then -1 else 1) * val xa) -
        1 / 2 ^ 49 * arccos ((if neg then -1 else 1) * val xa) ∧
      arccos ((if neg then -1 else 1) * val xa) + 1 / 2 ^ 49 * arccos ((if neg then -1 else 1) * val xa) <
        g25 (n + 1) := by
  rcases segCover_sound hc a h1 h2 with ⟨s, hsm, hs1, hs2⟩ | hl'
  · have hok := hs s hsm
    have hok' := hok
    simp only [csegOK, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hok'
    obtain ⟨⟨⟨⟨⟨hlo, hhi⟩, hlo23⟩, hhi31⟩, -⟩, -⟩ := hok'
    have ha31 : ExecFloat.Binary.toNatBits xa < 2 ^ 31 := by omega
    have e1 := (val_word_le hxa (c := s.alo) hlo23 ha31).2 (by omega)
    have e2 := (val_word_le hxa (c := s.ahi) (by omega) ha31).1 (by omega)
    rw [wordAbs_eq hlo hlo23 (by omega)] at e1
    rw [wordAbs_eq hhi (by omega) hhi31] at e2
    have := csegOK_sound hok e1 e2
    rw [hn s hsm] at this
    exact ⟨_, this⟩
  · rw [hl] at hl'; exact absurd hl' (by decide)

set_option maxRecDepth 4000 in
/-- Every input of `acos` that is not checked directly. -/
private theorem acos_word (x : Binary32) (hx : Fin32 x) (hx1 : |val x| < 1)
    (hl : CertAcos.listed (Nat.ble (2 ^ 31) (ExecFloat.Binary.toNatBits x))
      (ExecFloat.Binary.toNatBits x % 2 ^ 31) = false) :
    ∃ n : ℕ, g25 n < arccos (val x) - acosfCellB (val x) ∧
      arccos (val x) + acosfCellB (val x) < g25 (n + 1) := by
  unfold acosfCellB
  set w := ExecFloat.Binary.toNatBits x with hw
  have hw32 : w < 2 ^ 32 := bits32_lt x
  set xa := ExecFloat.Binary.abs x
  have hxa : Fin32 xa := abs_fin hx
  have hwa : ExecFloat.Binary.toNatBits xa = w % 2 ^ 31 := toNatBits_abs32 x
  set a := w % 2 ^ 31 with ha
  set y := val xa with hy
  have hya : y = |val x| := val_abs hx
  set neg : Bool := Nat.ble (2 ^ 31) w with hneg
  have hnF : w < 2 ^ 31 → neg = false := fun h => by
    rw [hneg, Bool.eq_false_iff]; intro hc; rw [Nat.ble_eq] at hc; omega
  have hnT : 2 ^ 31 ≤ w → neg = true := fun h => by rw [hneg, Nat.ble_eq]; exact h
  have hσ : val x = (if neg then -1 else 1) * y := by
    rw [hya]
    rcases Nat.lt_or_ge w (2 ^ 31) with h | h
    · have := (val_word_sign x hx).1 h
      rw [hnF h, abs_of_nonneg this]; simp
    · have := (val_word_sign x hx).2.1 h
      rw [hnT h, abs_of_nonpos this]; simp
  have hy0 : 0 ≤ y := by rw [hya]; exact abs_nonneg _
  have ha31 : ExecFloat.Binary.toNatBits xa < 2 ^ 31 := by rw [hwa]; omega
  -- `|x| ≤ 2^-26`
  by_cases hs : a ≤ 0x32800000
  · have h := word_cmp32 hxa (c := 0x32800000) (by norm_num)
    rw [hwa, Nat.mod_eq_of_lt (by omega), ← hy, abs_of_nonneg hy0] at h
    have e : wordAbs32 0x32800000 = 1 / 2 ^ 26 := by unfold wordAbs32; norm_num
    have : y ≤ 1 / 2 ^ 26 := by
      rcases Nat.lt_or_eq_of_le hs with h' | h'
      · rw [← e]; exact (h.1 (by omega)).le
      · rw [← e]; exact (h.2.1 (by omega)).le
    refine ⟨_, cell_small (x := val x) ?_⟩
    rw [← hya]; exact this
  -- `|x| < 1`
  have hlt1 : a ≤ 0x3f7fffff := by
    by_contra hc
    have h := (val_word_le hxa (c := 0x3f800000) (by norm_num) ha31).2 (by rw [hwa]; omega)
    have e : wordAbs32 0x3f800000 = 1 := by unfold wordAbs32; norm_num
    rw [e, ← hy, hya] at h
    linarith only [h, hx1]
  have hhi := (val_word_le hxa (c := 0x3f7fffff) (by norm_num) ha31).1 (by rw [hwa]; exact hlt1)
  have e1 : wordAbs32 0x3f7fffff = 1 - 1 / 2 ^ 24 := by unfold wordAbs32; norm_num
  rw [e1, ← hy] at hhi
  rw [hσ]
  -- the segments next to `π/2`
  by_cases hsp : neg = false ∧ a ≤ 0x32ffffff
  · obtain ⟨hn, ha3⟩ := hsp
    rw [hn] at hl ⊢
    have hok := List.all_eq_true.1 CertAcos.segs_ok
    have hneg := CertAcos.segs_neg
    simp only [Bool.and_eq_true, List.all_eq_true] at hneg
    exact cell_seg (fun s hs => hok s (List.mem_append_left _ hs))
      (fun s hs => by simpa using hneg.1 s hs) CertAcos.segsP_cover xa hxa hwa (by omega) ha3 hl
  by_cases hsn : neg = true ∧ a ≤ 0x347fffff
  · obtain ⟨hn, ha3⟩ := hsn
    rw [hn] at hl ⊢
    have hok := List.all_eq_true.1 CertAcos.segs_ok
    have hneg := CertAcos.segs_neg
    simp only [Bool.and_eq_true, List.all_eq_true] at hneg
    exact cell_seg (fun s hs => hok s (List.mem_append_right _ hs))
      (fun s hs => hneg.2 s hs) CertAcos.segsN_cover xa hxa hwa (by omega) ha3 hl
  -- the lanes
  have hlo := (val_word_le hxa (c := 0x32800001) (by norm_num) ha31).2 (by rw [hwa]; omega)
  have e0 : wordAbs32 0x32800001 = 8388609 / 2 ^ 49 := by unfold wordAbs32; norm_num
  rw [e0, ← hy] at hlo
  have hyp : 0 < y := lt_of_lt_of_le (by norm_num) hlo
  have hb := arccos_bounds (z := (if neg then -1 else 1) * y)
    (by cases neg <;> simp <;> linarith only [hhi, hy0])
    (by cases neg <;> simp <;> linarith only [hhi, hy0])
  refine cell_lanes_acos (onGrid_val hxa) hyp (by linarith only [hhi]) hb.1 hb.2 ?_ ?_ ?_
  · intro hn
    have : ¬ a ≤ 0x32ffffff := fun h => hsp ⟨hn, h⟩
    have hge := (val_word_le hxa (c := 0x33000000) (by norm_num) ha31).2 (by rw [hwa]; omega)
    have e : wordAbs32 0x33000000 = 1 / 2 ^ 25 := by unfold wordAbs32; norm_num
    rw [e, ← hy] at hge
    have := le_arcsin hy0 (by linarith only [hhi])
    rw [arccos_eq_pi_div_two_sub_arcsin]; linarith only [this, hge]
  · intro hn
    have : ¬ a ≤ 0x347fffff := fun h => hsn ⟨hn, h⟩
    have hge := (val_word_le hxa (c := 0x34800000) (by norm_num) ha31).2 (by rw [hwa]; omega)
    have e : wordAbs32 0x34800000 = 1 / 2 ^ 22 := by unfold wordAbs32; norm_num
    rw [e, ← hy] at hge
    have := le_arcsin hy0 (by linarith only [hhi])
    rw [arccos_eq_pi_div_two_sub_arcsin, arcsin_neg]; linarith only [this, hge]
  · intro N E dd hv hN2 hN1
    have := word_of_near xa hxa hyp hv hN2 hN1
    rw [hwa] at this
    rw [← this]
    exact hl

end Mathri.Atan.F32.CR.CellPoly

namespace Mathri.TMD

open Mathri.Atan.F32.CR.CellPoly Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **The statement of the axiom `acosf_cell`, proved**, with no axiom beyond Lean's. -/
theorem acosf_cell_proved : AcosfCell acosfCellNear := by
  intro x hx h0 h1
  split
  · rename_i n hn
    obtain ⟨c, hc, hcw⟩ := List.any_eq_true.1
      (List.all_eq_true.1 CertAcos.cells_cover _ (lookup_mem hn))
    simp only [Bool.and_eq_true, beq_iff_eq] at hcw
    obtain ⟨hcw, rfl⟩ := hcw
    exact (cell_word x hc hcw).imp_right And.left
  · rename_i hn
    by_cases hm : CertAcos.mlisted (ExecFloat.Binary.toNatBits x) = true
    · obtain ⟨c, hc, hcm⟩ := List.any_eq_true.1 hm
      simp only [Bool.and_eq_true, beq_iff_eq] at hcm
      exact ⟨c.n, (cell_word x hc hcm.2).2.2 hcm.1⟩
    · refine acos_word x hx h1 ?_
      have e : (if Nat.ble (2 ^ 31) (ExecFloat.Binary.toNatBits x) = true then
          2 ^ 31 + ExecFloat.Binary.toNatBits x % 2 ^ 31 else ExecFloat.Binary.toNatBits x % 2 ^ 31) =
          ExecFloat.Binary.toNatBits x := by
        have := bits32_lt x
        split_ifs with h <;> rw [Nat.ble_eq] at * <;> omega
      unfold CertAcos.listed
      rw [e, hn, Bool.eq_false_iff.2 hm]; rfl

end Mathri.TMD
