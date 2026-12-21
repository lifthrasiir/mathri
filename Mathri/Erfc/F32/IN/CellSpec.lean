/-
`mathri_erfcf_in` on the kernel value of `mathri_erfcf_cr` in every rounding mode
(`erfcInFn_spec`), for any Horner scheme `HM` with the promise `HornerErr` and `e^X` by `EF` with
the promise of `Mathri.Exp.expE_spec`: the same checks (`ErfcCROKG`) and the axiom
`Mathri.TMD.erfcf_cell` as for `mathri_erfcf_cr` (`Mathri.Erfc.F32.CR.Spec`).

`erfc x` is positive. The binary64 `a` that `Mathri.Erfc.erfcEnds` takes the ends of, the exception
listed for the word of `x` or the kernel value (or a constant of the shell: `1 ∓ 2^-40` below
`2^-26`, `2^-200` from `10.0625` on, `2 - 2^-39` below `-0x1.f64p1`), lies in the cell of `erfc x`
on the 25-bit grid (`erfcEnds_cell`): from `2^-149` up its ends are those of `erfc x`
(`Mathri.F32.tail2M_enclX_cell_signed`), and below it, where the cell lies below `2^-149` too, they
are `[+0, 2^-149]` (`Mathri.F32.enclX_min_pos`).
-/
module

public import Mathri.Erfc.F32.IN.CellFn
public import Mathri.Erfc.F32.CR.Spec
public import Mathri.Erfc.Spec
public import Mathri.Erf.F32.IN.CellSpec
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.EndsX
import Mathri.F32.InMin
import Mathri.F32.Special
import Mathri.F32.Dual
import Mathri.F32.Decode
import FloatLib.Tactic.FloatDecide

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
  FloatLib.Numerics
open Mathri.F32 (cpLook_some' cpLook_none' endsW tail2FM)
open Mathri.Erfc.F32.Data (words)
open Mathri.Exp2.F64.AnyMode.Data (T512 tab512OK)

set_option exponentiation.threshold 2000

/-! ## The cells below `2^-149` -/

private theorem g25_le2 {n : ℕ} (h : n ≤ 2) : F32.g25 n ≤ 2 ^ (-149 : ℤ) := by
  unfold F32.g25
  rw [ite_eq_left (by omega)]
  have : (n : ℝ) ≤ 2 := by exact_mod_cast h
  calc (n : ℝ) * 2 ^ (-150 : ℤ) ≤ 2 * 2 ^ (-150 : ℤ) :=
        mul_le_mul_of_nonneg_right this (by positivity)
    _ = 2 ^ (-149 : ℤ) := by norm_num

private theorem g25_ge2 {n : ℕ} (h : 2 ≤ n) : (2 : ℝ) ^ (-149 : ℤ) ≤ F32.g25 n := by
  unfold F32.g25
  by_cases hn : n < 2 ^ 24
  · rw [ite_eq_left hn]
    have : (2 : ℝ) ≤ n := by exact_mod_cast h
    calc (2 : ℝ) ^ (-149 : ℤ) = 2 * 2 ^ (-150 : ℤ) := by norm_num
      _ ≤ n * 2 ^ (-150 : ℤ) := mul_le_mul_of_nonneg_right this (by positivity)
  · rw [ite_eq_right hn]
    have h1 : (2 : ℝ) ^ 24 ≤ ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) := by
      have : 2 ^ 24 ≤ 2 ^ 24 + n % 2 ^ 24 := Nat.le_add_right _ _
      exact_mod_cast this
    have h2 : (2 : ℝ) ^ (-150 : ℤ) ≤ 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) :=
      zpow_le_zpow_right₀ (by norm_num) (by have : 1 ≤ n / 2 ^ 24 := by omega
                                            omega)
    calc (2 : ℝ) ^ (-149 : ℤ) ≤ 2 ^ 24 * 2 ^ (-150 : ℤ) := by norm_num
      _ ≤ ((2 ^ 24 + n % 2 ^ 24 : ℕ) : ℝ) * 2 ^ (((n / 2 ^ 24 : ℕ) : ℤ) - 151) :=
        mul_le_mul h1 h2 (by positivity) (by positivity)

/-- **The ends of a binary64 in the cell of `F`**: `[+0, 2^-149]` below `2^-149` (the cell and `F`
lie below it too), and the ends of `F` otherwise. -/
theorem erfcEnds_cell (m : Mode) {a : Binary64} (ha : Fin64 a) {F : ℝ} {n : ℕ}
    (ha1 : F32.g25 n < val a) (ha2 : val a < F32.g25 (n + 1)) (hmax : val a ≤ F32.maxR)
    (hF1 : F32.g25 n < F) (hF2 : F < F32.g25 (n + 1)) :
    F32.EnclX (erfcEnds m a).1 (erfcEnds m a).2.1 F := by
  have hg : 0 ≤ F32.g25 n := g25_nonneg n
  have hF0 : 0 < F := by linarith only [hg, hF1]
  have ha0 : 0 < val a := by linarith only [hg, ha1]
  obtain ⟨wf, wv⟩ := of_decodes (w := w149) (q := 1 / 2 ^ 149) (by unfold w149; decide +kernel)
  have wv' : val (f64w w149) = 2 ^ (-149 : ℤ) := by rw [wv]; push_cast; norm_num
  unfold erfcEnds
  by_cases hv : decide (a < f64w w149) = true
  · rw [ite_eq_left hv]
    have hlt : val a < 2 ^ (-149 : ℤ) := by
      have := (lt_iff ha wf).1 (of_decide_eq_true hv)
      rwa [wv'] at this
    have hn : n ≤ 1 := by
      by_contra hn
      have := g25_ge2 (n := n) (by omega)
      linarith only [this, ha1, hlt]
    have := g25_le2 (n := n + 1) (by omega)
    exact F32.enclX_min_pos hF0 (by linarith only [hF2, this])
  · rw [ite_eq_right hv]
    have hge : 2 ^ (-149 : ℤ) ≤ val a := by
      have : ¬ val a < val (f64w w149) := fun h => hv (decide_eq_true ((lt_iff ha wf).2 h))
      rw [wv'] at this; exact not_lt.1 this
    have hn : 2 ≤ n := by
      by_contra hn
      have := g25_le2 (n := n + 1) (by omega)
      linarith only [this, ha2, hge]
    have h149 := g25_ge2 hn
    exact Mathri.Erf.ends_cell (m := m) ha (n := n)
      (by constructor <;> intro h <;> linarith only [h, ha0, hF0])
      (by rw [abs_of_pos hF0]; linarith only [h149, hF1])
      (by rw [abs_of_pos ha0]; exact ha1) (by rw [abs_of_pos ha0]; exact ha2)
      (by rw [abs_of_pos ha0]; exact hmax) (by rw [abs_of_pos hF0]; exact hF1)
      (by rw [abs_of_pos hF0]; exact hF2)

/-! ## The kernel path -/

/-- A listed exception word is among those the checks list, in the cell of the axiom. -/
private theorem erfcZ_none {X near : List (ℕ × ℕ)} (h : erfcExcOK X near = true) {w : ℕ}
    (hw : w < 2 ^ 32) (hl : near.lookup w = none) (y : Binary64) :
    erfcZ X (BitVec.ofNat 32 w) y = y := by
  unfold erfcZ
  cases hL : cpLook X (BitVec.ofNat 32 w) with
  | none => rfl
  | some z =>
    exfalso
    obtain ⟨p, hp, hp1, -⟩ := cpLook_some' hL
    have hh := List.all_eq_true.1 h p hp
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hh
    have hpx : p.1 = w := by
      have := congrArg BitVec.toNat hp1
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hh.1,
        Nat.mod_eq_of_lt hw] at this
    rw [hpx, hl] at hh
    exact absurd hh.2 (by simp)

/-- **The kernel path, interval form**: for `2^-26 ≤ |x|`, `-0x1.f64p1 < x < 10.0625`, the ends of
the exception's binary64 or of the kernel value are those of `erfc x` in `m`. -/
theorem erfcIn_mainG {HM : Mode → Binary64 → List Nat → Binary64}
    {EF : List (BitVec 64) → Mode → Binary64 → Binary64}
    (hHM : Erf.HornerErr HM)
    (hEF : ∀ (m : Mode) {x : Binary64}, Fin64 x → |val x| < 690 → Fin64 (EF T512 m x) ∧
      |val (EF T512 m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
        (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x))
    {X near : List (ℕ × ℕ)} (h : ErfcCROKG HM EF X near) (hax : Mathri.TMD.ErfcfCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hlo : 0x32800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hin : (ExecFloat.Binary.toNatBits x < 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x < wTiny) ∨
      (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < Erf.wBig)) :
    F32.EnclX
      (erfcEnds m (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (erfcValG HM EF m Erf.F32.Data.words T512 words
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))).1
      (erfcEnds m (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
        (erfcValG HM EF m Erf.F32.Data.words T512 words
          (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))))).2.1
      (erfc (F32.val x)) := by
  set F := erfc (F32.val x) with hFd
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hF0 : 0 < F := erfc_pos _
  have hF2 : F < 2 := erfc_lt_two _
  have hmaxF : F + F ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]; have : (4 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith only [hF2, this]
  have hr1 : -(2009 / 512) < F32.val x := by
    rcases hin with ⟨hp, -⟩ | ⟨-, hb⟩
    · have := (F32.val_word_sign x hx).1 hp; linarith only [this]
    · have := abs_lt_word hx (by norm_num) wa_big hb
      exact (abs_lt.1 this).1
  have hr2 : F32.val x < 161 / 16 := by
    rcases hin with ⟨hp, ht⟩ | ⟨hn, -⟩
    · have := abs_lt_word hx (by norm_num) wa_tiny
        (by rw [Nat.mod_eq_of_lt hp]; unfold wTiny at ht; exact ht)
      exact (abs_lt.1 this).2
    · have := (F32.val_word_sign x hx).2.1 hn; linarith only [this]
  have hc := hax x hx (le_abs_word hx (by norm_num) wa_near0 hlo) hr1 hr2
  unfold erfcZ
  cases hL : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | some z =>
    simp only
    obtain ⟨p, hpE, hp1, hp2⟩ := cpLook_some' hL
    have hp := List.all_eq_true.1 h.excOK p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨hp32, hpc⟩ := hp
    have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
      have := congrArg BitVec.toNat hp1
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
        Nat.mod_eq_of_lt hw] at this
      exact this.symm
    rw [← hpx] at hpc
    cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
    | none => rw [hl] at hpc; exact absurd hpc (by simp)
    | some n =>
      rw [hl] at hpc hc
      obtain ⟨zf, z1, z2, zmax⟩ := cpInCell_spec hpc
      rw [← hp2]
      exact erfcEnds_cell m zf z1 z2 zmax hc.1 hc.2
  | none =>
    simp only
    have hnone := cpLook_none' hL
    have hl : near.lookup (ExecFloat.Binary.toNatBits x) = none := by
      cases hl : near.lookup (ExecFloat.Binary.toNatBits x) with
      | none => rfl
      | some v =>
        exfalso
        have := List.all_eq_true.1 h.cover _ (mem_of_lookup hl)
        simp only [List.contains_iff_mem, List.mem_map] at this
        obtain ⟨p, hp, hp1⟩ := this
        exact hnone p hp (by rw [hp1])
    rw [hl] at hc
    obtain ⟨n, h1, h2⟩ := hc
    obtain ⟨hyf, hyF⟩ := val_specG hHM hEF m hx h0 hlo hin
    set y := erfcValG HM EF m Erf.F32.Data.words T512 words
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    obtain ⟨hy1, hy2⟩ := abs_le.1 hyF
    have hsm : 0 ≤ 1 / 2 ^ 49 * F := by positivity
    have hsm' : 1 / 2 ^ 49 * F ≤ F := mul_le_of_le_one_left hF0.le (by norm_num)
    exact erfcEnds_cell m hyf (by linarith only [hy1, h1]) (by linarith only [hy2, h2])
      (by linarith only [hy2, hsm', hmaxF]) (by linarith only [h1, hsm])
      (by linarith only [h2, hsm])

/-! ## The shell -/

/-- The ends of a binary64 word `wz` of value `q` in the cell `n` of `F`. -/
private theorem shell_ends (m : Mode) {wz : ℕ} {q : ℚ} (hd : decodes wz q = true) (n : ℕ)
    (hq1 : F32.g25 n < q) (hq2 : (q : ℝ) < F32.g25 (n + 1)) (hqm : (q : ℝ) ≤ 2) {F : ℝ}
    (hv1 : F32.g25 n < F) (hv2 : F < F32.g25 (n + 1)) :
    F32.EnclX (erfcEnds m (f64w wz)).1 (erfcEnds m (f64w wz)).2.1 F := by
  obtain ⟨zf, zv⟩ := of_decodes hd
  have zv' : val (f64w wz) = q := zv
  refine erfcEnds_cell m zf (by rw [zv']; exact hq1) (by rw [zv']; exact hq2) ?_ hv1 hv2
  rw [zv', F32.maxR, F32.posMax_eq]
  have : (2 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
  linarith only [hqm, this]

/-- **Near `0`**: for `0 < |x| < 2^-26`, the ends of `1 ∓ 2^-40` are those of `erfc x`. -/
theorem erfcIn_near0 (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hs : |F32.val x| < 1 / 2 ^ 26) :
    F32.EnclX
      (erfcEnds m (if ExecFloat.Binary.toNatBits x < 0x80000000 then f64w Erf.wOneM
        else f64w wOneP)).1
      (erfcEnds m (if ExecFloat.Binary.toNatBits x < 0x80000000 then f64w Erf.wOneM
        else f64w wOneP)).2.1
      (erfc (F32.val x)) := by
  obtain ⟨hpos, hneg⟩ := erfc_near0 hs
  by_cases hw : ExecFloat.Binary.toNatBits x < 0x80000000
  · rw [ite_eq_left hw]
    have hxp : 0 < F32.val x := lt_of_le_of_ne ((F32.val_word_sign x hx).1 (by omega)) (Ne.symm h0)
    obtain ⟨b1, b2⟩ := hpos hxp
    have g1 : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
    have g2 : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by unfold F32.g25; norm_num
    exact shell_ends m (q := 1 - 1 / 2 ^ 40) (by decide +kernel) _ (by rw [g1]; norm_num)
      (by rw [g2]; norm_num) (by norm_num) (by rw [g1]; exact b1) (by rw [g2]; exact b2)
  · rw [ite_eq_right hw]
    have hxn : F32.val x < 0 := (neg_iff_word hx h0).2 (by omega)
    obtain ⟨b1, b2⟩ := hneg hxn
    have g1 : F32.g25 (127 * 2 ^ 24) = 1 := by unfold F32.g25; norm_num
    have g2 : F32.g25 (127 * 2 ^ 24 + 1) = 1 + 1 / 2 ^ 24 := by unfold F32.g25; norm_num
    exact shell_ends m (q := 1 + 1 / 2 ^ 40) (by unfold wOneP; decide +kernel) _
      (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num) (by rw [g1]; exact b1)
      (by rw [g2]; exact b2)

/-- **From `10.0625` on**: the ends of `2^-200` are those of `erfc x`, `[+0, 2^-149]`. -/
theorem erfcIn_tiny (m : Mode) {x : Binary32} (hb : 161 / 16 ≤ F32.val x) :
    F32.EnclX (erfcEnds m (f64w wTiny64)).1 (erfcEnds m (f64w wTiny64)).2.1 (erfc (F32.val x)) := by
  obtain ⟨b1, b2⟩ := erfc_tiny32 hb
  have g1 : F32.g25 0 = 0 := by unfold F32.g25; norm_num
  have g2 : F32.g25 (0 + 1) = 1 / 2 ^ 150 := by unfold F32.g25; norm_num
  exact shell_ends m (q := 1 / 2 ^ 200) (by unfold wTiny64; decide +kernel) 0
    (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num) (by rw [g1]; exact b1)
    (by rw [g2]; exact b2)

/-- **Up to `-0x1.f64p1`**: the ends of `2 - 2^-39` are those of `erfc x`. -/
theorem erfcIn_big (m : Mode) {x : Binary32} (hb : F32.val x ≤ -(2009 / 512)) :
    F32.EnclX (erfcEnds m (f64w wTwoM)).1 (erfcEnds m (f64w wTwoM)).2.1 (erfc (F32.val x)) := by
  obtain ⟨b1, b2⟩ := Erf.erf_big32 (x := -F32.val x) (by linarith only [hb])
  have e : erfc (F32.val x) = 1 + erf (-F32.val x) := by unfold erfc; rw [erf_neg]; ring
  have g1 : F32.g25 (2 ^ 31 - 1) = 2 - 1 / 2 ^ 24 := by unfold F32.g25; norm_num
  have g2 : F32.g25 (2 ^ 31 - 1 + 1) = 2 := by unfold F32.g25; norm_num
  rw [e]
  exact shell_ends m (q := 2 - 1 / 2 ^ 39) (by unfold wTwoM; decide +kernel) _
    (by rw [g1]; norm_num) (by rw [g2]; norm_num) (by norm_num)
    (by rw [g1]; linarith only [b1]) (by rw [g2]; linarith only [b2])

/-- **Every finite nonzero input**: the ends of the model enclose `erfc x`. -/
theorem erfcInG_enclX {HM : Mode → Binary64 → List Nat → Binary64}
    {EF : List (BitVec 64) → Mode → Binary64 → Binary64}
    (hHM : Erf.HornerErr HM)
    (hEF : ∀ (m : Mode) {x : Binary64}, Fin64 x → |val x| < 690 → Fin64 (EF T512 m x) ∧
      |val (EF T512 m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
        (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x))
    {X near : List (ℕ × ℕ)} (h : ErfcCROKG HM EF X near) (hax : Mathri.TMD.ErfcfCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.EnclX (erfcInG HM EF m Erf.F32.Data.words T512 words X x).1
      (erfcInG HM EF m Erf.F32.Data.words T512 words X x).2.1 (erfc (F32.val x)) := by
  have hw := F32.bits32_lt x
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun hz =>
    h0 ((F32.val_word_sign x hx).2.2.2 hz)
  have hz' : ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 := by
    intro hz
    have := congrArg BitVec.toNat hz
    rw [F32.word_abs_toNat _ hw] at this
    exact hnz this
  unfold erfcInG
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this),
    ite_eq_right hz']
  obtain ⟨vn, vt, vb⟩ := val_constG (HM := HM) (EF := EF) m hw hnz
  set w := ExecFloat.Binary.toNatBits x with hwd
  by_cases hn0 : w % 2 ^ 31 < 0x32800000
  · rw [erfcZ_none h.excOK hw (lookup_none h.nearOK (by omega)), vn hn0]
    exact erfcIn_near0 m hx h0 (abs_lt_word hx (by norm_num) wa_near0 hn0)
  · push Not at hn0
    by_cases hp : w < 2 ^ 31
    · by_cases ht : w < wTiny
      · exact erfcIn_mainG hHM hEF h hax m hx h0 hn0 (Or.inl ⟨hp, ht⟩)
      · unfold wTiny at ht
        rw [erfcZ_none h.excOK hw (lookup_none h.nearOK (by omega)), vt hp (by omega)]
        refine erfcIn_tiny m ?_
        have := le_abs_word hx (by norm_num) wa_tiny (by rw [Nat.mod_eq_of_lt hp]; omega)
        rwa [abs_of_nonneg ((F32.val_word_sign x hx).1 hp)] at this
    · push Not at hp
      by_cases hb : w % 2 ^ 31 < Erf.wBig
      · exact erfcIn_mainG hHM hEF h hax m hx h0 hn0 (Or.inr ⟨hp, hb⟩)
      · unfold Erf.wBig at hb
        rw [erfcZ_none h.excOK hw (lookup_none h.nearOK (by omega)), vb hp (by omega)]
        refine erfcIn_big m ?_
        have := le_abs_word hx (by norm_num) wa_big (by omega)
        rw [abs_of_nonpos ((F32.val_word_sign x hx).2.1 hp)] at this
        linarith only [this]

/-- The non-finite inputs: NaN to NaN, `+∞` to `[+0, +0]`, `-∞` to `[2, 2]`. -/
theorem erfcInG_special (HM : Mode → Binary64 → List Nat → Binary64)
    (EF : List (BitVec 64) → Mode → Binary64 → Binary64) (m : Mode) (WE : Erf.ErfWords)
    (TE : List (BitVec 64)) (W : ErfcWords) (X : List (ℕ × ℕ)) :
    (∀ x : Binary32, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (erfcInG HM EF m WE TE W X x).1 = true ∧
        ExecFloat.Binary.isNaN (erfcInG HM EF m WE TE W X x).2.1 = true) ∧
    erfcInG HM EF m WE TE W X F32.inf32 = (pzero32, pzero32, ()) ∧
    erfcInG HM EF m WE TE W X F32.ninf32 = (two32, two32, ()) := by
  have hinf : (0x7f800000#32).toNat = 0x7f800000 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := F32.nan_ax hx
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    have hne : ∀ c : BitVec 32, (ExecFloat.Binary.ofNatBits c.toNat : Binary32).isNaN = false →
        ¬ BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = c := by
      intro c hc hxc
      have : x = ExecFloat.Binary.ofNatBits c.toNat := by
        rw [← hxc, F32.word32_toNat, ExecFloat.Binary.ofNatBits_toNatBits]
      rw [this, hc] at hx; exact Bool.false_ne_true hx
    unfold erfcInG
    dsimp only
    rw [F32.word_abs_toNat _ (F32.bits32_lt x), hinf]
    rw [ite_eq_right (by omega), ite_eq_right (hne _ (by decide)),
      ite_eq_right (hne _ (by decide))]
    decide
  · unfold erfcInG F32.inf32 pzero32 endsW; simp +decide only [ite_true, ite_false]
  · unfold erfcInG F32.ninf32 two32 endsW; simp +decide only [ite_true, ite_false]

/-- The signed zeros give `[1, 1]`. -/
theorem erfcInG_zero (HM : Mode → Binary64 → List Nat → Binary64)
    (EF : List (BitVec 64) → Mode → Binary64 → Binary64) (m : Mode) (WE : Erf.ErfWords)
    (TE : List (BitVec 64)) (W : ErfcWords) (X : List (ℕ × ℕ)) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    erfcInG HM EF m WE TE W X x = (one32, one32, ()) := by
  have hw := F32.bits32_lt x
  have hz : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32 = 0#32 :=
    BitVec.eq_of_toNat_eq (by rw [F32.word_abs_toNat _ hw, F32.word_zero hx h0]; rfl)
  unfold erfcInG
  dsimp only
  rw [F32.word_abs_toNat _ hw, ite_eq_left (by have := F32.fin_ax hx; rwa [F32.ax_toNat] at this),
    ite_eq_left hz]
  unfold endsW one32
  rfl

/-- **`mathri_erfcf_in` in every mode**, from the checks and the axiom's statement. -/
theorem erfcInG_spec {HM : Mode → Binary64 → List Nat → Binary64}
    {EF : List (BitVec 64) → Mode → Binary64 → Binary64}
    (hHM : Erf.HornerErr HM)
    (hEF : ∀ (m : Mode) {x : Binary64}, Fin64 x → |val x| < 690 → Fin64 (EF T512 m x) ∧
      |val (EF T512 m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
        (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x))
    {X near : List (ℕ × ℕ)} (h : ErfcCROKG HM EF X near) (hax : Mathri.TMD.ErfcfCell near)
    (m : Mode) :
    ErfcSpec32In (fun x => ((erfcInG HM EF m Erf.F32.Data.words T512 words X x).1,
      (erfcInG HM EF m Erf.F32.Data.words T512 words X x).2.1)) := by
  obtain ⟨s1, s2, s3⟩ := erfcInG_special HM EF m Erf.F32.Data.words T512 words X
  refine ⟨fun x hx => ?_, ?_, ?_, s1, fun x hx h0 => ?_⟩
  · dsimp only
    by_cases h0 : F32.val x = 0
    · rw [erfcInG_zero HM EF m _ _ _ X hx h0]
      obtain ⟨f1, v1⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
      push_cast at v1
      have := F32.enclX_self f1
      rw [v1] at this
      rw [h0, show erfc 0 = 1 by unfold erfc; rw [erf_zero]; ring]
      exact this
    · exact erfcInG_enclX hHM hEF h hax m hx h0
  · simp only [s2]
  · simp only [s3]
  · simp only [erfcInG_zero HM EF m _ _ _ X hx h0]

/-- **`mathri_erfcf_in` in every mode**: the program with the kernel value `val`. -/
theorem erfcInFn_spec {HM : Mode → Binary64 → List Nat → Binary64}
    {EF : List (BitVec 64) → Mode → Binary64 → Binary64}
    (hHM : Erf.HornerErr HM)
    (hEF : ∀ (m : Mode) {x : Binary64}, Fin64 x → |val x| < 690 → Fin64 (EF T512 m x) ∧
      |val (EF T512 m x) - Real.exp (val x)| ≤ 5 / 2 ^ 54 * Real.exp (val x) ∧
        (2 : ℝ) ^ (-1002 : ℤ) ≤ Real.exp (val x))
    {X near : List (ℕ × ℕ)} (h : ErfcCROKG HM EF X near) (hax : Mathri.TMD.ErfcfCell near)
    {H : ExHash} (hH : cpHashOK H X = true) {val : Exp [.u32, .f32] .f64}
    (hs : ∀ (m : Mode) (ux : BitVec 32) (x : Binary32),
      val.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
        erfcValG HM EF m Erf.F32.Data.words T512 words ux)
    (name : String) (m : Mode) : ErfcSpec32In ((erfcInFn X H val name).runM m) := by
  have e : (erfcInFn X H val name).runM m =
      fun x => ((erfcInG HM EF m Erf.F32.Data.words T512 words X x).1,
        (erfcInG HM EF m Erf.F32.Data.words T512 words X x).2.1) :=
    funext (erfcInFn_runM m HM EF Erf.F32.Data.words T512 words hH (hs m) name)
  rw [e]
  exact erfcInG_spec hHM hEF h hax m

end Mathri.Erfc
