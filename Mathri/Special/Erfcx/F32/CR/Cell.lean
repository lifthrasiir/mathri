/-
The binary64 behind `mathri_erfcxf_cr` and `mathri_erfcxf_in`: for a finite nonzero binary32 `x`
with `erfcx x < 2^128`, the exception listed for `x` or the kernel's value (`z x`) lies strictly
inside the cell of the 25-bit grid that holds `erfcx x` (`cell_spec`), from the axiom's statement
and the checks of an instance (`CROK`):

* for `2^-26 ≤ |x|`, the axiom `Mathri.TMD.erfcxf_cell` around the kernel's error `2^-49·erfcx x`
  (`Mathri.Special.Erfcx.val_spec`);
* for `0 < |x| < 2^-26`, `1 ∓ 2^-40` in the cell below or above `1` (`Mathri.Special.Erfcx.erfcx_near0`).
-/
module

public import Mathri.Special.Erfcx.F32.Kernel
public import Mathri.Special.Erfcx.F32.Range
public import Mathri.Special.Erfcx.F32.CR.TMD
public import Mathri.Erfc.F32.IN.CellFn
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.EndsX
import Mathri.F32.CellInSigned

@[expose] public section

namespace Mathri.Special.Erfcx

open Mathri.F64 Mathri.CellPoly FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode ExHash)
open Mathri.F32 (cpLook_some' cpLook_none')
open Mathri.Erfc (erfcExcOK erfcCover erfcZ)
open Mathri.Erfc.F32.Data (words)
open Mathri.Exp2.F64.AnyMode.Data (T512)

/-- Every listed word is in the axiom's range. -/
def nearInRange (near : List (ℕ × ℕ)) : Bool :=
  near.all fun p => decide (0x32800000 ≤ p.1 % 2 ^ 31) &&
    (decide (p.1 < 2 ^ 31) || decide (p.1 % 2 ^ 31 < 0x41161e5f))

/-- The checks of an instance, beside the axiom and the kernel's. -/
structure CROK (X near : List (ℕ × ℕ)) : Prop where
  nearOK : nearInRange near = true
  cover : erfcCover near X = true
  excOK : erfcExcOK X near = true

/-- The kernel's binary64 with the instance's words, on the word of `x`. -/
noncomputable def kval (m : Mode) (x : Binary32) : Binary64 :=
  valM m Erf.F32.Data.words T512 words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- The binary64 lies in the cell of `F`, up to the largest binary32. -/
def InCellOf (z : Binary64) (F : ℝ) : Prop :=
  Fin64 z ∧ ∃ n : ℕ, F32.g25 n < val z ∧ val z < F32.g25 (n + 1) ∧ val z ≤ F32.maxR ∧
    F32.g25 n < F ∧ F < F32.g25 (n + 1)

/-- An unlisted word has no exception. -/
theorem erfcZ_none {X near : List (ℕ × ℕ)} (h : erfcExcOK X near = true) {w : ℕ}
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

/-- A word outside the axiom's range is not listed. -/
theorem lookup_none {near : List (ℕ × ℕ)} (h : nearInRange near = true) {w : ℕ}
    (hout : ¬ (0x32800000 ≤ w % 2 ^ 31 ∧ (w < 2 ^ 31 ∨ w % 2 ^ 31 < 0x41161e5f))) :
    near.lookup w = none := by
  cases hl : near.lookup w with
  | none => rfl
  | some n =>
    have := List.all_eq_true.1 h _ (mem_of_lookup hl)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at this
    exact absurd this hout

/-- `x > -0x1.2c3cbep+3` on the word. -/
theorem range_word {x : Binary32} (hx : F32.Fin32 x)
    (hin : ExecFloat.Binary.toNatBits x < 2 ^ 31 ∨
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41161e5f) :
    -(9838174 / 1048576) ≤ F32.val x := by
  rcases hin with hp | hb
  · have := (F32.val_word_sign x hx).1 hp; linarith only [this]
  · have h := F32.word_cmp32 hx (c := 0x41161e5e) (by norm_num)
    rw [wa_last] at h
    have : |F32.val x| ≤ 9838174 / 1048576 := by
      rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x41161e5e with h' | h'
      · exact (h.1 h').le
      · exact (h.2.1 (by omega)).le
    exact (abs_le.1 this).1

/-- **The kernel path.** -/
theorem cell_main {X near : List (ℕ × ℕ)} (h : CROK X near) (hax : Mathri.TMD.ErfcxfCell near)
    (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 0x32800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hin : ExecFloat.Binary.toNatBits x < 2 ^ 31 ∨
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x41161e5f) :
    InCellOf (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (kval m x))
      (erfcx (F32.val x)) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  have hr := range_word hx hin
  have hc := hax x hx (Mathri.Erfc.le_abs_word hx (by norm_num) Mathri.Erfc.wa_near0 hlo)
    (by linarith only [hr])
  have hF0 := erfcx_pos (F32.val x)
  have hmaxF := erfcx_under hr
  set F := erfcx (F32.val x) with hFd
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
      exact ⟨zf, n, z1, z2, zmax, hc.1, hc.2⟩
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
    obtain ⟨hyf, hyF⟩ := val_spec m hx hlo hin
    obtain ⟨hy1, hy2⟩ := abs_le.1 hyF
    unfold kval
    refine ⟨hyf, n, by linarith only [hy1, h1], by linarith only [hy2, h2], ?_, ?_, ?_⟩
    · have : 1 / 2 ^ 49 * F ≤ 1 / 2 ^ 40 * F :=
        mul_le_mul_of_nonneg_right (by norm_num) hF0.le
      linarith only [hy2, hmaxF, this]
    · linarith only [h1, hF0]
    · linarith only [h2, hF0]

/-- The kernel's value on the words of its constant branches. -/
theorem kval_const (m : Mode) (x : Binary32) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 → kval m x = f64w Mathri.Erfc.wOne) ∧
    (ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 →
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32800000 →
      kval m x = if ExecFloat.Binary.toNatBits x < 0x80000000 then f64w Erf.wOneM
        else f64w Mathri.Erfc.wOneP) ∧
    (2 ^ 31 ≤ ExecFloat.Binary.toNatBits x →
      0x41161e5f ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 → kval m x = f64w wBig64) := by
  have hw : ExecFloat.Binary.toNatBits x < 2 ^ 32 := F32.bits32_lt x
  unfold kval valM
  dsimp only
  generalize ExecFloat.Binary.toNatBits x = w at hw ⊢
  rw [Mathri.Erfc.mask_eq w hw, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    Nat.mod_eq_of_lt (by omega : w % 2 ^ 31 < 2 ^ 32)]
  unfold wNear Erf.wSmall wOver
  refine ⟨fun h => ?_, fun h0 h => ?_, fun hn hb => ?_⟩
  · rw [ite_eq_left (by omega), h, ite_eq_left rfl]
  · rw [ite_eq_left h, ite_eq_right ?_]
    intro h'
    have := congrArg BitVec.toNat h'
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : w % 2 ^ 31 < 2 ^ 32)] at this
    exact h0 this
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
      ite_eq_right (by omega)]

/-- **Near `0`.** -/
theorem cell_near0 {X near : List (ℕ × ℕ)} (h : CROK X near) (m : Mode) {x : Binary32}
    (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hlo : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32800000) :
    InCellOf (erfcZ X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (kval m x))
      (erfcx (F32.val x)) := by
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun hz =>
    h0 ((F32.val_word_sign x hx).2.2.2 hz)
  rw [erfcZ_none h.excOK (F32.bits32_lt x) (lookup_none h.nearOK (by omega)),
    (kval_const m x).2.1 hnz hlo]
  obtain ⟨hpos, hneg⟩ := erfcx_near0
    (Mathri.Erfc.abs_lt_word hx (by norm_num) Mathri.Erfc.wa_near0 hlo)
  have hM : (2 : ℝ) ≤ F32.maxR := by rw [F32.maxR, F32.posMax_eq]; norm_num
  by_cases hw : ExecFloat.Binary.toNatBits x < 0x80000000
  · rw [ite_eq_left hw]
    have hxp : 0 < F32.val x := lt_of_le_of_ne ((F32.val_word_sign x hx).1 (by omega)) (Ne.symm h0)
    obtain ⟨b1, b2⟩ := hpos hxp
    have g1 : F32.g25 (127 * 2 ^ 24 - 1) = 1 - 1 / 2 ^ 25 := by unfold F32.g25; norm_num
    have g2 : F32.g25 (127 * 2 ^ 24 - 1 + 1) = 1 := by unfold F32.g25; norm_num
    obtain ⟨zf, zv⟩ := of_decodes (w := Erf.wOneM) (q := 1 - 1 / 2 ^ 40) (by decide +kernel)
    have zv' : val (f64w Erf.wOneM) = 1 - 1 / 2 ^ 40 := by unfold f64w; rw [zv]; push_cast; ring
    refine ⟨zf, 127 * 2 ^ 24 - 1, ?_, ?_, ?_, by rw [g1]; exact b1, by rw [g2]; exact b2⟩
    · rw [zv', g1]; norm_num
    · rw [zv', g2]; norm_num
    · rw [zv']; refine le_trans ?_ hM; norm_num
  · rw [ite_eq_right hw]
    have hxn : F32.val x < 0 := (Mathri.Erfc.neg_iff_word hx h0).2 (by omega)
    obtain ⟨b1, b2⟩ := hneg hxn
    have g1 : F32.g25 (127 * 2 ^ 24) = 1 := by unfold F32.g25; norm_num
    have g2 : F32.g25 (127 * 2 ^ 24 + 1) = 1 + 1 / 2 ^ 24 := by unfold F32.g25; norm_num
    obtain ⟨zf, zv⟩ := of_decodes (w := Mathri.Erfc.wOneP) (q := 1 + 1 / 2 ^ 40)
      (by unfold Mathri.Erfc.wOneP; decide +kernel)
    have zv' : val (f64w Mathri.Erfc.wOneP) = 1 + 1 / 2 ^ 40 := by
      unfold f64w; rw [zv]; push_cast; ring
    refine ⟨zf, 127 * 2 ^ 24, ?_, ?_, ?_, by rw [g1]; exact b1, by rw [g2]; exact b2⟩
    · rw [zv', g1]; norm_num
    · rw [zv', g2]; norm_num
    · rw [zv']; refine le_trans ?_ hM; norm_num

end Mathri.Special.Erfcx
