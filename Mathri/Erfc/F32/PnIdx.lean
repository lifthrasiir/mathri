/-
The cell of the binary32 `erfc` tiers (`Mathri.Erfc.pnIdxC`): for a finite `x` with `x < 161/16` or
`-0x1.f64p1 < x ≤ 0`, the cell `k` has the center `cellCenter k` (`j/16` for `x ≥ 0`, `-j/16` from
`k = 162`), `|x - cellCenter k| ≤ 1/32`, `k < 226`, and `x - cellCenter k` is a grid point (so
that the subtraction is exact). The cell is that of `Mathri.Erf.pnIdx` at the word of `2|x|`.
-/
module

public import Mathri.Erfc.F32.PnFn
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.F32.Ops
import Mathri.F32.Word
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Interval

@[expose] public section

namespace Mathri.Erfc

open Mathri.F32 FloatLib.Floats Mathri.Erf

/-- The center of the cell `k`: `k/16` for `k < 162`, `-(k - 162)/16` above. -/
def cellCenter (k : ℕ) : ℚ := if k < 162 then (k : ℚ) / 16 else -((k : ℚ) - 162) / 16

/-- The number of cells. -/
def nCell : ℕ := 226

/-- The word of `2a` for the word `aw` of a positive normal `a`: the value doubles. -/
private theorem val_double {a : Binary32} (ha : Fin32 a) (hw : ExecFloat.Binary.toNatBits a < 2 ^ 31)
    (hE1 : 1 ≤ ExecFloat.Binary.toNatBits a / 2 ^ 23)
    (hE2 : ExecFloat.Binary.toNatBits a / 2 ^ 23 ≤ 253) :
    Fin32 (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits a + 0x800000) : Binary32) ∧
      ExecFloat.Binary.toNatBits
        (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits a + 0x800000) : Binary32) =
        ExecFloat.Binary.toNatBits a + 0x800000 ∧
      val (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits a + 0x800000) : Binary32) =
        2 * val a := by
  set w := ExecFloat.Binary.toNatBits a with hwd
  have hlt : w + 0x800000 < 0x7f800000 := by omega
  have hfin := fin_of_word (n := w + 0x800000) hlt
  have htn := toNatBits_ofNatBits32 (w + 0x800000) (by omega)
  refine ⟨hfin, htn, ?_⟩
  set a2 : Binary32 := ExecFloat.Binary.ofNatBits (w + 0x800000) with ha2
  have e1 : w / 2 ^ 23 % 256 = w / 2 ^ 23 := Nat.mod_eq_of_lt (by omega)
  have hv1 := val_of_word a ha (by rw [← hwd, e1]; omega)
  have hv2 := val_of_word a2 hfin (by rw [htn]; omega)
  rw [htn] at hv2
  have e2 : (w + 0x800000) / 2 ^ 23 % 256 = w / 2 ^ 23 + 1 := by omega
  have e3 : (w + 0x800000) % 2 ^ 23 = w % 2 ^ 23 := by omega
  have e4 : (w + 0x800000) / 2 ^ 31 = 0 := by omega
  have e5 : w / 2 ^ 31 = 0 := by omega
  rw [← hwd, e1, e5] at hv1
  rw [e2, e3, e4] at hv2
  rw [hv1, hv2]
  simp only [Nat.cast_add, Nat.cast_one]
  rw [show (((w / 2 ^ 23 : ℕ) : ℤ) + 1 - 150) = ((w / 2 ^ 23 : ℕ) : ℤ) - 150 + 1 by ring,
    zpow_add₀ (by norm_num)]
  push_cast; ring

/-- **The cell of `x`.** -/
theorem pnIdxC_spec {x : Binary32} (hx : Fin32 x) (ux : BitVec 32)
    (hux : ux.toNat = ExecFloat.Binary.toNatBits x)
    (hin : (ExecFloat.Binary.toNatBits x < wHi) ∨
      (0x80000000 ≤ ExecFloat.Binary.toNatBits x ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < wBig)) :
    (pnIdxC ux).toNat < nCell ∧ |val x - cellCenter (pnIdxC ux).toNat| ≤ 1 / 32 ∧
      OnGrid (val x - cellCenter (pnIdxC ux).toNat) := by
  have hu : ux = wordOf x := BitVec.eq_of_toNat_eq (by rw [hux, wordOf_toNat])
  subst hu
  have hb := bits32_lt x
  set w := ExecFloat.Binary.toNatBits x with hwd
  have hax := ax_toNat x
  rw [← hwd] at hax
  have hA2 : ((wordOf x &&& 0x7fffffff#32) + 0x800000#32).toNat = w % 2 ^ 31 + 0x800000 := by
    rw [BitVec.toNat_add, hax, show (0x800000#32).toNat = 0x800000 from rfl]
    omega
  have hwb : wBig = 0x407b2000 := rfl
  unfold wHi at hin
  by_cases hs : w % 2 ^ 31 < 0x3d000000
  · -- below 1/32: the cell of the center 0
    have hj : pnIdx ((wordOf x &&& 0x7fffffff#32) + 0x800000#32) = 0#32 := by
      unfold pnIdx; rw [ite_eq_left (by rw [hA2]; omega)]
    have hc := word_cmp32 hx (c := 0x3d000000) (by norm_num)
    have hv : wordAbs32 0x3d000000 = 1 / 32 := by unfold wordAbs32; norm_num
    rw [hv] at hc
    have hsm := hc.1 (by omega)
    have hk : (pnIdxC (wordOf x)).toNat = 0 ∨ (pnIdxC (wordOf x)).toNat = 162 := by
      unfold pnIdxC
      rw [hj]
      by_cases h : (wordOf x).toNat < 0x80000000
      · left; rw [ite_eq_left h]; rfl
      · right; rw [ite_eq_right h]; rfl
    have hcc : cellCenter (pnIdxC (wordOf x)).toNat = 0 := by
      rcases hk with h | h <;> rw [h] <;> simp [cellCenter]
    simp only [hcc, Rat.cast_zero, sub_zero]
    exact ⟨by rcases hk with h | h <;> rw [h] <;> norm_num [nCell], hsm.le, onGrid_val hx⟩
  · -- the cell of `2|x|`
    have hE1 : 122 ≤ w % 2 ^ 31 / 2 ^ 23 := by omega
    have hE2 : w % 2 ^ 31 / 2 ^ 23 ≤ 130 := by omega
    have ha := abs_fin hx
    have hav := val_abs hx
    have hat := toNatBits_abs32 x
    rw [← hwd] at hat
    obtain ⟨hf2, ht2, hv2⟩ := val_double ha (by rw [hat]; omega) (by rw [hat]; omega)
      (by rw [hat]; omega)
    rw [hat] at hf2 ht2 hv2
    set a2 : Binary32 := ExecFloat.Binary.ofNatBits (w % 2 ^ 31 + 0x800000) with ha2
    rw [hav] at hv2
    set A2 := (wordOf x &&& 0x7fffffff#32) + 0x800000#32 with hA2d
    obtain ⟨hr, hg, hm⟩ := pnIdx_cell hf2 A2 (by rw [hA2, ht2]) (by rw [ht2]; omega)
      (by rw [ht2]; omega)
    obtain ⟨m, hm1, hm2⟩ := hm (by rw [ht2]; omega)
    set j := (pnIdx A2).toNat with hjd
    rw [hv2] at hr hm2
    have he2 : (w % 2 ^ 31 + 0x800000) / 2 ^ 23 = w % 2 ^ 31 / 2 ^ 23 + 1 := by omega
    rw [ht2, he2] at hm2
    rw [Nat.cast_add_one] at hm2
    have hge : ((w % 2 ^ 31 / 2 ^ 23 : ℕ) : ℤ) + 1 - 150 = ((w % 2 ^ 31 / 2 ^ 23 : ℕ) : ℤ) - 150 + 1 :=
      by ring
    -- `x - j/16 = m·2^(e - 150)` up to the sign
    have hd16 : |val x| - (j : ℝ) / 16 = m * 2 ^ (((w % 2 ^ 31 / 2 ^ 23 : ℕ) : ℤ) - 150) := by
      have : (2 : ℝ) ^ (((w % 2 ^ 31 / 2 ^ 23 : ℕ) : ℤ) + 1 - 150) =
          2 * 2 ^ (((w % 2 ^ 31 / 2 ^ 23 : ℕ) : ℤ) - 150) := by
        rw [hge, zpow_add₀ (by norm_num)]; ring
      rw [this] at hm2
      linarith only [hm2]
    have hr16 : abs (|val x| - (j : ℝ) / 16) ≤ 1 / 32 := by
      rw [abs_le] at hr ⊢; constructor <;> linarith only [hr.1, hr.2]
    have hge' : (-149 : ℤ) ≤ ((w % 2 ^ 31 / 2 ^ 23 : ℕ) : ℤ) - 150 := by omega
    by_cases hneg : w < 2 ^ 31
    · -- x ≥ 0
      have hxp := ((val_word_sign x hx).1 hneg)
      have hlt : w < 0x41210000 := by omega
      have hc := word_cmp32 hx (c := 0x41210000) (by norm_num)
      have hv : wordAbs32 0x41210000 = 161 / 16 := by unfold wordAbs32; norm_num
      rw [hv] at hc
      have hsm := hc.1 (by rw [Nat.mod_eq_of_lt hneg]; exact hlt)
      rw [abs_of_nonneg hxp] at hsm hd16 hr16
      have hj162 : j < 162 := by
        have : (j : ℝ) < 162 := by
          have := (abs_le.1 hr).1
          rw [abs_of_nonneg hxp] at this
          linarith only [this, hsm]
        exact_mod_cast this
      have hk : (pnIdxC (wordOf x)).toNat = j := by
        unfold pnIdxC
        rw [ite_eq_left (by rw [wordOf_toNat]; omega)]
      rw [hk]
      refine ⟨by unfold nCell; omega, ?_, ?_⟩
      · unfold cellCenter; rw [ite_eq_left hj162]; push_cast; exact hr16
      · unfold cellCenter; rw [ite_eq_left hj162]; push_cast; rw [hd16]
        exact onGrid_of_int m _ hm1 hge'
    · -- x < 0
      have hxn := ((val_word_sign x hx).2.1 (by omega))
      have hwb' : w % 2 ^ 31 < 0x407b2000 := by
        rcases hin with h | h
        · omega
        · rw [hwb] at h; exact h.2
      have hc := word_cmp32 hx (c := 0x407b2000) (by norm_num)
      have hv : wordAbs32 0x407b2000 = 2009 / 512 := by unfold wordAbs32; norm_num
      rw [hv] at hc
      have hsm := hc.1 hwb'
      rw [abs_of_nonpos hxn] at hsm hd16 hr16
      have hj63 : j < 64 := by
        have : (j : ℝ) < 64 := by
          have := (abs_le.1 hr).1
          rw [abs_of_nonpos hxn] at this
          linarith only [this, hsm]
        exact_mod_cast this
      have hk : (pnIdxC (wordOf x)).toNat = j + 162 := by
        unfold pnIdxC
        rw [ite_eq_right (by rw [wordOf_toNat, ← hwd]; omega), BitVec.toNat_add,
          show (162#32).toNat = 162 from rfl]
        rw [← hA2d]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hk]
      refine ⟨by unfold nCell; omega, ?_, ?_⟩
      · unfold cellCenter
        rw [ite_eq_right (by omega), show ((j + 162 : ℕ) : ℚ) - 162 = j by push_cast; ring]
        push_cast
        have : val x - -(j : ℝ) / 16 = -(-val x - (j : ℝ) / 16) := by ring
        rw [this, abs_neg]; exact hr16
      · unfold cellCenter
        rw [ite_eq_right (by omega), show ((j + 162 : ℕ) : ℚ) - 162 = j by push_cast; ring]
        push_cast
        have : val x - -(j : ℝ) / 16 = -(m * 2 ^ (((w % 2 ^ 31 / 2 ^ 23 : ℕ) : ℤ) - 150)) := by
          linarith only [hd16]
        rw [this]
        have hg2 := onGrid_of_int (-m) (((w % 2 ^ 31 / 2 ^ 23 : ℕ) : ℤ) - 150)
          (by rw [abs_neg]; exact hm1) hge'
        push_cast at hg2
        rwa [neg_mul] at hg2

end Mathri.Erfc
