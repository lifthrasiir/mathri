/-
The big path of the binary64 `erfc_in`, `7/16 ≤ x < 26.5`: `erfc_cr`'s pair `(H, Lo)` with
`H + Lo` within `(ET/lo + 2^-62)·V` of `V = 2^K·erfc x` (`Mathri.Erfc.cfBigM_specS`), then the
test
and the step toward zero of `sin_in` (`Mathri.Sin.zStep`) with the width `2·z_i`, `z_i` the bound
of `erfc_cr`'s test (a table of at most `2^-59`), then the scaling by `2^-K` of `erfc_cr`
(`c64Scale`): a strict truncation of `erfc x`, or NaN when the test fails (`cfInZ_ok`).
No axiom.
-/
module

public import Mathri.Erfc.F64.CR.FastOut
public import Mathri.Sin.F64.IN.Near
public import Mathri.Erfc.F64.IN.Scale
import Mathri.Erfc.F64.IN.Two
import Mathri.Erfc.F64.Fin
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Erfc

open Mathri.F64 FloatLib.Floats FloatLib.Numerics FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Sin (zStep zStep_ok)
open Mathri.Erf (dq isFinW erfTab decodes_dq)
open Mathri.Erfc.F64.CR.FastData (cells words zE)

set_option exponentiation.threshold 2000

/-- The table `zE` is at most `2^-59`. -/
def zEBoundOK : Bool :=
  decide (zE.length = 128) && (List.range 128).all (fun j =>
    decide (dq (zE.getD j 0).toNat ≤ 1 / 2 ^ 59))

set_option maxRecDepth 100000 in
theorem zEBound_ok : zEBoundOK = true := by decide +kernel

theorem zE_le (i : BitVec 32) : dq (erfTab zE i) ≤ 1 / 2 ^ 59 := by
  have h := zEBound_ok
  unfold zEBoundOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨hl, ha⟩ := h
  unfold erfTab
  have := ha (i.toNat % zE.length) (List.mem_range.2 (by rw [hl]; exact Nat.mod_lt _ (by norm_num)))
  simpa using this

/-- The width of the big path's test: twice the table's bound. -/
noncomputable def cfInE (x : Binary64) : Binary64 :=
  f64w (erfTab zE (c64Idx (bits64 x &&& 0x7fffffffffffffff#64))) * d64 wTwo

/-- The big path's step on the cell path `Bf`: a truncation of `2^K·erfc x`, or NaN. -/
noncomputable def cfInZG (Bf : Mode → C64Words → Binary64 → BitVec 64 →
    BitVec 64 × Binary64 × Binary64) (x : Binary64) : Binary64 :=
  zStep (cfInE x) (Bf .nearest words x (bits64 x &&& 0x7fffffffffffffff#64)).2.1
    (Bf .nearest words x (bits64 x &&& 0x7fffffffffffffff#64)).2.2

/-- The big path's result on `Bf`: the step scaled by `2^-K`. -/
noncomputable def cfInSG (Bf : Mode → C64Words → Binary64 → BitVec 64 →
    BitVec 64 × Binary64 × Binary64) (x : Binary64) : Binary64 :=
  c64Scale .nearest ((Bf .nearest words x (bits64 x &&& 0x7fffffffffffffff#64)).1 >>> 8)
    (cfInZG Bf x)

/-- The big path's step: a truncation of `2^K·erfc x`, or NaN. -/
noncomputable abbrev cfInZ (x : Binary64) : Binary64 := cfInZG cfBigM x

/-- The big path's result: the step scaled by `2^-K`. -/
noncomputable abbrev cfInS (x : Binary64) : Binary64 := cfInSG cfBigM x

set_option maxRecDepth 10000 in
/-- **The big path's step is a strict truncation of `2^K·erfc x`, or not finite; scaled, a strict
truncation of `erfc x`.** -/
theorem cfInZG_ok {Bf : Mode → C64Words → Binary64 → BitVec 64 →
      BitVec 64 × Binary64 × Binary64} (hBf : CfBigSpec Bf) {x : Binary64} (fx : Fin64 x)
    {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : w716 ≤ A) (h2 : A < wFast) :
    ¬ Fin64 (cfInZG Bf x) ∨ TruncOK (cfInSG Bf x) (erfc (val x)) := by
  have hax : (bits64 x &&& 0x7fffffffffffffff#64) = BitVec.ofNat 64 A := by
    apply BitVec.eq_of_toNat_eq; rw [word64_abs_toNat, hA, BitVec.toNat_ofNat]
    exact (Nat.mod_eq_of_lt (by unfold wFast at h2; omega)).symm
  simp only [cfInSG, cfInZG, cfInE]
  rw [hax]
  obtain ⟨fH, fLo, hH1, hH2, hLo, -, hK, hET0, hz, V, hV1, hV, hVe⟩ :=
    hBf .nearest fx hA hpos h1 h2
  generalize hed : cells.getD (A / 2 ^ 48 - 0x3fdc) ⟨0, 0, [], 0, 0, 0, 0, 0⟩ = e at *
  simp only [cfZivOK, Bool.and_eq_true, decide_eq_true_eq] at hz
  obtain ⟨⟨⟨⟨⟨hzf, hz0⟩, hz1⟩, hlo8⟩, hETl⟩, hzz⟩ := hz
  obtain ⟨fz, vz⟩ := of_decodes (decodes_dq hzf)
  have hz59 : val (f64w (erfTab zE (c64Idx (BitVec.ofNat 64 A)))) ≤ 1 / 2 ^ 59 := by
    rw [vz]
    have := zE_le (c64Idx (BitVec.ofNat 64 A))
    rw [← Rat.cast_le (K := ℝ)] at this
    push_cast at this; exact this
  have hlo6 : (1 / 2 ^ 6 : ℝ) ≤ e.lo := by
    have : ((1 / 2 ^ 6 : ℚ) : ℝ) ≤ e.lo := by exact_mod_cast hlo8
    push_cast at this; exact this
  have hlo0 : (0 : ℝ) < e.lo := lt_of_lt_of_le (by norm_num) hlo6
  have hr0 : (0 : ℝ) ≤ e.ET / e.lo := div_nonneg hET0 hlo0.le
  have hzz' : ((e.ET / e.lo + 5 / 2 ^ 64) * (1 + 1 / 2 ^ 11) : ℚ) ≤
      ((dq (erfTab zE (c64Idx (BitVec.ofNat 64 A))) * (1 - 1 / 2 ^ 50) : ℚ) : ℝ) := by
    exact_mod_cast hzz
  push_cast at hzz'
  rw [← vz] at hzz'
  set zv := val (f64w (erfTab zE (c64Idx (BitVec.ofNat 64 A)))) with hzvd
  set r : ℝ := e.ET / e.lo with hrd
  have hzlo : 5 / 2 ^ 64 ≤ zv := by
    linarith only [hzz', hr0, hz59]
  have hzl' : (1 : ℝ) / 2 ^ 1000 ≤ zv := by
    linarith only [hzlo, show (1 : ℝ) / 2 ^ 1000 ≤ 5 / 2 ^ 64 by norm_num]
  have hzu' : zv ≤ 2 ^ 1000 := by
    linarith only [hz59, show (1 : ℝ) / 2 ^ 59 ≤ 2 ^ 1000 by norm_num]
  obtain ⟨fE, vE⟩ := mul_two_val fz hzl' hzu'
  have hrz : r ≤ zv := by linarith only [hzz', hr0, hz59]
  set H := val (Bf .nearest words x (BitVec.ofNat 64 A)).2.1
  set Lo := val (Bf .nearest words x (BitVec.ofNat 64 A)).2.2
  have hV0 : 0 < V := lt_of_lt_of_le (by norm_num) hV1
  have hKV : (r + 1 / 2 ^ 62) * V ≤ 1 / 2 ^ 58 * V :=
    mul_le_mul_of_nonneg_right (by linarith only [hrz, hz59]) hV0.le
  have hVup : V ≤ 4 := by
    have := (abs_le.1 hV).1
    have h3 := (abs_le.1 hLo).2
    linarith only [this, hKV, hH2, h3, hH1]
  have hVlo : H * (1 - 1 / 2 ^ 13) ≤ V * (1 + 1 / 2 ^ 58) := by
    have := (abs_le.1 hV).2
    have h3 := (abs_le.1 hLo).1
    linarith only [this, hKV, h3]
  have hs1 : (1 : ℝ) / 2 ^ 61 ≤ |V| := by
    rw [abs_of_pos hV0]; linarith only [hV1]
  have hs2 : |V| ≤ 2 ^ 62 := by
    rw [abs_of_pos hV0]; linarith only [hVup]
  have hlV : |Lo| ≤ 1 / 2 ^ 10 * |V| := by
    rw [abs_of_pos hV0]
    have := (abs_le.1 hLo).2
    have h5 : H * (1 / 2 ^ 13) ≤ V * (1 / 2 ^ 12) := by
      linarith only [hVlo, hV0, hH1]
    linarith only [hLo, h5, this, abs_le.1 hLo |>.1, hV0]
  have hy : |H + Lo - V| ≤ (r + 1 / 2 ^ 62) * |V| := by rw [abs_of_pos hV0]; exact hV
  have hz := zStep_ok fH fLo fE vE (e := 2 * zv) (K := r + 1 / 2 ^ 62) (s := V)
    (by linarith only [hzlo]) (by linarith only [hz59]) (by linarith only [hr0])
    (by linarith only [hrz, hz59]) (by linarith only [hzz', hr0, hz59, hzlo]) hy hlV hs1 hs2
  rcases hz with hz | hz
  · exact Or.inl hz
  · right
    set zz := zStep (f64w (erfTab zE (c64Idx (BitVec.ofNat 64 A))) * d64 wTwo)
        (Bf .nearest words x (BitVec.ofNat 64 A)).2.1
        (Bf .nearest words x (BitVec.ofNat 64 A)).2.2 with hzd
    have fzz := hz.1
    have hl9 := trunc_lower hz (by linarith only [hV1])
    have hzv4 : val zz ≤ 4 := by
      have := hz.2.2.1
      rw [abs_of_pos hV0, abs_of_pos (lt_of_lt_of_le (by norm_num) hl9)] at this
      linarith only [this, hVup]
    have h12 : (1 : ℝ) / 2 ^ 12 ≤ val zz := by
      linarith only [hl9, show (1 : ℝ) / 2 ^ 12 ≤ 1 / 2 ^ 9 by norm_num]
    have hK' : ((Bf .nearest words x (BitVec.ofNat 64 A)).1 >>> 8).toNat ≤ 1013 := hK
    obtain ⟨fr, vr⟩ := c64Scale_val .nearest fzz (K := (Bf .nearest words x
      (BitVec.ofNat 64 A)).1 >>> 8) (by omega) h12 hzv4
    set K := ((Bf .nearest words x (BitVec.ofNat 64 A)).1 >>> 8).toNat
    have hn : (2 : ℝ) ^ (-1022 : ℤ) ≤ val zz * 2 ^ (-(K : ℤ)) := by
      have h1 : (2 : ℝ) ^ (-1013 : ℤ) ≤ 2 ^ (-(K : ℤ)) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
      calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 9 * 2 ^ (-1013 : ℤ) := by norm_num
        _ ≤ _ := mul_le_mul hl9 h1 (two_zpow_pos _).le
          (by linarith only [hl9, show (0 : ℝ) < 1 / 2 ^ 9 by norm_num])
    have vex := scale_exact .nearest fzz h12 hn
    rw [vex] at vr
    have := truncOK_scale hz (by linarith only [hV1]) hVup (k := -(K : ℤ)) (by omega) (by omega)
      fr vr
    rw [hVe] at this
    exact this

theorem cfInZ_ok {x : Binary64} (fx : Fin64 x) {A : ℕ}
    (hA : ExecFloat.Binary.toNatBits x % 2 ^ 63 = A) (hpos : ExecFloat.Binary.toNatBits x < 2 ^ 63)
    (h1 : w716 ≤ A) (h2 : A < wFast) :
    ¬ Fin64 (cfInZ x) ∨ TruncOK (cfInS x) (erfc (val x)) :=
  cfInZG_ok cfBigM_specS fx hA hpos h1 h2

end Mathri.Erfc
