/-
The cell of the binary32 `erf` tiers (`Mathri.Erf.pnIdx`): for a finite `a ≥ 0` below `0x1.f64p1`,
`j = ⌊8a + 1/2⌋` (`0` below `1/16`) is at most `31`, within `1/16` of `a` and `a - j/8` is a grid
point (so the subtraction is exact).
-/
module

public import Mathri.Erf.F32.PnFn
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Grid
import Mathri.F32.Ops

@[expose] public section

namespace Mathri.Erf

open Mathri.F32 FloatLib.Floats

private theorem div_bracket' (M s : ℕ) :
    ((M / 2 ^ s : ℕ) : ℝ) ≤ M / 2 ^ s ∧ (M : ℝ) / 2 ^ s < (M / 2 ^ s : ℕ) + 1 := by
  have h2 : (0 : ℝ) < 2 ^ s := by positivity
  have e := Nat.div_add_mod M (2 ^ s)
  have hr : M % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
  have e' : (M : ℝ) = 2 ^ s * (M / 2 ^ s : ℕ) + (M % 2 ^ s : ℕ) := by exact_mod_cast e.symm
  have hr' : ((M % 2 ^ s : ℕ) : ℝ) < 2 ^ s := by exact_mod_cast hr
  have h0 : (0 : ℝ) ≤ (M % 2 ^ s : ℕ) := Nat.cast_nonneg _
  constructor
  · rw [le_div_iff₀ h2, e']; linarith only [h0]
  · rw [div_lt_iff₀ h2, e']; linarith only [hr']

/-- The index from the word, as a natural number. -/
theorem pnIdx_toNat (w : ℕ) (hw : w < 2 ^ 31) (hE1 : 123 ≤ w / 2 ^ 23)
    (hE2 : w / 2 ^ 23 ≤ 146) :
    (pnIdx (BitVec.ofNat 32 w)).toNat =
      ((w % 2 ^ 23 + 2 ^ 23) / 2 ^ (146 - w / 2 ^ 23) + 1) / 2 := by
  have hw' : w < 2 ^ 32 := by omega
  have hm : (BitVec.ofNat 32 w &&& 0x7fffff#32).toNat = w % 2 ^ 23 := by
    rw [BitVec.toNat_and, show (0x7fffff#32).toNat = 2 ^ 23 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw']
  have hM : ((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32).toNat = w % 2 ^ 23 + 2 ^ 23 := by
    rw [BitVec.toNat_add, hm, show (0x800000#32).toNat = 2 ^ 23 from rfl]
    have : w % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    omega
  have hE : (BitVec.ofNat 32 w >>> 23).toNat = w / 2 ^ 23 := by
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw',
      Nat.shiftRight_eq_div_pow]
  have hs : (146#32 - BitVec.ofNat 32 w >>> 23).toNat % 32 = 146 - w / 2 ^ 23 := by
    rw [BitVec.toNat_sub, hE, show (146#32).toNat = 146 from rfl]
    omega
  have hq : ((((BitVec.ofNat 32 w &&& 0x7fffff#32) + 0x800000#32) >>>
      ((146#32 - BitVec.ofNat 32 w >>> 23).toNat % 32))).toNat =
      (w % 2 ^ 23 + 2 ^ 23) / 2 ^ (146 - w / 2 ^ 23) := by
    rw [BitVec.toNat_ushiftRight, hM, hs, Nat.shiftRight_eq_div_pow]
  have hlt : ¬ (BitVec.ofNat 32 w).toNat < 0x3d800000 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw']; omega
  unfold pnIdx
  rw [ite_eq_right hlt, BitVec.toNat_ushiftRight, BitVec.toNat_add, hq,
    show (1#32).toNat = 1 from rfl, Nat.shiftRight_eq_div_pow]
  have : (w % 2 ^ 23 + 2 ^ 23) / 2 ^ (146 - w / 2 ^ 23) ≤ w % 2 ^ 23 + 2 ^ 23 :=
    Nat.div_le_self _ _
  have : w % 2 ^ 23 < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
  rw [Nat.mod_eq_of_lt (by omega)]

/-- The value of a positive normal word, times 16. -/
private theorem val16' {x : Binary32} (hx : Fin32 x) (hw : ExecFloat.Binary.toNatBits x < 2 ^ 31)
    (hE1 : 1 ≤ ExecFloat.Binary.toNatBits x / 2 ^ 23)
    (hE2 : ExecFloat.Binary.toNatBits x / 2 ^ 23 ≤ 146) :
    16 * val x = ((ExecFloat.Binary.toNatBits x % 2 ^ 23 + 2 ^ 23 : ℕ) : ℝ) /
      2 ^ (146 - ExecFloat.Binary.toNatBits x / 2 ^ 23) := by
  set w := ExecFloat.Binary.toNatBits x with hwd
  have he : w / 2 ^ 23 % 256 = w / 2 ^ 23 := Nat.mod_eq_of_lt (by omega)
  have hv := val_of_word x hx (by rw [← hwd, he]; omega)
  rw [← hwd, he, ite_eq_right (by omega), one_mul] at hv
  rw [hv, add_comm (w % 2 ^ 23)]
  have e : (((w / 2 ^ 23 : ℕ) : ℤ) - 150) = -((146 - w / 2 ^ 23 : ℕ) : ℤ) - 4 := by
    omega
  rw [e, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast]
  field_simp
  norm_num

/-- **The cell**, for every `a` below `2^13`: `|a - j/8| ≤ 1/16` and the difference is a grid
point (the `erfc` tiers use it at `a` up to `2·10.0625`). -/
theorem pnIdx_cell {a : Binary32} (ha : Fin32 a) (ax : BitVec 32)
    (hax : ax.toNat = ExecFloat.Binary.toNatBits a)
    (hw31 : ExecFloat.Binary.toNatBits a < 2 ^ 31)
    (hE2' : ExecFloat.Binary.toNatBits a / 2 ^ 23 ≤ 140) :
    |val a - ((pnIdx ax).toNat : ℝ) / 8| ≤ 1 / 16 ∧
      OnGrid (val a - ((pnIdx ax).toNat : ℝ) / 8) ∧
      (0x3d800000 ≤ ExecFloat.Binary.toNatBits a →
        ∃ m : ℤ, |m| < 2 ^ 24 ∧ val a - ((pnIdx ax).toNat : ℝ) / 8 =
          m * 2 ^ (((ExecFloat.Binary.toNatBits a / 2 ^ 23 : ℕ) : ℤ) - 150)) := by
  have hb := bits32_lt a
  by_cases hs : ExecFloat.Binary.toNatBits a < 0x3d800000
  · have hj : pnIdx ax = 0#32 := by
      unfold pnIdx; rw [ite_eq_left (by rw [hax]; exact hs)]
    rw [hj]
    have hc := word_cmp32 ha (c := 0x3d800000) (by norm_num)
    have hv : wordAbs32 0x3d800000 = 1 / 16 := by unfold wordAbs32; norm_num
    rw [hv] at hc
    have := hc.1 (by omega)
    refine ⟨?_, ?_, fun h => absurd h (by omega)⟩
    · simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, zero_div, sub_zero]
      exact this.le
    · simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.cast_zero, zero_div, sub_zero]
      exact onGrid_val ha
  · set w := ExecFloat.Binary.toNatBits a with hwd
    have hE1 : 123 ≤ w / 2 ^ 23 := by omega
    have hidx : pnIdx ax = pnIdx (BitVec.ofNat 32 w) := by
      congr 1
      apply BitVec.eq_of_toNat_eq
      rw [hax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    rw [hidx, pnIdx_toNat w hw31 hE1 (by omega)]
    set M := w % 2 ^ 23 + 2 ^ 23 with hM
    set k := 146 - w / 2 ^ 23 with hk
    set t := M / 2 ^ k with ht
    set j := (t + 1) / 2 with hj
    have h16 := val16' ha hw31 (by omega) (by omega)
    rw [← hwd, ← hM, ← hk] at h16
    obtain ⟨hb1, hb2⟩ := div_bracket' M k
    rw [← ht] at hb1 hb2
    have hv : 16 * val a = (M : ℝ) / 2 ^ k := by rw [h16]
    have h2j : 2 * j ≤ t + 1 ∧ t + 1 < 2 * j + 2 := by omega
    have h2j' : (2 * (j : ℝ)) ≤ t + 1 ∧ (t : ℝ) + 1 ≤ 2 * j + 1 := by
      constructor <;> exact_mod_cast (by omega : _)
    have hlo : (t : ℝ) ≤ 16 * val a := by rw [hv]; exact hb1
    have hhi : 16 * val a < (t : ℝ) + 1 := by rw [hv]; exact hb2
    have hr : |val a - (j : ℝ) / 8| ≤ 1 / 16 := by
      rw [abs_le]; constructor <;> nlinarith only [h2j', hlo, hhi]
    set e := w / 2 ^ 23 with he
    have hval : val a = (M : ℝ) * 2 ^ ((e : ℤ) - 150) := by
      have h256 : w / 2 ^ 23 % 256 = e := Nat.mod_eq_of_lt (by omega)
      have := val_of_word a ha (by rw [← hwd, h256]; omega)
      rw [← hwd, h256, ite_eq_right (by omega), one_mul] at this
      rw [this, hM, add_comm (w % 2 ^ 23)]
    have hjv : (j : ℝ) / 8 = ((j * 2 ^ (147 - e) : ℕ) : ℝ) * 2 ^ ((e : ℤ) - 150) := by
      have e1 : (2 : ℝ) ^ ((e : ℤ) - 150) = 1 / 2 ^ (147 - e) / 8 := by
        have : ((e : ℤ) - 150) = -((147 - e : ℕ) : ℤ) - 3 := by omega
        rw [this, zpow_sub₀ (by norm_num), zpow_neg, zpow_natCast]; norm_num
      push_cast
      rw [e1]
      field_simp
    have hd : val a - (j : ℝ) / 8 =
        (((M : ℤ) - ((j * 2 ^ (147 - e) : ℕ) : ℤ) : ℤ) : ℝ) * 2 ^ ((e : ℤ) - 150) := by
      rw [hval, hjv]; push_cast; ring
    have hint : |(M : ℤ) - ((j * 2 ^ (147 - e) : ℕ) : ℤ)| < 2 ^ 24 := by
      -- |val a - j/8| ≤ 1/16 gives the bound
      rw [hd] at hr
      have hp : (0 : ℝ) < 2 ^ ((e : ℤ) - 150) := zpow_pos (by norm_num) _
      rw [abs_mul, abs_of_pos hp, ← Int.cast_abs] at hr
      have h24 : ((|((M : ℤ) - ((j * 2 ^ (147 - e) : ℕ) : ℤ))| : ℤ) : ℝ) ≤
          1 / 16 / 2 ^ ((e : ℤ) - 150) := by
        rw [le_div_iff₀ hp]; exact hr
      have hq : (1 : ℝ) / 16 / 2 ^ ((e : ℤ) - 150) = 2 ^ (146 - e) := by
        have : ((e : ℤ) - 150) = -((150 - e : ℕ) : ℤ) := by omega
        rw [this, zpow_neg, zpow_natCast]
        have : (2 : ℝ) ^ (150 - e) = 2 ^ (146 - e) * 16 := by
          rw [show 150 - e = (146 - e) + 4 by omega, pow_add]; norm_num
        rw [this]; field_simp
      rw [hq] at h24
      have h3 : (2 : ℝ) ^ (146 - e) ≤ 2 ^ 23 := pow_le_pow_right₀ (by norm_num) (by omega)
      have : ((|((M : ℤ) - ((j * 2 ^ (147 - e) : ℕ) : ℤ))| : ℤ) : ℝ) < 2 ^ 24 := by
        linarith only [h24, h3]
      exact_mod_cast this
    refine ⟨hr, ?_, fun _ => ⟨_, hint, hd⟩⟩
    rw [hd]
    exact onGrid_of_int _ _ hint (by omega)

/-- **The cell**: for a finite `a`, `0 ≤ a < 0x1.f64p1`, `j < 32`, `|a - j/8| ≤ 1/16` and the
difference is a grid point. -/
theorem pnIdx_spec {a : Binary32} (ha : Fin32 a) (ax : BitVec 32)
    (hax : ax.toNat = ExecFloat.Binary.toNatBits a)
    (hlt : ExecFloat.Binary.toNatBits a < wBig) :
    (pnIdx ax).toNat < 32 ∧ |val a - ((pnIdx ax).toNat : ℝ) / 8| ≤ 1 / 16 ∧
      OnGrid (val a - ((pnIdx ax).toNat : ℝ) / 8) := by
  have hw31 : ExecFloat.Binary.toNatBits a < 2 ^ 31 := by unfold wBig at hlt; omega
  obtain ⟨hr, hg, -⟩ := pnIdx_cell ha ax hax hw31 (by unfold wBig at hlt; omega)
  refine ⟨?_, hr, hg⟩
  have hbig : |val a| < 2009 / 512 := by
    have hc := word_cmp32 ha (c := wBig) (by unfold wBig; norm_num)
    have hv' : wordAbs32 wBig = 2009 / 512 := by unfold wordAbs32 wBig; norm_num
    rw [hv'] at hc
    exact hc.1 (by rw [Nat.mod_eq_of_lt hw31]; exact hlt)
  have hpos : 0 ≤ val a := (val_word_sign a ha).1 hw31
  rw [abs_of_nonneg hpos] at hbig
  have : ((pnIdx ax).toNat : ℝ) < 32 := by
    have := (abs_le.1 hr).1
    linarith only [this, hbig]
  exact_mod_cast this

end Mathri.Erf
