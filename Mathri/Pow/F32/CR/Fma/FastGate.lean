/-
The rounding test on a word (`Mathri.Pow.F32.Fast.fkFlag`): a normal binary64 `E` whose low 29 bits are
farther than `2^15` from `2^28` lies farther than `2^15` units of its last place from every midpoint of
binary32, so every real within `2^-38·E` of it has its rounding (`gate_spec`).
-/
module

public import Mathri.F64.Scale
public import Mathri.F32.Directed
public import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.EndsX
import Mathri.F32.Interval
import Mathri.F64.EFT
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- A real close to `n·2^c`, `2^23 ≤ n ≤ 2^24`, rounds to it: within half its spacing, and within a
quarter below `2^23·2^c`. -/
private theorem near {v : ℝ} {n c : ℤ} (hc : -149 ≤ c) (h1 : 2 ^ 23 ≤ n) (h2 : n ≤ 2 ^ 24)
    (hv : |v - n * 2 ^ c| < 2 ^ c / 2)
    (hb : (n : ℝ) * 2 ^ c ≤ v ∨ 2 ^ 23 < n ∨ |v - n * 2 ^ c| < 2 ^ c / 4) :
    Model.roundAt F32.fmt v = n * 2 ^ c := by
  have hg := two_zpow_pos c
  have gn : F32.OnGrid ((n : ℝ) * 2 ^ c) := F32.onGrid_of_int_le n c (by
    rw [abs_of_nonneg (by omega)]; exact h2) (by omega)
  have g0 : F32.OnGrid ((2 : ℝ) ^ (c + 23)) := by
    have := F32.onGrid_of_int 1 (c + 23) (by norm_num) (by omega)
    simpa using this
  have e0 : (2 : ℝ) ^ (c + 23) = 2 ^ 23 * 2 ^ c := by rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
  have hn1 : (2 : ℝ) ^ 23 ≤ n := by exact_mod_cast h1
  have hnn : (2 : ℝ) ^ (c + 23) ≤ n * 2 ^ c := by
    rw [e0]; exact mul_le_mul_of_nonneg_right hn1 hg.le
  have hd := F32.round_nearest gn v
  rw [abs_sub_comm (n * 2 ^ c : ℝ) v] at hd
  set w := Model.roundAt F32.fmt v
  have tri : |w - n * 2 ^ c| ≤ |w - v| + |v - n * 2 ^ c| := abs_sub_le _ _ _
  have ee : (2 : ℝ) ^ (c + 23 - 23) = 2 ^ c := by congr 1; ring
  have pos : ∀ {x : ℝ}, (2 : ℝ) ^ (c + 23) ≤ x → (2 : ℝ) ^ (c + 23) ≤ |x| :=
    fun h => h.trans (le_abs_self _)
  have up : (2 : ℝ) ^ (c + 23) ≤ v → w = n * 2 ^ c := fun h => by
    have hw : (2 : ℝ) ^ (c + 23) ≤ w := by
      have := Model.roundAt_mono F32.fmt h
      rwa [F32.roundAt_of_onGrid g0] at this
    exact F32.grid_eq_of_close (F32.onGrid_roundAt v) gn (c + 23) (pos hw) (pos hnn)
      (by rw [ee]; linarith only [tri, hd, hv])
  rcases hb with hb | hb | hb
  · exact up (hnn.trans hb)
  · refine up ?_
    have : (2 : ℝ) ^ 23 + 1 ≤ n := by exact_mod_cast hb
    have h3 := mul_le_mul_of_nonneg_right this hg.le
    rw [e0]; linarith only [h3, (abs_lt.1 hv).1, hg]
  · have e1 : (2 : ℝ) ^ (c + 22 - 23) = 2 ^ c / 2 := by
      rw [show c + 22 - 23 = c - 1 by ring, zpow_sub₀ (by norm_num), zpow_one]
    have e2 : (2 : ℝ) ^ (c + 22) = 2 ^ 22 * 2 ^ c := by rw [zpow_add₀ (by norm_num), mul_comm]; norm_num
    have hlow : (2 : ℝ) ^ (c + 22) ≤ n * 2 ^ c - 2 ^ c / 2 := by
      have := mul_le_mul_of_nonneg_right hn1 hg.le
      rw [e2]; linarith only [this, hg]
    have t2 := (abs_le.1 (tri.trans (by linarith only [hd, hb] : _ ≤ (2 : ℝ) ^ c / 2))).1
    have hw : (2 : ℝ) ^ (c + 22) ≤ w := by linarith only [hlow, t2]
    exact F32.grid_eq_of_close (F32.onGrid_roundAt v) gn (c + 22) (hw.trans (le_abs_self _))
      ((hlow.trans (by linarith only [hg])).trans (le_abs_self _))
      (by rw [e1]; linarith only [tri, hd, hb])

private theorem low_nat {b : ℕ} (h : 65536 < (b + 268468224) % 536870912) :
    b % 536870912 < 268402688 ∨ 268468225 ≤ b % 536870912 := by omega

/-- The low 29 bits. On a word, not on its number: matching the literals of a rewritten hypothesis
makes the kernel unfold `Nat.mod`. -/
private theorem low_bits (n : BitVec 64)
    (h : (65536#64).toNat < ((n + 0x10008000#64) &&& 0x1fffffff#64).toNat) :
    n.toNat % 536870912 < 268402688 ∨ 268468225 ≤ n.toNat % 536870912 := by
  rw [BitVec.toNat_and, BitVec.toNat_add, show (0x10008000#64).toNat = 268468224 from rfl,
    show (0x1fffffff#64).toNat = 2 ^ 29 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    show (65536#64).toNat = 65536 from rfl, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by norm_num)),
    show 2 ^ 29 = 536870912 from rfl] at h
  exact low_nat h

private theorem parts (b : ℕ) :
    4503599627370496 + b % 4503599627370496 =
      (4503599627370496 + b % 4503599627370496) / 536870912 * 536870912 + b % 536870912 ∧
    8388608 ≤ (4503599627370496 + b % 4503599627370496) / 536870912 ∧
    (4503599627370496 + b % 4503599627370496) / 536870912 < 16777216 ∧ b % 536870912 < 536870912 := by
  omega

set_option maxRecDepth 8000 in
/-- **The test.** -/
theorem gate_spec {E : Binary64} (fE : Fin64 E) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ val E) {R : ℝ}
    (hR : |val E - R| ≤ 1 / 2 ^ 38 * val E)
    (hg : (65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits E) + 0x10008000#64) &&&
      0x1fffffff#64).toNat) :
    Model.roundAt F32.fmt R = Model.roundAt F32.fmt (val E) := by
  obtain ⟨w1, w2, hv⟩ := pos_word fE (le_trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) h1)
  set b := ExecFloat.Binary.toNatBits E
  have hE0 : 897 ≤ b / 2 ^ 52 := by
    clear hg hR
    by_contra hc
    have := (wordAbs_bounds b).2
    rw [← hv] at this
    have h2 : (2 : ℝ) ^ (((b / 2 ^ 52 : ℕ) : ℤ) - 1022) ≤ 2 ^ (-126 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    exact lt_irrefl _ (h1.trans_lt (this.trans_le h2))
  -- the low bits
  have hm := low_bits _ hg
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (w1.trans (by norm_num))] at hm
  obtain ⟨hAm, hA1, hA2, hm29⟩ := parts b
  set c : ℤ := ((b / 2 ^ 52 : ℕ) : ℤ) - 1046 with hc
  have hc149 : -149 ≤ c := by clear hm hAm hA1 hA2 hm29 hg; omega
  have hcg := two_zpow_pos c
  generalize hA : (4503599627370496 + b % 4503599627370496) / 536870912 = A at hAm hA1 hA2
  generalize hmd : b % 536870912 = m at hAm hm29 hm
  have eE : val E = (A + (m : ℝ) / 2 ^ 29) * 2 ^ c := by
    rw [hv]; unfold wordAbs
    rw [show 2 ^ 52 + b % 2 ^ 52 = A * 536870912 + m by norm_num; exact hAm, show ((b / 2 ^ 52 : ℕ) : ℤ) - 1075 = c - 29 by rw [hc]; ring, zpow_sub₀ (by norm_num)]
    push_cast; norm_num; ring
  have hmr : (m : ℝ) < 2 ^ 29 := by exact_mod_cast hm29
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA2r : (A : ℝ) + 1 ≤ 2 ^ 24 := by exact_mod_cast hA2
  have hEu : val E ≤ 2 ^ 24 * 2 ^ c := by
    rw [eE]; refine mul_le_mul_of_nonneg_right ?_ hcg.le
    have : (m : ℝ) / 2 ^ 29 ≤ 1 := by rw [div_le_one (by positivity)]; exact hmr.le
    linarith only [this, hA2r]
  have hR' := abs_le.1 (hR.trans (by linarith only [hEu] : _ ≤ (2 : ℝ) ^ c / 2 ^ 14))
  clear hg hE0 w1 w2 hA hmd hAm
  rcases hm with hlow | hmu'
  · have hml : (m : ℝ) ≤ 2 ^ 28 - 2 ^ 15 - 1 := by
      have : m + 1 ≤ 268402688 := hlow
      have := (Nat.cast_le (α := ℝ)).2 this
      push_cast at this; linarith only [this]
    have d : val E - (A : ℤ) * 2 ^ c = (m : ℝ) / 2 ^ 29 * 2 ^ c := by rw [eE]; push_cast; ring
    have d0 : 0 ≤ (m : ℝ) / 2 ^ 29 * 2 ^ c := by positivity
    have d1 : (m : ℝ) / 2 ^ 29 * 2 ^ c ≤ (1 / 2 - 1 / 2 ^ 14) * 2 ^ c - 2 ^ c / 2 ^ 29 := by
      have := mul_le_mul_of_nonneg_right hml hcg.le
      linarith only [this]
    have pE : Model.roundAt F32.fmt (val E) = (A : ℤ) * 2 ^ c :=
      near hc149 (by exact_mod_cast hA1) (by exact_mod_cast hA2.le)
        (by rw [d, abs_of_nonneg d0]; linarith only [d1, hcg]) (.inl (by linarith only [d, d0]))
    have pR : Model.roundAt F32.fmt R = (A : ℤ) * 2 ^ c := by
      refine near hc149 (by exact_mod_cast hA1) (by exact_mod_cast hA2.le) ?_ ?_
      · rw [abs_lt]; constructor <;> linarith only [hR'.1, hR'.2, d, d0, d1, hcg]
      · rcases le_or_gt ((A : ℤ) * (2 : ℝ) ^ c) R with h | h
        · exact .inl h
        · right; right; rw [abs_of_neg (by linarith only [h])]
          linarith only [hR'.2, d, d0, hcg]
    rw [pE, pR]
  · have hmu : (2 : ℝ) ^ 28 + 2 ^ 15 + 1 ≤ m := by
      have := (Nat.cast_le (α := ℝ)).2 hmu'
      push_cast at this; linarith only [this]
    have d : ((A + 1 : ℕ) : ℤ) * (2 : ℝ) ^ c - val E = (1 - (m : ℝ) / 2 ^ 29) * 2 ^ c := by
      rw [eE]; push_cast; ring
    have d0 : 0 ≤ (1 - (m : ℝ) / 2 ^ 29) * 2 ^ c :=
      mul_nonneg (by rw [sub_nonneg, div_le_one (by positivity)]; exact hmr.le) hcg.le
    have d1 : (1 - (m : ℝ) / 2 ^ 29) * 2 ^ c ≤ (1 / 2 - 1 / 2 ^ 14) * 2 ^ c - 2 ^ c / 2 ^ 29 := by
      have := mul_le_mul_of_nonneg_right hmu hcg.le
      linarith only [this]
    have nb : (2 : ℤ) ^ 23 < ((A + 1 : ℕ) : ℤ) := by exact_mod_cast Nat.lt_succ_of_le hA1
    have nu : ((A + 1 : ℕ) : ℤ) ≤ 2 ^ 24 := by exact_mod_cast hA2
    have pE : Model.roundAt F32.fmt (val E) = ((A + 1 : ℕ) : ℤ) * 2 ^ c :=
      near hc149 nb.le nu (by rw [abs_sub_comm, d, abs_of_nonneg d0]; linarith only [d1, hcg])
        (.inr (.inl nb))
    have pR : Model.roundAt F32.fmt R = ((A + 1 : ℕ) : ℤ) * 2 ^ c :=
      near hc149 nb.le nu
        (by rw [abs_lt]; constructor <;> linarith only [hR'.1, hR'.2, d, d0, d1, hcg]) (.inr (.inl nb))
    rw [pE, pR]

end Mathri.Pow.F32.Fast
