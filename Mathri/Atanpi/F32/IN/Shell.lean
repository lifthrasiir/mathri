/-
The pieces of the interval shells of `mathri_atanpif_in`, `mathri_asinpif_in` and
`mathri_acospif_in` that do not depend on the function:

* `ax_sub_lt`, `ax_eq`: the conditions on the word of `|x|` that the programs test;
* `inTiny_enclX`: for the words `1`, `2`, `3` of `|x|`, an odd `F` with `0 < F a < 2^-149` has the
  ends `[+0, 2^-149]` or `[-2^-149, -0]` (`Mathri.Atanpi.atpTinyF`);
* `inPm_enclX`: at `x = ±1`, an `F` with binary32 values `F 1`, `F (-1)` has the ends `[q, q]`
  (`Mathri.Atanpi.atpPmF`).
-/
module

public import Mathri.Atanpi.F32.IN.Fn
import Mathri.F32.Bits
import Mathri.F32.Decode
import Mathri.F32.EndsX
import Mathri.F32.InMin
import Mathri.F32.Sign
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Atanpi

open FloatLib.Floats
open Mathri.F32 (endsW wordOf)

/-- `(ax - k) < N` as an interval of the word `w` of `|x|`. -/
theorem ax_sub_lt (x : Binary32) (k N : BitVec 32) (h : k.toNat + N.toNat ≤ 2 ^ 32) :
    (((wordOf x &&& 0x7fffffff#32) - k).toNat < N.toNat ↔
      k.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < k.toNat + N.toNat) := by
  have h' := F32.ax_toNat x
  have hl : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
  rw [BitVec.toNat_sub, h']
  omega

/-- `ax = c` as the word of `|x|`. -/
theorem ax_eq (x : Binary32) (c : BitVec 32) :
    ((wordOf x &&& 0x7fffffff#32) = c ↔ ExecFloat.Binary.toNatBits x % 2 ^ 31 = c.toNat) := by
  rw [← F32.ax_toNat x]
  exact ⟨fun e => by rw [e], fun e => BitVec.eq_of_toNat_eq e⟩

/-- **The words `1`, `2`, `3`**: `[+0, 2^-149]` or `[-2^-149, -0]` enclose an odd `F` strictly. -/
theorem inTiny_enclX {F : ℝ → ℝ} (hodd : ∀ t, F (-t) = -F t)
    (hF : ∀ a : ℝ, 0 < a → a ≤ 3 * (2 : ℝ) ^ (-149 : ℤ) → 0 < F a ∧ F a < (2 : ℝ) ^ (-149 : ℤ))
    {x : Binary32} (hx : F32.Fin32 x) (hw0 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31)
    (hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 3) :
    F32.EnclX (atpTinyF (wordOf x)).1 (atpTinyF (wordOf x)).2.1 (F (F32.val x)) := by
  have hu32 := F32.bits32_lt x
  have hx0 : F32.val x ≠ 0 := (F32.val_word_sign x hx).2.2.1 (by omega)
  have hv := F32.abs_val_sub (x := x) (by omega)
  have hp : (0 : ℝ) < 2 ^ (-149 : ℤ) := zpow_pos (by norm_num) _
  have hA0 : 0 < |F32.val x| := abs_pos.2 hx0
  have hA3 : |F32.val x| ≤ 3 * 2 ^ (-149 : ℤ) := by
    rw [hv]
    have : ((ExecFloat.Binary.toNatBits x % 2 ^ 31 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hw1
    exact mul_le_mul_of_nonneg_right this hp.le |>.trans_eq (by ring)
  obtain ⟨hpos, hlt⟩ := hF _ hA0 hA3
  unfold atpTinyF
  rw [F32.wordOf_toNat]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have xp : 0 < F32.val x := lt_of_le_of_ne ((F32.val_word_sign x hx).1 hs) (Ne.symm hx0)
    rw [abs_of_pos xp] at hlt hpos
    rw [ite_eq_left (by exact hs)]
    exact F32.enclX_min_pos hpos hlt
  · have xn : F32.val x < 0 :=
      lt_of_le_of_ne ((F32.val_word_sign x hx).2.1 (by omega)) hx0
    have hF' : F (F32.val x) = -F |F32.val x| := by
      rw [← hodd, abs_of_neg xn, neg_neg]
    rw [ite_eq_right (by exact hs), hF']
    exact F32.enclX_min_neg (by linarith only [hpos]) (by linarith only [hlt])

/-- **`|x| = 1`**: `[q, q]` at `x = 1` and `[q', q']` at `x = -1` enclose `F`, for binary32
`q = F 1` and `q' = F (-1)`. -/
theorem inPm_enclX {F : ℝ → ℝ} {a b : BitVec 32} {q q' : ℝ}
    (hF1 : F 1 = q) (hF2 : F (-1) = q')
    (ha : F32.Fin32 (ExecFloat.Binary.ofNatBits a.toNat : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits a.toNat : Binary32) = q)
    (hb : F32.Fin32 (ExecFloat.Binary.ofNatBits b.toNat : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits b.toNat : Binary32) = q')
    {x : Binary32} (hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0x3f800000) :
    F32.EnclX (atpPmF (wordOf x) a b).1 (atpPmF (wordOf x) a b).2.1 (F (F32.val x)) := by
  have hu32 := F32.bits32_lt x
  unfold atpPmF
  rw [F32.wordOf_toNat]
  by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
  · have hxw : x = ExecFloat.Binary.ofNatBits 0x3f800000 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    obtain ⟨-, v⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
    rw [ite_eq_left (by exact hs)]
    have := F32.enclX_self ha.1
    simp only [endsW]
    rw [ha.2] at this
    rw [hxw, v]
    norm_num
    rw [hF1]
    exact this
  · have hxw : x = ExecFloat.Binary.ofNatBits 0xbf800000 := by
      rw [← ExecFloat.Binary.ofNatBits_toNatBits x]; congr 1; omega
    obtain ⟨-, v⟩ := F32.of_decodes (w := 0xbf800000) (q := -1) (by decide +kernel)
    rw [ite_eq_right (by exact hs)]
    have := F32.enclX_self hb.1
    simp only [endsW]
    rw [hb.2] at this
    rw [hxw, v]
    norm_num
    rw [hF2]
    exact this

end Mathri.Atanpi
