/-
The tail of `rootnf_in` (`Mathri.Rootn.rfTailIn`): with `E` within `2^-40·R` of `R ∈ [2^-160,
2^130]`, a word of `Mathri.Pow.InN` that encloses `R`, or `c + 2^31` with `c` the positive word of a
value within `2^-38·R` of `R`, for the decoding step (`rfTailIn_spec`).

With `g = RN32(E)`: below `E·(1 - 2^-39)` it lies below `R`, and the next binary32 above `R` (it is
farther from `E` than `g`); above `E·(1 + 2^-39)` symmetrically.
-/
module

public import Mathri.Rootn.F32.IN.Fn
public import Mathri.Pow.F32.IN.Ends
import Mathri.Rootn.F32.CR.Tail
import Mathri.Rootn.F32.CR.Grid
import Mathri.Pow.F32.IN.Mag
import Mathri.F64.Cvt
import Mathri.F32.EFT
import Mathri.F32.Interval

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

private theorem wOvf_spec : Fin64 (f64w wOvf) ∧ val (f64w wOvf) = 2 ^ 128 - 2 ^ 103 := by
  refine ⟨by decide, ?_⟩
  rw [show f64w wOvf = (ExecFloat.Binary.ofNatBits 0x47effffff0000000 : Binary64) from rfl,
    val_of_word _ (by decide) (by decide)]
  have : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits 0x47effffff0000000 : Binary64) =
    0x47effffff0000000 := by decide
  rw [this]; norm_num

/-- The value of a finite nonnegative word. -/
theorem valW {w : ℕ} (hw : w < 0x7f800000) :
    F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = F32.wordVal w := by
  have := F32.val_eq_wordVal (F32.fin_of_word hw) (by rw [F32.bits_lt32 w (by omega)]; omega)
  rwa [F32.bits_lt32 w (by omega)] at this

set_option maxHeartbeats 800000 in
/-- **The tail of `rootnf_in`.** -/
theorem rfTailIn_spec {e : Binary64} (hef : Fin64 e) {R : ℝ} (hR0 : 1 / 2 ^ 160 ≤ R)
    (hR1 : R ≤ 2 ^ 130) (he : |val e - R| ≤ 1 / 2 ^ 40 * R) (yd : Binary64) (ax : BitVec 32) :
    ((rfTailIn e yd ax).toNat < 2 ^ 31 ∧ InN (rfTailIn e yd ax).toNat R) ∨
      ∃ c : ℕ, 1 ≤ c ∧ c < 0x7f800000 ∧ (rfTailIn e yd ax).toNat = c + 2 ^ 31 ∧
        R * (1 - 1 / 2 ^ 38) ≤ F32.wordVal c ∧ F32.wordVal c ≤ R * (1 + 1 / 2 ^ 38) := by
  obtain ⟨fL, vL⟩ := wRlo_spec
  obtain ⟨fH, vH⟩ := wRhi_spec
  obtain ⟨fO, vO⟩ := wOvf_spec
  have he' := abs_le.1 he
  have hR0' : 0 < R := lt_of_lt_of_le (by norm_num) hR0
  have hv0 : R * (1 - 1 / 2 ^ 40) ≤ val e := by linarith only [he'.1]
  have hv1 : val e ≤ R * (1 + 1 / 2 ^ 40) := by linarith only [he'.2]
  have he0 : 0 < val e := lt_of_lt_of_le (by nlinarith only [hR0']) hv0
  have he1 : val e ≤ 2 ^ 131 := by nlinarith only [hv1, hR1]
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  have hu : u = 1 / 2 ^ 53 := by norm_num
  unfold rfTailIn
  by_cases ho : e < f64w wOvf
  swap
  · left
    simp only [decide_eq_false ho, Bool.false_eq_true, ite_false]
    have h : 2 ^ 128 - 2 ^ 103 ≤ val e := by rw [lt_iff hef fO, vO] at ho; exact not_lt.1 ho
    refine ⟨by decide, in_inf ?_⟩
    linarith only [h, hv1]
  simp only [decide_eq_true ho, ite_true]
  have hvO : val e < 2 ^ 128 - 2 ^ 103 := by rw [lt_iff hef fO, vO] at ho; exact ho
  obtain ⟨cf, cv⟩ := rnd_spec_ovf hef he0.le (by norm_num at hvO ⊢; linarith only [hvO])
  obtain ⟨xf, xv⟩ := ext_spec cf
  have hb31 := rnd_bits_pos hef he0
  set c := rndF e with hcd
  have hfw := (F32.fin_iff_word _).1 cf
  have hk : ExecFloat.Binary.toNatBits c < 0x7f800000 := by omega
  have hgk : F32.val c = F32.wordVal (ExecFloat.Binary.toNatBits c) := F32.val_eq_wordVal cf hb31
  have hcw : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits c) : Binary32) = c :=
    ExecFloat.Binary.ofNatBits_toNatBits c
  have hwk : (wordOf c).toNat = ExecFloat.Binary.toNatBits c := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have hRN : ∀ w : ℕ, |F32.val c - val e| ≤ |F32.wordVal w - val e| := fun w => by
    have := Mathri.F32.round_nearest (onGrid_wordVal w) (val e); rwa [← cv] at this
  set k := ExecFloat.Binary.toNatBits c with hkd
  obtain ⟨mL, lL, uL⟩ := pmul hef fL vL (by norm_num) (by norm_num) he0.le he1
  obtain ⟨mH, lH, uH⟩ := pmul hef fH vH (by norm_num) (by norm_num) he0.le he1
  rw [hu] at lL uL lH uH
  by_cases hA : extF c < e * f64w wRlo
  · -- `g` below `R`: `[c, c + 1]`
    left
    simp only [decide_eq_true hA, ite_true]
    rw [lt_iff xf mL, xv] at hA
    rw [hwk]
    have hgv : F32.val c < val e := by linarith only [hA, uL, hv0, hR0, hη]
    refine ⟨by omega, k, k + 1, by omega, .inl ⟨rfl, .inl rfl⟩, enclX_step hk ?_ ?_⟩
    · rw [hcw]; linarith only [hA, uL, hv1, hη, hR0]
    · by_cases hk1 : k + 1 = 0x7f800000
      · exact .inl hk1
      right
      rw [valW (by omega)]
      have hy := wordVal_lt_succ k
      rw [← hgk] at hy
      have hn := hRN (k + 1)
      rw [abs_of_neg (by linarith only [hgv])] at hn
      have hyv : val e < F32.wordVal (k + 1) := by
        by_contra h
        rw [not_lt] at h
        rw [abs_of_nonpos (by linarith only [h])] at hn
        linarith only [hn, hy]
      rw [abs_of_pos (by linarith only [hyv])] at hn
      linarith only [hn, hA, uL, hv0, hη, hR0]
  simp only [decide_eq_false hA, Bool.false_eq_true, ite_false]
  rw [lt_iff xf mL, xv, not_lt] at hA
  have hg0 : 0 < F32.val c := lt_of_lt_of_le (by linarith only [lL, hv0, hη, hR0]) hA
  have hk1 := (F32.word_pos cf hg0).1
  by_cases hB : e * f64w wRhi < extF c
  · -- `g` above `R`: `[c - 1, c]`
    left
    simp only [decide_eq_true hB, ite_true]
    rw [lt_iff mH xf, xv] at hB
    have hsub : (wordOf c - 1#32).toNat = k - 1 := by
      rw [BitVec.toNat_sub, hwk]; simp only [BitVec.toNat_ofNat]; omega
    rw [hsub]
    have hvg : val e < F32.val c := by linarith only [hB, lH, hv0, hR0, hη]
    have e1 : k - 1 + 1 = k := by omega
    have h1 : F32.val (ExecFloat.Binary.ofNatBits (k - 1) : Binary32) < R := by
      rw [valW (by omega)]
      have hy : F32.wordVal (k - 1) < F32.wordVal k := F32.wordVal_lt (by omega)
      have hn := hRN (k - 1)
      rw [abs_of_pos (by linarith only [hvg])] at hn
      have hyv : F32.wordVal (k - 1) < val e := by
        by_contra h
        rw [not_lt] at h
        rw [abs_of_nonneg (by linarith only [h])] at hn
        rw [← hgk] at hy
        linarith only [hn, hy]
      rw [abs_of_neg (by linarith only [hyv])] at hn
      linarith only [hn, hB, lH, hv1, hη, hR0]
    have h2 : R < F32.val (ExecFloat.Binary.ofNatBits (k - 1 + 1) : Binary32) := by
      rw [e1, hcw]; linarith only [hB, lH, hv0, hη, hR0]
    have := enclX_step (L := k - 1) (by omega) h1 (.inr h2)
    rw [e1] at this
    exact ⟨by omega, k - 1, k, by omega, .inl ⟨by omega, .inl rfl⟩, this⟩
  · -- undecided: decode
    right
    simp only [decide_eq_false hB, Bool.false_eq_true, ite_false]
    rw [lt_iff mH xf, xv, not_lt] at hB
    refine ⟨k, hk1, hk, word_or_sign (by omega), ?_, ?_⟩
    · rw [← hgk]; linarith only [hA, lL, hv0, hη, hR0]
    · rw [← hgk]; linarith only [hB, uH, hv1, hη, hR0]

end Mathri.Rootn
