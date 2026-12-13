/-
**The accurate path of the correctly rounded binary64 `sinh` on `[1/16, ∞)` rounds right**: for
`Y±` at most `2` below `(±X + 2048)·2^128`, `2^-26 ≤ X ≤ 1025 - 2^-44` and `4^X ≥ 9/8`, the word
`shAccBW D Y⁺ Y⁻` is that of `RN(s)`, `s = 2^X/2 - 2^-X/2` (`sinh a` for `X = a/log 2`), when
`s ± 2^-118·s` round the same way.

`D·c⁺/2` lies within `2^-118·s` of `s` (`shBD_real`), so it rounds as `s` (`round_eq_of_tmd64`).
`atan`'s output gives `RN(D/2^129)` with `D/2^129 ≥ 2^-5`, and adding `ie⁺` to the exponent field
scales it to `RN(D·c⁺/2)` (`shCR_scaleRN`), below the largest finite value since `s < 2^1024·(1 -
2^-47)`.
-/
module

public import Mathri.Sinh.F64.CR.SinhAccB
import Mathri.Sinh.F64.CR.SinhFastBig
import Mathri.Atan.F64.CR.AccOut
import Mathri.Atan.F64.CR.LinOut
public import Mathri.Exp2.F64.CR.AccOut
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- The word of the output: `atan`'s word with `k` added to its exponent field. -/
private theorem shAccB_word (V k : ℕ) (hV : V < 2 ^ 64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits V : Binary64)) +
        BitVec.ofInt 64 ((k : ℤ) * 2 ^ 52)).toNat = (V + k * 2 ^ 52) % 2 ^ 64 := by
  rw [toNatBits_ofNatBits_lt V hV, show ((k : ℤ) * 2 ^ 52) = ((k * 2 ^ 52 : ℕ) : ℤ) by push_cast; ring,
    BitVec.ofInt_natCast, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, ← Nat.add_mod]

/-- **The accurate path on `[1/16, ∞)` rounds right.** -/
theorem shAccB_spec {D : A64Data} (hD : A64DataOK D = true) {Yp Yn : ℕ} {X : ℝ}
    (hp1 : (Yp : ℝ) ≤ (X + 2048) * 2 ^ 128) (hp2 : (X + 2048) * 2 ^ 128 ≤ (Yp : ℝ) + 2)
    (hn1 : (Yn : ℝ) ≤ (-X + 2048) * 2 ^ 128) (hn2 : (-X + 2048) * 2 ^ 128 ≤ (Yn : ℝ) + 2)
    (hX0 : 1 / 2 ^ 26 ≤ X) (hX1 : X ≤ 1025 - 1 / 2 ^ 44) (hX2 : 9 / 8 ≤ (2 : ℝ) ^ X * (2 : ℝ) ^ X)
    (htmd : Model.roundAt fmt ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2 -
        ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) / 2 ^ 118) =
      Model.roundAt fmt ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2 +
        ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) / 2 ^ 118)) :
    2048 ≤ Yp / 2 ^ 128 ∧ Yp / 2 ^ 128 ≤ 3072 ∧ Yp < 2 ^ 140 ∧ Yn < 2 ^ 140 ∧
      2 ^ 124 ≤ shBD D Yp Yn ∧ shBD D Yp Yn < 2 ^ 129 ∧
      Fin64 (ExecFloat.Binary.ofNatBits (shAccBW D Yp Yn) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (shAccBW D Yp Yn) : Binary64) =
        Model.roundAt fmt ((2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2) := by
  obtain ⟨hip1, hip2, hYp, hYn, hD1, hD2, herr⟩ := shBD_real hD hp1 hp2 hn1 hn2 hX0 hX1 hX2
  refine ⟨hip1, hip2, hYp, hYn, hD1, hD2, ?_⟩
  set ip := Yp / 2 ^ 128 with hipd
  set Dv := shBD D Yp Yn with hDvd
  set s := (2 : ℝ) ^ X / 2 - (2 : ℝ) ^ (-X) / 2 with hsd
  set c := (Dv : ℝ) * 2 ^ ((ip : ℤ) - 2048 - 128) / 2 with hcd
  -- `atan`'s output
  have hV1 : 2 ^ 134 ≤ Dv * 2 ^ 61 := by
    calc 2 ^ 134 ≤ 2 ^ 124 * 2 ^ 61 := by norm_num
      _ ≤ Dv * 2 ^ 61 := Nat.mul_le_mul_right _ hD1
  have hV2 : Dv * 2 ^ 61 < 2 ^ 192 := by
    calc Dv * 2 ^ 61 < 2 ^ 129 * 2 ^ 61 := Nat.mul_lt_mul_of_pos_right hD2 (by positivity)
      _ ≤ 2 ^ 192 := by norm_num
  obtain ⟨flb, vlb⟩ := Mathri.Atan.arcOut_spec hV1 hV2 false
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at vlb
  rw [show ((Dv * 2 ^ 61 : ℕ) : ℝ) / 2 ^ 190 = (Dv : ℝ) / 2 ^ 129 by push_cast; field_simp; norm_num]
    at vlb
  have hT1 : 1 / 32 ≤ (Dv : ℝ) / 2 ^ 129 := by
    rw [le_div_iff₀ (by positivity)]
    have : ((2 ^ 124 : ℕ) : ℝ) ≤ Dv := by exact_mod_cast hD1
    push_cast at this; linarith only [this]
  have hk : (0 : ℤ) ≤ ((ip - 2048 : ℕ) : ℤ) := by positivity
  have hc : c = (Dv : ℝ) / 2 ^ 129 * 2 ^ (((ip - 2048 : ℕ) : ℤ)) := by
    rw [hcd, show ((ip : ℤ) - 2048 - 128) = ((ip - 2048 : ℕ) : ℤ) - 128 by push_cast [hip1]; ring,
      zpow_sub₀ (by norm_num)]
    norm_num; field_simp; ring
  -- `c` within `2^-118·s` of `s`
  have hE0 : 0 < (2 : ℝ) ^ X := Mathri.Real.two_rpow_pos X
  have hF0 : 0 < (2 : ℝ) ^ (-X) := Mathri.Real.two_rpow_pos (-X)
  have hFE : (2 : ℝ) ^ (-X) ≤ 2 ^ X := Mathri.Real.two_rpow_le (by linarith only [hX0])
  have hs0 : 0 ≤ s := by rw [hsd]; linarith only [hFE]
  have hEhi := two_rpow_hi1025 hX1
  have hc1 : c ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 53) := by
    have := (abs_le.1 herr).2
    have hs1 : s ≤ 2 ^ (1024 : ℤ) * (1 - 1 / 2 ^ 47) := by rw [hsd]; linarith only [hEhi, hF0]
    have hz : (0 : ℝ) < 2 ^ (1024 : ℤ) := by positivity
    linarith only [this, hs1, hs0, hz]
  obtain ⟨fr, vr⟩ := shCR_scaleRN flb vlb hT1 hk hc hc1
  rw [shAccB_word _ _ (Mathri.Atan.arcOut_lt hV1 hV2 false)] at fr vr
  have hw : shAccBW D Yp Yn = (Mathri.Atan.arcOut (Dv * 2 ^ 61) false + (ip - 2048) * 2 ^ 52) % 2 ^ 64 :=
    rfl
  rw [hw]
  exact ⟨fr, by rw [vr]; exact round_eq_of_tmd64 (by positivity) htmd herr⟩

end Mathri.Sinh
