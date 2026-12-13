/-
Words of the binary64 `atan`, `asin` and `acos` (`Mathri.Atan.atan64F`, …): the word
`absW x` of `|x|` and its value, the sign step `a64Sgn`, the thresholds the branches compare
`|x|`'s word with, NaNs and zeros, and the constants `π/2` and `π` as double-doubles.
-/
module

public import Mathri.Atan.F64.Kernel
public import Mathri.F64.Scale
public import Mathri.F64.Sign
public import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## Words and the sign -/

/-! ## `|x|` -/

/-! ## Comparisons -/

theorem sp64_wa_huge : wordAbs 0x4350000000000000 = 2 ^ 54 := by unfold wordAbs; norm_num
theorem sp64_wa_at : wordAbs 0x3e40000000000000 = 1 / 2 ^ 27 := by unfold wordAbs; norm_num
theorem sp64_wa_as : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by unfold wordAbs; norm_num
theorem sp64_wa_ac : wordAbs 0x3c80000000000000 = 1 / 2 ^ 55 := by unfold wordAbs; norm_num
/-- `A1`, the value of `wISq2` (`RN(1/√2)`), and `A0`, the binary64 below it. -/
theorem sp64_wa_isq : wordAbs wISq2 = 6369051672525773 / 2 ^ 53 := by unfold wordAbs wISq2; norm_num
theorem sp64_wa_isq1 : wordAbs (wISq2 - 1) = 1592262918131443 / 2 ^ 51 := by
  unfold wordAbs wISq2; norm_num

/-- A word below `1`'s plus one is a finite value in `[-1, 1]`. -/
theorem sp64_dom {x : Binary64} (h : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 + 1) :
    Fin64 x ∧ |val x| ≤ 1 := by
  have hx : Fin64 x := by
    show ExecFloat.Binary.isFinite x = true
    rw [fin_iff_word64]; unfold wOne64 at h; have := toNatBits_lt64 x; omega
  refine ⟨hx, ?_⟩
  obtain ⟨h1, h2, -⟩ := word_cmp hx (c := wOne64) (by unfold wOne64; norm_num)
  rw [sp64_wa_one] at h1 h2
  rcases (show ExecFloat.Binary.toNatBits x % 2 ^ 63 < wOne64 ∨
    ExecFloat.Binary.toNatBits x % 2 ^ 63 = wOne64 by omega) with h' | h'
  · exact (h1 h').le
  · exact (h2 h').le

/-! ## Constants -/

theorem sp64_PI2h : Fin64 (d64 wPI2h) ∧ val (d64 wPI2h) = 884279719003555 / 2 ^ 49 := by
  have := of_decodes (w := wPI2h) (q := 884279719003555 / 2 ^ 49) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

theorem sp64_PI2l : Fin64 (d64 wPI2l) ∧ val (d64 wPI2l) = 4967757600021511 / 2 ^ 106 := by
  have := of_decodes (w := wPI2l) (q := 4967757600021511 / 2 ^ 106) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

theorem sp64_PIh : Fin64 (d64 wPIh) ∧ val (d64 wPIh) = 884279719003555 / 2 ^ 48 := by
  have := of_decodes (w := wPIh) (q := 884279719003555 / 2 ^ 48) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

theorem sp64_PIl : Fin64 (d64 wPIl) ∧ val (d64 wPIl) = 4967757600021511 / 2 ^ 105 := by
  have := of_decodes (w := wPIl) (q := 4967757600021511 / 2 ^ 105) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; push_cast; ring⟩

/-- `PI2h + PI2l` is `π/2` to `2^-90`, `PI2h` alone to `2^-53`. -/
theorem sp64_pi2 :
    |val (d64 wPI2h) + val (d64 wPI2l) - Real.pi / 2| ≤ 1 / 2 ^ 90 ∧
      |val (d64 wPI2h) - Real.pi / 2| ≤ 1 / 2 ^ 53 := by
  rw [sp64_PI2h.2, sp64_PI2l.2]
  obtain ⟨h1, h2⟩ := Mathri.Real.pi_mem96
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h1, h2]

/-- `PIh + PIl` is `π` to `2^-90`, `PIh` alone to `2^-52`. -/
theorem sp64_pi :
    |val (d64 wPIh) + val (d64 wPIl) - Real.pi| ≤ 1 / 2 ^ 90 ∧
      |val (d64 wPIh) - Real.pi| ≤ 1 / 2 ^ 52 := by
  rw [sp64_PIh.2, sp64_PIl.2]
  obtain ⟨h1, h2⟩ := Mathri.Real.pi_mem96
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [h1, h2]

/-! The words of `±∞` and of `-RN(π/2)`. -/

theorem sp64_neg_PI2h : -(d64 wPI2h) = ExecFloat.Binary.ofNatBits 0xbff921fb54442d18 := by
  rw [← sp64_xor_neg, toNatBits_ofNatBits_lt _ (by unfold wPI2h; norm_num)]
  rfl

end Mathri.Atan
