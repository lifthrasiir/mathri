/-
**Ziv's test of `powf_cr`**: with `E` within `2^-41·R` of `R = |x|^y ∈ [2^-160, 2^129]`, the
binary64 products `E·(1 - 2^-40)` and `E·(1 + 2^-40)` lie below and above `R`, so their binary32
roundings `lo`, `hi` enclose `RN(R)`: when their words agree, `hi` is `RN(R)` (`pw_ziv`), a word
below `2^31`.
-/
module

public import Mathri.Pow.F32.P0.Spec
import Mathri.Pow.F32.CR.ZivW

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1 - 2^-40` and `1 + 2^-40` in binary64. -/
def wPlo : Nat := 0x3fefffffffffe000
def wPhi : Nat := 0x3ff0000000001000

private theorem wPlo_spec : Fin64 (f64w wPlo) ∧ val (f64w wPlo) = 1 - 1 / 2 ^ 40 := by
  obtain ⟨f, v⟩ := of_decodes (w := wPlo) (q := 1099511627775 / 1099511627776) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem wPhi_spec : Fin64 (f64w wPhi) ∧ val (f64w wPhi) = 1 + 1 / 2 ^ 40 := by
  obtain ⟨f, v⟩ := of_decodes (w := wPhi) (q := 1099511627777 / 1099511627776) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

/-- **Ziv's test passes**: `hi` is `RN(R)`, a word below `2^31`. -/
theorem pw_ziv {e : Binary64} (hef : Fin64 e) {R : ℝ} (hR0 : 1 / 2 ^ 160 ≤ R) (hR1 : R ≤ 2 ^ 129)
    (he : |val e - R| ≤ 1 / 2 ^ 41 * R)
    (h : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (e * f64w wPhi))) =
      BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (rndF (e * f64w wPlo)))) :
    ExecFloat.Binary.toNatBits (rndF (e * f64w wPhi)) < 2 ^ 31 ∧
      RN32 (rndF (e * f64w wPhi)) R := by
  obtain ⟨fL, vL⟩ := wPlo_spec
  obtain ⟨fH, vH⟩ := wPhi_spec
  exact pw_zivW hef (δ := 1 / 2 ^ 40) (by norm_num) (by norm_num) fL vL fH vH hR0 hR1
    (by rw [show 1 / 2 ^ 40 / 2 * R = 1 / 2 ^ 41 * R by ring]; exact he) h

end Mathri.Pow
