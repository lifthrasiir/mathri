/-
The outputs of the exp path of the binary64 `expm1`: `p0`'s is faithful (`emExpF_spec`), and `cr`'s
test gives `RN(e^x - 1)` or calls the accurate path of the sign of `x` (`emExpCRF_spec`).
-/
module

public import Mathri.Expm1.F64.ExpPath
public import Mathri.Expm1.F64.Ziv
import Mathri.F64.EFT
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **`p0`'s exp path is faithful.** -/
theorem emExpF_spec {ker : Mathri.Exp2.Ker64} {x : Binary64} (hx : Fin64 x)
    (hK : Mathri.Exp2.E64KerOK (val x / Real.log 2) (ker x)) (ha : 1 / 16 ≤ |val x|)
    (hlo : -emLoT < val x) (hhi : val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2) :
    Fin64 (emExpF ker x) ∧
      |val (emExpF ker x) - (Real.exp (val x) - 1)| ≤ ulp (Real.exp (val x) - 1) := by
  obtain ⟨ie, Y, hk, hie, ⟨δ, fs, fl, -, hd, hm, hw0, -, hl, hs⟩, hwY, hY1, hYt, hYE⟩ :=
    emExpP_spec hx hK ha hlo hhi
  unfold emExpF
  simp only
  rw [hk]
  have fy := add_fin fs fl (le_2_1023'' (by
    have := abs_add_le (val (emExpP ker x).1) (val (emExpP ker x).2.1)
    linarith only [this, hl, hs]))
  refine emExpOut_faithful fy hY1 hie hYt ?_ hYE
  rw [add_val fy]
  apply faithful
  have hu := ulp_ge Y
  rw [abs_of_pos (by linarith only [hY1]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have := abs_nonneg (val (emExpP ker x).2.1)
  linarith only [hd, hm, hwY, hu, hY1, this]

/-- **`cr`'s exp path**: the accurate path of the sign of `x`, or `RN(e^x - 1)`. -/
theorem emExpCRF_spec {ker : Mathri.Exp2.Ker64} {accP accN : BitVec 64 → Binary64} {x : Binary64}
    (hx : Fin64 x) (hK : Mathri.Exp2.E64KerOK (val x / Real.log 2) (ker x)) (ha : 1 / 16 ≤ |val x|)
    (hlo : -emLoT < val x) (hhi : val x ≤ (1024 - 1 / 2 ^ 45) * Real.log 2) :
    emExpCRF ker accP accN x =
        (if (wordOf x).toNat < (0x8000000000000000#64).toNat then accP (wordOf x)
          else accN (wordOf x)) ∨
      (Fin64 (emExpCRF ker accP accN x) ∧
        val (emExpCRF ker accP accN x) = Model.roundAt fmt (Real.exp (val x) - 1)) := by
  obtain ⟨ie, Y, hk, hie, ⟨δ, fs, fl, fw, hd, hm, hw0, hw1, hl, hs⟩, -, hY1, hYt, hYE⟩ :=
    emExpP_spec hx hK ha hlo hhi
  unfold emExpCRF
  simp only
  rcases emZiv_spec (fin := emFin x (emExpP ker x).2.2.2)
    (acc := fun u => if u.toNat < (0x8000000000000000#64).toNat then accP u else accN u)
    (u := wordOf x) fs fl fw hd hw0 hw1 hl hs hm with h | ⟨lb, g, v, e⟩
  · exact Or.inl h
  · right
    rw [e, hk]
    exact emExpOut_cr g hY1 hie hYt v hYE

end Mathri.Expm1
