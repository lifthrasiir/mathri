/-
Accuracy of the two ends of the no-FMA exp2m1 and exp10m1 point programs.
The middle of the domain is handled by the original faithful kernel.
-/
module

public import Mathri.Expm1.F64.AnyMode.NoFma.Ends
import Mathri.Expm1.F64.AnyMode.NoFma.Spec
import Mathri.Expm1.F64.AnyMode.Spec
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Sign
import Mathri.Promise

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- Tiny inputs use a lower approximation to the slope. Beyond the exponent range,
the positive end overflows and the negative end lies within an ulp of `-1`. -/
theorem bxWideFn_spec {B : BaseNfW} {ker : BaseKer}
    {kerIR : ∀ {Γ : List Ty}, Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])}
    {lam T F bnd u q n R : ℝ} {w s : ℕ} {p : ℤ}
    (hB : BaseOK B.toBaseW ker lam T F bnd) (hS : SqOK B lam F bnd u q n)
    (hk : KerEval ker kerIR) (ha : BxSlope (d64 w) lam R p) (hp : p = 0 ∨ 2 ≤ p)
    (hs : s ≤ wTinyB.toNat) (ht : wTinyB.toNat < B.aPoly.toNat) (hb : B.aPoly.toNat < bxLimit)
    (hs0 : 2^52 ≤ s) (hsv : wordAbs s = R) (hn : 1 ≤ n) (hn' : n ≤ 2048)
    (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) :
    let y := (bxWideFn B kerIR w s p name).runM m x
    let t := Real.exp (val x * lam) - 1
    ((val x < n → Fin64 y ∧ |val y - t| ≤ 2 ^ p * ulp t) ∧ (n ≤ val x → y = inf64)) ∧
      (val x = 0 → y = x) := by
  dsimp only
  rw [bxWideFn_runM hk w s p name m x hs ht hb]
  have p0 : 0 ≤ p := by omega
  split_ifs with tiny small positive
  · have h := (abs_cmp hx hs0 hsv).1 tiny
    have hlt := (le_abs_self _).trans_lt h
    obtain ⟨e, z⟩ := bxMul_close ha hp hm hx h.le
    exact ⟨⟨fun _ => e, fun hge => by linarith only [hge, hn, hlt, ha.small]⟩, z⟩
  · obtain ⟨e, hi⟩ := bxNf_spec hB hS hm hx
    refine ⟨⟨fun h => F64.close_mono (m := 0) ?_ p0, hi⟩, bxNf_zero hB m hx⟩
    rw [zpow_zero, one_mul]
    exact e h
  · have h := (abs_cmp hx (c := bxLimit) (T := 2048) (by decide)
      (by unfold wordAbs; norm_num [bxLimit])).2 small
    rw [abs_of_nonneg ((val_word_sign x hx).1 positive)] at h
    exact ⟨⟨fun hlt => absurd (hn'.trans h) (not_le.2 hlt), fun _ => rfl⟩,
      fun z => by linarith only [z, h]⟩
  · have h := (abs_cmp hx (c := bxLimit) (T := 2048) (by decide)
      (by unfold wordAbs; norm_num [bxLimit])).2 small
    rw [abs_of_nonpos ((val_word_sign x hx).2.1 (not_lt.1 positive))] at h
    have h40 : val x * lam ≤ -40 := by
      have := mul_le_mul_of_nonneg_right (show val x ≤ -2048 by linarith only [h])
        (show 0 ≤ lam by linarith only [hB.lam_lo])
      linarith only [this, hB.lam_lo]
    have e := farNf_spec .down h40
    rw [show emNfFar .down = d64 wMOne from by decide +kernel] at e
    refine ⟨⟨fun _ => F64.close_mono (m := 0) ?_ p0,
      fun hge => by linarith only [hge, hn, h]⟩, fun z => by linarith only [z, h]⟩
    rw [zpow_zero, one_mul]
    exact ⟨e.1, e.2.2⟩

end Mathri.Expm1
