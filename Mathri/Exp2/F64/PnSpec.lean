/-
The promises of the `pN` tiers of the binary64 `exp2` (`Mathri.Exp2.pn2Fn`), given a faithful slow path:
`p1` (`pn2_p1`) and `p4` (`pn2_p4`), on the fast path of `Mathri.Exp2.F64.PnErr`. No axiom.
-/
module

public import Mathri.Exp2.F64.PnErr
public import Mathri.Exp2.Spec
import Mathri.Exp2.F64.CR.Quick
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The whole functions -/

private theorem wordAbs_quick : wordAbs wQuickHi.toNat = 900 := by
  change wordAbs 0x408c200000000000 = 900
  unfold wordAbs; norm_num

/-- A fast path within `2^p` ulp on `|x| < 900`, `p ≥ 0`, and a faithful slow path. -/
private theorem pn2_shell {fast : Binary64 → Binary64} {slow : Binary64 → Binary64} {p : ℕ}
    (hS : Exp2Spec64 slow 0)
    (hF : ∀ x : Binary64, Fin64 x → |val x| < 900 →
      Fin64 (fast x) ∧ |val (fast x) - (2 : ℝ) ^ val x| ≤ 2 ^ (p : ℤ) * ulp ((2 : ℝ) ^ val x)) :
    Exp2Spec64 (pnShellF wQuickHi fast slow) p := by
  obtain ⟨hp0, hhi, hlo, hnan, hinf, hninf⟩ := hS
  have hslow : ∀ x : Binary64, (Fin64 x → 900 ≤ |val x|) → pnShellF wQuickHi fast slow x = slow x :=
    fun x hx => pnShell_slow (by decide) (by decide) wordAbs_quick _ _ hx
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · rcases pnShell_or (by decide) (by decide) wordAbs_quick fast slow x with ⟨-, hxa, he⟩ | he
    · rw [he]; exact hF x hx hxa
    · rw [he]
      obtain ⟨hf, hb⟩ := hp0 x hx h1024
      refine ⟨hf, hb.trans ?_⟩
      have hu := (mul_nonneg (by positivity) (abs_nonneg _)).trans (ulp_ge ((2 : ℝ) ^ val x))
      refine mul_le_mul_of_nonneg_right ?_ hu
      rw [zpow_zero, zpow_natCast]; exact one_le_pow₀ (by norm_num)
  · rw [hslow x (fun _ => le_abs.2 (.inl (by linarith only [h])))]; exact hhi x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by linarith only [h])))]; exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

variable {W : QuickWords} {T : List (BitVec 64)} {lo hi B c1 c2 c3 c4 : ℚ} {slow : Fn1D}

/-- **`p1`**: degree 4 without the tail. -/
theorem pn2_p1 (f : Bool) (hI : PnInst true W T lo hi (1 / 1024) B c1 c2 c3 c4) (hL : Real.log 2 ∈ Set.Icc (lo : ℝ) hi)
    (hhi : hi ≤ 6931472 / 10000000) (hc1 : |c1| ≤ 7 / 10) (hB : B ≤ 100 / 2 ^ 63) (hS : Exp2Spec64 slow.run 0)
    (slowName name : String) :
    Exp2Spec64 (pn2Fn f false true W T slow slowName name).run 1 := by
  rw [show (pn2Fn f false true W T slow slowName name).run = _ from
    funext (pn2Fn_run f false true W T slow slowName name)]
  have hB' : (B : ℝ) ≤ 100 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  exact pn2_shell (p := 1) hS fun x hx hxa => pnEnd_p1 (δ := 240)
    (pn2F_V f false hI hL hhi hc1 (by linarith only [hB']) (by norm_num) hx hxa) (by norm_num)

/-- **`p4`**: degree 3 without the tail. -/
theorem pn2_p4 (f : Bool) (hI : PnInst false W T lo hi (1 / 1024) B c1 c2 c3 c4) (hL : Real.log 2 ∈ Set.Icc (lo : ℝ) hi)
    (hhi : hi ≤ 6931472 / 10000000) (hc1 : |c1| ≤ 7 / 10) (hB : B ≤ 14000 / 2 ^ 63) (hS : Exp2Spec64 slow.run 0)
    (slowName name : String) :
    Exp2Spec64 (pn2Fn f false false W T slow slowName name).run 4 := by
  rw [show (pn2Fn f false false W T slow slowName name).run = _ from
    funext (pn2Fn_run f false false W T slow slowName name)]
  have hB' : (B : ℝ) ≤ 14000 / 2 ^ 63 := by
    have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this
  exact pn2_shell (p := 4) hS fun x hx hxa => pnEnd_pN (δ := 14200)
    (pn2F_V f false hI hL hhi hc1 (by linarith only [hB']) (by norm_num) hx hxa) (by norm_num)
    (by norm_num) (by norm_num)

end Mathri.Exp2
