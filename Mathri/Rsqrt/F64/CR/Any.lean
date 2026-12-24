/-
The FMA-free `mathri_rsqrt_cr` as a program within one ulp of `1/√x` in every rounding mode (`any`): what the
`_pN` tiers of `rsqrt` run outside round-to-nearest (`Mathri.AltMode64`), on every finite input
(`finBound`, the word of `+∞`).
-/
module

public import Mathri.Rsqrt.F64.CR.Spec
public import Mathri.Rsqrt.F64.Shell
public import Mathri.Promise.Alt64
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Ovf
import Mathri.F64.EFT
import Mathri.F64.EndsX

@[expose] public section

namespace Mathri.Rsqrt.F64.CR.Any

open Mathri Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The word of `+∞`: `alt64Cond finBound x` holds on the finite `x`. -/
def finBound : BitVec 64 := 0x7ff0000000000000#64

/-- The condition holds exactly on the finite `x`. -/
theorem cond_iff (x : Binary64) : alt64Cond finBound x ↔ Fin64 x := by
  unfold alt64Cond
  rw [word64_abs_toNat, show finBound.toNat = 0x7ff0000000000000 from rfl]
  have h := fin_iff_word64 x
  have := toNatBits_lt64 x
  change _ ↔ ExecFloat.Binary.isFinite x = true
  rw [h]
  omega

/-- Rounding in any direction is within one ulp. -/
theorem roundAt_err_ulp (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ ulp z := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ z

private theorem rmax (m : Mode) : Model.roundAt fmt ((2 : ℝ) ^ (537 : ℤ)) m = 2 ^ (537 : ℤ) :=
  Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 ⟨1, 537, by norm_num, by norm_num, by norm_num⟩) m

private theorem rmin (m : Mode) : Model.roundAt fmt ((2 : ℝ) ^ (-512 : ℤ)) m = 2 ^ (-512 : ℤ) :=
  Model.roundAt_of_genericFormat fmt ((onGrid_iff _).2 ⟨1, -512, by norm_num, by norm_num, by norm_num⟩) m

/-- **A rounding in any mode of `v ∈ [2^-512, 2^537]`** is a finite binary64 within one ulp of `v`. -/
theorem isRound_close (m : Mode) {v : ℝ} {y : Binary64} (h : IsRound m v y)
    (h1 : (2 : ℝ) ^ (-512 : ℤ) ≤ v) (h2 : v ≤ 2 ^ (537 : ℤ)) :
    Fin64 y ∧ |val y - v| ≤ ulp v := by
  have r1 : Model.roundAt fmt v m ≤ 2 ^ (537 : ℤ) := rmax m ▸ Model.roundAt_mono fmt h2 m
  have r2 : 2 ^ (-512 : ℤ) ≤ Model.roundAt fmt v m := rmin m ▸ Model.roundAt_mono fmt h1 m
  have hmax : (2 : ℝ) ^ (537 : ℤ) ≤ maxR := by
    have := max_lt_two_1024
    rw [maxR, posMax_eq]; norm_num
  have hpos : (0 : ℝ) < 2 ^ (-512 : ℤ) := two_zpow_pos _
  have hr : |Model.roundAt fmt v m| ≤ maxR := by
    rw [abs_of_pos (lt_of_lt_of_le hpos r2)]; exact r1.trans hmax
  unfold IsRound at h
  rw [ite_eq_left hr] at h
  obtain ⟨hf, hy, -⟩ := h
  exact ⟨hf, by rw [hy]; exact roundAt_err_ulp m v⟩

/-- **The FMA-free `mathri_rsqrt_cr` is within one ulp of `1/√x` in every mode.** -/
theorem any (m : Mode) : RsqrtSpec64 (Mathri.Rsqrt.F64.fn.runM m) 0 := by
  obtain ⟨h1, h2⟩ := Mathri.Rsqrt.F64.fn_spec m
  refine ⟨fun x hx hpos => ?_, h2⟩
  obtain ⟨hr1, hr2⟩ := rsqrt_range hx hpos
  obtain ⟨hf, he⟩ := isRound_close m (h1 x hx hpos) hr1 hr2
  exact ⟨hf, by rw [zpow_zero, one_mul]; exact he⟩

private theorem fin_zero : Fin64 zero64 := by unfold zero64 Fin64; decide
private theorem fin_nzero : Fin64 Mathri.Rsqrt.nzero64 := by unfold Mathri.Rsqrt.nzero64 Fin64; decide
private theorem nfin_inf : ¬ Fin64 inf64 := by unfold inf64 Fin64; decide
private theorem nfin_ninf : ¬ Fin64 ninf64 := by unfold ninf64 Fin64; decide

/-- **A tier within `2^p` ulp, `p ≥ 0`, in every mode of C**: `f` in round-to-nearest, and outside
it `g` on the finite inputs (`Mathri.AltMode64` with the bound `finBound`), `g` being within an
ulp in every mode. -/
theorem alt_spec {f g : Mathri.IR.Fn1D} {p : ℤ} (hp : 0 ≤ p) (hf : RsqrtSpec64 f.run p)
    (hg : ∀ m : Mode, RsqrtSpec64 (g.runM m) 0) (m : Mode) :
    RsqrtSpec64 (f.runAlt64 g finBound m) p := by
  by_cases hn : m = .nearest
  · have e : f.runAlt64 g finBound m = f.run := by
      funext x; unfold Mathri.IR.Fn1D.runAlt64; rw [ite_eq_right_iff.2 (fun h => absurd hn h.1)]
    rw [e]; exact hf
  have hfin : ∀ x, Fin64 x → f.runAlt64 g finBound m x = g.runM m x := fun x hx => by
    unfold Mathri.IR.Fn1D.runAlt64; rw [ite_eq_left_iff.2 (fun h => absurd ⟨hn, (cond_iff x).2 hx⟩ h)]
  have hnf : ∀ x, ¬ Fin64 x → f.runAlt64 g finBound m x = f.run x := fun x hx => by
    unfold Mathri.IR.Fn1D.runAlt64
    rw [ite_eq_right_iff.2 (fun h => absurd ((cond_iff x).1 h.2) hx)]
  obtain ⟨hf1, e1, e2, e3, e4, e5, e6⟩ := hf
  obtain ⟨hg1, g1, g2, g3, g4, g5, g6⟩ := hg m
  refine ⟨fun x hx hpos => ?_, ?_, ?_, ?_, fun x hx hneg => ?_, ?_, fun x hx => ?_⟩
  · rw [hfin x hx]
    obtain ⟨hf', he⟩ := hg1 x hx hpos
    refine ⟨hf', he.trans ?_⟩
    have h0 : 0 ≤ ulp (rsqrtR (val x)) :=
      le_trans (mul_nonneg (by positivity) (abs_nonneg _)) (ulp_ge _)
    have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp
    nlinarith only [h0, h1]
  · rw [hfin _ fin_zero]; exact g1
  · rw [hfin _ fin_nzero]; exact g2
  · rw [hnf _ nfin_inf]; exact e3
  · rw [hfin x hx]; exact g4 x hx hneg
  · rw [hnf _ nfin_ninf]; exact e5
  · rw [hnf x (fun h => by
      have := Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx
      exact Bool.false_ne_true (this.symm.trans h))]
    exact e6 x hx

end Mathri.Rsqrt.F64.CR.Any
