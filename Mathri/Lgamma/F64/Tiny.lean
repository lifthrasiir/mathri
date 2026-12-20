/-
The binary64 `lgamma` on `0 < |x| < 2^-56`: `-log |x|` (`lnK`), since
`|log |Γ(x)| + log |x|| = |log Γ(1 + x)| ≤ 4|x|` (`tiny_real`, from the convexity of `log Γ`).
-/
module

public import Mathri.Lgamma.F64.LnK
public import Mathri.Lgamma.Spec
public import Mathri.Pow.F64.Fn
import Mathri.Lgamma.F64.Convex
import Mathri.F64.Abs
import Mathri.F64.Word
import Mathri.F64.EFT
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Pow (ofW64 word64)

set_option exponentiation.threshold 2000

/-- `|x|`, from its word. -/
noncomputable def absX (x : Binary64) : Binary64 := ofW64 (word64 x &&& 0x7fffffffffffffff#64)

theorem absX_spec {x : Binary64} (fx : Fin64 x) : Fin64 (absX x) ∧ val (absX x) = |val x| := by
  have e : absX x = ExecFloat.Binary.abs x := by
    unfold absX ofW64 word64; rw [word64_abs_toNat, ← abs_eq_word]
  rw [e]; exact ⟨abs_fin fx, val_abs fx⟩

/-- `-log |x|`. -/
noncomputable def lgTiny (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 :=
  let m := lnK nf L (absX x)
  (-m.1) + (-m.2)

/-- `log Γ(1 + x)` within `4|x|` of `0`, for `|x| ≤ 1/2`. -/
theorem lgam1_small {x : ℝ} (h : |x| ≤ 1 / 2) : |lgam (1 + x)| ≤ 4 * |x| := by
  have hc := lgam_convex_pos
  have l1 : lgam 1 = 0 := by simp [lgam]
  have l2 : lgam 2 = 0 := by simp [lgam]
  have lh : lgam (1 / 2) ≤ 2 := by
    unfold lgam
    rw [Real.Gamma_one_half_eq, abs_of_pos (Real.sqrt_pos.2 Real.pi_pos)]
    have := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 Real.pi_pos)
    have hs : Real.sqrt Real.pi ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; have := Real.pi_lt_d2; linarith only [this]
    linarith only [this, hs]
  have hx := abs_le.1 h
  have m1 : (1 : ℝ) ∈ Set.Ioi 0 := by simp
  have m2 : (2 : ℝ) ∈ Set.Ioi 0 := by simp only [Set.mem_Ioi]; norm_num
  have mh : (1 / 2 : ℝ) ∈ Set.Ioi 0 := by simp only [Set.mem_Ioi]; norm_num
  have mx : 1 + x ∈ Set.Ioi 0 := by simp only [Set.mem_Ioi]; linarith only [hx.1]
  rcases le_or_gt 0 x with h0 | h0
  · rw [abs_of_nonneg h0]
    have up : lgam (1 + x) ≤ 0 := by
      have := lgam_le_seg hc m1 m2 (x := 1 + x) (by linarith only [h0]) (by linarith only [hx.2])
      rw [l1, l2, max_self] at this; exact this
    rcases eq_or_lt_of_le h0 with h00 | hp
    · rw [← h00, add_zero, l1]; simp
    have hp' : 0 < x + 1 / 2 := by linarith only [hp]
    have key := hc.2 mh mx (show (0 : ℝ) ≤ x / (x + 1 / 2) by positivity)
      (show (0 : ℝ) ≤ (1 / 2) / (x + 1 / 2) by positivity) (by field_simp)
    have e : (x / (x + 1 / 2)) • (1 / 2 : ℝ) + ((1 / 2) / (x + 1 / 2)) • (1 + x) = 1 := by
      simp only [smul_eq_mul]; field_simp; ring
    rw [e, l1] at key
    simp only [smul_eq_mul] at key
    have k2 : 0 ≤ x * lgam (1 / 2) + 1 / 2 * lgam (1 + x) := by
      have := mul_le_mul_of_nonneg_left key hp'.le
      rw [mul_zero] at this
      have e2 : (x + 1 / 2) * (x / (x + 1 / 2) * lgam (1 / 2) + 1 / 2 / (x + 1 / 2) * lgam (1 + x)) =
          x * lgam (1 / 2) + 1 / 2 * lgam (1 + x) := by field_simp
      linarith only [this, e2]
    have k3 : x * lgam (1 / 2) ≤ x * 2 := mul_le_mul_of_nonneg_left lh h0
    rw [abs_of_nonpos up]; linarith only [k2, k3, h0]
  · rw [abs_of_neg h0]
    have lo : 0 ≤ lgam (1 + x) := by
      have := lgam_ge_left hc mx m2 (a := 1) (by linarith only [h0]) (by norm_num) (by rw [l1, l2])
      rw [l1] at this; exact this
    have key := hc.2 mh m1 (show (0 : ℝ) ≤ -2 * x by linarith only [h0])
      (show (0 : ℝ) ≤ 1 + 2 * x by linarith only [hx.1]) (by ring)
    have e : (-2 * x) • (1 / 2 : ℝ) + (1 + 2 * x) • (1 : ℝ) = 1 + x := by
      simp only [smul_eq_mul]; ring
    rw [e, l1] at key
    simp only [smul_eq_mul, mul_zero, add_zero] at key
    have k3 : -2 * x * lgam (1 / 2) ≤ -2 * x * 2 := mul_le_mul_of_nonneg_left lh (by linarith only [h0])
    rw [abs_of_nonneg lo]; linarith only [key, k3]

/-- `|log |Γ(x)| + log |x|| ≤ 4|x|` for `0 < |x| ≤ 1/2`. -/
theorem tiny_real {x : ℝ} (h0 : x ≠ 0) (h : |x| ≤ 1 / 2) : |lgam x + Real.log (|x|)| ≤ 4 * |x| := by
  have hx := abs_le.1 h
  have hG := Real.Gamma_pos_of_pos (by linarith only [hx.1] : (0 : ℝ) < 1 + x)
  have e1 : Real.Gamma (1 + x) = x * Real.Gamma x := by rw [add_comm]; exact Real.Gamma_add_one h0
  have e : lgam x + Real.log (|x|) = lgam (1 + x) := by
    unfold lgam
    rw [e1, abs_mul, Real.log_mul (abs_ne_zero.2 h0) (by
      intro hz; rw [abs_eq_zero] at hz; rw [hz, mul_zero] at e1; linarith only [e1, hG])]
    ring
  rw [e]; exact lgam1_small h

/-- **Tiny inputs**: `lgTiny` is faithful on `0 < |x| < 2^-56`. -/
theorem lgTiny_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h0 : val x ≠ 0) (h : |val x| < 1 / 2 ^ 56) :
    Fin64 (lgTiny nf L x) ∧ |val (lgTiny nf L x) - lgam (val x)| ≤ ulp (lgam (val x)) := by
  obtain ⟨fa, va⟩ := absX_spec fx
  have ha0 : 0 < val (absX x) := by rw [va]; exact abs_pos.2 h0
  obtain ⟨-, hhi⟩ := pos_range fa ha0
  obtain ⟨hlo, -⟩ := pos_range fa ha0
  obtain ⟨fH, fLo, e, bLo, bH, -⟩ := lnK_spec nf hL fa ha0 (by
    rw [va]; intro h1; rw [h1] at h; norm_num at h)
  rw [va] at e bLo bH hlo
  set Lx := Real.log |val x| with hLx
  have hax : 0 < |val x| := abs_pos.2 h0
  -- `-745 ≤ log |x| ≤ -38`
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hL1 : Lx ≤ -38 := by
    have : Lx ≤ Real.log (1 / 2 ^ 56) := Real.log_le_log hax h.le
    rw [one_div, Real.log_inv, Real.log_pow] at this
    norm_num at this hl2 ⊢; linarith only [this, hl2]
  have hL2 : -746 ≤ Lx := by
    have : Real.log (2 ^ (-1074 : ℤ)) ≤ Lx := Real.log_le_log (two_zpow_pos _) hlo
    rw [Real.log_zpow] at this
    norm_num at this hl2' ⊢; linarith only [this, hl2']
  have hT := tiny_real h0 (h.le.trans (by norm_num))
  have hFn : |Lx| = -Lx := abs_of_neg (by linarith only [hL1])
  rw [hFn] at e bLo bH
  set F := lgam (val x) with hF
  have hT' := abs_le.1 hT
  have hFp : 37 ≤ F := by linarith only [hT'.1, hL1, h, hax]
  have fnH := neg_fin fH
  have fnL := neg_fin fLo
  have vnH := val_neg fH
  have vnL := val_neg fLo
  unfold lgTiny
  dsimp only
  refine fin_rn fnH fnL ?_ ?_
  · rw [vnH, vnL, abs_neg, abs_neg]; linarith only [bLo, bH, hL2]
  · rw [vnH, vnL, abs_of_pos (by linarith only [hFp] : (0 : ℝ) < F)]
    have e' := abs_le.1 e
    rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, hT'.1, hT'.2, h, hax, hL1, hFp]

end Mathri.Lgamma
