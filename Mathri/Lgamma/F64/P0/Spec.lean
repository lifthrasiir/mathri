/-
The binary64 `lgamma_p0` keeps its promise: `lgW` is within an ulp of `log |Γ(x)|` (or `+∞` past
the largest finite value) on every input without a pole, and follows ISO C Annex F on the others
(`lgW_spec`). In round-to-nearest, no axiom.
-/
module

public import Mathri.Lgamma.F64.Fn
public import Mathri.Lgamma.Spec
public import Mathri.Log2.F64.Spec
import Mathri.Lgamma.F64.Mid
import Mathri.Lgamma.F64.Wrap
import Mathri.Lgamma.F64.Tiny
import Mathri.Lgamma.F64.Big
import Mathri.Lgamma.F64.BigSpec
import Mathri.Lgamma.F64.BigNeg
import Mathri.Pow.F64.Word
import Mathri.Pow.F64.Shell
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Big
import Mathri.F64.Word
import Mathri.F64.Class
import FloatLib.Floats.Formats.BinaryInterchange.Arithmetic.SignedSemantics.Commutation

@[expose] public section

namespace Mathri.Lgamma

open Mathri.Pow
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Tgamma (Reg w85 w184)

set_option exponentiation.threshold 2000

private theorem add_nan {x : Binary64} (hx : ExecFloat.Binary.isNaN x = true) :
    ExecFloat.Binary.isNaN (x + x) = true := by
  unfold ExecFloat.Binary.isNaN at *
  rw [ExecFloat.Binary.toModel_hAdd]
  exact Model.isNaN_add_of_isNaN (Or.inl hx) _

/-- The integer test: `yNotIntD` on the word of `|x|` tells the integers apart. -/
private theorem int_cases {x : Binary64} (fx : Fin64 x) (h0 : val x ≠ 0) :
    (yNotIntD (word64 x &&& 0x7fffffffffffffff#64) = true ∧ ∀ j : ℤ, val x ≠ j) ∨
    (yNotIntD (word64 x &&& 0x7fffffffffffffff#64) = false ∧ ∃ j : ℤ, val x = j) := by
  have hi := isInt_valD_iff fx h0 _ (ax_toNatD x)
  rw [yNotIntD_eq]
  cases h : yIntD (word64 x &&& 0x7fffffffffffffff#64)
  · refine Or.inl ⟨rfl, fun j hj => ?_⟩
    have := hi.2 ⟨j, hj⟩
    rw [h] at this; exact Bool.false_ne_true this
  · exact Or.inr ⟨rfl, hi.1 h⟩

private theorem c85 : Fin64 (f64w w85) ∧ val (f64w w85) = ((17 / 2 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

private theorem cM175 : Fin64 (f64w wM175) ∧ val (f64w wM175) = ((-35 / 2 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

private theorem c25 : Fin64 (f64w w25) ∧ val (f64w w25) = ((5 / 2 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

private theorem c184 : Fin64 (f64w w184) ∧ val (f64w w184) = ((184 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

private theorem c1015 : Fin64 (f64w w1015) ∧ val (f64w w1015) = ((2 ^ 1015 : ℚ) : ℝ) :=
  of_decodes (by decide +kernel)

private theorem cl0 {z : Binary64} {r : ℝ} (h : Fin64 z ∧ |val z - r| ≤ ulp r) : Close64 z r 0 :=
  Or.inl ⟨h.1, by rw [zpow_zero, one_mul]; exact h.2⟩

/-- `log |Γ(Y)|` passes `2^1024` from `Y = 2^1015` on. -/
theorem lg_ovf {Y : ℝ} (hY : 2 ^ 1015 ≤ Y) : 2 ^ (1024 : ℝ) ≤ lgam Y := by
  have h184 : (184 : ℝ) ≤ Y := le_trans (by norm_num) hY
  have hb := bg_stir h184
  have hl : 703 ≤ Real.log Y := by
    have h1 : Real.log (2 ^ 1015) ≤ Real.log Y := Real.log_le_log (by positivity) hY
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_gt_d9
    push_cast at h1
    linarith only [h1, h2]
  have hc0 : 0 ≤ val (f64w wBgC0) := by rw [c0_val]; positivity
  have hY1 : (1 : ℝ) ≤ Y := le_trans (by norm_num) h184
  have hT : -1 ≤ 1 / (12 * Y) - 1 / (360 * Y ^ 3) := by
    have a : 0 ≤ 1 / (12 * Y) := by positivity
    have b : 1 / (360 * Y ^ 3) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have := one_le_pow₀ (n := 3) hY1
      linarith only [this]
    linarith only [a, b]
  have hm : (Y - 1 / 2) * 703 ≤ (Y - 1 / 2) * Real.log Y :=
    mul_le_mul_of_nonneg_left hl (by linarith only [hY1])
  have e : bgPhi false Y 0 = (Y - 1 / 2) * Real.log Y - Y + val (f64w wBgC0) +
      (1 / (12 * Y) - 1 / (360 * Y ^ 3)) := by
    unfold bgPhi bgS; simp only [Bool.false_eq_true, ↓reduceIte]; ring
  rw [e, abs_le] at hb
  have h2 : (2 : ℝ) ^ (1024 : ℝ) = 2 ^ 1024 := by norm_cast
  have h3 : (2 : ℝ) ^ 1024 = 2 ^ 1015 * 512 := by norm_num
  rw [h2, h3]
  linarith only [hb.2, hm, hc0, hT, hY]

private theorem zero_close {r : ℝ} (h : r = 0) : Close64 (f64w 0) r 0 := by
  subst h
  obtain ⟨fz, vz⟩ := zero_c
  have hu : 0 ≤ ulp (0 : ℝ) := by
    obtain ⟨c, -, hc, -⟩ := ulp_spec (0 : ℝ)
    exact hc ▸ (zpow_pos (by norm_num) c).le
  refine cl0 ⟨fz, ?_⟩
  rw [vz]; push_cast; rw [sub_zero, abs_zero]; exact hu

/-- From `-35/2` down. -/
private theorem negW_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h1 : val x ≤ -35 / 2) (hni : ∀ j : ℤ, val x ≠ j) :
    Close64 (lgNegW nf L x) (lgam (val x)) 0 := by
  obtain ⟨fa, va⟩ := absX_spec fx
  obtain ⟨f1, v1⟩ := c184
  push_cast at v1
  unfold lgNegW
  by_cases hb : -val x < 184
  · rw [ite_eq_left ((lt_dec fa f1).2 (by rw [va, v1, abs_of_neg (by linarith only [h1])]; exact hb))]
    exact cl0 (lgNeg_spec nf hL fx (by linarith only [h1]) hb hni)
  · rw [ite_eq_right (fun h => hb (by
      have := (lt_dec fa f1).1 h
      rwa [va, v1, abs_of_neg (by linarith only [h1])] at this))]
    exact lgBigN_spec nf hL fx (by linarith only [hb]) hni

/-- From `17/2` up to `2^1015`. -/
private theorem posW_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (h1 : 17 / 2 ≤ val x) (h2 : val x < 2 ^ 1015) :
    Close64 (lgPosW nf L x) (lgam (val x)) 0 := by
  obtain ⟨f1, v1⟩ := c184
  push_cast at v1
  unfold lgPosW
  by_cases hb : 184 < val x
  · rw [ite_eq_left ((lt_dec f1 fx).2 (by rw [v1]; exact hb))]
    exact lgBig_pos nf hL fx hb.le h2
  · rw [ite_eq_right (fun h => hb (by have := (lt_dec f1 fx).1 h; rwa [v1] at this))]
    exact cl0 (lgPos_spec nf hL fx h1 (not_lt.1 hb))

/-- **The finite inputs.** -/
theorem lgW_fin (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {x : Binary64} (fx : Fin64 x)
    (hr : Reg (val x)) : Close64 (lgW nf L x) (lgam (val x)) 0 := by
  have h0 : val x ≠ 0 := fun h => hr 0 (by rw [h]; simp)
  have hni : ∀ j : ℤ, j ≤ 0 → val x ≠ j := fun j hj h => hr j.natAbs (by
    have e' : ((j.natAbs : ℕ) : ℝ) = -(j : ℝ) := by
      rw [Nat.cast_natAbs, Int.cast_abs, abs_of_nonpos (by exact_mod_cast hj)]
    rw [h, e', neg_neg])
  have hax := ax_toNatD x
  have hfin : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
    have := sp64_fin_lt fx; omega
  unfold lgW
  by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c70000000000000
  · rw [ite_eq_left (by rw [decide_eq_true_iff, hax]; exact ht)]
    have hz : ¬ (word64 x &&& 0x7fffffffffffffff#64 = 0#64) := fun h => by
      have := congrArg BitVec.toNat h
      rw [hax] at this
      exact h0 (zero_of_magword this).2
    rw [ite_eq_right (by simpa only [decide_eq_true_iff] using hz)]
    have hs : |val x| < 1 / 2 ^ 56 := by
      have := abs_lt_of_word fx (T := 967) (by norm_num) (by omega)
      have e2 : (2 : ℝ) ^ (((967 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 56 := by norm_num
      rwa [e2] at this
    exact cl0 (lgTiny_spec nf hL fx h0 hs)
  rw [ite_eq_right (by rw [decide_eq_true_iff, hax]; exact ht),
    ite_eq_left (by rw [decide_eq_true_iff, hax]; exact hfin)]
  have h56 : 1 / 2 ^ 56 ≤ |val x| := by
    have := (le_abs_of_word fx (T := 967) (by norm_num) (by omega)).1
    have e2 : (2 : ℝ) ^ (((967 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 56 := by norm_num
    rwa [e2] at this
  obtain ⟨f85, v85⟩ := c85
  obtain ⟨fM, vM⟩ := cM175
  obtain ⟨f25, v25⟩ := c25
  obtain ⟨fz, vz⟩ := zero_c
  obtain ⟨f15, v15⟩ := c1015
  push_cast at v85 vM v25 vz v15
  by_cases h8 : val x < 17 / 2
  · rw [ite_eq_left ((lt_dec fx f85).2 (by rw [v85]; exact h8))]
    by_cases h17 : -35 / 2 < val x
    · rw [ite_eq_left ((lt_dec fM fx).2 (by rw [vM]; linarith only [h17]))]
      rcases int_cases fx h0 with ⟨hy, hnot⟩ | ⟨hy, j, hj⟩
      · rw [ite_eq_left hy]
        exact cl0 (lgMid_spec nf hL fx h56 h17 h8 hni
          ⟨fun h => hnot 1 (by rw [h]; simp), fun h => hnot 2 (by rw [h]; simp)⟩)
      · rw [ite_eq_right (by rw [hy]; decide)]
        by_cases h25 : 5 / 2 < val x
        · rw [ite_eq_left ((lt_dec f25 fx).2 (by rw [v25]; exact h25))]
          exact cl0 (lgMid_spec nf hL fx h56 h17 h8 hni
            ⟨by intro h; linarith only [h, h25], by intro h; linarith only [h, h25]⟩)
        · rw [ite_eq_right (fun h => h25 (by have := (lt_dec f25 fx).1 h; rwa [v25] at this))]
          by_cases hp : 0 < val x
          · rw [ite_eq_left ((lt_dec fz fx).2 (by rw [vz]; exact hp))]
            have a : (0 : ℝ) < j := hj ▸ hp
            have b : (j : ℝ) < 3 := by rw [← hj]; linarith only [h25]
            have a' : 0 < j := by exact_mod_cast a
            have b' : j < 3 := by exact_mod_cast b
            apply zero_close
            rw [hj]
            rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
            · simp [lgam]
            · simp [lgam]
          · exfalso
            exact hni j (by
              have : (j : ℝ) ≤ 0 := by rw [← hj]; linarith only [hp]
              exact_mod_cast this) hj
    · rw [ite_eq_right (fun h => h17 (by have := (lt_dec fM fx).1 h; rw [vM] at this; linarith only [this]))]
      rcases int_cases fx h0 with ⟨hy, hnot⟩ | ⟨hy, j, hj⟩
      · rw [ite_eq_left hy]
        exact negW_spec nf hL fx (by linarith only [h17]) hnot
      · exfalso
        exact hni j (by
          have : (j : ℝ) ≤ 0 := by rw [← hj]; linarith only [h17]
          exact_mod_cast this) hj
  · rw [ite_eq_right (fun h => h8 (by have := (lt_dec fx f85).1 h; rwa [v85] at this))]
    by_cases h15 : val x < 2 ^ 1015
    · rw [ite_eq_left ((lt_dec fx f15).2 (by rw [v15]; exact h15))]
      exact posW_spec nf hL fx (not_lt.1 h8) h15
    · rw [ite_eq_right (fun h => h15 (by have := (lt_dec fx f15).1 h; rwa [v15] at this))]
      exact close64_inf (lg_ovf (not_lt.1 h15))

set_option maxRecDepth 100000 in
/-- **`lgamma_p0`**: within an ulp of `log |Γ(x)|`, and the ends of ISO C Annex F. -/
theorem lgW_spec (nf : Bool) {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) :
    LgammaSpec64 (lgW nf L) 0 := by
  refine ⟨fun x fx hr => lgW_fin nf hL fx hr, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    have hw := sp64_nan_word hx
    have hax := ax_toNatD x
    have k1 : (0x3c70000000000000#64).toNat = 0x3c70000000000000 := rfl
    have k2 : (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 := rfl
    unfold lgW
    rw [ite_eq_right (by rw [decide_eq_true_iff, hax, k1]; omega),
      ite_eq_right (by rw [decide_eq_true_iff, hax, k2]; omega)]
    have hne : ¬ (word64 x &&& 0x7fffffffffffffff#64 = 0x7ff0000000000000#64) := fun h => by
      have := congrArg BitVec.toNat h
      rw [hax] at this
      omega
    rw [ite_eq_right (by simpa only [decide_eq_true_iff] using hne)]
    exact add_nan hx
  · unfold lgW
    rw [ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]
    rfl
  · unfold lgW
    rw [ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel)]
    rfl
  · unfold lgW
    rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
      ite_eq_left (by decide +kernel)]
    rfl
  · unfold lgW
    rw [ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
      ite_eq_left (by decide +kernel)]
    rfl
  · unfold lgW
    rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel),
      ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel),
      ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
      ite_eq_left (by decide +kernel)]
  · unfold lgW
    rw [ite_eq_right (by decide +kernel), ite_eq_left (by decide +kernel),
      ite_eq_left (by decide +kernel), ite_eq_left (by decide +kernel),
      ite_eq_right (by decide +kernel), ite_eq_right (by decide +kernel),
      ite_eq_left (by decide +kernel)]
  · intro x fx n hn hv
    have h1 : (1 : ℝ) ≤ |val x| := by
      rw [hv, abs_neg, Nat.abs_cast]; exact_mod_cast hn
    have hneg : val x < 0 := by
      rw [hv]; have : (0 : ℝ) < n := by exact_mod_cast hn
      linarith only [this]
    have h0 : val x ≠ 0 := hneg.ne
    have hax := ax_toNatD x
    have ht : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c70000000000000 := fun h => by
      have := abs_lt_of_word fx (T := 967) (by norm_num) (by omega)
      have e2 : (2 : ℝ) ^ (((967 : ℕ) : ℤ) - 1023) = 1 / 2 ^ 56 := by norm_num
      rw [e2] at this
      linarith only [this, h1]
    have hfin : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
      have := sp64_fin_lt fx; omega
    have hy : yNotIntD (word64 x &&& 0x7fffffffffffffff#64) = false := by
      rcases int_cases fx h0 with ⟨-, hnot⟩ | ⟨hy, -⟩
      · exact absurd (by rw [hv]; push_cast; ring) (hnot (-n))
      · exact hy
    obtain ⟨f85, v85⟩ := c85
    obtain ⟨f25, v25⟩ := c25
    obtain ⟨fz, vz⟩ := zero_c
    push_cast at v85 v25 vz
    unfold lgW
    rw [ite_eq_right (by rw [decide_eq_true_iff, hax]; exact ht),
      ite_eq_left (by rw [decide_eq_true_iff, hax]; exact hfin),
      ite_eq_left ((lt_dec fx f85).2 (by rw [v85]; linarith only [hneg]))]
    have hy' : ¬ (yNotIntD (word64 x &&& 0x7fffffffffffffff#64) = true) := by rw [hy]; decide
    split_ifs with h17 h25 hp
    · have := (lt_dec f25 fx).1 h25; rw [v25] at this; linarith only [this, hneg]
    · have := (lt_dec fz fx).1 hp; rw [vz] at this; linarith only [this, hneg]
    · rfl
    · rfl

end Mathri.Lgamma
