/-
`mathri_lambertwm1f_p0`: the binary32 `W₋₁` within one ulp, with no axiom and no FMA (the same program in
both ladders): the binary64 parts of `Mathri.Special.Lambertw0.F32.Val`, rounded once.
-/
module

public import Mathri.Special.Lambertw0.F32.Fn
public import Mathri.Special.Lambertwm1.Spec
import Mathri.Special.Lambertw0.F32.Val
import Mathri.Special.Erfinv.F64.Cast
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Bits
import Mathri.F64.Bits
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Lambertwm1.F32.P0.Gen

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv Mathri.Special.Lambertw0 FloatLib.Floats FloatLib.Numerics

/-- The model. -/
def F (x : Binary32) : Binary32 := wm1F Lambertw0.F32.Data.TM Lambertw0.F32.Data.TT Lambertw0.F32.Data.S x

theorem F_close {x : Binary32} (fx : F32.Fin32 x) (hx : -(Real.exp 1)⁻¹ ≤ F32.val x) (h0 : F32.val x < 0) :
    F32.Fin32 (F x) ∧
      |F32.val (F x) - lambertWm1 (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (lambertWm1 (F32.val x)) := by
  obtain ⟨hW1, hWe⟩ := lambertWm1_spec hx h0
  have hdom := (word_dom fx).1 hx
  have hw := F32.bits32_lt x
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x fx
  have hsg : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
    by_contra k; linarith only [s1 (not_le.1 k), h0]
  have hnz : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun k => h0.ne (s4 k)
  have hleast := ge_least fx hnz
  obtain ⟨fd, vd⟩ := ext_spec fx
  obtain ⟨br1, br2⟩ := branch_words fx hsg
  generalize hv : F32.val x = v at *
  generalize lambertWm1 v = W at *
  generalize hd : extF x = d at *
  obtain ⟨-, wl⟩ := neg_log h0 hWe
  have hlow : -(1035 / 10) ≤ Real.log (-v) := by
    rw [abs_of_neg h0] at hleast
    have h := Real.log_le_log (by positivity) hleast
    rw [Real.log_zpow] at h; push_cast at h
    linarith only [h, Real.log_two_lt_d9]
  -- the size of `W`
  have w1 : 1 ≤ -W := by linarith only [hW1]
  have w2 : |W| ≤ 200 := by
    have e : Real.log (-W) = Real.log (-W / 4) + 2 * Real.log 2 := by
      rw [show -W = -W / 4 * 2 ^ 2 by ring, Real.log_mul (by linarith only [w1]) (by norm_num), Real.log_pow]
      push_cast; ring_nf
    have := Real.log_le_sub_one_of_pos (by linarith only [w1] : 0 < -W / 4)
    rw [abs_of_nonpos (by linarith only [w1])]
    linarith only [this, e, wl, hlow, Real.log_two_lt_d9]
  have w3 : 1 / 10 ≤ |-W| := by rw [abs_of_nonneg (by linarith only [w1])]; linarith only [w1]
  have fin : ∀ z, Fin64 z ∧ |val z - -W| ≤ 3 / 2 ^ 31 →
      F32.Fin32 (rndF (-z)) ∧ |F32.val (rndF (-z)) - W| ≤ 2 ^ (0 : ℤ) * F32.ulp W := fun z h => by
    have := (relOK_of_abs h.1 w3 h.2).neg
    rw [neg_neg] at this
    exact this.close w2
  unfold F wm1F
  simp only [hd]
  split_ifs with c1 c2 c3 c4
  · -- the logarithm
    have a := le_of_word fx (c := 0x3e400000) (by norm_num) (by omega)
    rw [hv, wordAbs_316, abs_of_neg h0] at a
    have vn : val (-d) = -v := by rw [val_neg fd, vd]
    have hl : Real.log (-v) ≤ -(1635 / 1000) := by
      have h := Real.log_le_log (by linarith only [h0]) a
      have e : Real.log (3 / 16) = Real.log (3 / 4) - 2 * Real.log 2 := by
        rw [show (3 : ℝ) / 16 = 3 / 4 / 2 ^ 2 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]
        push_cast; ring
      have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
      linarith only [h, e, h2, Real.log_two_gt_d9]
    exact fin _ (log_row_m (neg_fin fd) (by rw [vn]; linarith only [h0]) (by rw [vn]; linarith only [hl])
      (by rw [vn]; linarith only [hlow]) w1 (by rw [vn]; exact wl))
  · obtain ⟨e1, e2, e3, -⟩ := br1 c2.1 c2.2
    exact fin _ (small_n fd (by rw [vd]; exact e1) (by rw [vd]; exact e2) (by rw [vd]; exact e3)
      (by rw [vd]; exact h0) w1 (by rw [vd]; exact wl))
  · have a := ge_of_word fx (c := 0x3e400000) (by norm_num) (by omega)
    rw [hv, wordAbs_316, abs_of_neg h0] at a
    obtain ⟨e1, e3⟩ := br2 c3.2
    exact fin _ (t_row_n fd (by rw [vd]; exact e1) (by rw [vd]; linarith only [a]) (by rw [vd]; exact e3) w1
      (by rw [vd]; exact wl))
  · omega
  · omega

theorem F_nan {x : Binary32} (h : 0xbebc5ab2 ≤ ExecFloat.Binary.toNatBits x ∨
    ExecFloat.Binary.toNatBits x < 2 ^ 31) : ExecFloat.Binary.isNaN (F x) = true := by
  have hw := F32.bits32_lt x
  unfold F wm1F
  simp only
  split_ifs <;> first | omega | exact nanV_nan

theorem F_ends : Lambertwm1Ends32 F := by
  have i0 : ExecFloat.Binary.toNatBits F32.zero32 = 0 := F32.toNatBits_ofNatBits32 _ (by norm_num)
  have i1 : ExecFloat.Binary.toNatBits F32.inf32 = 0x7f800000 := F32.toNatBits_ofNatBits32 _ (by norm_num)
  have i2 : ExecFloat.Binary.toNatBits F32.ninf32 = 0xff800000 := F32.toNatBits_ofNatBits32 _ (by norm_num)
  refine ⟨?_, F_nan (by omega), fun x fx h => ?_, F_nan (by omega), F_nan (by omega), fun x hx => ?_⟩
  · unfold F wm1F; rw [F32.toNatBits_ofNatBits32 _ (by norm_num)]; norm_num; rfl
  · rcases h with h | h
    · have := mt (word_dom fx).2 (not_le.2 h)
      exact F_nan (by omega)
    · refine F_nan (Or.inr ?_)
      by_contra k
      linarith only [(F32.val_word_sign x fx).2.1 (not_lt.1 k), h]
  · obtain ⟨a, b⟩ := word_nonfin hx
    have := F32.bits32_lt x
    exact F_nan (by omega)

/-- `mathri_lambertwm1f_p0`. -/
def p0 : CertifiedLambertwm1f where
  fn := ⟨"mathri_lambertwm1f_p0", wm1IR Lambertw0.F32.Data.TM Lambertw0.F32.Data.TT Lambertw0.F32.Data.S⟩
  p := 0
  theorem_ := "Mathri.Special.Lambertwm1.F32.P0.Gen.p0"
  sound := by
    rw [show (⟨"mathri_lambertwm1f_p0", wm1IR Lambertw0.F32.Data.TM Lambertw0.F32.Data.TT
      Lambertw0.F32.Data.S⟩ : Fn1).run = F from funext fun x => wm1IR_run _ _ _ _ x]
    exact ⟨fun _ fx h h0 => F_close fx h h0, F_ends⟩

end Mathri.Special.Lambertwm1.F32.P0.Gen
