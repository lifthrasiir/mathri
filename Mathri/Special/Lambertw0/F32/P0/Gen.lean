/-
`mathri_lambertw0f_p0`: the binary32 `W₀` within one ulp, with no axiom and no FMA (the same program in
both ladders): the binary64 parts of `Mathri.Special.Lambertw0.F32.Val`, rounded once.
-/
module

public import Mathri.Special.Lambertw0.F32.Fn
public import Mathri.Special.Lambertw0.Spec
import Mathri.Special.Lambertw0.F32.Val
import Mathri.Special.Erfinv.F64.Cast
import Mathri.F32.Cmp
import Mathri.F32.Sign
import Mathri.F32.Bits
import Mathri.F64.Bits
import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace Mathri.Special.Lambertw0.F32.P0.Gen

open Mathri.IR Mathri.F64 Mathri.Special.Erfinv Mathri.Special.Lambertw0 FloatLib.Floats FloatLib.Numerics

/-- The model. -/
def F (x : Binary32) : Binary32 :=
  w0F Lambertw0.F32.Data.TL Lambertw0.F32.Data.TT Lambertw0.F32.Data.S Lambertw0.F32.Data.Z x

theorem F_close {x : Binary32} (fx : F32.Fin32 x) (hx : -(Real.exp 1)⁻¹ ≤ F32.val x) :
    F32.Fin32 (F x) ∧ |F32.val (F x) - lambertW0 (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (lambertW0 (F32.val x)) := by
  obtain ⟨hW1, hWe⟩ := lambertW0_spec hx
  have hdom := (word_dom fx).1 hx
  have hfin := fin_word fx
  have hw := F32.bits32_lt x
  obtain ⟨s1, s2, s3, -⟩ := F32.val_word_sign x fx
  obtain ⟨fd, vd⟩ := ext_spec fx
  have br1 := fun h => (branch_words fx h).1
  have br2 := fun h => (branch_words fx h).2
  generalize hv : F32.val x = v at *
  generalize lambertW0 v = W at *
  generalize hd : extF x = d at *
  unfold F w0F
  simp only [hd]
  -- for `x < -1/8`
  have hneg : v ≤ -(1 / 8) → 1 / 10 ≤ |W| ∧ |W| ≤ 200 ∧ 0 < -W ∧ -W ≤ 1 ∧
      Real.log (-W) - -W = Real.log (-val d) := by
    intro k
    obtain ⟨a, b⟩ := neg_log (by linarith only [k]) hWe
    refine ⟨?_, ?_, by linarith only [a, k], by linarith only [hW1], by rw [vd]; exact b⟩
    · rw [abs_of_nonpos (by linarith only [a, k])]; linarith only [a, k]
    · rw [abs_of_nonpos (by linarith only [a, k])]; linarith only [hW1]
  split_ifs with c1 c2 c3 c4 c5
  · -- the logarithm
    have a := ge_of_word fx (c := 0x3e000000) (by norm_num) (by omega)
    have b := le_of_word fx (c := 0x7f800000) (by norm_num) (by omega)
    have hv0 := s1 (by omega)
    rw [hv, wordAbs_8, abs_of_nonneg hv0] at a
    rw [hv, wordAbs_top, abs_of_nonneg hv0] at b
    have hv1 : 0 < v := by linarith only [a]
    obtain ⟨w0, wl⟩ := pos_log hv1 hWe
    have hl : Real.log v ≤ 89 := by
      have h := Real.log_le_log hv1 b
      rw [Real.log_pow] at h; push_cast at h
      linarith only [h, Real.log_two_lt_d9]
    have w1 : 1 / 10 ≤ W := by
      by_contra k
      have e1 := Real.add_one_le_exp (-W)
      have e2 : v * Real.exp (-W) = W := by rw [← hWe, mul_assoc, ← Real.exp_add]; simp
      nlinarith only [e1, e2, k, a]
    have w2 : W ≤ 89 := by
      rcases le_total W 1 with k | k
      · linarith only [k]
      · linarith only [Real.log_nonneg k, wl, hl]
    obtain ⟨g1, g2⟩ := log_row fd (by rw [vd]; exact a) (by rw [vd]; exact hl) w0 (by rw [vd]; exact wl)
    exact (relOK_of_abs g1 (by rw [abs_of_pos w0]; exact w1) g2).close (by rw [abs_of_pos w0]; linarith only [w2])
  · -- around `0`
    have a := le_of_word fx (c := 0x3e000000) (by norm_num) (by omega)
    rw [hv, wordAbs_8] at a
    refine (zero_part fd (by rw [vd]; exact a) hW1 (by rw [vd]; exact hWe)).close ?_
    obtain ⟨a1, a2⟩ := abs_le.1 a
    rw [abs_le]; refine ⟨by linarith only [hW1], ?_⟩
    by_contra k
    nlinarith only [k, a2, hWe, Real.add_one_le_exp W]
  · obtain ⟨e1, e2, e3, e4⟩ := (br1 (by omega)) c3.1 c3.2
    obtain ⟨n1, n2, n3, n4, n5⟩ := hneg e4
    obtain ⟨g1, g2⟩ := small_p fd (by rw [vd]; exact e1) (by rw [vd]; exact e2) (by rw [vd]; exact e3)
      (by rw [vd]; linarith only [e4]) n3 n4 n5
    have := (relOK_of_abs g1 (by rw [abs_neg]; exact n1) g2).neg
    rw [neg_neg] at this
    exact this.close n2
  · have a := ge_of_word fx (c := 0x3e000000) (by norm_num) (by omega)
    rw [hv, wordAbs_8, abs_of_nonpos (s2 (by omega))] at a
    obtain ⟨e1, e3⟩ := (br2 (by omega)) c4.2
    obtain ⟨n1, n2, n3, n4, n5⟩ := hneg (by linarith only [a])
    obtain ⟨g1, g2⟩ := t_row_p fd (by rw [vd]; exact e1) (by rw [vd]; linarith only [a]) (by rw [vd]; exact e3)
      n3 n4 n5
    have := (relOK_of_abs g1 (by rw [abs_neg]; exact n1) g2).neg
    rw [neg_neg] at this
    exact this.close n2
  · omega
  · omega

theorem F_nan {x : Binary32} (h : 0xbebc5ab2 ≤ ExecFloat.Binary.toNatBits x ∨
    (0x7f800000 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 31)) :
    ExecFloat.Binary.isNaN (F x) = true := by
  have hw := F32.bits32_lt x
  unfold F w0F
  simp only
  split_ifs <;> first | omega | exact nanV_nan

theorem F_zero {x : Binary32} (fx : F32.Fin32 x) (h : F32.val x = 0) : F x = x := by
  have k : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by
    by_contra k; exact (F32.val_word_sign x fx).2.2.1 k h
  have hw := F32.bits32_lt x
  rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 2 ^ 31) with k | k
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, k]
    apply Formats.BinaryInterchange.Configured.Family.toModel_injective; decide +kernel
  · rw [← ExecFloat.Binary.ofNatBits_toNatBits x, k]
    apply Formats.BinaryInterchange.Configured.Family.toModel_injective; decide +kernel

theorem F_ends : Lambertw0Ends32 F := by
  have i1 : ExecFloat.Binary.toNatBits F32.inf32 = 0x7f800000 := F32.toNatBits_ofNatBits32 _ (by norm_num)
  have i2 : ExecFloat.Binary.toNatBits F32.ninf32 = 0xff800000 := F32.toNatBits_ofNatBits32 _ (by norm_num)
  refine ⟨fun x fx h => F_zero fx h, ?_, fun x fx h => ?_, F_nan (by omega), fun x hx => ?_⟩
  · unfold F w0F; rw [i1]; norm_num
  · have := mt (word_dom fx).2 (not_le.2 h)
    exact F_nan (by omega)
  · obtain ⟨a, b⟩ := word_nonfin hx
    have := F32.bits32_lt x
    exact F_nan (by omega)

/-- `mathri_lambertw0f_p0`. -/
def p0 : CertifiedLambertw0f where
  fn := ⟨"mathri_lambertw0f_p0",
    w0IR Lambertw0.F32.Data.TL Lambertw0.F32.Data.TT Lambertw0.F32.Data.S Lambertw0.F32.Data.Z⟩
  p := 0
  theorem_ := "Mathri.Special.Lambertw0.F32.P0.Gen.p0"
  sound := by
    rw [show (⟨"mathri_lambertw0f_p0", w0IR Lambertw0.F32.Data.TL Lambertw0.F32.Data.TT Lambertw0.F32.Data.S
      Lambertw0.F32.Data.Z⟩ : Fn1).run = F from funext fun x => w0IR_run _ _ _ _ _ x]
    exact ⟨fun _ fx h => F_close fx h, F_ends⟩

end Mathri.Special.Lambertw0.F32.P0.Gen
