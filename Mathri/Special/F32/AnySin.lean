/-
`sin x` in binary64 of a binary32 `x`, `|x| >= 2^-12`, in every rounding mode and without FMA
(`sinK`, the program `sinKIR`), within `2^-27` relatively (`sinK_spec`): the reductions and the
kernel of `mathri_sinf_p0_any` (`Mathri.Sin.anySinFnG`) without its last rounding. The functions of
`Mathri.Special` that are computed from a sine run it outside round-to-nearest.
-/
module

public import Mathri.Sin.F32.P0.AnyFn
public import Mathri.Sin.F32.CR.Gen
import Mathri.Sin.F32.P0.AnySpec
import Mathri.Sin.F32.NoFma
import Mathri.Sin.F32.CR.Tiny
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Special.F32

open Mathri.IR Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The words of the sine kernel. -/
abbrev sinW : CRWords := Mathri.Sin.F32.CR.Gen.W

/-! ## The program -/

/-- The fast reduction of `x` and the kernel, in the context `[ax, ux, x]`. -/
def sinFastIR : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "Fast reduction (|x| < 2^20): x*128/pi = K + t, K rounded on the bits, then the") <|
  .note (.rem "kernel.") <|
  .let_ "xd" (.ext (v# 2))
  (.let_ "kf" (.add64 (.mul64 (v# 0) (.f64 wMK)) (.f64 Mathri.Tan.wC30))
  (.let_ "n"
    (.shr (.iadd (.and (.bits64 (v# 0)) (.word 0xfffffffffffff#64)) (.word 0x200000#64)) 22)
  (.let_ "t" (.add64 (.sub64 (.mul64 (v# 2) (.f64 wMHI))
      (.cvt64 (.isub (v# 0) (.word 0x20000000#64))))
    (.mul64 (v# 2) (.f64 wMLO)))
  (.let_ "i" (.trunc (v# 1))
    (KerImpl.plain.IR sinW _)))))

/-- The 128-bit Payne-Hanek path, in the context `[ax, ux, x]`. -/
def sinSlowIR : Exp [.u32, .u32, .f32] .f64 :=
  .note (.rem "\nPayne-Hanek reduction (|x| >= 2^20): mantissa m and biased exponent b of |x|.") <|
  .let_ "m" (.zext (.iadd (.and (v# 1) (.word 0x7fffff#32)) (.word 0x800000#32)))
  (.let_ "b" (.and (.shr (v# 2) 23) (.word 0xff#32))
  (.note (.rem "Multiply m by 128 bits of the table of 2^(b-23)/pi, from 32-bit limbs.") <|
  .let_ "P3" (.imul (v# 1) (.table "" sinW.T3 (v# 0)))
  (.let_ "P2" (.iadd (.imul (v# 2) (.table "" sinW.T2 (v# 1)))
    (.shr (v# 0) 32))
  (.let_ "P1" (.iadd (.imul (v# 3) (.table "" sinW.T1 (v# 2)))
    (.shr (v# 0) 32))
  (.let_ "P0" (.iadd (.imul (v# 4)
      (.table "" sinW.T0 (v# 3)))
    (.shr (v# 0) 32))
  (.note (.rem "fhi, flo: the high and low 64 bits of the product.") <|
  .let_ "fhi" (.iadd (.shl (v# 0) 32) (.and (v# 1) (.word 0xffffffff#64)))
  (.let_ "flo" (.iadd (.shl (.and (v# 3) (.word 0xffffffff#64)) 32)
    (.and (v# 4) (.word 0xffffffff#64)))
  (.note (.rem "\nSplit: the top byte of r is the index i, rounded; rem is the signed rest.") <|
  .let_ "r" (.iadd (v# 1) (.word 0x80000000000000#64))
  (.let_ "rem" (.isub (.and (v# 0) (.word 0xffffffffffffff#64)) (.word 0x80000000000000#64))
  (.let_ "lb" (.and (v# 3) (.word 0xff#64))
  (.note (.rem "The rest t of the fraction as a double, in two parts to keep its precision.") <|
  .let_ "t" (.add64
      (.mul64 (.cvt64 (.isub (v# 1) (v# 0))) (.f64 w2m56))
      (.mul64 (.cvt64 (.iadd (.shl (v# 0) 45) (.shr (v# 3) 19)))
        (.f64 w2m101)))
  (.let_ "i" (.trunc (.shr (v# 3) 56))
  (.let_ "y" (KerImpl.plain.IR sinW _)
    (.note (.rem "The reduction used |x|; sine is odd.") <|
    .ite (.lt (v# 16)
        (.f32 0))
      (.neg64 (v# 0)) (v# 0)))))))))))))))

/-- `sin x`, as a program of `x`. -/
def sinKIR : Exp [.f32] .f64 :=
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
    (.ite (.lt (.abs (v# 2)) (.f32 0x49800000)) sinFastIR sinSlowIR))

/-- `sinKIR` of `a`, as a C function. -/
def sinCall {Γ : List Ty} (a : Exp Γ .f32) : Exp Γ .f64 :=
  .call (ps := [.f32]) "sinf_any_kernel" .hot sinKIR (.tcons a .tnil)

/-! ## The model -/

/-- `sinKIR` in the mode `m`. -/
noncomputable def sinK (m : Mode) (x : Binary32) : Binary64 :=
  if ExecFloat.Binary.abs x < (ExecFloat.Binary.ofNatBits 0x49800000 : Binary32) then
    kerAt (crKFM m) sinW (Mathri.Tan.tfRedM m x).1 (Mathri.Tan.tfRedM m x).2
  else
    let p := crPHFM m sinW.T0 sinW.T1 sinW.T2 sinW.T3
      (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
    if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then -kerAt (crKFM m) sinW p.1 p.2
    else kerAt (crKFM m) sinW p.1 p.2

private theorem sinFastIR_evalM (m : Mode) (ax ux : BitVec 32) (x : Binary32) :
    sinFastIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons ux (.cons x .nil))) =
      kerAt (crKFM m) sinW (Mathri.Tan.tfRedM m x).1 (Mathri.Tan.tfRedM m x).2 := by
  simp only [sinFastIR, Exp.evalM, Env.get, KerImpl.plain.evalM]
  rfl

theorem sinSlowIR_evalM (m : Mode) (ax : BitVec 32) (x : Binary32) :
    sinSlowIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons ax (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil))) =
      let p := crPHFM m sinW.T0 sinW.T1 sinW.T2 sinW.T3
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
      if x < (ExecFloat.Binary.ofNatBits 0 : Binary32) then -kerAt (crKFM m) sinW p.1 p.2
      else kerAt (crKFM m) sinW p.1 p.2 := by
  simp only [sinSlowIR, Exp.evalM, Env.get, KerImpl.plain.evalM, decide_eq_true_eq]
  rfl

private theorem sinKIR_evalM (m : Mode) (x : Binary32) :
    sinKIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) = sinK m x := by
  simp only [sinKIR, Exp.evalM, Env.get, sinFastIR_evalM, sinSlowIR_evalM, decide_eq_true_eq]
  rfl

theorem sinCall_evalM (m : Mode) {Γ : List Ty} (a : Exp Γ .f32) (ρ : Env Γ) :
    (sinCall a).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      sinK m (a.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) :=
  sinKIR_evalM m _

/-! ## Its error -/

/-- `|sin x| >= |x|/2` below `1/128`. -/
private theorem abs_sin_ge_small {x : ℝ} (hx : |x| < 1 / 128) : |x| / 2 ≤ |Real.sin x| := by
  have hp := Real.pi_gt_three
  have h := abs_sin_ge_of_dist (x := x) (δ := |x|) le_rfl (fun k hk => by
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk
    have h1 : Real.pi ≤ |(k : ℝ) * Real.pi| := by
      rw [abs_mul, abs_of_pos Real.pi_pos]
      have := mul_le_mul_of_nonneg_right hk1 Real.pi_pos.le
      linarith only [this]
    have h2 := abs_sub_abs_le_abs_sub ((k : ℝ) * Real.pi) x
    rw [abs_sub_comm] at h2
    linarith only [h1, h2, hx, hp])
  have : |x| / 2 ≤ 2 / Real.pi * |x| := by
    have h4 := Real.pi_lt_four
    rw [div_mul_eq_mul_div, le_div_iff₀ Real.pi_pos]
    have := mul_le_mul_of_nonneg_left h4.le (abs_nonneg x)
    linarith only [this]
  linarith only [this, h]

/-- The kernel's bound against `2^-28·|s|`. -/
private theorem rel28 {y s δ D : ℝ}
    (h : |y - s| ≤ 200 / 2 ^ 54 * |s| + 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189) (hs : D ≤ |s|)
    (hδ : 3 * (Real.pi / 128 * δ) + 1 / 2 ^ 189 ≤ D / 2 ^ 29) : |y - s| ≤ 1 / 2 ^ 28 * |s| := by
  have : D / 2 ^ 29 ≤ |s| / 2 ^ 29 := by gcongr
  have := abs_nonneg s
  linarith

theorem sinK_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|) :
    Fin64 (sinK m x) ∧ |val (sinK m x) - Real.sin (F32.val x)| ≤
      1 / 2 ^ 28 * |Real.sin (F32.val x)| := by
  have hW := Mathri.Sin.F32.CR.Gen.W_ok
  have hP := Mathri.Sin.F32.CR.Gen.P_ok
  have hs : 1 / 2 ^ 30 ≤ |Real.sin (F32.val x)| := by
    have h := abs_sin_ge_of_dist (x := F32.val x) (δ := 1 / 2 ^ 29)
      (le_trans (by norm_num) hlo) (Mathri.NoFma.hdist32 x hx)
    have : (1 : ℝ) / 2 ^ 30 ≤ 2 / Real.pi * (1 / 2 ^ 29) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      have := Real.pi_lt_d2
      norm_num at this ⊢; linarith only [this]
    linarith only [this, h]
  have hp4 := Real.pi_lt_four
  have hp0 := Real.pi_pos
  have ker : KRoundOK (crKFM m) (1 / 2 ^ 189) := KerImpl.plain.round m
  obtain ⟨h20f, h20v⟩ := Mathri.F32.of_decodes (w := 0x49800000) (q := 2 ^ 20) (by decide +kernel)
  obtain ⟨h0f, h0v⟩ := Mathri.F32.of_decodes (w := 0) (q := 0) (by decide +kernel)
  unfold sinK
  split_ifs with hf hn
  · have hxs : |F32.val x| < 2 ^ 20 := by
      have := (F32.lt_iff (F32.abs_fin hx) h20f).1 hf
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    obtain ⟨K, hi, hfin, hT, ht⟩ := Mathri.Tan.tfRedM_spec m hx hlo hxs
    have hδ0 : 0 ≤ 3 / 2 ^ 78 * |F32.val x| := by positivity
    have hδ1 : 3 / 2 ^ 78 * |F32.val x| ≤ 3 / 2 ^ 58 := by
      have := mul_le_mul_of_nonneg_left hxs.le (by positivity : (0 : ℝ) ≤ 3 / 2 ^ 78)
      linarith only [this]
    obtain ⟨hkf, hkb⟩ := anyKerM_spec ker hP hW Mathri.Sin.TableEncl.encl
      Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos (x := F32.val x) hi hfin hδ0
      (hδ1.trans (by norm_num)) hT (red_4u ht)
    refine ⟨hkf, ?_⟩
    have hpd : Real.pi / 128 ≤ 4 / 128 := by linarith only [hp4]
    by_cases hX7 : 1 / 128 ≤ |F32.val x|
    · refine rel28 hkb hs ?_
      have := mul_le_mul hpd hδ1 hδ0 (by norm_num)
      linarith only [this]
    · have hsm := abs_sin_ge_small (not_le.1 hX7)
      refine rel28 hkb (D := 1 / 8192) (by linarith only [hsm, hlo]) ?_
      have := mul_le_mul hpd (hδ1.trans (by norm_num : (3 : ℝ) / 2 ^ 58 ≤ 3 / 2 ^ 47)) hδ0
        (by norm_num)
      linarith only [this]
  all_goals
    have hbig : 2 ^ 20 ≤ |F32.val x| := by
      have := not_lt.1 (fun h => hf ((F32.lt_iff (F32.abs_fin hx) h20f).2 h))
      rw [F32.val_abs hx, h20v] at this; push_cast at this; exact this
    have hsa : |Real.sin (|F32.val x|)| = |Real.sin (F32.val x)| := by
      rcases le_or_gt 0 (F32.val x) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.sin_neg, abs_neg]
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, l0, l1, l2, l3, -, hrows, -, -⟩ :=
      crWords_spec hW
    obtain ⟨K, hidx, hfin, hT, htT⟩ := crPHM_spec m Mathri.Real.piLo270_lt Mathri.Real.lt_piHi270
      l0 l1 l2 l3 hrows x hx hbig
    have hi : (crPHFM m sinW.T0 sinW.T1 sinW.T2 sinW.T3
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.toNat % 256 = (K % 256).toNat := by
      have e : ((crPHFM m sinW.T0 sinW.T1 sinW.T2 sinW.T3
        (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2.toNat : ℤ) = K % 256 := hidx
      have h0 := Int.emod_nonneg K (by norm_num : (256 : ℤ) ≠ 0)
      have h1 := Int.emod_lt_of_pos K (by norm_num : (0 : ℤ) < 256)
      omega
    obtain ⟨hkf, hkb⟩ := anyKerM_spec ker hP hW Mathri.Sin.TableEncl.encl
      Mathri.Sin.F32.CR.Gen.hoc Mathri.Sin.F32.CR.Gen.hos (x := |F32.val x|) hi hfin
      (δ := 1 / 2 ^ 94) (by positivity) (by norm_num) (hT.trans (by norm_num)) (red_4u htT)
    have hb : |val (kerAt (crKFM m) sinW
          (crPHFM m sinW.T0 sinW.T1 sinW.T2 sinW.T3
            (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).1
          (crPHFM m sinW.T0 sinW.T1 sinW.T2 sinW.T3
            (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))).2) - Real.sin (|F32.val x|)| ≤
        1 / 2 ^ 28 * |Real.sin (|F32.val x|)| := by
      refine rel28 hkb (D := 1 / 2 ^ 30) (by rw [hsa]; exact hs) ?_
      have := mul_le_mul_of_nonneg_right (show Real.pi / 128 ≤ 4 / 128 by linarith only [hp4])
        (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 94)
      linarith only [this]
  · have hneg : F32.val x < 0 := by
      have := (F32.lt_iff hx h0f).1 hn; rw [h0v] at this; push_cast at this; exact this
    refine ⟨neg_fin hkf, ?_⟩
    rw [abs_of_neg hneg, Real.sin_neg] at hb
    rw [val_neg hkf]
    rw [abs_neg] at hb
    rwa [sub_neg_eq_add, ← abs_neg, neg_add'] at hb
  · have hpos : 0 ≤ F32.val x :=
      not_lt.1 (fun h => hn ((F32.lt_iff hx h0f).2 (by rw [h0v]; push_cast; exact h)))
    rw [abs_of_nonneg hpos] at hb
    exact ⟨hkf, hb⟩

end Mathri.Special.F32
