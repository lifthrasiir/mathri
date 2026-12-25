/-
`mathri_expf_p0` with FMA, on the table of `mathri_expf_cr` (`Mathri.Exp.Tab`): its reduction, then a
quadratic (`Mathri.FastM.tail2F`), within `2^-26` of `e^x` before the rounding to binary32. The
fast path is `2^-24 ≤ |x| < 86` in round-to-nearest; the other inputs run `Mathri.Exp.F32.P0.Gen.certified`, cold. No
axiom.
-/
module

public import Mathri.Exp.F32.CR.TabSpec
public import Mathri.Exp.F32.P0.Gen
public import Mathri.Exp2.F32.P0.Tail2
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F64.Bits
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp.F32.P0.GenTab

open Mathri.Exp Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp2.Tab FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The fast path: `2^-24 ≤ |x| < 86`. -/
def range : Range := ⟨0x33800000, 0x42ac0000, 0⟩

/-- `log 2` and `log 2²/2`. -/
def w0 : ℕ := 0x3fe62e42fefa39ef
def w1 : ℕ := 0x3fcebfbdff82c58e

/-- The kernel. -/
noncomputable def kF (m : Mode) (x : Binary32) : Binary64 :=
  tail2F m w0 w1 (teF T8 44 (redFS m 8 Mathri.Exp.Tab.wC32 x)) (Mathri.Exp.Tab.rF m x (redFS m 8 Mathri.Exp.Tab.wC32 x))

/-- The MathriIR of the kernel, in the context `[ux, x]`. -/
def kIR : Exp [.u32, .f32] .f64 :=
  .let_ (.fma (v# 1) (.f32 Mathri.Exp.Tab.wC32) (.f32 (wBig 8)))
  (.let_ (.fma64 (.ext (v# 2)) (.f64 Mathri.Exp.Tab.wC64) (.neg64 (.ext (.sub (v# 0) (.f32 (wBig 8))))))
  (.let_ (teIR T8 44 (v# 1)) (tail2IR w0 w1)))

theorem kIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    kIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kF m x := (rfl)

/-- **The kernel**: within `2^-26·e^x` of `e^x`. -/
theorem kF_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 86) :
    Fin64 (kF m x) ∧ |val (kF m x) - Real.exp (F32.val x)| ≤ 1 / 2 ^ 26 * Real.exp (F32.val x) := by
  obtain ⟨k, hk, hb, hrf, hra, hrd⟩ := Mathri.Exp.Tab.red m hx (hhi.trans (by norm_num))
  have hk' := abs_le.1 hk
  obtain ⟨l1, l2⟩ : 693147180559 / 10 ^ 12 ≤ Real.log 2 ∧ Real.log 2 ≤ 693147180560 / 10 ^ 12 := by
    obtain ⟨a, b⟩ := Mathri.Real.ln2_mem
    have n1 : (693147180559 / 10 ^ 12 : ℝ) ≤ (Mathri.Real.ln2Lo : ℚ) := by unfold Mathri.Real.ln2Lo; push_cast; norm_num
    have n2 : ((Mathri.Real.ln2Hi : ℚ) : ℝ) ≤ 693147180560 / 10 ^ 12 := by unfold Mathri.Real.ln2Hi; push_cast; norm_num
    exact ⟨n1.trans a, b.trans n2⟩
  have hl0 : 0 < Real.log 2 := by linarith only [l1]
  have hLr : |Real.log 2 * val (Mathri.Exp.Tab.rF m x (redFS m 8 Mathri.Exp.Tab.wC32 x))| ≤ 272 / 10 ^ 5 := by
    rw [abs_mul, abs_of_pos hl0]
    exact (mul_le_mul l2 hra (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨yf, ye⟩ := tail2_spec m T8_ok (by norm_num) (w0 := w0) (w1 := w1)
    (q0 := 6243314768165359 / 9007199254740992) (q1 := 4327536028902087 / 18014398509481984) (by decide +kernel)
    (by norm_num [abs_le]) (L := Real.log 2)
    (by rw [abs_le]; push_cast; constructor <;> linarith only [l1, l2])
    (by
      have s1 := mul_le_mul l1 l1 (by norm_num) hl0.le
      have s2 := mul_le_mul l2 l2 hl0.le (by norm_num)
      rw [abs_le]; push_cast; constructor <;> nlinarith only [s1, s2])
    hb (by omega) (by omega) hrf (hra.trans (by norm_num)) hLr
  refine ⟨yf, ?_⟩
  have h := tail2_shift (Mathri.Real.two_rpow_pos _) (hrd.trans (by
    have n : (3 / 1000 + 65 / 1000 * |F32.val x|) / 2 ^ 52 ≤ 6 / 2 ^ 52 :=
      div_le_div_of_nonneg_right (by linarith only [hhi]) (by positivity)
    exact n.trans (by norm_num))) ye
  have e : (2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) *
      Real.exp (F32.val x - k / (2 ^ 8 : ℕ) * Real.log 2) = Real.exp (F32.val x) := by
    rw [Mathri.Real.two_rpow_eq, ← Real.exp_add]; congr 1; ring
  rw [e] at h
  exact h

/-- `mathri_expf_p0`. -/
def certified : CertifiedExpf where
  fn := fastFn range kIR Gen.certified.fn "mathri_expf_p0"
  p := 0
  theorem_ := "Mathri.Exp.F32.P0.GenTab.certified"
  sound := by
    have hR : range.ok := by unfold Range.ok range; norm_num
    have hK := fun ux x => kIR_evalM .nearest ux x
    have hs := Gen.any .nearest
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := hs
    rw [show Fn1.run (fastFn range kIR Gen.certified.fn "mathri_expf_p0") = Fn1.runM (fastFn range kIR Gen.certified.fn "mathri_expf_p0") .nearest from
      funext fun x => (Fn1.runM_nearest _ x).symm]
    refine ⟨fun x hx hl => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
    · refine fastFn_spec hR hK (P := fun x y => F32.Fin32 x → F32.val x < 128 * Real.log 2 →
        F32.Fin32 y ∧ |F32.val y - Real.exp (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (Real.exp (F32.val x)))
        h0 (fun x hx _ hlo hhi _ _ => ?_) x hx hl
      rw [show F32.wordAbs32 range.lo = 1 / 2 ^ 24 by unfold range F32.wordAbs32; norm_num] at hlo
      rw [show F32.wordAbs32 range.hi = 86 by unfold range F32.wordAbs32; norm_num] at hhi
      obtain ⟨fy, hy⟩ := kF_spec .nearest hx  hhi
      rw [zpow_zero, one_mul]
      refine fastP0_close fy (Real.exp_pos _) ?_ hy
      have hL := Real.log_two_gt_d9
      rw [Mathri.Real.exp_eq_two_rpow, ← Mathri.Real.two_rpow_int]
      refine Mathri.Real.two_rpow_le ?_
      rw [div_le_iff₀ Mathri.Real.log2_pos]; push_cast; linarith only [(abs_lt.1 hhi).2, hL]
    · refine fastFn_spec hR hK (P := fun x y => F32.Fin32 x → 128 * Real.log 2 ≤ F32.val x → y = F32.inf32)
        h1 (fun x hx _ _ hhi _ h => ?_) x hx h
      rw [show F32.wordAbs32 range.hi = 86 by unfold range F32.wordAbs32; norm_num] at hhi
      exfalso
      linarith only [(abs_lt.1 hhi).2, h, Real.log_two_gt_d9]
    · refine fastFn_spec hR hK (P := fun x y => F32.Fin32 x → F32.val x ≤ -150 * Real.log 2 → y = F32.zero32)
        h2 (fun x hx _ _ hhi _ h => ?_) x hx h
      rw [show F32.wordAbs32 range.hi = 86 by unfold range F32.wordAbs32; norm_num] at hhi
      exfalso
      linarith only [(abs_lt.1 hhi).1, h, Real.log_two_gt_d9]
    · rw [fastFn_nan hR hK Gen.certified.fn _ hx]; exact h3 x hx
    · rw [fastFn_off hR hK Gen.certified.fn _ (by decide)]; exact h4
    · rw [fastFn_off hR hK Gen.certified.fn _ (by decide)]; exact h5

end Mathri.Exp.F32.P0.GenTab
