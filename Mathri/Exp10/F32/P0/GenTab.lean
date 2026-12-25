/-
`mathri_exp10f_p0` with FMA, on the table of `mathri_exp10f_cr` (`Mathri.Exp10.Tab`): its reduction, then a
quadratic (`Mathri.FastM.tail2F`), within `2^-26` of `10^x` before the rounding to binary32
(`Mathri.FastM.p0AllFn`). One test, `|x| < 45.125`, passes every input with a result between the two ends;
the others run `Mathri.Exp10.F32.P0.Gen.certified`. No axiom.
-/
module

public import Mathri.Exp10.F32.NearTab
public import Mathri.Exp10.F32.P0.Gen
public import Mathri.Exp2.F32.P0.FastAll
public import Mathri.Exp2.F32.P0.Tail2
import Mathri.Exp10.F32.Ends
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F64.Bits
import Mathri.Real.Exp2
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10.F32.P0.GenTab

open Mathri.Exp10 Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp2.Tab FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `45.125`. -/
def wHi : ℕ := 0x42348000

/-- `log 10` and `log 10²/2`. -/
def w0 : ℕ := 0x40026bb1bbb55516
def w1 : ℕ := 0x40053524c73cea6a

/-- The kernel. -/
noncomputable def kF (x : Binary32) : Binary64 :=
  tail2F .nearest w0 w1 (teF T8 44 (Mathri.Exp10.Tab.sN x)) (Mathri.Exp10.Tab.rF .nearest x (Mathri.Exp10.Tab.sN x))

/-- The MathriIR of the kernel, in the context `[ux, x]`. -/
def kIR : Exp [.u32, .f32] .f64 := Mathri.Exp10.Tab.redNIR (tail2IR w0 w1)

theorem kIR_evalM (ux : BitVec 32) (x : Binary32) :
    kIR.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kF x := (rfl)

/-- **The kernel**: within `2^-26·10^x` of `10^x`. -/
theorem kF_spec {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 452 / 10) :
    Fin64 (kF x) ∧ |val (kF x) - (10 : ℝ) ^ F32.val x| ≤ 1 / 2 ^ 26 * (10 : ℝ) ^ F32.val x := by
  obtain ⟨k, hk, hb, hrf, hra, hrd⟩ := Mathri.Exp10.Tab.red_near hx hhi
  have hk' := abs_le.1 hk
  obtain ⟨l1, l2⟩ : 2302585092994 / 10 ^ 12 ≤ Real.log 10 ∧ Real.log 10 ≤ 2302585092995 / 10 ^ 12 := by
    obtain ⟨a, b⟩ := ln10_mem
    have n1 : (2302585092994 / 10 ^ 12 : ℝ) ≤ (ln10Lo : ℚ) := by unfold ln10Lo; push_cast; norm_num
    have n2 : ((ln10Hi : ℚ) : ℝ) ≤ 2302585092995 / 10 ^ 12 := by unfold ln10Hi; push_cast; norm_num
    exact ⟨n1.trans a, b.trans n2⟩
  have hl0 : 0 < Real.log 10 := by linarith only [l1]
  have hLr : |Real.log 10 * val (Mathri.Exp10.Tab.rF .nearest x (Mathri.Exp10.Tab.sN x))| ≤ 272 / 10 ^ 5 := by
    rw [abs_mul, abs_of_pos hl0]
    exact (mul_le_mul l2 hra (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨yf, ye⟩ := tail2_spec .nearest T8_ok (by norm_num) (w0 := w0) (w1 := w1)
    (q0 := 2592480341699211 / 1125899906842624) (q1 := 2984703294338357 / 1125899906842624) (by decide +kernel)
    (by norm_num [abs_le]) (L := Real.log 10)
    (by rw [abs_le]; push_cast; constructor <;> linarith only [l1, l2])
    (by
      have s1 := mul_le_mul l1 l1 (by norm_num) hl0.le
      have s2 := mul_le_mul l2 l2 hl0.le (by norm_num)
      rw [abs_le]; push_cast; constructor <;> nlinarith only [s1, s2])
    hb (by omega) (by omega) hrf (hra.trans (by norm_num)) hLr
  refine ⟨yf, ?_⟩
  have h := tail2_shift (Mathri.Real.two_rpow_pos _) (hrd.trans (by norm_num)) ye
  have e : (2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) *
      Real.exp (F32.val x * Real.log 10 - k / (2 ^ 8 : ℕ) * Real.log 2) = (10 : ℝ) ^ F32.val x := by
    rw [Mathri.Real.two_rpow_eq, ← Real.exp_add, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 10)]
    congr 1; ring
  rw [e] at h
  exact h

/-- `mathri_exp10f_p0`, the program. -/
def fn : Fn1 := p0AllFn wHi kIR Gen.certified.fn "exp10f_p0_rest" "mathri_exp10f_p0"

private theorem all {P : Binary32 → Binary32 → Prop} (hs : ∀ x, P x (Gen.certified.fn.run x))
    (hf : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < 361 / 8 → Fin64 (kF x) →
      |val (kF x) - (10 : ℝ) ^ F32.val x| ≤ 1 / 2 ^ 26 * (10 : ℝ) ^ F32.val x → P x (rndF (kF x)))
    (x : Binary32) : P x (fn.run x) := by
  refine p0AllFn_spec (by unfold wHi; norm_num) (by unfold wHi; norm_num) (fun ux x => kIR_evalM ux x)
    hs (fun x hx h => ?_) x
  rw [show F32.wordAbs32 wHi = 361 / 8 by unfold wHi F32.wordAbs32; norm_num] at h
  obtain ⟨fy, hy⟩ := kF_spec hx (h.trans (by norm_num))
  exact hf x hx h fy hy

private theorem off {x : Binary32} (hx : ¬ F32.Fin32 x) : fn.run x = Gen.certified.fn.run x :=
  p0AllFn_off (by unfold wHi; norm_num) (fun ux x => kIR_evalM ux x) _ _ _ hx

/-- `mathri_exp10f_p0`. -/
def certified : CertifiedExp10f where
  fn := fn
  p := 0
  theorem_ := "Mathri.Exp10.F32.P0.GenTab.certified"
  sound := by
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := Gen.certified.sound
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
    · refine all (P := fun x y => F32.Fin32 x → F32.val x * Real.log 10 < 128 * Real.log 2 →
        F32.Fin32 y ∧ |F32.val y - (10 : ℝ) ^ F32.val x| ≤ 2 ^ (0 : ℤ) * F32.ulp ((10 : ℝ) ^ F32.val x))
        h0 (fun x _ _ fy hy hx h => ?_) x
      rw [zpow_zero, one_mul]
      exact (p0_rnd fy (exp10_eq_two_rpow _) hy).1 (e10_hi hx (not_le.1 fun hc => absurd h (not_lt.2 (le_mul_log10_iff.2 (e10_hi_ge hc)))))
    · exact all (P := fun x y => F32.Fin32 x → 128 * Real.log 2 ≤ F32.val x * Real.log 10 → y = F32.inf32)
        h1 (fun x _ _ fy hy _ h => (p0_rnd fy (exp10_eq_two_rpow _) hy).2 (le_mul_log10_iff.1 h)) x
    · refine all (P := fun x y => F32.Fin32 x → F32.val x * Real.log 10 ≤ -150 * Real.log 2 → y = F32.zero32)
        h2 (fun x _ hhi _ _ _ h => ?_) x
      exfalso
      have h := mul_log10_le_iff.1 h
      nlinarith only [(abs_lt.1 hhi).1, h, log2_10_mem.1, log2_10_mem.2]
    · intro hx
      rw [off fun h => Bool.false_ne_true
        ((Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx).symm.trans h)]
      exact h3 x hx
    · rw [off (by decide)]; exact h4
    · rw [off (by decide)]; exact h5

end Mathri.Exp10.F32.P0.GenTab
