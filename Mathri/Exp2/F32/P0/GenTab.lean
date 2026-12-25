/-
`mathri_exp2f_p0` with FMA, on the table of `mathri_exp2f_cr` (`Mathri.Exp2.Tab`): its reduction, then a
quadratic (`Mathri.FastM.tail2F`), within `2^-26` of `2^x` before the rounding to binary32
(`Mathri.FastM.p0AllFn`). One test, `|x| < 150`, passes every input with a result between the two ends;
the others run `Mathri.Exp2.F32.P0.Gen.certified`. No axiom.
-/
module

public import Mathri.Exp2.F32.CR.TabSpec
public import Mathri.Exp2.F32.P0.Gen
public import Mathri.Exp2.F32.P0.FastAll
public import Mathri.Exp2.F32.P0.Tail2
import Mathri.Exp2.F32.Spec
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F64.Bits
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2.F32.P0.GenTab

open Mathri.Exp2 Mathri.IR Mathri.F64 Mathri.FastM Mathri.Exp2.Tab FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The word of `150`. -/
def wHi : ℕ := 0x43160000

/-- `log 2` and `log 2²/2`. -/
def w0 : ℕ := 0x3fe62e42fefa39ef
def w1 : ℕ := 0x3fcebfbdff82c58e

/-- The kernel. -/
noncomputable def kF (m : Mode) (x : Binary32) : Binary64 :=
  tail2F m w0 w1 (teF T8 44 (redS m 8 x)) (extM m (redR m 8 x))

/-- The MathriIR of the kernel, in the context `[ux, x]`. -/
def kIR : Exp [.u32, .f32] .f64 :=
  .note (.rem "s = 1.5*2^15 + x rounds x to k/256; r = x - k/256;") <|
  .note (.rem "te = 2^(k/256) from a table by the bits of s.") <|
  .let_ "s" (.add (v# 1) (.f32 (wBig 8)))
  (.let_ "r" (.ext (.sub (v# 2) (.sub (v# 0) (.f32 (wBig 8)))))
  (.let_ "te" (teIR T8 44 (v# 1)) (tail2IR w0 w1)))

theorem kIR_evalM (m : Mode) (ux : BitVec 32) (x : Binary32) :
    kIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kF m x := (rfl)

/-- **The kernel** in round-to-nearest: within `2^-26·2^x` of `2^x`. -/
theorem kF_spec {x : Binary32} (hx : F32.Fin32 x) (hhi : |F32.val x| < 151) :
    Fin64 (kF .nearest x) ∧ |val (kF .nearest x) - (2 : ℝ) ^ F32.val x| ≤ 1 / 2 ^ 26 * (2 : ℝ) ^ F32.val x := by
  obtain ⟨k, hk, hb, hrf, hrv, hra⟩ := Mathri.Exp2.Tab.red_near hx hhi
  have hk' := abs_le.1 hk
  obtain ⟨l1, l2⟩ : 693147180559 / 10 ^ 12 ≤ Real.log 2 ∧ Real.log 2 ≤ 693147180560 / 10 ^ 12 := by
    obtain ⟨a, b⟩ := Mathri.Real.ln2_mem
    have n1 : (693147180559 / 10 ^ 12 : ℝ) ≤ (Mathri.Real.ln2Lo : ℚ) := by unfold Mathri.Real.ln2Lo; push_cast; norm_num
    have n2 : ((Mathri.Real.ln2Hi : ℚ) : ℝ) ≤ 693147180560 / 10 ^ 12 := by unfold Mathri.Real.ln2Hi; push_cast; norm_num
    exact ⟨n1.trans a, b.trans n2⟩
  have hl0 : 0 < Real.log 2 := by linarith only [l1]
  have hLr : |Real.log 2 * val (extM .nearest (redR .nearest 8 x))| ≤ 272 / 10 ^ 5 := by
    rw [abs_mul, abs_of_pos hl0]
    exact (mul_le_mul l2 hra (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨yf, ye⟩ := tail2_spec .nearest T8_ok (by norm_num) (w0 := w0) (w1 := w1)
    (q0 := 6243314768165359 / 9007199254740992) (q1 := 4327536028902087 / 18014398509481984) (by decide +kernel)
    (by norm_num [abs_le]) (L := Real.log 2)
    (by rw [abs_le]; push_cast; constructor <;> linarith only [l1, l2])
    (by
      have s1 := mul_le_mul l1 l1 (by norm_num) hl0.le
      have s2 := mul_le_mul l2 l2 hl0.le (by norm_num)
      rw [abs_le]; push_cast; constructor <;> nlinarith only [s1, s2])
    hb (by omega) (by omega) hrf (hra.trans (by norm_num)) hLr
  refine ⟨yf, ?_⟩
  have e : (2 : ℝ) ^ ((k : ℝ) / (2 ^ 8 : ℕ)) * Real.exp (Real.log 2 * val (extM .nearest (redR .nearest 8 x))) =
      (2 : ℝ) ^ F32.val x := by
    rw [mul_comm (Real.log 2), ← Mathri.Real.two_rpow_eq, ← Mathri.Real.two_rpow_add, hrv]
    congr 1; ring
  rw [e] at ye
  exact ye.trans (mul_le_mul_of_nonneg_right (by norm_num) (Mathri.Real.two_rpow_pos _).le)

/-- `mathri_exp2f_p0`, the program. -/
def fn : Fn1 := p0AllFn wHi kIR Gen.certified.fn "exp2f_p0_rest" "mathri_exp2f_p0"

private theorem all {P : Binary32 → Binary32 → Prop} (hs : ∀ x, P x (Gen.certified.fn.run x))
    (hf : ∀ x : Binary32, F32.Fin32 x → |F32.val x| < 150 → Fin64 (kF .nearest x) →
      |val (kF .nearest x) - (2 : ℝ) ^ F32.val x| ≤ 1 / 2 ^ 26 * (2 : ℝ) ^ F32.val x → P x (rndF (kF .nearest x)))
    (x : Binary32) : P x (fn.run x) := by
  refine p0AllFn_spec (by unfold wHi; norm_num) (by unfold wHi; norm_num) (fun ux x => kIR_evalM .nearest ux x)
    hs (fun x hx h => ?_) x
  rw [show F32.wordAbs32 wHi = 150 by unfold wHi F32.wordAbs32; norm_num] at h
  obtain ⟨fy, hy⟩ := kF_spec hx (h.trans (by norm_num))
  exact hf x hx h fy hy

private theorem off {x : Binary32} (hx : ¬ F32.Fin32 x) : fn.run x = Gen.certified.fn.run x :=
  p0AllFn_off (by unfold wHi; norm_num) (fun ux x => kIR_evalM .nearest ux x) _ _ _ hx

/-- `mathri_exp2f_p0`. -/
def certified : CertifiedExp2f where
  fn := fn
  p := 0
  theorem_ := "Mathri.Exp2.F32.P0.GenTab.certified"
  sound := by
    obtain ⟨h0, h1, h2, h3, h4, h5⟩ := Gen.certified.sound
    refine ⟨fun x => ?_, fun x => ?_, fun x => ?_, fun x => ?_, ?_, ?_⟩
    · refine all (P := fun x y => F32.Fin32 x → F32.val x < 128 →
        F32.Fin32 y ∧ |F32.val y - (2 : ℝ) ^ F32.val x| ≤ 2 ^ (0 : ℤ) * F32.ulp ((2 : ℝ) ^ F32.val x))
        h0 (fun x _ _ fy hy hx h => ?_) x
      rw [zpow_zero, one_mul]
      exact (p0_rnd fy rfl hy).1 ((f32_lt_128 hx h).trans (by norm_num))
    · exact all (P := fun x y => F32.Fin32 x → 128 ≤ F32.val x → y = F32.inf32)
        h1 (fun x _ _ fy hy _ h => (p0_rnd fy rfl hy).2 h) x
    · refine all (P := fun x y => F32.Fin32 x → F32.val x ≤ -150 → y = F32.zero32)
        h2 (fun x _ hhi _ _ _ h => ?_) x
      exfalso
      linarith only [(abs_lt.1 hhi).1, h]
    · intro hx
      rw [off fun h => Bool.false_ne_true
        ((Model.isFinite_eq_false_of_isNaN (x := ExecFloat.Binary.toModel x) hx).symm.trans h)]
      exact h3 x hx
    · rw [off (by decide)]; exact h4
    · rw [off (by decide)]; exact h5

end Mathri.Exp2.F32.P0.GenTab
