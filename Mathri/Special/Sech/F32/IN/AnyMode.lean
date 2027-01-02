/-
`mathri_sechf_in`, `mathri_cschf_in` and `mathri_cothf_in` of the caller's rounding mode (`Mathri.TryIn`), with
no FMA: in every mode their ends are right or NaN, and then the program of round-to-nearest takes the argument.
With `E ≈ e^x` (`Mathri.Exp.expE`) the ends are cut from the word of

    sech x = 2E/(E² + 1)        2^-13 ≤ |x| < 83
    csch x = 2E/(E² - 1)        2^-6  ≤ |x| < 83
    coth x = (E² + 1)/(E² - 1)  2^-6  ≤ |x| < 9

and below `2^-6`, down to `2^-126`, from that of `1/x + x·(c₁ + c₃x²)` for `csch` and `coth`
(`Mathri.Special.F32.cutFn`). Below `2^-13` (`sech`), past the overflow threshold, below the smallest binary32
and where `coth x` is within `2^-23` of `±1` the ends are constant words. The kernels are within `2^-42`, with
no axiom: one input in `2^16` runs the program of round-to-nearest for the test, as do `±0`, `±∞`, NaN and the
`x` with `83 ≤ |x| < 103.9…` (`sech`, `csch`).
-/
module

public import Mathri.Special.Sech.F32.IN.AnyKer
public import Mathri.Special.Sech.F32.IN.TryCommon
public import Mathri.Special.Sech.Promise
import Mathri.Special.Sech.F32.IN.AnyPoly
import Mathri.Special.Sech.F32.IN.AnyReal
import Mathri.Special.Sech.F32.Real
import Mathri.F64.Cvt
import Mathri.F32.Class

@[expose] public section

namespace Mathri.Special.Sech.Try

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Special.Sech FloatLib.Floats
open Mathri.F32 (NaNOr nanEnds nanEndsIR cutTryIR cutF cutFn wordsIR wordsF wordsIR_evalM wordsF_spec)
open Mathri.Exp (expE expEIR)
open Mathri.Exp2.F64.AnyMode.Data (T512)

set_option exponentiation.threshold 2000

/-! ## The programs -/

def mainS : Range := ⟨0x39000000, 0x42a60000, 0⟩
def mainC : Range := ⟨0x3c800000, 0x42a60000, 0⟩
def mainT : Range := ⟨0x3c800000, 0x41100000, 0⟩
def polyR : Range := ⟨0x00800000, 0x3c800000, 0⟩

/-- The test's bound, in the last places: `2^12`. -/
def wT : BitVec 32 := 4096#32

/-- `mathri_sechf_in` of the caller's mode. -/
def sechFn : Fn1I :=
  cutFn mainS wT sechKIR
    (wordsIR 1 0x39000000 0x3f7fffff#32 0x3f800000#32 0x3f7fffff#32 0x3f800000#32
      (wordsIR 0x42cff1b5 0x7f800000 0#32 1#32 0#32 1#32 nanEndsIR)) "mathri_sechf_in"

/-- `mathri_cschf_in` of the caller's mode. -/
def cschFn : Fn1I :=
  cutFn mainC wT cschKIR
    (cutTryIR polyR wT (polyKIR wS1 wS3)
      (wordsIR 1 0x00200001 0x7f7fffff#32 0x7f800000#32 0xff800000#32 0xff7fffff#32
        (wordsIR 0x42cff1b5 0x7f800000 0#32 1#32 0x80000001#32 0x80000000#32 nanEndsIR))) "mathri_cschf_in"

/-- `mathri_cothf_in` of the caller's mode. -/
def cothFn : Fn1I :=
  cutFn mainT wT cothKIR
    (cutTryIR polyR wT (polyKIR wT1 wT3)
      (wordsIR 1 0x00200001 0x7f7fffff#32 0x7f800000#32 0xff800000#32 0xff7fffff#32
        (wordsIR 0x41100000 0x7f800000 0x3f800000#32 0x3f800001#32 0xbf800001#32 0xbf800000#32 nanEndsIR)))
    "mathri_cothf_in"

/-! ## Right or NaN -/

private theorem r_ok : mainS.ok ∧ mainC.ok ∧ mainT.ok ∧ polyR.ok := by
  unfold Range.ok mainS mainC mainT polyR; norm_num

private theorem r_words : F32.wordAbs32 0x39000000 = 1 / 2 ^ 13 ∧ F32.wordAbs32 0x3c800000 = 1 / 64 ∧
    F32.wordAbs32 0x42a60000 = 83 ∧ F32.wordAbs32 0x41100000 = 9 ∧
    F32.wordAbs32 0x00800000 = 1 / 2 ^ 126 := by
  unfold F32.wordAbs32; norm_num

private theorem cut {R : Range} (hR : R.ok) {K : Binary32 → Binary64} {els : Binary32 → Binary32 × Binary32}
    {D : ℝ → Prop} {f : ℝ → ℝ} (hels : ∀ x, NaNOr D f x (els x))
    (hK : ∀ x : Binary32, F32.Fin32 x → F32.wordAbs32 R.lo ≤ |F32.val x| →
      |F32.val x| < F32.wordAbs32 R.hi → D (F32.val x) ∧ Near f x (K x))
    (x : Binary32) : NaNOr D f x (cutF R wT K els x) := by
  refine Mathri.F32.cutF_spec hR (T := wT) (ε := 1 / 2 ^ 42) (by decide) (by decide) (by norm_num) ?_
    (by norm_num) hels (fun x hx _ _ h1 h2 => ?_) x
  · rw [show wT.toNat = 4096 from rfl]; norm_num
  · obtain ⟨d, a, b, c, e⟩ := hK x hx h1 h2
    exact ⟨d, a, b, c, e⟩

private theorem nan_spec (D : ℝ → Prop) (f : ℝ → ℝ) (x : Binary32) : NaNOr D f x nanEnds :=
  Mathri.F32.nanOr_nan D f x

theorem sechFn_spec (m : IR.Mode) (x : Binary32) :
    NaNOr (fun _ => True) sechR x (sechFn.runM m x) := by
  obtain ⟨w13, -, w83, -, -⟩ := r_words
  set e2 := wordsF 0x42cff1b5 0x7f800000 0#32 1#32 0#32 1#32 (fun _ => nanEnds) with he2
  set e1 := wordsF 1 0x39000000 0x3f7fffff#32 0x3f800000#32 0x3f7fffff#32 0x3f800000#32 e2 with he1
  have s2 : ∀ x, NaNOr (fun _ => True) sechR x (e2 x) :=
    wordsF_spec (by norm_num) le_rfl (nan_spec _ _) fun x hx h _ =>
      ⟨trivial, fun _ => sech_huge hx h, fun _ => sech_huge hx h⟩
  have s1 : ∀ x, NaNOr (fun _ => True) sechR x (e1 x) :=
    wordsF_spec (by norm_num) (by norm_num) s2 fun x hx h h' =>
      ⟨trivial, fun _ => sech_small hx h h', fun _ => sech_small hx h h'⟩
  have e : sechFn.runM m x = cutF mainS wT (sechK m) e1 x := by
    refine Mathri.F32.cutFn_runM m mainS wT (K := sechK m) (fun ux x => sechKIR_evalM m ux x)
      (elsF := e1) _ x ?_
    exact wordsIR_evalM m _ _ _ _ _ _ x (wordsIR_evalM m _ _ _ _ _ _ x
      (elsF := fun _ => nanEnds) (Mathri.F32.nanEndsIR_evalM m _ _))
  rw [e]
  refine cut r_ok.1 s1 (fun x hx _ h2 => ⟨trivial, ?_⟩) x
  exact sechK_near m hx (by rw [show F32.wordAbs32 mainS.hi = 83 from w83] at h2; exact h2)

private theorem ovf_spec {F : ℝ → ℝ} (hP : Pole F) {els : Binary32 → Binary32 × Binary32}
    (hels : ∀ x, NaNOr (fun v => v ≠ 0) F x (els x)) (x : Binary32) :
    NaNOr (fun v => v ≠ 0) F x
      (wordsF 1 0x00200001 0x7f7fffff#32 0x7f800000#32 0xff800000#32 0xff7fffff#32 els x) :=
  wordsF_spec (by norm_num) (by norm_num) hels (fun x hx h h' => pole_over hP hx h h') x

private theorem csch_huge (x : Binary32) : NaNOr (fun v => v ≠ 0) cschR x
    (wordsF 0x42cff1b5 0x7f800000 0#32 1#32 0x80000001#32 0x80000000#32 (fun _ => nanEnds) x) := by
  refine wordsF_spec (by norm_num) le_rfl (nan_spec _ _) (fun x hx h _ => ?_) x
  have hs := (wMin_spec hx).2 h
  have h0 : F32.val x ≠ 0 := by
    intro c
    rw [c, abs_zero, Real.sinh_zero] at hs
    exact absurd hs (not_lt.2 (by positivity))
  refine ⟨h0, pole_under cschR_neg (fun v => cschR_pos) hx h0 ?_⟩
  rw [cschR, zpow_neg]
  exact inv_strictAnti₀ (by positivity) (by exact_mod_cast hs)

private theorem coth_huge (x : Binary32) : NaNOr (fun v => v ≠ 0) cothR x
    (wordsF 0x41100000 0x7f800000 0x3f800000#32 0x3f800001#32 0xbf800001#32 0xbf800000#32
      (fun _ => nanEnds) x) :=
  wordsF_spec (by norm_num) le_rfl (nan_spec _ _) (fun _ hx h _ => coth_sat hx h) x

private theorem cut_ne {R : Range} (hR : R.ok) (lo : 0 < F32.wordAbs32 R.lo) {K : Binary32 → Binary64}
    {els : Binary32 → Binary32 × Binary32} {f : ℝ → ℝ} (hels : ∀ x, NaNOr (fun v => v ≠ 0) f x (els x))
    (hK : ∀ x : Binary32, F32.Fin32 x → F32.wordAbs32 R.lo ≤ |F32.val x| →
      |F32.val x| < F32.wordAbs32 R.hi → Near f x (K x))
    (x : Binary32) : NaNOr (fun v => v ≠ 0) f x (cutF R wT K els x) :=
  cut hR hels (fun x hx h1 h2 => ⟨abs_pos.1 (lo.trans_le h1), hK x hx h1 h2⟩) x

theorem cschFn_spec (m : IR.Mode) (x : Binary32) :
    NaNOr (fun v => v ≠ 0) cschR x (cschFn.runM m x) := by
  obtain ⟨-, w6, w83, -, w126⟩ := r_words
  obtain ⟨f1, f3, -, -, d1, d3, -, -, b1, b3, -, -⟩ := words4
  set e3 := wordsF 0x42cff1b5 0x7f800000 0#32 1#32 0x80000001#32 0x80000000#32 (fun _ => nanEnds) with he3
  set e2 := wordsF 1 0x00200001 0x7f7fffff#32 0x7f800000#32 0xff800000#32 0xff7fffff#32 e3 with he2
  set e1 := cutF polyR wT (polyK wS1 wS3 m) e2 with he1
  have s2 : ∀ x, NaNOr (fun v => v ≠ 0) cschR x (e2 x) := ovf_spec csch_pole csch_huge
  have hlo : F32.wordAbs32 polyR.lo = 1 / 2 ^ 126 := w126
  have hhi : F32.wordAbs32 polyR.hi = 1 / 64 := w6
  have s1 : ∀ x, NaNOr (fun v => v ≠ 0) cschR x (e1 x) := by
    refine cut_ne r_ok.2.2.2 (by rw [hlo]; positivity) s2 fun x hx h1 h2 => ?_
    rw [hlo] at h1; rw [hhi] at h2
    exact poly_near m f1 rfl f3 rfl b1 b3 cschR_neg (fun v => cschR_pos)
      (fun a h0 h => csch_series h0 h d1 d3) hx h1 h2
  have e : cschFn.runM m x = cutF mainC wT (cschK m) e1 x := by
    refine Mathri.F32.cutFn_runM m mainC wT (K := cschK m) (fun ux x => cschKIR_evalM m ux x)
      (elsF := e1) _ x ?_
    refine Mathri.F32.cutTryIR_evalM m polyR wT (K := polyK wS1 wS3 m)
      (fun ux x => polyKIR_evalM m ux x _ _) (elsF := e2) x ?_
    exact wordsIR_evalM m _ _ _ _ _ _ x (wordsIR_evalM m _ _ _ _ _ _ x
      (elsF := fun _ => nanEnds) (Mathri.F32.nanEndsIR_evalM m _ _))
  rw [e]
  refine cut_ne r_ok.2.1 (by rw [show F32.wordAbs32 mainC.lo = 1 / 64 from w6]; norm_num) s1
    (fun x hx h1 h2 => ?_) x
  rw [show F32.wordAbs32 mainC.lo = 1 / 64 from w6] at h1
  rw [show F32.wordAbs32 mainC.hi = 83 from w83] at h2
  exact cschK_near m hx h1 h2

theorem cothFn_spec (m : IR.Mode) (x : Binary32) :
    NaNOr (fun v => v ≠ 0) cothR x (cothFn.runM m x) := by
  obtain ⟨-, w6, -, w9, w126⟩ := r_words
  obtain ⟨-, -, f1, f3, -, -, d1, d3, -, -, b1, b3⟩ := words4
  set e3 := wordsF 0x41100000 0x7f800000 0x3f800000#32 0x3f800001#32 0xbf800001#32 0xbf800000#32
    (fun _ => nanEnds) with he3
  set e2 := wordsF 1 0x00200001 0x7f7fffff#32 0x7f800000#32 0xff800000#32 0xff7fffff#32 e3 with he2
  set e1 := cutF polyR wT (polyK wT1 wT3 m) e2 with he1
  have s2 : ∀ x, NaNOr (fun v => v ≠ 0) cothR x (e2 x) := ovf_spec coth_pole coth_huge
  have hlo : F32.wordAbs32 polyR.lo = 1 / 2 ^ 126 := w126
  have hhi : F32.wordAbs32 polyR.hi = 1 / 64 := w6
  have s1 : ∀ x, NaNOr (fun v => v ≠ 0) cothR x (e1 x) := by
    refine cut_ne r_ok.2.2.2 (by rw [hlo]; positivity) s2 fun x hx h1 h2 => ?_
    rw [hlo] at h1; rw [hhi] at h2
    exact poly_near m f1 rfl f3 rfl b1 b3 cothR_neg (fun v => cothR_pos)
      (fun a h0 h => coth_series h0 h d1 d3) hx h1 h2
  have e : cothFn.runM m x = cutF mainT wT (cothK m) e1 x := by
    refine Mathri.F32.cutFn_runM m mainT wT (K := cothK m) (fun ux x => cothKIR_evalM m ux x)
      (elsF := e1) _ x ?_
    refine Mathri.F32.cutTryIR_evalM m polyR wT (K := polyK wT1 wT3 m)
      (fun ux x => polyKIR_evalM m ux x _ _) (elsF := e2) x ?_
    exact wordsIR_evalM m _ _ _ _ _ _ x (wordsIR_evalM m _ _ _ _ _ _ x
      (elsF := fun _ => nanEnds) (Mathri.F32.nanEndsIR_evalM m _ _))
  rw [e]
  refine cut_ne r_ok.2.2.1 (by rw [show F32.wordAbs32 mainT.lo = 1 / 64 from w6]; norm_num) s1
    (fun x hx h1 h2 => ?_) x
  rw [show F32.wordAbs32 mainT.lo = 1 / 64 from w6] at h1
  rw [show F32.wordAbs32 mainT.hi = 9 from w9] at h2
  exact cothK_near m hx h1 h2

/-! ## The entries -/

/-- `mathri_sechf_in` in the caller's mode. -/
def sechfTryIn : TryIn where
  F := sechfIn
  onRun := SechSpec32In
  promise_iff f := by
    show SechSpec32In f.run ↔ SechSpec32In (f.runM .nearest)
    rw [show f.runM .nearest = f.run from f.runM_nearest]
  fn := sechFn
  anyMode m _ hf := sech_orElse hf (sechFn_spec m)
  theorem_ := "Mathri.Special.Sech.Try.sechfTryIn"

/-- `mathri_cschf_in` in the caller's mode. -/
def cschfTryIn : TryIn where
  F := cschfIn
  onRun := CschSpec32In
  promise_iff f := by
    show CschSpec32In f.run ↔ CschSpec32In (f.runM .nearest)
    rw [show f.runM .nearest = f.run from f.runM_nearest]
  fn := cschFn
  anyMode m _ hf := pole_orElse hf (cschFn_spec m)
  theorem_ := "Mathri.Special.Sech.Try.cschfTryIn"

/-- `mathri_cothf_in` in the caller's mode. -/
def cothfTryIn : TryIn where
  F := cothfIn
  onRun := CothSpec32In
  promise_iff f := by
    show CothSpec32In f.run ↔ CothSpec32In (f.runM .nearest)
    rw [show f.runM .nearest = f.run from f.runM_nearest]
  fn := cothFn
  anyMode m _ hf := pole_orElse hf (cothFn_spec m)
  theorem_ := "Mathri.Special.Sech.Try.cothfTryIn"

end Mathri.Special.Sech.Try
