/-
`mathri_log10_p0`, `p2`, `p4`, `p20` and `p27` outside round-to-nearest (`Mathri.AltMode64`): in the directed
modes they run, on every input and with no change of mode, the kernel of `cr`'s fast path in the caller's
mode (`Mathri.Log.lcpFn`, printed as `mathri_log10_<acc>_any`): `p0` with a step against the mode,
faithful, the others with the plain sum, within 4 ulps. The subnormal inputs go to a program on the kernel of
`log2` (`any`), called cold. Round-to-nearest keeps each name's program. The FMA-free variants are in
`NoFma.Inst`.
-/
module

public import Mathri.Log10.F64.AnyMode.Fn
public import Mathri.Log10.F64.Inst
public import Mathri.Log10.F64.P0.Gen
public import Mathri.Log10.F64.P2.Gen
public import Mathri.Log10.F64.P20.Gen
public import Mathri.Log10.Promise
public import Mathri.Log2.F64.AnyMode.Inst
public import Mathri.Log10.F64.P4.Gen
public import Mathri.Log10.F64.P27.Gen
public import Mathri.Log.F64.AnyMode.PnFn
public import Mathri.Log10.F64.CR.FastData
import Mathri.Log.F64.AnyMode.PnSpec
import Mathri.Exp10m1.Real

@[expose] public section

namespace Mathri.Log10.F64.AnyMode.Inst

open Mathri.Log10 Mathri.Log2 Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode Fn1D)
open Mathri.Log2.F64.AnyMode.Inst (wAll alt64_all lhOK)

/-- The program of every mode on the kernel of `log2`, faithful on every input. -/
def any (name : String) : Fn1D := lgmFn Log2.F64.Data.W name

theorem any_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Log10Spec64 ((any name).runM m) 0 :=
  lgmFn_spec Log2.F64.Inst.inst Log2.F64.Inst.pinst lhOK name hm

/-- `pN` in the directed modes, on the kernel of `cr`'s fast path, faithful with `nudge`; `any` takes the
subnormal inputs. -/
def pn (nudge : Bool) (name : String) : Fn1D :=
  Mathri.Log.lcpFn nudge false false CR.FastData.P (any "log10_any") "log10_any_full" name

set_option maxRecDepth 100000 in
private theorem one0 : Mathri.Log.lcpOneOK true false false CR.FastData.P = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem one2 : Mathri.Log.lcpOneOK false false false CR.FastData.P = true := by decide +kernel

/-- Faithful. -/
theorem pn_faithful (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Log10Spec64 ((pn true name).runM m) 0 := by
  have hg := (any_spec "log10_any" hm).1
  have h := Mathri.Log.lcpFn_spec hm CR.FastData.all (by simp) (by simp)
    CR.FastData.poly (by push_cast; linarith only [Mathri.Exp10m1.ln10_lt]) (by push_cast; linarith only [Mathri.Exp10m1.ln10_lt])
    one0 (g := any "log10_any") (by simpa only [zpow_zero, one_mul, Real.logb] using hg) "log10_any_full" name
  unfold Log10Spec64 Real.logb
  have e : (2 : ℝ) ^ (0 : ℤ) = Mathri.Log.lcpU true := by norm_num [Mathri.Log.lcpU]
  rw [e]
  simpa only [pn] using h

/-- Within 4 ulps. -/
theorem pn_four (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    Log10Spec64 ((pn false name).runM m) 2 := by
  have hg := (any_spec "log10_any" hm).1
  have h := Mathri.Log.lcpFn_spec hm CR.FastData.all (by simp) (by simp)
    CR.FastData.poly (by push_cast; linarith only [Mathri.Exp10m1.ln10_lt]) (by push_cast; linarith only [Mathri.Exp10m1.ln10_lt])
    one2 (g := any "log10_any") (by simpa only [zpow_zero, one_mul, Real.logb] using hg) "log10_any_full" name
  unfold Log10Spec64 Real.logb
  have e : (2 : ℝ) ^ (2 : ℤ) = Mathri.Log.lcpU false := by norm_num [Mathri.Log.lcpU]
  rw [e]
  simpa only [pn] using h

/-- The promise of `mathri_log10_<acc>`, of the function a program computes. -/
def log10On64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => Log10Spec64CR g
  | .p n => Log10Spec64 g n

/-- A program of `log10` within `2^p` ulp run outside round-to-nearest as a `g` within `2^q` ulp, `q ≤ p`
(`Mathri.AltMode64`). -/
def altLog10 (c : CertifiedLog10) {q : ℤ} (hp : q ≤ c.p) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → Log10Spec64 (g.runM m) q)
    (thm : String) : AltMode64 :=
  ⟨log10, log10On64, fun _ a => by cases a <;> exact Iff.rfl, ofLog10 c, g, wAll,
    fun m hm => alt64_all (P := (Log10Spec64 · c.p)) c.sound
      (fun m hm => ⟨fun x hx hl => F64.close_mono ((hg m hm).1 x hx hl) hp, (hg m hm).2⟩) m hm,
    thm⟩

/-- `mathri_log10_p0`, `pn` (as `mathri_log10_p0_any`) outside round-to-nearest. -/
def p0 : AltMode64 :=
  altLog10 F64.P0.Gen.certified le_rfl (pn true "mathri_log10_p0_any") (fun _ hm => pn_faithful _ hm)
    "Mathri.Log10.F64.AnyMode.Inst.p0"

/-- `mathri_log10_p4`, `pn` (as `mathri_log10_p4_any`) outside round-to-nearest. -/
def p4 : AltMode64 :=
  altLog10 F64.P4.Gen.p4 (by decide) (pn false "mathri_log10_p4_any") (fun _ hm => pn_four _ hm)
    "Mathri.Log10.F64.AnyMode.Inst.p4"

/-- `mathri_log10_p27`, `pn` (as `mathri_log10_p27_any`) outside round-to-nearest. -/
def p27 : AltMode64 :=
  altLog10 F64.P27.Gen.p27 (by decide) (pn false "mathri_log10_p27_any") (fun _ hm => pn_four _ hm)
    "Mathri.Log10.F64.AnyMode.Inst.p27"

/-- `mathri_log10_p2`, `pn` (as `mathri_log10_p2_any`) outside round-to-nearest. -/
def p2 : AltMode64 :=
  altLog10 F64.P2.Gen.certified (by decide) (pn false "mathri_log10_p2_any") (fun _ hm => pn_four _ hm)
    "Mathri.Log10.F64.AnyMode.Inst.p2"

/-- `mathri_log10_p20`, `pn` (as `mathri_log10_p20_any`) outside round-to-nearest. -/
def p20 : AltMode64 :=
  altLog10 F64.P20.Gen.certified (by decide) (pn false "mathri_log10_p20_any") (fun _ hm => pn_four _ hm)
    "Mathri.Log10.F64.AnyMode.Inst.p20"

end Mathri.Log10.F64.AnyMode.Inst
