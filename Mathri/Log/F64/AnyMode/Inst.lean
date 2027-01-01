/-
`mathri_log_p0`, `p1`, `p2`, `p3`, `p20` and `p26` outside round-to-nearest (`Mathri.AltMode64`): in the directed
modes they run, on every input and with no change of mode, the kernel of `cr`'s fast path in the caller's
mode (`Mathri.Log.lcpFn`, printed as `mathri_log_<acc>_any`): `p0` and `p1` with a step against the mode,
faithful, the others with the plain sum, within 4 ulps. The subnormal inputs go to a program on the kernel of
`log2` (`any`), called cold. Round-to-nearest keeps each name's program. The FMA-free variants are in
`NoFma.Inst`.
-/
module

public import Mathri.Log.F64.AnyMode.Fn
public import Mathri.Log.F64.Inst
public import Mathri.Log.F64.P0.Gen
public import Mathri.Log.F64.P2.Gen
public import Mathri.Log.F64.P20.Gen
public import Mathri.Log.F64.P1.Gen
public import Mathri.Log.F64.P3.Gen
public import Mathri.Log.F64.P26.Gen
public import Mathri.Log.Promise
public import Mathri.Log2.F64.AnyMode.Inst
public import Mathri.Log.F64.AnyMode.PnFn
public import Mathri.Log.F64.CR.FastData
import Mathri.Log.F64.AnyMode.PnSpec

@[expose] public section

namespace Mathri.Log.F64.AnyMode.Inst

open Mathri.Log Mathri.Log2 Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode Fn1D)
open Mathri.Log2.F64.AnyMode.Inst (wAll alt64_all lhOK)

/-- The program of every mode on the kernel of `log2`, faithful on every input. -/
def any (name : String) : Fn1D := lnmFn Log2.F64.Data.W name

theorem any_spec (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    LogSpec64 ((any name).runM m) 0 :=
  lnmFn_spec Log2.F64.Inst.inst Log2.F64.Inst.pinst lhOK name hm

/-- `pN` in the directed modes, on the kernel of `cr`'s fast path, faithful with `nudge`; `any` takes the
subnormal inputs. -/
def pn (nudge : Bool) (name : String) : Fn1D :=
  Mathri.Log.lcpFn nudge false true CR.FastData.P (any "log_any") "log_any_full" name

set_option maxRecDepth 100000 in
private theorem one0 : Mathri.Log.lcpOneOK true false true CR.FastData.P = true := by decide +kernel

set_option maxRecDepth 100000 in
private theorem one2 : Mathri.Log.lcpOneOK false false true CR.FastData.P = true := by decide +kernel

/-- Faithful. -/
theorem pn_faithful (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    LogSpec64 ((pn true name).runM m) 0 := by
  have hg := (any_spec "log_any" hm).1
  have h := Mathri.Log.lcpFn_spec hm CR.FastData.all (fun _ => rfl) (by simp)
    CR.FastData.poly (by norm_num) (by norm_num)
    one0 (g := any "log_any") (by simpa only [zpow_zero, one_mul, div_one] using hg) "log_any_full" name
  unfold LogSpec64
  have e : (2 : ℝ) ^ (0 : ℤ) = Mathri.Log.lcpU true := by norm_num [Mathri.Log.lcpU]
  rw [e]
  simpa only [div_one, pn] using h

/-- Within 4 ulps. -/
theorem pn_four (name : String) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) :
    LogSpec64 ((pn false name).runM m) 2 := by
  have hg := (any_spec "log_any" hm).1
  have h := Mathri.Log.lcpFn_spec hm CR.FastData.all (fun _ => rfl) (by simp)
    CR.FastData.poly (by norm_num) (by norm_num)
    one2 (g := any "log_any") (by simpa only [zpow_zero, one_mul, div_one] using hg) "log_any_full" name
  unfold LogSpec64
  have e : (2 : ℝ) ^ (2 : ℤ) = Mathri.Log.lcpU false := by norm_num [Mathri.Log.lcpU]
  rw [e]
  simpa only [div_one, pn] using h

/-- The promise of `mathri_log_<acc>`, of the function a program computes. -/
def logOn64 (g : Binary64 → Binary64) : Acc → Prop
  | .cr => LogSpec64CR g
  | .p n => LogSpec64 g n

/-- A program of `log` within `2^p` ulp run outside round-to-nearest as a `g` within `2^q` ulp, `q ≤ p`
(`Mathri.AltMode64`). -/
def altLog (c : CertifiedLog) {q : ℤ} (hp : q ≤ c.p) (g : Fn1D)
    (hg : ∀ m : Mode, m = .down ∨ m = .up ∨ m = .towardZero → LogSpec64 (g.runM m) q)
    (thm : String) : AltMode64 :=
  ⟨log, logOn64, fun _ a => by cases a <;> exact Iff.rfl, ofLog c, g, wAll,
    fun m hm => alt64_all (P := (LogSpec64 · c.p)) c.sound
      (fun m hm => ⟨fun x hx hl => F64.close_mono ((hg m hm).1 x hx hl) hp, (hg m hm).2⟩) m hm,
    thm⟩

/-- `mathri_log_p0`, `pn` (as `mathri_log_p0_any`) outside round-to-nearest. -/
def p0 : AltMode64 :=
  altLog F64.P0.Gen.certified le_rfl (pn true "mathri_log_p0_any") (fun _ hm => pn_faithful _ hm)
    "Mathri.Log.F64.AnyMode.Inst.p0"

/-- `mathri_log_p1`, `pn` (as `mathri_log_p1_any`) outside round-to-nearest. -/
def p1 : AltMode64 :=
  altLog F64.P1.Gen.p1 (by decide) (pn true "mathri_log_p1_any") (fun _ hm => pn_faithful _ hm)
    "Mathri.Log.F64.AnyMode.Inst.p1"

/-- `mathri_log_p3`, `pn` (as `mathri_log_p3_any`) outside round-to-nearest. -/
def p3 : AltMode64 :=
  altLog F64.P3.Gen.p3 (by decide) (pn false "mathri_log_p3_any") (fun _ hm => pn_four _ hm)
    "Mathri.Log.F64.AnyMode.Inst.p3"

/-- `mathri_log_p26`, `pn` (as `mathri_log_p26_any`) outside round-to-nearest. -/
def p26 : AltMode64 :=
  altLog F64.P26.Gen.p26 (by decide) (pn false "mathri_log_p26_any") (fun _ hm => pn_four _ hm)
    "Mathri.Log.F64.AnyMode.Inst.p26"

/-- `mathri_log_p2`, `pn` (as `mathri_log_p2_any`) outside round-to-nearest. -/
def p2 : AltMode64 :=
  altLog F64.P2.Gen.certified (by decide) (pn false "mathri_log_p2_any") (fun _ hm => pn_four _ hm)
    "Mathri.Log.F64.AnyMode.Inst.p2"

/-- `mathri_log_p20`, `pn` (as `mathri_log_p20_any`) outside round-to-nearest. -/
def p20 : AltMode64 :=
  altLog F64.P20.Gen.certified (by decide) (pn false "mathri_log_p20_any") (fun _ hm => pn_four _ hm)
    "Mathri.Log.F64.AnyMode.Inst.p20"

end Mathri.Log.F64.AnyMode.Inst
