/-
The binary64 `hypot` without FMA outside round-to-nearest, in the caller's mode, for the programs of the
FMA-free ladder: `mathri_hypot_p0` and `_p1` first try `anFnNf`, `_p45` and `_p49` the root alone `quickFn`
(`Mathri.TryMode`), and `mathri_hypot_cr` first tries `anCRFnNf` (`Mathri.TryDir`).
-/
module

public import Mathri.Hypot.F64.AnyMode.NoFma.Fn
public import Mathri.Hypot.F64.AnyMode.Inst
public import Mathri.Hypot.Promise
public import Mathri.Hypot.F64.P1.Gen
public import Mathri.Hypot.F64.P45.Gen
public import Mathri.Hypot.F64.P49.Gen
public import Mathri.Hypot.F64.QuickInst
public import Mathri.Promise.Try
import Mathri.Hypot.F64.AnyMode.NoFma.Spec
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Hypot.F64.AnyMode.NoFma.Inst

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `c` after `anFnNf` outside round-to-nearest. -/
def alt (c : CertifiedHypot) (hp : 0 ≤ c.p) (thm : String) : TryMode :=
  ⟨hypot, fun g _ => fun
      | .cr => HypotSpec64CR (fun x y => g (x, y))
      | .p n => HypotSpec64 (fun x y => g (x, y)) n,
    fun _ a => by cases a <;> exact Iff.rfl, ofHypot c, anFnNf,
    fun m hm => AnyMode.Inst.try_grade (q := 0) hp (fun m' hm' x y => by
      rw [anFnNf_runM]; exact anFNf_spec hm' x y) c.sound m hm, thm⟩

/-- `c`, within at least `2^13` ulp, after `quickFn` outside round-to-nearest. -/
def altQuick (c : CertifiedHypot) (hp : 13 ≤ c.p) (thm : String) : TryMode :=
  ⟨hypot, fun g _ => fun
      | .cr => HypotSpec64CR (fun x y => g (x, y))
      | .p n => HypotSpec64 (fun x y => g (x, y)) n,
    fun _ a => by cases a <;> exact Iff.rfl, ofHypot c, quickFn,
    fun m hm => AnyMode.Inst.try_grade (q := 13) hp (fun m' _ x y => by
      rw [quickFn_runM]; exact quickF_spec m' x y) c.sound m hm, thm⟩

def p0 : TryMode := alt QuickInst.p0VNoFma (by decide) "Mathri.Hypot.F64.AnyMode.NoFma.Inst.p0"
def p0Scalar : TryMode :=
  alt QuickInst.p0NoFma (by decide) "Mathri.Hypot.F64.AnyMode.NoFma.Inst.p0Scalar"
def p1 : TryMode := alt P1.Gen.certified (by decide) "Mathri.Hypot.F64.AnyMode.NoFma.Inst.p1"
def p1Scalar : TryMode := alt QuickInst.p1 (by decide) "Mathri.Hypot.F64.AnyMode.NoFma.Inst.p1Scalar"
def p45 : TryMode := altQuick P45.Gen.certified (by decide) "Mathri.Hypot.F64.AnyMode.NoFma.Inst.p45"
def p49 : TryMode := altQuick P49.Gen.certified (by decide) "Mathri.Hypot.F64.AnyMode.NoFma.Inst.p49"

/-- `mathri_hypot_cr` in the directed modes, without FMA. -/
def altDir : TryDir where
  k := .f64x2
  func := "hypot"
  F := .mk fun d => norm d.1 d.2
  dom := fun _ => True
  alt := anCRFnNf
  anyMode := fun m hm d => by
    rw [Erased.out_mk]
    change ExecFloat.Binary.isNaN (anCRFnNf.runM m d.1 d.2) = true ∨
      (Fin64 d.1 ∧ Fin64 d.2) ∧ True ∧
        IsRound m (norm (val d.1) (val d.2)) (anCRFnNf.runM m d.1 d.2)
    rw [anCRFnNf_runM]
    rcases anCRNf_spec hm d.1 d.2 with c | ⟨a, b, c⟩
    · exact .inl c
    · exact .inr ⟨⟨a, b⟩, trivial, c⟩
  theorem_ := "Mathri.Hypot.F64.AnyMode.NoFma.Inst.altDir"

end Mathri.Hypot.F64.AnyMode.NoFma.Inst
