/-
`mathri_asecf_in` of the caller's rounding mode (`Mathri.TryIn`): in every mode its ends are right or NaN, and
then the program of round-to-nearest takes the argument. For `1 < |x| < ∞` the ends are cut from the word of

    asec x = arctan s       x > 0        s = √((x - 1)(x + 1))
    asec x = π - arctan s   x < 0

with `arctan` the any-mode kernel of the binary64 `atan` (`Mathri.Atan.amHL`, without FMA `Mathri.Atan.anfHL`),
within `2^-42` (`Mathri.Special.F32.cutFn`). No axiom: one input in `2^16` runs the program of round-to-nearest
for the test, as do `±1`, `±∞`, NaN and the `x` with `|x| < 1`.
-/
module

public import Mathri.Special.Asec.F32.IN.AnyKer
public import Mathri.Special.F32.CutTry
public import Mathri.Special.Asec.Promise
import Mathri.Atan.F64.AnyMode.Spec
import Mathri.Atan.F64.AnyMode.NoFma.Spec
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Special.Asec.F32.IN.AnyMode

open Mathri.IR Mathri.F64 Mathri.FastM Mathri.Special.Asec FloatLib.Floats
open _root_.Real
open Mathri.F32 (NaNOr nanEnds nanEndsIR cutF cutFn)
open Mathri.Atan (amHL anfHL amHLCall anfHLCall amHLCall_evalM anfHLCall_evalM)

set_option exponentiation.threshold 2000

/-! ## The programs -/

def mainR : Range := ⟨0x3f800001, 0x7f800000, 0⟩

/-- The test's bound, in the last places: `2^12`. -/
def wT : BitVec 32 := 4096#32

def fmaFn : Fn1I := cutFn mainR wT fmaKIR nanEndsIR "mathri_asecf_in"

def nofmaFn : Fn1I := cutFn mainR wT nofmaKIR nanEndsIR "mathri_asecf_in"

private theorem r_ok : mainR.ok := by unfold Range.ok mainR; norm_num

private theorem r_lo : F32.wordAbs32 mainR.lo = 1 + 1 / 2 ^ 23 := by unfold F32.wordAbs32 mainR; norm_num

private theorem spec_of {K : Exp [.u32, .f32] .f64} {hl : IR.Mode → Binary64 → Binary64 × Binary64}
    (m : IR.Mode)
    (hK : ∀ ux x, K.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) = kerF hl m x)
    (hhl : ∀ s : Binary64, Fin64 s → 1 / 2 ^ 27 ≤ |val s| → |val s| < 2 ^ 400 →
      Fin64 (hl m s).1 ∧ Fin64 (hl m s).2 ∧
        |val (hl m s).1 + val (hl m s).2 - arctan (val s)| ≤ 1 / 2 ^ 62 * |arctan (val s)| ∧
        |val (hl m s).2| ≤ |arctan (val s)| / 2 ^ 15)
    (name : String) (x : Binary32) :
    NaNOr (fun v => 1 ≤ |v| ∧ v ≠ 1) asecR x ((cutFn mainR wT K nanEndsIR name).runM m x) := by
  rw [Mathri.F32.cutFn_runM m mainR wT hK (elsF := fun _ => nanEnds) name x (Mathri.F32.nanEndsIR_evalM m _ _)]
  refine Mathri.F32.cutF_spec r_ok (T := wT) (ε := 1 / 2 ^ 42) (by decide) (by decide) (by norm_num) ?_
    (by norm_num) (fun x => Mathri.F32.nanOr_nan _ _ x) (fun x hx _ _ h1 _ => ?_) x
  · rw [show wT.toNat = 4096 from rfl]; norm_num
  · rw [r_lo] at h1
    have h2 : 1 < |F32.val x| := lt_of_lt_of_le (by norm_num) h1
    obtain ⟨a, b, c, d⟩ := ker_near m hhl hx h1
    refine ⟨⟨h2.le, fun c => ?_⟩, a, b, c, d⟩
    rw [c, abs_one] at h2
    exact lt_irrefl _ h2

theorem fmaFn_spec (m : IR.Mode) (x : Binary32) :
    NaNOr (fun v => 1 ≤ |v| ∧ v ≠ 1) asecR x (fmaFn.runM m x) :=
  spec_of m (hl := amHL) (fmaKIR_evalM m) (fun s fs h0 h1 => by
    obtain ⟨a, b, c, d⟩ := Mathri.Atan.amHL_spec m fs h0 h1
    have n := abs_nonneg (arctan (val s))
    exact ⟨a, b, by linarith only [c, n], by linarith only [d, n]⟩) _ x

theorem nofmaFn_spec (m : IR.Mode) (x : Binary32) :
    NaNOr (fun v => 1 ≤ |v| ∧ v ≠ 1) asecR x (nofmaFn.runM m x) :=
  spec_of m (hl := anfHL) (nofmaKIR_evalM m) (fun s fs h0 _ => by
    obtain ⟨a, b, c, d⟩ := Mathri.Atan.anfHL_spec m fs h0
    have n := abs_nonneg (arctan (val s))
    exact ⟨a, b, by linarith only [c, n], d⟩) _ x

/-! ## The entries -/

theorem spec_orElse {f g : Binary32 → Binary32 × Binary32} (hf : AsecSpec32In f)
    (hg : ∀ x, NaNOr (fun v => 1 ≤ |v| ∧ v ≠ 1) asecR x (g x)) :
    AsecSpec32In (fun x => if ExecFloat.Binary.isNaN (g x).1 then f x else g x) := by
  have key : ∀ x : Binary32, ¬(F32.Fin32 x ∧ 1 ≤ |F32.val x| ∧ F32.val x ≠ 1) →
      (if ExecFloat.Binary.isNaN (g x).1 then f x else g x) = f x := fun x c => by
    rcases hg x with n | s
    · exact ite_eq_left n
    · exact absurd ⟨s.1, s.2.1⟩ c
  have nf : ∀ w : Binary32, ¬F32.Fin32 w → ¬(F32.Fin32 w ∧ 1 ≤ |F32.val w| ∧ F32.val w ≠ 1) :=
    fun w h c => h c.1
  have one : F32.val (ExecFloat.Binary.ofNatBits 0x3f800000) = 1 := by
    have := (F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)).2
    push_cast at this
    exact this
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hf
  refine ⟨fun x hx ha h0 => ?_, ?_, ?_, ?_, fun x hx ha => ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs with n
    · exact h1 x hx ha h0
    · exact ((hg x).resolve_left n).2.2
  · dsimp only
    rw [key _ fun c => c.2.2 one]; exact h2
  · dsimp only
    rw [key _ (nf _ (by unfold F32.Fin32; decide +kernel))]; exact h3
  · dsimp only
    rw [key _ (nf _ (by unfold F32.Fin32; decide +kernel))]; exact h4
  · dsimp only
    rw [key x fun c => absurd c.2.1 (not_le.2 ha)]; exact h5 x hx ha
  · dsimp only
    rw [key x (nf _ fun f => Bool.false_ne_true ((F32.not_nan_of_fin f).symm.trans hx))]; exact h6 x hx

def entry (fn : Fn1I) (h : ∀ m x, NaNOr (fun v => 1 ≤ |v| ∧ v ≠ 1) asecR x (fn.runM m x)) (name : String) :
    TryIn where
  F := asecfIn
  onRun := AsecSpec32In
  promise_iff f := by
    show AsecSpec32In f.run ↔ AsecSpec32In (f.runM .nearest)
    rw [show f.runM .nearest = f.run from f.runM_nearest]
  fn := fn
  anyMode m _ hf := spec_orElse hf (h m)
  theorem_ := name

/-- `mathri_asecf_in` in the caller's mode, with FMA. -/
def asecfTryInFma : TryIn := entry fmaFn fmaFn_spec "Mathri.Special.Asec.F32.IN.AnyMode.asecfTryInFma"

/-- `mathri_asecf_in` in the caller's mode, without FMA. -/
def asecfTryIn : TryIn := entry nofmaFn nofmaFn_spec "Mathri.Special.Asec.F32.IN.AnyMode.asecfTryIn"

end Mathri.Special.Asec.F32.IN.AnyMode
