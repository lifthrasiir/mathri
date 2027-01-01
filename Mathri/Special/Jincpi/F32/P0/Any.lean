/-
`mathri_jincpif_p0_any` (`anyFn`): `2·J_1(πx)/(πx)` within an ulp in every rounding mode, with no axiom, which `mathri_jincpif_p0` runs
outside round-to-nearest: its scheme in the caller's mode, with the number of the row by `Mathri.Special.BesselJ.F32.nrM`, then rounded
to nearest on its words.
-/
module

public import Mathri.Special.Jincpi.Promise
public import Mathri.Special.Jincpi.F32.P0.Gen
public import Mathri.Special.BesselJ.F32.AnyOut
public import Mathri.Registry.Base
import Mathri.Special.Jincpi.Real
import Mathri.F32.Class
import Mathri.F32.Grid
import Mathri.F32.Cmp
import Mathri.F32.Sign

@[expose] public section

set_option exponentiation.threshold 2000
set_option maxRecDepth 2000

namespace Mathri.Special.Jincpi.F32.P0.Any

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Special.BesselJ.F32 Mathri.Special.Jincpi Mathri.Special.Jincpi.F32

/-- The program. -/
def anyFn (fma : Bool) : Fn1 := jGen fma Data.J1 "mathri_jincpif_p0_any" ixJMIR (F32.rndWIR (v# 0))

/-- Its model. -/
def anyF (m : Mode) (fma : Bool) (x : Binary32) : Binary32 :=
  let ua := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  if ua.toNat < (0x7f800000#32).toNat then F32.rndWF (valJM m fma Data.J1 (ixJM m) ua)
  else ExecFloat.Binary.ofNatBits (if ua = 0x7f800000#32 then 0#32 else 0x7fc00000#32).toNat

theorem anyFn_runM (m : Mode) (fma : Bool) : (anyFn fma).runM m = anyF m fma := by
  funext x
  have h := fun q a ρ => rowJIR_eval m fma Data.J1 (Γ := [.u32, .u32, .u32, .f32]) (fun a ρ => ixJMIR_eval m a ρ) q a ρ
  unfold anyFn jGen Fn1.runM anyF valJM aM
  simp only [Exp.evalM, Env.get, h, farJIR_eval, F32.rndWIR_evalM, decide_eq_true_eq]
  split_ifs <;> rfl

theorem anyF_near (m : Mode) (fma : Bool) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0) :
    F32.Fin32 (anyF m fma x) ∧ |F32.val (anyF m fma x) - jincpiR (F32.val x)| ≤ F32.ulp (jincpiR (F32.val x)) := by
  obtain ⟨f, k⟩ := valJM_ok m fma good hx h0 (ix := ixJM m) fun s fs s0 s1 => by
    obtain ⟨j, hj, e, l, u⟩ := nrM_spec m fs s0 (N := 24) (by norm_num) (s1.le.trans (by norm_num))
    exact ⟨j, by omega, by rw [ixJM, BitVec.toNat_mul, e, show (13#32).toNat = 13 from rfl]; omega, l, u⟩
  unfold anyF
  dsimp only
  rw [ite_eq_left (F32.fin_ax hx)]
  refine rndW_far_le f k ?_
  rw [jincpiR_abs h0]
  exact (jinc_le (by have := abs_pos.2 h0; positivity)).trans (by norm_num)

theorem anyF_ends (m : Mode) (fma : Bool) : JincpiEnds32 (anyF m fma) := by
  refine ⟨fun x hx hz => ?_, ?_, ?_, fun x hx => ?_⟩
  · have hw := F32.bits32_lt x
    have h := F32.word_zero hx hz
    rcases (by omega : ExecFloat.Binary.toNatBits x = 0 ∨ ExecFloat.Binary.toNatBits x = 0x80000000) with e | e
    · rw [word_eq e]; cases m <;> cases fma <;> decide +kernel
    · rw [word_eq e]; cases m <;> cases fma <;> decide +kernel
  · unfold anyF; dsimp only; rw [ite_eq_right (by decide +kernel)]; decide +kernel
  · unfold anyF; dsimp only; rw [ite_eq_right (by decide +kernel)]; decide +kernel
  · have h := F32.nan_ax hx
    rw [show (0x7f800001#32).toNat = 0x7f800001 from rfl, F32.ax_toNat] at h
    have e := F32.word_abs_toNat _ (F32.bits32_lt x)
    unfold anyF
    dsimp only
    rw [ite_eq_right (by rw [e, show (0x7f800000#32).toNat = 0x7f800000 from rfl]; omega), ite_eq_right (fun h' => by
      have := congrArg BitVec.toNat h'
      rw [e, show (0x7f800000#32).toNat = 0x7f800000 from rfl] at this; omega)]
    decide

theorem specM (fma : Bool) (m : Mode) : JincpiSpec32 ((anyFn fma).runM m) 0 := by
  rw [anyFn_runM]
  refine ⟨fun x hx => ?_, anyF_ends m fma⟩
  rw [zpow_zero, one_mul]
  by_cases hz : F32.val x = 0
  · rw [(anyF_ends m fma).1 x hx hz, hz]; exact one_near
  · exact anyF_near m fma hx hz

/-! ## The registrations -/

open Mathri.Registry Mathri.Special.Jincpi.F32.P0.Gen

def cert (fm : Bool) : CertifiedJincpi32 where
  fn := anyFn fm
  p := 0
  theorem_ := "Mathri.Special.Jincpi.F32.P0.Any.cert"
  sound := (funext (anyFn fm).runM_nearest : (anyFn fm).runM .nearest = (anyFn fm).run) ▸ specM fm .nearest

def anyMode (fm : Bool) : AnyMode32 where
  F := Jincpi.jincpif
  onRun f a := match a with
    | .cr => False
    | .p k => JincpiSpec32 f k
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofJincpif (cert fm)
  anyMode := specM fm
  theorem_ := "Mathri.Special.Jincpi.F32.P0.Any.specM"

theorem alt_any (p : CertifiedJincpi32) (fm : Bool) (hp : (0 : ℤ) = p.p) (m : Mode) : JincpiSpec32 (p.fn.runAlt (anyFn fm) m) p.p := by
  by_cases h : m = .nearest
  · rw [h, Fn1.runAlt_nearest]; exact p.sound
  · rw [Fn1.runAlt_ne _ _ h, ← hp]; exact specM fm m

def altFma : AltMode32 where
  F := Jincpi.jincpif
  onRun := (anyMode true).onRun
  promise_iff := (anyMode true).promise_iff
  impl := ofJincpif jincpif_p0
  alt := anyMode true
  anyMode := alt_any jincpif_p0 true rfl
  theorem_ := "Mathri.Special.Jincpi.F32.P0.Any.alt_any"

def altNoFma : AltMode32 where
  F := Jincpi.jincpif
  onRun := (anyMode false).onRun
  promise_iff := (anyMode false).promise_iff
  impl := ofJincpif jincpif_p0NoFma
  alt := anyMode false
  anyMode := alt_any jincpif_p0NoFma false rfl
  theorem_ := "Mathri.Special.Jincpi.F32.P0.Any.alt_any"

end Mathri.Special.Jincpi.F32.P0.Any
