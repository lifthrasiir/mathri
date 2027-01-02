/-
`mathri_sincos_cr`: the correctly rounded binary64 `sin` and `cos` of one argument, on every input and in every
rounding mode, with FMA and without. Axioms: those of `mathri_sin_cr`, `mathri_cos_cr`, `mathri_sin_in` and
`mathri_cos_in`, whose programs are the slow path, behind a second kernel (`Mathri.Special.Sincos.midSlow`).
-/
module

public import Mathri.Special.Sincos.F64.CR.Fn
public import Mathri.Special.Sincos.F64.CR.Mid
public import Mathri.Special.Sincos.F64.CR.Quick
public import Mathri.Special.Sincos.Promise
public import Mathri.Special.Sincos.F64.CR.NoFma
public import Mathri.Sin.F64.AnyMode.SinCos
public import Mathri.Sin.F64.AnyMode.Inst
public import Mathri.Cos.F64.AnyMode.Inst
public import Mathri.Sin.F64.AnyMode.NoFma.Inst
public import Mathri.Sin.F64.AnyMode.NoFma.Mid
public import Mathri.Cos.F64.AnyMode.NoFma.Inst
public import Mathri.Sin.F64.CR.GenDd
public import Mathri.Cos.F64.CR.GenDd
public import Mathri.Sin.F64.NoFma
public import Mathri.Cos.F64.CR.NoFma
import Mathri.Sin.F64.AnyMode.FullSpec
import Mathri.Sin.F64.CR.FastTable
import Mathri.Cos.F64.AnyMode.NoFma.Spec
import Mathri.Cos.F64.Lower
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Sincos.F64.CR.Gen

open Mathri.IR Mathri.Sin Mathri.F64 FloatLib.Floats Mathri.Sin.F64.TableData

/-- The two slow paths: an end of each interval version in the directed modes. -/
theorem slow_dir {inS inC : Fn1DI} {rs rc : Fn1D} (hs : ∀ m, SinSpec64In (inS.runM m))
    (hc : ∀ m, Cos.CosSpec64In (inC.runM m)) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    (a b c d e f : String) :
    Spec64Dir m fun x => ((slowFn a b c rs inS).runM m x, (slowFn d e f rc inC).runM m x) := by
  have pick : ∀ (p : Binary64 → Prop) {l h : Binary64}, p l → p h → p (sel m l h) := by
    intro p l h h1 h2
    rcases hm with rfl | rfl | rfl <;> simp only [sel]
    · exact h1
    · exact h2
    · split_ifs <;> assumption
  refine ⟨fun x hx h0 => ?_, fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;>
    simp only [slowFn_directed _ _ _ _ _ hm]
  · have hv : Real.sin (val x) ≠ 0 := by
      by_cases h : 1 / 2 ^ 27 ≤ |val x|
      · intro h'
        have := sin_low_all hx h
        rw [h', abs_zero] at this; norm_num at this
      · have h1 := lt_trans (not_le.1 h) (by norm_num : (1 : ℝ) / 2 ^ 27 < 1)
        have p := Real.pi_gt_three
        obtain ⟨a, b⟩ := abs_lt.1 h1
        exact fun h' => h0 ((Real.sin_eq_zero_iff_of_lt_of_lt (by linarith only [a, p]) (by linarith only [b, p])).1 h')
    exact sel_spec hm ((hs m).1 x hx) hv
  · have hv : Real.cos (val x) ≠ 0 := fun h' => by
      have := Cos.d1_cos_lower (onGrid_val hx) (abs_val_lt_1024 hx)
      rw [h', abs_zero] at this; norm_num at this
    exact sel_spec hm ((hc m).1 x hx) hv
  · obtain ⟨a, b⟩ := (hs m).2.1 x hx
    obtain ⟨c, d⟩ := (hc m).2 x hx
    exact ⟨pick (fun y => ExecFloat.Binary.isNaN y = true) a b, pick (fun y => ExecFloat.Binary.isNaN y = true) c d⟩
  · rw [(hs m).2.2 x hx h0]
    exact pick (· = x) rfl rfl

/-! ## With FMA -/

set_option compiler.extract_closed false in
def sinSlow : Fn1D := slowFn "mathri_sincos_cr_sin" "sin_cr_stage2" "sin_any_in" Sin.F64.CR.GenDd.certified.fn
  Sin.F64.AnyMode.Inst.inFn

set_option compiler.extract_closed false in
def cosSlow : Fn1D := slowFn "mathri_sincos_cr_cos" "cos_cr_stage2" "cos_any_in" Cos.F64.CR.GenDd.certified.fn
  Cos.F64.AnyMode.Inst.inFn

/-- `h + l` of the second kernel. -/
def midIR (off : BitVec 32) : Exp [.f64] (.tup [.f64, .f64]) :=
  midHLIR T.ws true "trig64_any_stage2" "trig64_any_red" ahRedIR off (v# 0)

set_option compiler.extract_closed false in
def sinMid : Fn1D := midSlow true "mathri_sincos_cr_sin" "sincos_cr_sin_accurate" (midIR 0#32) sinSlow

set_option compiler.extract_closed false in
def cosMid : Fn1D := midSlow true "mathri_sincos_cr_cos" "sincos_cr_cos_accurate" (midIR 64#32) cosSlow

theorem midIR_evalM (off : BitVec 32) (m : Mode) (x : Binary64) :
    (midIR off).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((midHL T.ws m off x).1, (midHL T.ws m off x).2, ()) :=
  midHLIR_evalM T.ws true _ _ off (v# 0) m _ _ rfl (ahRedIR_evalM m x)

def names : Names := ⟨"trig64_any_red", "sincos_any_head", "sincos_cr_sin", "sincos_cr_cos", "sincos_cr_rest"⟩

set_option compiler.extract_closed false in
/-- The program of every mode, with FMA. -/
def anyFn : Fn1DI := ⟨"mathri_sincos_cr", crBody true wAhE names ahRedIR (ahSinCosKerIR T.ws) sinMid.body cosMid.body
  (restFn "mathri_sincos_cr_rest" "sincos_cr_sin" "sincos_cr_cos" sinMid cosMid).body⟩

theorem anyFn_spec (m : Mode) : Spec64CRM m (anyFn.runM m) := by
  refine cr_spec (fma := true) (E := ExecFloat.Binary.ofNatBits wAhE) (S := sinMid) (C := cosMid)
    (name := "mathri_sincos_cr_rest") (sname := "sincos_cr_sin") (cname := "sincos_cr_cos")
    (hl := fun x => (ahHL T.ws m 0#32 x, ahCosHL T.ws m x)) (fun x => ?_)
    (fun x hx hlo => ahSin_near T_ok d1TabCR_ok m hx hlo) (fun x hx hlo => ahCosHL_near T_ok d1TabCR_ok ahTurn_ok m hx hlo)
    (fun _ => ⟨?_, ?_⟩) (fun hm => midSlow_dir (midIR_evalM 0#32 m) (midIR_evalM 64#32 m) (midSin_near T_ok d1TabCR_ok m)
      (midCos_near T_ok d1TabCR_ok m) (slow_dir Sin.F64.AnyMode.Inst.inFn_spec Cos.F64.AnyMode.Inst.inFn_spec hm ..))
  · have h := crBody_evalM true wAhE names (S := sinMid.body) (C := cosMid.body)
      (rest := (restFn "mathri_sincos_cr_rest" "sincos_cr_sin" "sincos_cr_cos" sinMid cosMid).body) m
      (fun w => ExecFloat.Binary.ofNatBits w) x (ahRedIR_evalM m x)
      (ahSinCosKerIR_evalM T.ws m _ (ahRed m x).1 (ahRed m x).2.1 (ahRed m x).2.2 .nil)
    have e : ahHL T.ws m 0#32 x = ahKer T.ws m (ahRed m x).1 (ahRed m x).2.1 (ahRed m x).2.2 := by
      unfold ahHL; rw [BitVec.add_zero]
    dsimp only
    unfold Fn1DI.runM anyFn
    rw [e]
    dsimp only
    erw [h]
    split_ifs <;> rfl
  · refine midSlow_sin (midIR_evalM _ .nearest) (midSin_near T_ok d1TabCR_ok .nearest) ?_
    unfold sinSlow; rw [funext (slowFn_nearest _ _ _ _ _)]; exact Sin.F64.CR.GenDd.certified.sound
  · refine midSlow_cos (midIR_evalM _ .nearest) (midCos_near T_ok d1TabCR_ok .nearest) ?_
    unfold cosSlow; rw [funext (slowFn_nearest _ _ _ _ _)]; exact Cos.F64.CR.GenDd.certified.sound

set_option compiler.extract_closed false in
/-- The program with FMA: a shorter path to nearest in front of it. -/
def fn : Fn1DI := quickFn T.ws Sin.F64.CR.GenDd.certified.fn Cos.F64.CR.GenDd.certified.fn anyFn "mathri_sincos_cr"

/-- **`mathri_sincos_cr` is correctly rounded in every rounding mode.** -/
theorem fn_spec (m : Mode) : Spec64CRM m (fn.runM m) :=
  quickFn_spec Sin.F64.CR.GenDd.certified.sound Cos.F64.CR.GenDd.certified.sound anyFn_spec T_ok d1TabCR_ok _ m

/-! ## Without FMA -/

set_option compiler.extract_closed false in
def sinSlowNf : Fn1D := slowFn "mathri_sincos_cr_sin" "sin_cr_nf_full" "sin_any_nf_in" (NoFma.nfCRFn "mathri_sin_cr")
  Sin.F64.AnyMode.NoFma.Inst.inFn

set_option compiler.extract_closed false in
def cosSlowNf : Fn1D := slowFn "mathri_sincos_cr_cos" "cos_cr_nf_full" "cos_any_nf_in" (Cos.nfCosCRFn "mathri_cos_cr")
  Cos.F64.AnyMode.NoFma.Inst.inFn

/-- `h + l` of the second kernel. -/
def midNfIR (off : BitVec 32) : Exp [.f64] (.tup [.f64, .f64]) :=
  midHLIR T.ws false "trig64_any_nf_stage2" "trig64_any_nf_red" nfRedMIR off (v# 0)

set_option compiler.extract_closed false in
def sinMidNf : Fn1D := midSlow false "mathri_sincos_cr_sin" "sincos_cr_nf_sin_accurate" (midNfIR 0#32) sinSlowNf

set_option compiler.extract_closed false in
def cosMidNf : Fn1D := midSlow false "mathri_sincos_cr_cos" "sincos_cr_nf_cos_accurate" (midNfIR 64#32) cosSlowNf

theorem midNfIR_evalM (off : BitVec 32) (m : Mode) (x : Binary64) :
    (midNfIR off).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) =
      ((midNfHL T.ws m off x).1, (midNfHL T.ws m off x).2, ()) :=
  midHLIR_evalM T.ws false _ _ off (v# 0) m _ _ rfl (nfRedMIR_evalM m x)

def namesNf : Names :=
  ⟨"trig64_any_nf_red", "sincos_any_nf_head", "sincos_cr_nf_sin", "sincos_cr_nf_cos", "sincos_cr_nf_rest"⟩

set_option compiler.extract_closed false in
/-- The program without FMA. -/
def fnNf : Fn1DI := ⟨"mathri_sincos_cr", crBody false wAnE namesNf nfRedMIR (nfSinCosKerIR T.ws) sinMidNf.body
  cosMidNf.body (restFn "mathri_sincos_cr_rest" "sincos_cr_nf_sin" "sincos_cr_nf_cos" sinMidNf cosMidNf).body⟩

theorem fnNf_spec (m : Mode) : Spec64CRM m (fnNf.runM m) := by
  refine cr_spec (fma := false) (E := ExecFloat.Binary.ofNatBits wAnE) (S := sinMidNf) (C := cosMidNf)
    (name := "mathri_sincos_cr_rest") (sname := "sincos_cr_nf_sin") (cname := "sincos_cr_nf_cos")
    (hl := fun x => (anNfHL T.ws m 0#32 x, anNfHL T.ws m 64#32 x)) (fun x => ?_)
    (fun x hx hlo => anNfSin_near T_ok d1TabCR_ok m hx hlo) (fun x hx hlo => Cos.anNfCos_near T_ok d1TabCR_ok m hx hlo)
    (fun _ => ⟨?_, ?_⟩)
    (fun hm => midSlow_dir (midNfIR_evalM 0#32 m) (midNfIR_evalM 64#32 m) (midNfSin_near T_ok d1TabCR_ok m)
      (midNfCos_near T_ok d1TabCR_ok m)
      (slow_dir Sin.F64.AnyMode.NoFma.Inst.inFn_spec Cos.F64.AnyMode.NoFma.Inst.inFn_spec hm ..))
  · have h := crBody_evalM false wAnE namesNf (S := sinMidNf.body) (C := cosMidNf.body)
      (rest := (restFn "mathri_sincos_cr_rest" "sincos_cr_nf_sin" "sincos_cr_nf_cos" sinMidNf cosMidNf).body) m
      (fun w => ExecFloat.Binary.ofNatBits w) x (nfRedMIR_evalM m x)
      (nfSinCosKerIR_evalM T.ws m _ (nfRedM m x).1 (nfRedM m x).2.1 (nfRedM m x).2.2)
    dsimp only
    unfold Fn1DI.runM fnNf anNfHL
    rw [BitVec.add_zero]
    dsimp only
    erw [h]
    split_ifs <;> rfl
  · refine midSlow_sin (midNfIR_evalM _ .nearest) (midNfSin_near T_ok d1TabCR_ok .nearest) ?_
    unfold sinSlowNf; rw [funext (slowFn_nearest _ _ _ _ _)]; exact NoFma.nfCRFn_spec _
  · refine midSlow_cos (midNfIR_evalM _ .nearest) (midNfCos_near T_ok d1TabCR_ok .nearest) ?_
    unfold cosSlowNf; rw [funext (slowFn_nearest _ _ _ _ _)]; exact Cos.nfCosCRFn_spec _

/-! ## The registration -/

def any : CRModeIn := anySincos fn "Mathri.Special.Sincos.F64.CR.Gen.fn_spec" fn_spec

def anyNoFma : CRModeIn := anySincos fnNf "Mathri.Special.Sincos.F64.CR.Gen.fnNf_spec" fnNf_spec

def cr : InImpl sincosCR :=
  ⟨fn, "Mathri.Special.Sincos.F64.CR.Gen.fn_spec",
    some "Mathri.TMD.sin_tmd, Mathri.TMD.cos_tmd, Mathri.TMD.sin_in_tmd, Mathri.TMD.cos_in_tmd", any.sound,
    some ⟨fnNf, "Mathri.Special.Sincos.F64.CR.Gen.fnNf_spec", anyNoFma.sound⟩⟩

end Mathri.Special.Sincos.F64.CR.Gen
