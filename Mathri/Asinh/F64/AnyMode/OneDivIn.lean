/-
The interval versions of the binary64 `asinh`, `acosh` and `atanh` with FMA in every rounding mode
(`odAsInFn`, `odAcInFn`, `odAtInFn`): the shell of the programs without FMA
(`Mathri.Asinh.F64.AnyMode.NoFma.In`), with its tiny inputs, its ends and its integer accurate path, around
`h`, `l` and `e` of the one-division programs (`Mathri.Asinh.F64.AnyMode.OneDivLog`). The accurate paths need
the axioms `Mathri.TMD.asinh_in_tmd`, `acosh_in_tmd` and `atanh_in_tmd`.
-/
module

public import Mathri.Asinh.F64.AnyMode.OneDivSpec
public import Mathri.Asinh.F64.AnyMode.NoFma.In
public import Mathri.Asinh.Promise
public import Mathri.Promise.AnyModeIn
import Mathri.Asinh.F64.AnyMode.NoFma.Spec
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Log FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Asinh.NF (NK NKS kHalf shellIR inRangeIR slowIR asnRestIR acnRestIR atnRestIR wOneUp wOneW w26i w27i
  DA D2 E3 pool0 axw uxw)

set_option exponentiation.threshold 2000

/-! ## `h`, `l` and `w` -/

/-- Of `asinh`, on `[ax, ux, x]`. -/
def odAsHLIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64]) :=
  .let_ "a" (.ofBits64 (v# 0))
    (.unpack (names := ["T", "X"]) asXIR (lcrDDIR odP (odHLIR
      -- [e, l, v2, l0, h, …, X, T, a, ax, ux, x]
      (.tcons (sgnIR (v# 4) (v# 23)) (.tcons (sgnIR (v# 1) (v# 23)) (.tcons (v# 0) .tnil))))))

/-- Of `acosh`. -/
def odAcHLIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64]) :=
  .let_ "x" (v# 2)
    (.unpack (names := ["T", "X"]) acXIR (lcrDDIR odP (odHLIR
      (.tcons (v# 4) (.tcons (v# 1) (.tcons (v# 0) .tnil))))))

/-- Of `atanh`, halved. -/
def odAtHLIR : Exp [.u64, .u64, .f64] (.tup [.f64, .f64, .f64]) :=
  .let_ "x" (v# 2)
    (.unpack (names := ["T", "X"]) atXIR (lcrDDIR odP (odHLIR
      (.tcons (.mul64 (v# 4) (.f64 wHalfAt)) (.tcons (.mul64 (v# 1) (.f64 wHalfAt))
        (.tcons (.mul64 (v# 0) (.f64 wHalfAt)) .tnil))))))

noncomputable def odAsHL (m : Mode) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  (a64Sgn (odH m (asXd m (odAbs x)).1) x, a64Sgn (odL m (asXd m (odAbs x)).1 (asXd m (odAbs x)).2) x,
    odE m (asXd m (odAbs x)).1)

noncomputable def odAcHL (m : Mode) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  (odH m (acXd m x).1, odL m (acXd m x).1 (acXd m x).2, odE m (acXd m x).1)

noncomputable def odAtHL (m : Mode) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  (kHalf m true (odH m (atXd m x).1), kHalf m true (odL m (atXd m x).1 (atXd m x).2),
    kHalf m true (odE m (atXd m x).1))

set_option maxRecDepth 8000 in
private theorem odAsHL_eval (m : Mode) (x : Binary64) :
    odAsHLIR.evalM m pool0 (E3 x) = ((odAsHL m x).1, (odAsHL m x).2.1, (odAsHL m x).2.2, ()) := by
  unfold odAsHLIR
  simp only [Exp.evalM, Env.get, asXIR_evalM, Env.pushT, List.reverseAux]
  refine odHLIR_evalM m pool0 _ _ _ fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp only [sgnIR, Exp.evalM, Env.get]
  rfl

set_option maxRecDepth 8000 in
private theorem odAcHL_eval (m : Mode) (x : Binary64) :
    odAcHLIR.evalM m pool0 (E3 x) = ((odAcHL m x).1, (odAcHL m x).2.1, (odAcHL m x).2.2, ()) := by
  unfold odAcHLIR
  simp only [Exp.evalM, Env.get, acXIR_evalM, Env.pushT, List.reverseAux]
  refine odHLIR_evalM m pool0 _ _ _ fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp only [Exp.evalM, Env.get]
  rfl

set_option maxRecDepth 8000 in
private theorem odAtHL_eval (m : Mode) (x : Binary64) :
    odAtHLIR.evalM m pool0 (E3 x) = ((odAtHL m x).1, (odAtHL m x).2.1, (odAtHL m x).2.2, ()) := by
  unfold odAtHLIR
  simp only [Exp.evalM, Env.get, atXIR_evalM, Env.pushT, List.reverseAux]
  refine odHLIR_evalM m pool0 _ _ _ fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  simp only [Exp.evalM, Env.get]
  rfl

/-- What the ends ask of `h`, `l` and `e`. -/
private theorem od_nk (m : Mode) {X T : Binary64} {Z : ℝ} (A : DdArg X T Z) (hZ0 : 0 < Z)
    (hY : 1 / 2 ^ 27 ≤ |Real.log Z|) :
    NK (odH m X) (odL m X T) (odE m X) (Real.log Z) ∧ NKS (odH m X) (odL m X T) (odE m X) (Real.log Z) := by
  have H := (od_gen m A hZ0 hY).1
  obtain ⟨F, -, hw⟩ := lcrDD_front m Mathri.Log.F64.CR.FastData.all A.fX A.fT A.h0 A.h1 A.hT
    hZ0 A.hZ hY
  obtain ⟨fh, fl, fe, he0, he1, hl, -, -, h1, -, hh, hE, hL, e0, e1⟩ := H
  rw [show lcrH m (lcrS m odP X) (lcrV m odP X) = odH m X from rfl] at fh hh hE e0 e1 he0 he1 fe
  rw [show lcrL m odP (lcrV m odP X) (lcrS m odP X) (lcrV m odP X) (lcrDA m odP X T) = odL m X T from rfl]
    at fl hl hE hL
  rw [show lcrE m wOdE (lcrV m odP X) (odH m X) = odE m X from rfl] at fe he0 he1 e0 e1
  have hM0 := F.hM0
  have hM1 : |val (lcrS m odP X) + val (lcrV m odP X)| ≤ 1101 := by
    have := abs_add_le (val (lcrS m odP X)) (val (lcrV m odP X)); linarith only [this, F.hsb, F.htb]
  have hW0 := mul_self_nonneg (val (lcrV m odP X))
  set W := val (lcrV m odP X) * val (lcrV m odP X)
  set M := |val (lcrS m odP X) + val (lcrV m odP X)| with hMd
  push_cast at hE hL e0 e1
  have hh1 := hh.abs_le hMd.ge
  have hlo : 9999 / 10000 * M ≤ |val (odH m X)| := by
    have := abs_sub_abs_le_abs_sub (val (lcrS m odP X) + val (lcrV m odP X)) (val (odH m X))
    rw [abs_sub_comm, ← hMd] at this
    linarith only [this, hh1.1, hM0]
  have hδ : |val (odH m X) + val (odL m X T) - Real.log Z| ≤ 26 / 100 / 2 ^ 53 * M := by
    linarith only [hE, hw, hW0, hM0]
  have hl2 : |val (odL m X T)| ≤ 11 / 1000 * M := by linarith only [hL, hw, hM0]
  have hT0 : 98 / 100 * M ≤ |Real.log Z| := by
    have a1 := abs_sub_abs_le_abs_sub (val (odH m X) + val (odL m X T)) (Real.log Z)
    have a2 := abs_sub_abs_le_abs_sub (val (odH m X)) (-val (odL m X T))
    rw [abs_neg, sub_neg_eq_add] at a2
    linarith only [a1, a2, hδ, hl2, hlo, hM0]
  have hT1 : |Real.log Z| ≤ 2 ^ 11 := by
    have a1 := abs_sub_abs_le_abs_sub (Real.log Z) (val (odH m X) + val (odL m X T))
    rw [abs_sub_comm] at a1
    have a2 := abs_add_le (val (odH m X)) (val (odL m X T))
    linarith only [a1, a2, hδ, hl2, hh1.2, hM1]
  have h900 : (1 : ℝ) / 2 ^ 900 ≤ 1 / 2 ^ 400 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h400 : (1 : ℝ) / 2 ^ 400 ≤ 1 / 2 ^ 200 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))
  refine ⟨⟨fh, fl, fe, he0, he1, ?_, ?_, ?_, ?_, hl, h1, hT1, ?_⟩, ?_, ?_, ?_⟩
  · linarith only [hE, hL, e0, e1, hW0, hM0]
  · linarith only [e1, hw, hlo, hM0]
  · linarith only [hl2, hlo, hM0]
  · linarith only [hh1.2, hM1]
  · linarith only [hδ, hT0, h900, h400, hM0]
  · linarith only [hl2, hlo, hM0]
  · linarith only [hE, hL, e0, e1, hW0, hM0]
  · linarith only [hδ, hl2, hT0, h400, hM0]

/-- The sign of `x` on `h` and `l`. -/
private theorem nk_sgn {h l w x : Binary64} {T : ℝ} (H : NK h l w T) :
    NK (a64Sgn h x) (a64Sgn l x) w (if ExecFloat.Binary.toNatBits x < 2 ^ 63 then T else -T) := by
  rw [sp64_sgn, sp64_sgn]
  split_ifs
  · exact H
  have vh := val_neg H.fh
  have vl := val_neg H.fl
  have e : |-val h + -val l - -T| = |val h + val l - T| := by
    rw [show -val h + -val l - -T = -(val h + val l - T) by ring, abs_neg]
  refine ⟨neg_fin H.fh, neg_fin H.fl, H.fw, H.w0, H.w1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [vh, vl, e, abs_neg]; exact H.hm
  · rw [vh, abs_neg]; exact H.hw
  · rw [vh, vl, abs_neg, abs_neg]; exact H.hl
  · rw [vh, abs_neg]; exact H.hH
  · rw [vl, abs_neg]; exact H.l1
  · rw [abs_neg]; exact H.hY1
  · rw [abs_neg]; exact H.hY2
  · rw [vh, vl, e, abs_neg]; exact H.hf

/-! ## The programs -/

set_option compiler.extract_closed false in
/-- `asinh_in`. -/
def odAsInFn (name : String) : Fn1DI :=
  ⟨name, shellIR "asinh_in: the two neighboring doubles around asinh x, the lower one first. The float \
      operations may round in any mode." (inRangeIR (v# 0) w26i wOdBig) odAsHLIR
    (slowIR (asInAccCall DA D2) (v# 7)) (asnRestIR (asInAccCall DA D2))⟩

set_option compiler.extract_closed false in
/-- `acosh_in`. -/
def odAcInFn (name : String) : Fn1DI :=
  ⟨name, shellIR "acosh_in: the two neighboring doubles around acosh x, the lower one first. The float \
      operations may round in any mode." (inRangeIR (v# 1) wOneUp wOdBig) odAcHLIR
    (slowIR (acInAccCall DA D2) (v# 7)) (acnRestIR (acInAccCall DA D2) wOdBig)⟩

set_option compiler.extract_closed false in
/-- `atanh_in`. -/
def odAtInFn (name : String) : Fn1DI :=
  ⟨name, shellIR "atanh_in: the two neighboring doubles around atanh x, the lower one first. The float \
      operations may round in any mode." (inRangeIR (v# 0) w27i wOneW) odAtHLIR
    (slowIR (atInAccCall DA D2) (v# 7)) (atnRestIR (atInAccCall DA D2))⟩

set_option maxRecDepth 8000 in
theorem odAsIn_spec (name : String) (m : Mode) : AsinhSpec64In ((odAsInFn name).runM m) := by
  refine NF.asinh_shellIn name _ m (by decide) (by decide) (odAsHL_eval m) fun x hx h0 h1 => ?_
  rw [NF.axw_toNat] at h0 h1
  obtain ⟨A, hZ, hY, e⟩ := odAs_arg m hx (by omega) h1
  have k := nk_sgn (x := x) (od_nk m A hZ hY).1
  rwa [e] at k

set_option maxRecDepth 8000 in
theorem odAcIn_spec (name : String) (m : Mode) : AcoshSpec64In ((odAcInFn name).runM m) := by
  refine NF.acosh_shellIn name _ m (by decide) (by decide) (odAcHL_eval m) fun x h0 h1 => ?_
  rw [NF.uxw_toNat] at h0 h1
  obtain ⟨A, hZ, hY, e⟩ := odAc_arg m h0 h1
  rw [← e]
  exact (od_nk m A hZ hY).1

set_option maxRecDepth 8000 in
theorem odAtIn_spec (name : String) (m : Mode) : AtanhSpec64In ((odAtInFn name).runM m) := by
  refine NF.atanh_shellIn name _ m (odAtHL_eval m) fun x hx h0 h1 => ?_
  rw [NF.axw_toNat] at h0 h1
  obtain ⟨A, hZ, hY, e⟩ := odAt_arg m hx h0 h1
  rw [e]
  obtain ⟨k1, k2⟩ := od_nk m A hZ hY
  exact k1.half m (le_trans (by norm_num) hY) k2

end Mathri.Asinh

namespace Mathri.Asinh.F64.AnyMode.OneDivIn

open Mathri Mathri.Asinh

/-- `mathri_asinh_in` (axiom `Mathri.TMD.asinh_in_tmd`). -/
def asinh_in : AnyModeIn where
  F := asinhIn
  onRun f := AsinhSpec64In f
  promise_iff f := by
    show AsinhSpec64In f.run ↔ AsinhSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := odAsInFn "mathri_asinh_in"
  implThm := "Mathri.Asinh.odAsIn_spec"
  anyMode := odAsIn_spec _
  theorem_ := "Mathri.Asinh.odAsIn_spec"

/-- `mathri_acosh_in` (axiom `Mathri.TMD.acosh_in_tmd`). -/
def acosh_in : AnyModeIn where
  F := acoshIn
  onRun f := AcoshSpec64In f
  promise_iff f := by
    show AcoshSpec64In f.run ↔ AcoshSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := odAcInFn "mathri_acosh_in"
  implThm := "Mathri.Asinh.odAcIn_spec"
  anyMode := odAcIn_spec _
  theorem_ := "Mathri.Asinh.odAcIn_spec"

/-- `mathri_atanh_in` (axiom `Mathri.TMD.atanh_in_tmd`). -/
def atanh_in : AnyModeIn where
  F := atanhIn
  onRun f := AtanhSpec64In f
  promise_iff f := by
    show AtanhSpec64In f.run ↔ AtanhSpec64In (f.runM .nearest)
    rw [f.runM_nearest]
  fn := odAtInFn "mathri_atanh_in"
  implThm := "Mathri.Asinh.odAtIn_spec"
  anyMode := odAtIn_spec _
  theorem_ := "Mathri.Asinh.odAtIn_spec"

end Mathri.Asinh.F64.AnyMode.OneDivIn
