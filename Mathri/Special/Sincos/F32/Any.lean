/-
`mathri_sincosf_p0` with FMA in every rounding mode, with no change of mode (docs/sincos.md). For `2^-12 ≤ |x| < 2^20`:

* in round-to-nearest the program of `Mathri.Special.Sincos.F32.Fn`;
* in the directed modes one reduction of the row kernel of `sinf` in the caller's mode (`Mathri.Sin.Row.rdM`), the
  kernel on the rows `k` and `k + 32`, and two roundings that are faithful in every mode
  (`Mathri.F64.snap_faithful`).

Any other input goes to one program for both results (`Mathri.Special.Sincos.farFn`). Each result is within an ulp, with
no axiom.
-/
module

public import Mathri.Special.Sincos.F32.Fn
public import Mathri.Special.Sincos.F32.Far
public import Mathri.Sin.F32.AnyMode.RowDir
public import Mathri.Sin.F32.P0.RowFn
public import Mathri.IR.ModeIn
import Mathri.F64.Snap

@[expose] public section

namespace Mathri.Special.Sincos

open Mathri.IR Mathri.IR.Prim Mathri.F64 Mathri.Sin Mathri.Sin.Row FloatLib.Floats

/-! ## The program -/

/-- The joint program out of the short path, called. -/
def farCall {Γ : List Ty} (dir : Bool) (k : KerImpl) (W : CRWords) (x : Exp Γ .f32) : Exp Γ (.tup [.f32, .f32]) :=
  .call (ps := [.f32]) (if dir then "sincosf_far_any" else "sincosf_far") .dontCare (farFn dir k W "").body (.tcons x .tnil)
    (params := ["x"])

/-- Round-to-nearest: `sc32IR` with FMA, and the joint program elsewhere. -/
def rnIR (k : KerImpl) (W : CRWords) : Exp [.f32] (.tup [.f32, .f32]) :=
  .ite (.expect (.ult (.isub (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word (rwLo false)))
      (.word (0x49800000#32 - rwLo false))) true)
    (.let_ "xd" (.ext (v# 0))
      (r20IR (rwC false)
        (.note (.rem "The kernel on row k0 mod 128, eight words each, and for cos a quarter turn on.") <|
         .let_ "k" (.trunc (.bits64 (v# 1)))
          (.let_ "sinx" (.let_ "i8" (.shl (.and (v# 0) (.word 127#32)) 3)
            (.rnd (.let_ "rs" (v# 2) (.let_ "is" (v# 1) kcubIR))))
          (.let_ "cosx" (.let_ "j8" (.shl (.and (.iadd (v# 1) (.word 32#32)) (.word 127#32)) 3)
            (.rnd (.let_ "rc" (v# 3) (.let_ "ic" (v# 1) kcubIR))))
          (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))
    (farCall false k W (v# 0))

/-- The directed modes. -/
def dirIR (k : KerImpl) (W : CRWords) : Exp [.f32] (.tup [.f32, .f32]) :=
  .note (.rem "The directed modes, 2^-12 <= |x| < 2^20, in the caller's mode.") <|
  .let_ "ux" (.bits (v# 0))
  (.ite (.expect (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x10000000#32)) true)
    (rdIR 0x40345f306dc9c883 0x3f90000000000000 (v# 1)
      (.note (.rem "The kernel on row k mod 128, eight words each, and for cos a quarter turn on.") <|
       .let_ "sinx" (.let_ "i8" (.shl (.and (v# 1) (.word 127#32)) 3) (.rnd (.prim snapd (.tcons ksinIR .tnil))))
      (.let_ "rc" (v# 1)
      (.let_ "cosx" (.let_ "j8" (.shl (.and (.iadd (v# 3) (.word 32#32)) (.word 127#32)) 3)
          (.rnd (.prim snapd (.tcons ksinIR .tnil))))
        (.tcons (v# 2) (.tcons (v# 0) .tnil))))))
    (farCall true k W (v# 1)))

/-- `rnIR` in round-to-nearest, `dirIR` in the other modes. -/
def anyFn (k : KerImpl) (W : CRWords) (name : String) : Fn1I := ⟨name, .ite (.expect .isRn true) (rnIR k W) (dirIR k W)⟩

/-- One result in the mode `m`. -/
def dirG (m : Mode) (c : Bool) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then rndM m (snapdS (kerD m c x)) else g x

private theorem farCall_evalM (m : Mode) {dir : Bool} (hd : dir = true ↔ m ≠ .nearest) {Γ : List Ty} (k : KerImpl)
    (W : CRWords) (e : Exp Γ .f32) (ρ : Env Γ) {x : Binary32}
    (he : e.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = x)
    (h : ¬ dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) :
    ((farCall dir k W e).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ).1 = anySinFG m (k.F m) W x ∧
      ((farCall dir k W e).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ).2.1 = Cos.anyCosFG m (k.F m) W x := by
  subst he
  have := farFn_runM m hd k W "" h
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem anyFn_nearest (k : KerImpl) (W : CRWords) (name : String) :
    (anyFn k W name).runM .nearest =
      sc32F r20 kcub (anySinFG .nearest (k.F .nearest) W) (Cos.anyCosFG .nearest (k.F .nearest) W) := by
  funext x
  unfold anyFn Fn1I.runM rnIR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, decide_true]
  change ((if dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then _ else _ : Ty.denote (.tup [.f32, .f32])).1,
    (if dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then _ else _ : Ty.denote (.tup [.f32, .f32])).2.1) =
    ((if dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then rwY r20 kcub false x else _),
      (if dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) then _ else _))
  by_cases h : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · simp only [h, ite_true]; rfl
  · simp only [h, ite_false]
    obtain ⟨a, b⟩ := farCall_evalM .nearest (dir := false) (by simp) k W (v# 0) (.cons x .nil) (x := x) rfl h
    exact Prod.ext a b

theorem anyFn_runM (k : KerImpl) (W : CRWords) (name : String) {m : Mode} (hm : m ≠ .nearest) :
    (anyFn k W name).runM m =
      fun x => (dirG m false (anySinFG m (k.F m) W) x, dirG m true (Cos.anyCosFG m (k.F m) W) x) := by
  funext x
  unfold anyFn Fn1I.runM dirIR dirG
  simp only [Exp.evalM, hm, decide_false, Env.get, decide_eq_true_eq]
  change ((if dirIn _ then _ else _ : Ty.denote (.tup [.f32, .f32])).1,
    (if dirIn _ then _ else _ : Ty.denote (.tup [.f32, .f32])).2.1) = _
  by_cases h : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))
  · simp only [h, ite_true]
    rw [rdIR_evalM m _ _ _ _ _ x rfl]
    simp only [Exp.evalM, Env.get, ksinIR_evalM]
    rfl
  · simp only [h, ite_false]
    obtain ⟨a, b⟩ := farCall_evalM m (dir := true) (by simp [hm]) k W (Γ := [.u32, .f32]) (v# 1)
      (.cons (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)) (x := x) rfl h
    exact Prod.ext a b

/-! ## The promise -/

/-- One result within an ulp. -/
private theorem dirG_ulp (m : Mode) (c : Bool) {x : Binary32}
    (h : dirIn (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))) :
    F32.Fin32 (rndM m (snapdS (kerD m c x))) ∧
      |F32.val (rndM m (snapdS (kerD m c x))) - scpFun c (F32.val x)| ≤ 2 ^ (0 : ℤ) * F32.ulp (scpFun c (F32.val x)) := by
  obtain ⟨hx, -, -, hlo, hhi⟩ := dirIn_spec h
  obtain ⟨fy, h0, he⟩ := kerD_err m c hx hlo hhi
  have h1 : |scpFun c (F32.val x)| ≤ 1 := by
    cases c
    exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
  rw [zpow_zero, one_mul]
  exact snap_faithful m fy (le_trans (by norm_num) h0) (h1.trans (by norm_num)) (he.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)))

/-- **The program keeps its promise in every rounding mode** when the two programs of every mode do. -/
theorem anyFn_spec (k : KerImpl) (W : CRWords) (name : String)
    (hs : ∀ m, SinSpecFull (anySinFG m (k.F m) W) 0) (hc : ∀ m, Cos.CosSpecFull (Cos.anyCosFG m (k.F m) W) 0) (m : Mode) :
    Spec32 ((anyFn k W name).runM m) 0 := by
  by_cases hm : m = .nearest
  · rw [hm, anyFn_nearest]; exact sc32F_spec r20_ok kcub_ok (hs _) (hc _)
  rw [anyFn_runM k W name hm]
  refine ⟨⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩, fun x hx => ?_, fun x hx => ?_⟩ <;> dsimp only <;>
    unfold dirG <;> split_ifs with h
  · exact dirG_ulp m false h
  · exact (hs m).1 x hx
  · exact absurd (dirIn_spec h).1 hx
  · exact (hs m).2.1 x hx
  · have := (dirIn_spec h).2.2.2.1; rw [h0, abs_zero] at this; norm_num at this
  · exact (hs m).2.2 x hx h0
  · exact dirG_ulp m true h
  · exact (hc m).1 x hx
  · exact absurd (dirIn_spec h).1 hx
  · exact (hc m).2 x hx

end Mathri.Special.Sincos
