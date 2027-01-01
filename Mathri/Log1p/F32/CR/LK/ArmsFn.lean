/-
The programs of `Mathri.Log1p.F32.CR.LK.Arms` in MathriIR:

* `armFn`: the correctly rounded function, the same program in every rounding mode (`armFn_runM`); for `log1pf`
  (`tn`) with `Mathri.Log1p.tinyArmIR` in front of its slow program;
* `armInFn`: the interval version, in every rounding mode too (`armInFn_runM`).
-/
module

public import Mathri.Log1p.F32.CR.LK.Arms
public import Mathri.Log1p.F32.CR.LK.TinyArm
public import Mathri.IR.Cold
public import Mathri.IR.ModeIn

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## Pieces, in the context `[ux, x]` or below it -/

def armTestIR : Exp [.u32, .f32] .bool :=
  .ite (.ult (.isub (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x03800000#32)) (.word 0x7c000000#32))
    (.ult (v# 0) (.word 0xbf800000#32)) (.bconst false)

/-- `|x| < 2^-7`, on the word `u`. -/
def armSmallIR {Γ : List Ty} (u : Exp Γ .u32) : Exp Γ .bool :=
  .ult (.and u (.word 0x7fffffff#32)) (.word 0x3c000000#32)

/-- The kernel `k`, on `[X, ux, x]`. -/
def armKerIR (nf : Bool) (W : Words) (S : SmWords) : Exp [.f64, .u32, .f32] .f64 :=
  .ite (.expect (armSmallIR (v# 1)) false) (smKerIR nf S) (kerIR nf W (.add64 (.f64 wOne64) (v# 0)))

/-- `x = ±0`. -/
def armZeroIR : Exp [.u32, .f32] .bool := .eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)

theorem armTestIR_evalM (m : Mode) (x : Binary32) :
    armTestIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (wordF x) (.cons x .nil)) = armTest x := by
  simp only [armTestIR, Exp.evalM, Env.get, decide_eq_true_eq]; rfl

theorem armSmallIR_evalM (m : Mode) {Γ : List Ty} (u : Exp Γ .u32) (ρ : Env Γ) (x : Binary32)
    (h : u.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = wordF x) :
    (armSmallIR u).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = armSmall x := by
  simp only [armSmallIR, Exp.evalM, h]; rfl

theorem armKerIR_evalM (nf : Bool) (m : Mode) (W : Words) (S : SmWords) (x : Binary32) :
    (armKerIR nf W S).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (extM m x) (.cons (wordF x) (.cons x .nil))) = armKer nf m W S x := by
  have h1 := armSmallIR_evalM m (v# 1 : Exp [.f64, .u32, .f32] .u32)
    (.cons (extM m x) (.cons (wordF x) (.cons x .nil))) x rfl
  have h2 : (kerIR nf W (.add64 (.f64 wOne64) (v# 0))).evalM m (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (extM m x) (.cons (wordF x) (.cons x .nil)) : Env [.f64, .u32, .f32]) =
        kerM nf m W (opArg m x) := by
    rw [kerIR_evalM]; rfl
  unfold armKerIR armKer
  simp only [Exp.evalM, h1, h2, smKerIR_evalM]

/-! ## The correctly rounded program -/

/-- The slow program `f`, called cold, behind the tiny inputs of `log1pf` where `tn`. -/
def armSlowIR (tn : Bool) (slow : String) (f : Fn1) {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .f32 :=
  if tn then Mathri.Log1p.tinyArmIR x (slowIR slow f x) else slowIR slow f x

/-- Its function in the mode `m`. -/
def armSlow (tn : Bool) (m : Mode) (f : Binary32 → Binary32) : Binary32 → Binary32 :=
  if tn then Mathri.Log1p.tinyArmF m f else f

theorem armSlowIR_evalM (tn : Bool) (m : Mode) (slow : String) (f : Fn1) {Γ : List Ty} (x : Exp Γ .f32)
    (ρ : Env Γ) : (armSlowIR tn slow f x).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      armSlow tn m (f.runM m) (x.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  cases tn
  · exact slowIR_evalM m slow f x ρ
  · exact Mathri.Log1p.tinyArmIR_evalM m rfl (slowIR_evalM m slow f x ρ)

/-- The program around the slow `f`, printed as the cold function `slow`. -/
def armFn (tn nf : Bool) (W : Words) (S : SmWords) (f : Fn1) (slow name : String) : Fn1 where
  name := name
  body := .note (.rem "Both arms around one test, and the slow function where it cannot decide.") <|
    .let_ "ux" (.bits (v# 0)) (.ite (.expect armTestIR true)
    -- X: [ux, x];  k: [X, ux, x]
    (.note (.rem "k ~ log(1 + x) in the base: from 2^-7 on by the table, below it by a polynomial.") <|
     .let_ "X" (.ext (v# 1))
    (.let_ "k" (armKerIR nf W S)
    -- a, b, b' : [k, X, ux, x]
    (.note (.rem "\nThe result lies in [k, k + 2^-38], or in k*(1 -+ 2^-41) below 2^-7. If both ends") <|
     .note (.rem "round to the same number, it is the result.") <|
     .let_ "a" (lpMaIR nf (v# 0) (.f64 wSmN) (v# 0))
    (.let_ "b" (lpMaIR nf (v# 1) (.f64 wSmE) (v# 1))
    (.let_ "bp" (.add64 (v# 2) (.f64 wBr))
    -- A, B: [b', b, a, k, X, ux, x]
    (.let_ "A" (.rnd (.ite (armSmallIR (v# 5)) (v# 2) (v# 3)))
    (.let_ "B" (.rnd (.ite (armSmallIR (v# 6)) (v# 2) (v# 1)))
    -- [B, A, b', b, a, k, X, ux, x]
    (.ite (.expect (.eq (.bits (v# 1)) (.bits (v# 0))) true) (v# 1) (armSlowIR tn slow f (v# 8))))))))))
    (.ite armZeroIR (v# 1) (armSlowIR tn slow f (v# 1))))

private theorem bits_eq (y z : Binary32) : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits y) =
    BitVec.ofNat 32 (ExecFloat.Binary.toNatBits z)) ↔ y = z := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h' := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (F32.bits32_lt y),
    Nat.mod_eq_of_lt (F32.bits32_lt z)] at h'
  rw [← ExecFloat.Binary.ofNatBits_toNatBits y, h', ExecFloat.Binary.ofNatBits_toNatBits]

/-- `runM` on a program given by its body. -/
private theorem fn1_runM (name : String) (b : Exp [.f32] .f32) (m : Mode) (x : Binary32) :
    (Fn1.mk name b).runM m x = b.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil) := rfl

/-- **The program in the mode `m` is the model.** -/
theorem armFn_runM (tn nf : Bool) (m : Mode) (W : Words) (S : SmWords) (f : Fn1) (slow name : String) :
    (armFn tn nf W S f slow name).runM m = armShell nf m W S (armSlow tn m (f.runM m)) := by
  funext x
  have hu : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = wordF x := rfl
  have ho : (ExecFloat.Binary.toNatBits x).cast = ExecFloat.Binary.toNatBits x := rfl
  unfold armFn
  rw [fn1_runM]
  simp only [Exp.evalM, Env.get, hu, armTestIR_evalM, lpMaIR_evalM]
  unfold armShell
  by_cases ht : armTest x = true
  · rw [ite_eq_left ht, ite_eq_left ht]
    have hk := armKerIR_evalM nf m W S x
    unfold extM at hk
    rw [hk]
    simp only [armSmallIR, armSlowIR_evalM, Exp.evalM, Env.get, decide_eq_true_eq, bits_eq]
    unfold armLo armHi armSmall lkHiM rndM add64M f64w
    simp only [decide_eq_true_eq]
  · rw [ite_eq_right ht, ite_eq_right ht]
    simp only [armZeroIR, armSlowIR_evalM, Exp.evalM, Env.get, decide_eq_true_eq]

/-! ## The interval program -/

/-- The program around the slow `g`, printed as the cold function `cold`. -/
def armInFn (nf : Bool) (W : Words) (S : SmWords) (g : Fn1I) (cold name : String) : Fn1I :=
  ⟨name, .let_ "ux" (.bits (v# 0)) (.ite (.expect armTestIR true)
    -- X: [ux, x];  k: [X, ux, x]
    (.note (.rem "k ~ log(1 + x) in the base: from 2^-7 on by the table, below it by a polynomial.") <|
     .let_ "X" (.ext (v# 1))
    (.let_ "k" (armKerIR nf W S)
    (.note (.rem "\nThe result lies in [k, k + 2^-38], or in k*(1 -+ 2^-41) below 2^-7.") <|
     .let_ "a" (.ite (armSmallIR (v# 2)) (lpMaIR nf (v# 0) (.f64 wSmN) (v# 0)) (v# 0))
    -- b: [a, k, X, ux, x]
    (.let_ "b" (.ite (armSmallIR (v# 3)) (lpMaIR nf (v# 1) (.f64 wSmE) (v# 1)) (.add64 (v# 1) (.f64 wBr)))
    (F32.brkIR (g.cold cold (v# 6)))))))
    (.ite armZeroIR (.tcons (v# 1) (.tcons (v# 1) .tnil)) (g.cold cold (v# 1))))⟩

theorem armInFn_runM (nf : Bool) (m : Mode) (W : Words) (S : SmWords) (g : Fn1I) (cold name : String) :
    (armInFn nf W S g cold name).runM m = armInF nf m W S (g.runM m) := by
  funext x
  have hu : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = wordF x := rfl
  have hc : ∀ {Γ : List Ty} (y : Exp Γ .f32) (ρ : Env Γ),
      y.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ = x →
      (g.cold cold y).evalM m (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        ((g.runM m x).1, (g.runM m x).2, ()) := fun y ρ h => by subst h; rfl
  have h0 : (armInFn nf W S g cold name).runM m x =
      (((armInFn nf W S g cold name).body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)).1,
        ((armInFn nf W S g cold name).body.evalM m (fun w => ExecFloat.Binary.ofNatBits w)
          (.cons x .nil)).2.1) := rfl
  rw [h0]
  unfold armInFn armInF
  simp only [Exp.evalM, Env.get, hu, armTestIR_evalM]
  by_cases ht : armTest x = true
  · rw [ite_eq_left ht, ite_eq_left ht]
    have hk := armKerIR_evalM nf m W S x
    unfold extM at hk
    rw [hk, F32.brkIR_evalM m _ _ _ (z := g.runM m x) (fun w => hc _ _ (by simp only [Exp.evalM, Env.get]))]
    have ea : ∀ {a b a' b' : Binary64} (z : Binary32 × Binary32), a = a' → b = b' →
        ((F32.brkSel a b z).1, (F32.brkSel a b z).2) = F32.brkSel a' b' z := fun z h1 h2 => by rw [h1, h2]
    refine ea _ ?_ ?_
    · unfold armLo armSmall
      simp only [armSmallIR, lpMaIR_evalM, Exp.evalM, Env.get, decide_eq_true_eq]
    · unfold armHi armSmall lkHiM
      simp only [armSmallIR, lpMaIR_evalM, Exp.evalM, Env.get, decide_eq_true_eq]
  · rw [ite_eq_right ht, ite_eq_right ht, hc (v# 1) _ (by simp only [Exp.evalM, Env.get])]
    simp only [armZeroIR, Exp.evalM, Env.get, decide_eq_true_eq]
    split_ifs <;> rfl

end Mathri.Log.LK
