/-
The programs of `Mathri.Log1p.F32.CR.LK.Arms` in MathriIR:

* `armFn`: the correctly rounded function, the same program in every rounding mode (`armFn_runM`);
* `armInFn`: the interval version, `armInF` in round-to-nearest and the slow program in the other modes
  (`armInFn_spec`).
-/
module

public import Mathri.Log1p.F32.CR.LK.Arms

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

/-- The program around the slow `f`, printed as the cold function `slow`. -/
def armFn (nf : Bool) (W : Words) (S : SmWords) (f : Fn1) (slow name : String) : Fn1 where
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
    (.ite (.expect (.eq (.bits (v# 1)) (.bits (v# 0))) true) (v# 1) (slowIR slow f (v# 8))))))))))
    (.ite armZeroIR (v# 1) (slowIR slow f (v# 1))))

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
theorem armFn_runM (nf : Bool) (m : Mode) (W : Words) (S : SmWords) (f : Fn1) (slow name : String) :
    (armFn nf W S f slow name).runM m = armShell nf m W S (f.runM m) := by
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
    simp only [armSmallIR, slowIR_evalM, Exp.evalM, Env.get, decide_eq_true_eq, bits_eq]
    unfold armLo armHi armSmall lkHiM rndM add64M f64w
    simp only [decide_eq_true_eq]
  · rw [ite_eq_right ht, ite_eq_right ht]
    simp only [armZeroIR, slowIR_evalM, Exp.evalM, Env.get, decide_eq_true_eq]

/-! ## The interval program -/

/-- The neighbour test on `hi`, `lo` (variables 0 and 1), which it returns, or `slow`. -/
def nbr32IR {Γ : List Ty} (slow : Exp (.f32 :: .f32 :: Γ) (.tup [.f32, .f32])) :
    Exp (.f32 :: .f32 :: Γ) (.tup [.f32, .f32]) :=
  .ite (.expect (.eq (.or (.and (.iadd (.isub (.bits (v# 0)) (.bits (v# 1))) (.word 1#32))
      (.word 0xfffffffd#32))
      (.shr (.xor (.bits (v# 1)) (.bits (v# 0))) 23)) (.word 0#32)) true)
    (.tcons (v# 1) (.tcons (v# 0) .tnil)) slow

theorem nbr32IR_evalM (m : Mode) {Γ : List Ty} {slow : Exp (.f32 :: .f32 :: Γ) (.tup [.f32, .f32])}
    (lo hi : Binary32) (ρ : Env Γ) {z : Binary32 × Binary32}
    (hz : slow.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons hi (.cons lo ρ)) = (z.1, z.2, ())) :
    (nbr32IR slow).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons hi (.cons lo ρ)) =
      ((F32.nbrSel32 (lo, hi) z).1, (F32.nbrSel32 (lo, hi) z).2, ()) := by
  simp only [nbr32IR, Exp.evalM, Env.get, decide_eq_true_eq, hz]
  unfold F32.nbrSel32 F32.nbrOK32
  dsimp only
  split_ifs <;> rfl

/-- The program in round-to-nearest: `g` its slow path, printed as the cold function `cold`. -/
def armInRnFn (nf : Bool) (W : Words) (S : SmWords) (g : Fn1I) (cold name : String) : Fn1I :=
  ⟨name, .let_ "ux" (.bits (v# 0)) (.ite (.expect armTestIR true)
    -- X: [ux, x];  k: [X, ux, x]
    (.note (.rem "k ~ log(1 + x) in the base: from 2^-7 on by the table, below it by a polynomial.") <|
     .let_ "X" (.ext (v# 1))
    (.let_ "k" (armKerIR nf W S)
    -- w0: [k, X, ux, x];  w1: [w0, k, X, ux, x]
    (.note (.rem "\nThe ends k -+ about half a unit: when they are neighbours, they enclose the result.") <|
     .let_ "w0" (nbrHalfIR wNbrLP (v# 0))
    (.let_ "w1" (.sub64 (v# 0) (.f64 wBr))
    -- lo: [w1, w0, k, X, ux, x], hi: [lo, w1, w0, k, X, ux, x]
    (.let_ "lo" (.rnd (.sub64 (v# 2) (.ite (armSmallIR (v# 4)) (v# 1) (v# 0))))
    (.let_ "hi" (.rnd (.add64 (v# 3) (v# 2)))
    (nbr32IR (g.cold cold (v# 7)))))))))
    (.ite armZeroIR (.tcons (v# 1) (.tcons (v# 1) .tnil)) (g.cold cold (v# 1))))⟩

/-- The program: the other modes run `g`. -/
def armInFn (nf : Bool) (W : Words) (S : SmWords) (g : Fn1I) (cold name : String) : Fn1I :=
  F32.dualInFn name (armInRnFn nf W S g cold name) ⟨cold, g.cold cold (v# 0)⟩

theorem armInRnFn_run (nf : Bool) (W : Words) (S : SmWords) (g : Fn1I) (cold name : String) (x : Binary32) :
    (armInRnFn nf W S g cold name).run x = armInF nf W S g.run x := by
  have hc : ∀ {Γ : List Ty} (y : Exp Γ .f32) (ρ : Env Γ),
      y.evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ = x →
      (g.cold cold y).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) ρ =
        ((g.run x).1, (g.run x).2, ()) := fun y ρ h => by
    rw [← evalM_rn] at h ⊢
    rw [Fn1I.cold_eval, h]
  refine in_run_of ?_
  rw [evalM_rn]
  unfold armInRnFn
  have hu : BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) = wordF x := rfl
  simp only [Exp.evalM, Env.get, hu, armTestIR_evalM]
  unfold armInF
  by_cases ht : armTest x = true
  · rw [ite_eq_left ht, ite_eq_left ht]
    have hk := armKerIR_evalM nf .nearest W S x
    unfold extM at hk
    rw [hk]
    rw [nbr32IR_evalM .nearest _ _ _ (z := g.run x) (hc _ _ (by simp only [Exp.evalM, Env.get]))]
    unfold armInEnds lpInEnds
    generalize armKer nf .nearest W S x = r
    have e : ∀ {a b : Binary32 × Binary32} (z : Binary32 × Binary32), a = b →
        ((F32.nbrSel32 a z).1, (F32.nbrSel32 a z).2, ()) =
          ((F32.nbrSel32 b z).1, (F32.nbrSel32 b z).2, ()) := fun z h => by rw [h]
    refine e _ ?_
    simp only [nbrHalfIR, armSmallIR, Exp.evalM, Env.get, decide_eq_true_eq]
    unfold armSmall
    by_cases hs : (wordF x &&& 0x7fffffff#32).toNat < (0x3c000000#32).toNat
    · simp only [hs, decide_true, ↓reduceIte]; rfl
    · simp only [hs, decide_false, Bool.false_eq_true, ↓reduceIte]; rfl
  · rw [ite_eq_right ht, ite_eq_right ht, hc (v# 1) _ (by simp only [Exp.evalM, Env.get])]
    simp only [armZeroIR, Exp.evalM, Env.get, decide_eq_true_eq]
    split_ifs <;> rfl

/-- **The program keeps a promise in every mode** that `armInF` keeps around `g` in round-to-nearest,
and `g` in every mode. -/
theorem armInFn_spec (nf : Bool) (P : (Binary32 → Binary32 × Binary32) → Prop) {W : Words} {S : SmWords} {g : Fn1I}
    (cold name : String) (hf : P (armInF nf W S g.run)) (hg : ∀ m, P (g.runM m)) (m : Mode) :
    P ((armInFn nf W S g cold name).runM m) := by
  refine F32.dualInFn_spec P name ?_ (fun m _ => ?_) m
  · rwa [show (armInRnFn nf W S g cold name).run = armInF nf W S g.run from
      funext (armInRnFn_run nf W S g cold name)]
  · exact hg m

end Mathri.Log.LK
