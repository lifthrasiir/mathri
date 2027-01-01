/-
The binary32 `jincpi` as a MathriIR program and its Lean model, in binary64, with the rows and the constants of `j1f`
(`Mathri.Special.BesselJ.F32`): with `a = |x|`, no less than `2^-30`, and `q = (2/π)/a`,

    a < 31/4:            J_1(πa) by a row, whose `z = πa - c` comes from two parts of `π`
    from there on:       J_1(πa) by the amplitude and the phase in `16/(πa) = 8q`; the reduction of `πa` modulo `π` is that of
                         `a` modulo 1, a shift

and `q` times it, rounded once to binary32. The parts are in any rounding mode `m` (`valJM`), with the number of the row by `ixJ` or `ixJM`.
-/
module

public import Mathri.Special.BesselJ.F32.Fn

@[expose] public section

namespace Mathri.Special.Jincpi.F32

open Mathri.IR Mathri.F64 Mathri.Special.BesselI.F32 Mathri.Special.BesselJ.F32 FloatLib.Floats

/-- `π` in two parts, the first of 27 bits; `2/π`, `2^31` and `8`. -/
def wP1 : ℕ := 0x400921fb54000000
def wP2 : ℕ := 0x3e210b4611a62633
def wQ : ℕ := 0x3fe45f306dc9c883
def w31 : ℕ := 0x41e0000000000000
def w8 : ℕ := 0x4020000000000000

/-- `J_1(πa)` below `31/4`, `ix` being the number of the row. -/
def rowJ (m : Mode) (fma : Bool) (D : Dt) (ix : Binary64 → BitVec 32) (a : Binary64) : Binary64 :=
  let p := mul64M m a (ExecFloat.Binary.ofNatBits wP1)
  let t := mul64M m a (ExecFloat.Binary.ofNatBits wP2)
  let r := ix (add64M m p t)
  rowZV m fma D.T r (add64M m (sub64M m p (rwF D.T r 0)) t)

/-- `2^63·(b + 1/4)` modulo `2^64`. -/
def gV (m : Mode) (b : Binary64) : BitVec 64 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (add64M m b (ExecFloat.Binary.ofNatBits w31)))) <<< 42 + 0x2000000000000000#64

/-- `a` without its multiple of 2, or all of it: 0 from `2^24` on, where `a` is an even integer. -/
def aE (m : Mode) (ua : BitVec 32) : Binary64 :=
  extM m (ExecFloat.Binary.ofNatBits (if ua.toNat < (0x4b800000#32).toNat then ua else 0#32).toNat)

/-- `J_1(πa)` from `31/4` on; `y = 16/(πa)`. -/
def farJ (m : Mode) (fma : Bool) (D : Dt) (ua : BitVec 32) (y : Binary64) : Binary64 :=
  let G := gV m (aE m ua)
  ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (farW m fma D.W G y))) ^^^
    (G &&& 0x8000000000000000#64)).toNat

/-- `|x|`, no less than `2^-30`. -/
def aM (m : Mode) (ua : BitVec 32) : Binary64 :=
  extM m (ExecFloat.Binary.ofNatBits (if ua.toNat < (0x30800000#32).toNat then 0x30800000#32 else ua).toNat)

/-- The value before the rounding. -/
def valJM (m : Mode) (fma : Bool) (D : Dt) (ix : Binary64 → BitVec 32) (ua : BitVec 32) : Binary64 :=
  let a := aM m ua
  let q := div64M m (ExecFloat.Binary.ofNatBits wQ) a
  mul64M m (if ua.toNat < (0x40f80000#32).toNat then rowJ m fma D ix a else farJ m fma D ua (mul64M m (ExecFloat.Binary.ofNatBits w8) q)) q

/-- `valJM` in round-to-nearest. -/
def valJ (fma : Bool) (D : Dt) (ua : BitVec 32) : Binary64 := valJM .nearest fma D ixJ ua

/-- The model. -/
def jF (fma : Bool) (D : Dt) (x : Binary32) : Binary32 :=
  let ua := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  if ua.toNat < (0x7f800000#32).toNat then rndF (valJ fma D ua)
  else ExecFloat.Binary.ofNatBits (if ua = 0x7f800000#32 then 0#32 else 0x7fc00000#32).toNat

/-- `rowJ`, on `[q, a, …]`, `ix` on `[p + t, t, p, q, a, …]`. -/
def rowJIR (fma : Bool) (D : Dt) {Γ : List Ty} (ix : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .u32) : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "p" (.mul64 (v# 1) (.f64 wP1)) <|
  .let_ "t" (.mul64 (v# 2) (.f64 wP2)) <|
  .let_ "r" (.let_ "s" (.add64 (v# 1) (v# 0)) ix) <|
  .let_ "z" (.add64 (.sub64 (v# 2) (rwIR D.nm D.T (v# 0) 0)) (v# 1)) (rowZIR D.nm fma D.T)

theorem rowJIR_eval (m : Mode) (fma : Bool) (D : Dt) {Γ : List Ty} {ix : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .u32}
    {iv : Binary64 → BitVec 32} (hi : ∀ a ρ, ix.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a ρ) = iv a) (q a : Binary64) (ρ : Env Γ) :
    (rowJIR fma D ix).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons q (.cons a ρ)) = rowJ m fma D iv a := by
  simp only [rowJIR, Exp.evalM, Env.get, hi, rowZIR_eval]; rfl

/-- `farJ`, on `[q, a, ua, …]`. -/
def farJIR (fma : Bool) (D : Dt) {Γ : List Ty} : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64 :=
  .note (.rem "G = 2^63*(|x| + 1/4) mod 2^64: its top bit is the sign, the others the distance from the zeros") <|
  .let_ "ub" (.ite (.ult (v# 2) (.word 0x4b800000#32)) (v# 2) (.word 0#32)) <|
  .let_ "G" (.iadd (.shl (.bits64 (.add64 (.ext (.ofBits (v# 0))) (.f64 w31))) 42) (.word 0x2000000000000000#64)) <|
  .let_ "y" (.mul64 (.f64 w8) (v# 2)) (farGIR fma D.W)

theorem farJIR_eval (m : Mode) (fma : Bool) (D : Dt) {Γ : List Ty} (q a : Binary64) (ua : BitVec 32) (ρ : Env Γ) :
    (farJIR fma D).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons q (.cons a (.cons ua ρ))) =
      farJ m fma D ua (mul64M m (ExecFloat.Binary.ofNatBits w8) q) := by
  simp only [farJIR, Exp.evalM, Env.get, farGIR_eval, decide_eq_true_eq]; rfl

/-- The program, with the number `ix` of the row and the last rounding `out`. -/
def jGen (fma : Bool) (D : Dt) (name : String) (ix : Exp [.f64, .f64, .f64, .f64, .f64, .u32, .u32, .u32, .f32] .u32)
    (out : Exp [.f64, .u32, .u32, .f32] .f32) : Fn1 := ⟨name,
  -- [ua, x]
  .let_ "ua" (.and (.bits (v# 0)) (.word 0x7fffffff#32)) <|
  .ite (.expect (.ult (v# 0) (.word 0x7f800000#32)) true)
    (.let_ "um" (.ite (.ult (v# 0) (.word 0x30800000#32)) (.word 0x30800000#32) (v# 0)) <|
     .let_ "v" (.let_ "ur" (v# 1) <| .let_ "a" (.ext (.ofBits (v# 1))) <|
       .let_ "q" (.div64 (.f64 wQ) (v# 0)) <|
       .mul64 (.ite (.ult (v# 2) (.word 0x40f80000#32))
         (.note (.rem "|x| < 7.75: a polynomial about the centre of the row, a zero of the function if it has one") (rowJIR fma D ix))
         (farJIR fma D)) (v# 0)) <|
     out)
    (.note (.rem "+-inf and NaN") <|
     .ofBits (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.word 0#32) (.word 0x7fc00000#32)))⟩

/-- The program in round-to-nearest. -/
def jFn (fma : Bool) (D : Dt) (name : String) : Fn1 := jGen fma D name ixJIR (.rnd (v# 0))

theorem jFn_run (fma : Bool) (D : Dt) (name : String) (x : Binary32) : (jFn fma D name).run x = jF fma D x := by
  rw [← Fn1.runM_nearest]
  have h := fun q a ρ => rowJIR_eval .nearest fma D (Γ := [.u32, .u32, .u32, .f32]) (fun a ρ => ixJIR_eval a ρ) q a ρ
  unfold jFn jGen Fn1.runM jF valJ valJM aM
  simp only [Exp.evalM, Env.get, h, farJIR_eval, decide_eq_true_eq]
  split_ifs <;> rfl

end Mathri.Special.Jincpi.F32
