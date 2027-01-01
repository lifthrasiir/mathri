/-
The binary32 `j0`, `j1`, `y0` and `y1` as MathriIR programs and their Lean model, in binary64 for `a = |x|`:

    Y, x < 2^-7:   two polynomials in `x²` and `log x` (`Mathri.Special.BesselJ.F32.smY`)
    a < 49/2:      a row of the table: `f + z·h(z)`, `z = a - c`, with `c` next to the zero that the row may have
    from there on: `±sin r` times an amplitude, `r` being the distance of `x + φ(x)` from the zeros, reduced modulo π in
                   64-bit integers (`Mathri.Special.BesselJ.F32.farV`)

One rounding to binary32 ends. `J_1` takes the sign of `x`.
-/
module

public import Mathri.Special.BesselJ.F32.FarIR
public import Mathri.Special.BesselJ.F32.Ix
public import Mathri.Special.BesselJ.F32.Row
public import Mathri.Special.BesselJ.F32.Near
public import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Special.BesselJ.F32

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- What a function has of its own: the name and the table of the rows, the constants of the far path and, for `Y`, the
coefficients below `2^-7`. -/
structure Dt where
  nm : String
  T : List (BitVec 64)
  W : FarW
  A : List ℕ
  B : List ℕ

/-- The tables of `1/π`. -/
def hiT : List (BitVec 64) := Mathri.Sin.phHI Mathri.Real.piLo 129
def midT : List (BitVec 64) := Mathri.Sin.phMID Mathri.Real.piLo 129

/-! ## `J` -/

/-- `J_n(a)` in the mode `m`; `ux` is the word of `x`, `r` the row. -/
def valJM (m : Mode) (fma : Bool) (D : Dt) (r : BitVec 32) (ux : BitVec 32) (a : Binary64) : Binary64 :=
  if (ux &&& 0x7fffffff#32).toNat < (0x41c40000#32).toNat then rowV m fma D.T r a else farV m fma hiT midT D.W ux a

/-- `valJM` in round-to-nearest. -/
def valJ (fma : Bool) (D : Dt) (ux : BitVec 32) (a : Binary64) : Binary64 := valJM .nearest fma D (ixJ a) ux a

/-- `valJM`, on `[a, ux, …]`, with the row `r` of `[a, a, ux, …]`. -/
def valJMIR (fma : Bool) (D : Dt) {Γ : List Ty} (r : Exp (.f64 :: .f64 :: .u32 :: Γ) .u32) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .ite (.ult (.and (v# 1) (.word 0x7fffffff#32)) (.word 0x41c40000#32))
    (.note (.rem "|x| < 24.5: a polynomial about the centre of the row, a zero of the function if it has one") <|
     .let_ "xr" (v# 0) (.let_ "r" r (rowIR D.nm fma D.T)))
    (farIR fma hiT midT D.W)

/-- `valJ`, on `[a, ux, …]`. -/
def valJIR (fma : Bool) (D : Dt) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 := valJMIR fma D ixJIR

theorem valJMIR_eval (m : Mode) (fma : Bool) (D : Dt) {Γ : List Ty} {r : Exp (.f64 :: .f64 :: .u32 :: Γ) .u32} {i : BitVec 32} (a : Binary64)
    (ux : BitVec 32) (ρ : Env Γ) (hr : r.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons a (.cons ux ρ))) = i) :
    (valJMIR fma D r).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = valJM m fma D i ux a := by
  unfold valJMIR valJM
  simp only [Exp.evalM, Env.get, hr, rowIR_eval, farIR_eval, decide_eq_true_eq]

theorem valJIR_eval (fma : Bool) (D : Dt) {Γ : List Ty} (a : Binary64) (ux : BitVec 32) (ρ : Env Γ) :
    (valJIR fma D).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = valJ fma D ux a := by
  exact valJMIR_eval _ _ _ _ _ _ (ixJIR_eval _ _)

/-- `v` with the sign of `x`. -/
def sgV (ux : BitVec 32) (v : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)) ^^^ (ux.setWidth 64 <<< 32 &&& 0x8000000000000000#64)).toNat

/-- The model of `J_n`. -/
def jF (fma : Bool) (n : ℕ) (D : Dt) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    let v := valJ fma D ux (extF (ExecFloat.Binary.abs x))
    rndF (if n = 0 then v else sgV ux v)
  else ExecFloat.Binary.ofNatBits
    (if ux &&& 0x7fffffff#32 = 0x7f800000#32 then (if n = 0 then 0#32 else ux &&& 0x80000000#32) else 0x7fc00000#32).toNat

/-- The program. -/
def jFn (fma : Bool) (n : ℕ) (D : Dt) (name : String) : Fn1 := ⟨name,
  -- [ux, x]
  .let_ "ux" (.bits (v# 0)) <|
  .ite (.expect (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32)) true)
    (.let_ "a" (.ext (.abs (v# 1))) <|
     .let_ "v" (valJIR fma D) <|
     .rnd (if n = 0 then v# 0 else .ofBits64 (.xor (.bits64 (v# 0)) (.and (.shl (.zext (v# 2)) 32) (.word 0x8000000000000000#64)))))
    (.note (.rem "+-inf and NaN") <|
     .ofBits (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (if n = 0 then .word 0#32 else .and (v# 0) (.word 0x80000000#32)) (.word 0x7fc00000#32)))⟩

theorem jFn_run (fma : Bool) (n : ℕ) (D : Dt) (name : String) (x : Binary32) : (jFn fma n D name).run x = jF fma n D x := by
  rw [← Fn1.runM_nearest]
  unfold jFn Fn1.runM jF sgV
  by_cases hn : n = 0
  · simp only [Exp.evalM, Env.get, valJIR_eval, decide_eq_true_eq, hn, ite_true]
    split_ifs <;> rfl
  · simp only [Exp.evalM, Env.get, valJIR_eval, decide_eq_true_eq, hn, ite_false]
    split_ifs <;> rfl

/-! ## `Y` -/

/-- `Y_n(a)`, `a > 0`, in the mode `m`, with the logarithm `L` of `a` and the row `r`. -/
def valYM (m : Mode) (fma : Bool) (n : ℕ) (D : Dt) (L : Binary64) (r : BitVec 32) (ux : BitVec 32) (a : Binary64) : Binary64 :=
  if ux.toNat < (0x3c000000#32).toNat then smY m fma n D.A D.B L a
  else if ux.toNat < (0x41c40000#32).toNat then rowV m fma D.T r a else farV m fma hiT midT D.W ux a

/-- `valYM` in round-to-nearest. -/
def valY (fma : Bool) (n : ℕ) (D : Dt) (ux : BitVec 32) (a : Binary64) : Binary64 :=
  valYM .nearest fma n D (BesselK.F32.lg fma a) (ixY ux a) ux a

/-- `valYM`, on `[a, ux, …]`, with the logarithm `lx` of `[s, a, a, ux, …]` and the row `r` of `[a, ux, a, a, ux, …]`. -/
def valYMIR (fma : Bool) (n : ℕ) (D : Dt) {Γ : List Ty} (lx : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64)
    (r : Exp (.f64 :: .u32 :: .f64 :: .f64 :: .u32 :: Γ) .u32) : Exp (.f64 :: .u32 :: Γ) .f64 :=
  .ite (.ult (v# 1) (.word 0x3c000000#32))
    (.note (.rem "x < 2^-7: two polynomials in x^2 and log(x)") <| smYIR fma n D.A D.B lx)
    (.ite (.ult (v# 1) (.word 0x41c40000#32))
      (.note (.rem "x < 24.5: a polynomial about the centre of the row, a zero of the function if it has one") <|
       .let_ "xr" (v# 0) (.let_ "r" (.let_ "ur" (v# 2) (.let_ "ar" (v# 1) r)) (rowIR D.nm fma D.T)))
      (farIR fma hiT midT D.W))

/-- `valY`, on `[a, ux, …]`. -/
def valYIR (fma : Bool) (n : ℕ) (D : Dt) {Γ : List Ty} : Exp (.f64 :: .u32 :: Γ) .f64 :=
  valYMIR fma n D (.let_ "xl" (v# 1) (BesselK.F32.lgIR fma)) ixYIR

theorem valYMIR_eval (m : Mode) (fma : Bool) (n : ℕ) (D : Dt) {Γ : List Ty} {lx : Exp (.f64 :: .f64 :: .u32 :: Γ) .f64}
    {r : Exp (.f64 :: .u32 :: .f64 :: .f64 :: .u32 :: Γ) .u32} {L : Binary64} {i : BitVec 32} (a : Binary64) (ux : BitVec 32) (ρ : Env Γ)
    (hl : lx.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons (mul64M m a a) (.cons a (.cons ux ρ))) = L)
    (hr : r.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux (.cons a (.cons a (.cons ux ρ))))) = i) :
    (valYMIR fma n D lx r).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = valYM m fma n D L i ux a := by
  have hs := smYIR_eval m fma n D.A D.B lx a L (.cons ux ρ) hl
  unfold valYMIR valYM
  simp only [Exp.evalM, Env.get, hs, hr, rowIR_eval, farIR_eval, decide_eq_true_eq]

theorem valYIR_eval (fma : Bool) (n : ℕ) (D : Dt) {Γ : List Ty} (a : Binary64) (ux : BitVec 32) (ρ : Env Γ) :
    (valYIR fma n D).evalM .nearest (fun w => ExecFloat.Binary.ofNatBits w) (.cons a (.cons ux ρ)) = valY fma n D ux a :=
  valYMIR_eval _ _ _ _ _ _ _ (by simp only [Exp.evalM, Env.get, BesselK.F32.lgIR_eval]) (ixYIR_eval _ _ _)

/-- `±0`, `x < 0`, `±∞` and NaN: the result's word. -/
def coldY (ux : BitVec 32) : BitVec 32 :=
  if ux &&& 0x7fffffff#32 = 0#32 then 0xff800000#32 else if ux = 0x7f800000#32 then 0#32 else 0x7fc00000#32

/-- The model of `Y_n`. -/
def yF (fma : Bool) (n : ℕ) (D : Dt) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux - 1#32).toNat < (0x7f7fffff#32).toNat then rndF (valY fma n D ux (extF x)) else ExecFloat.Binary.ofNatBits (coldY ux).toNat

/-- The program. -/
def yFn (fma : Bool) (n : ℕ) (D : Dt) (name : String) : Fn1 := ⟨name,
  -- [ux, x]
  .let_ "ux" (.bits (v# 0)) <|
  .ite (.expect (.ult (.isub (v# 0) (.word 1#32)) (.word 0x7f7fffff#32)) true)
    (.rnd (.let_ "a" (.ext (v# 1)) (valYIR fma n D)))
    (.note (.rem "+-0, x < 0, +-inf and NaN") <|
     .ofBits (.ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32)) (.word 0xff800000#32)
      (.ite (.eq (v# 0) (.word 0x7f800000#32)) (.word 0#32) (.word 0x7fc00000#32))))⟩

theorem yFn_run (fma : Bool) (n : ℕ) (D : Dt) (name : String) (x : Binary32) : (yFn fma n D name).run x = yF fma n D x := by
  rw [← Fn1.runM_nearest]
  unfold yFn Fn1.runM yF coldY
  simp only [Exp.evalM, Env.get, valYIR_eval, decide_eq_true_eq]
  split_ifs <;> rfl

end Mathri.Special.BesselJ.F32
