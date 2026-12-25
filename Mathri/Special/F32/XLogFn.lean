/-
The programs of `x·g(y)` in binary32, `g` a logarithm (`Mathri.Special.F32.XLog`): in binary64,

    P = x·l(y)                             l a binary64 log or log1p
    the result is P rounded to binary32    by its magnitude, for an overflow of either sign

on finite `x ≠ 0` and finite `y > lo`; every other input goes to a cold function (`coldIR`).
-/
module

public import Mathri.Special.F32.XLog
public import Mathri.Special.F32.Pair
public import Mathri.F64.Cvt

@[expose] public section

namespace Mathri.F32.XLog

open Mathri.IR Mathri.F32 Mathri.F32.Pair FloatLib.Floats
open Mathri.F64 (extF rndF d64)

/-! ## The model -/

/-- A binary64 rounded to binary32, `±∞` from the overflow threshold on. -/
def rsign (P : Binary64) : Binary32 :=
  if decide (P < d64 0) then -(rndF (-P)) else rndF P

/-- `x·l(y)`. -/
def ker (l : Binary64 → Binary64) (x y : Binary32) : Binary32 := rsign (extF x * l (extF y))

/-- `+∞` or `-∞`: with the sign of `x`, or against it. -/
def sInf (x : Binary32) : Binary32 :=
  if decide ((wd x).toNat < (0x80000000#32).toNat) then ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
def nInf (x : Binary32) : Binary32 :=
  if decide ((wd x).toNat < (0x80000000#32).toNat) then ExecFloat.Binary.ofNatBits (0xff800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat

/-- A quiet NaN. -/
def qnan : Binary32 := ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- The special inputs, with `lo` and `pt` as binary32. -/
def cold (lo pt x y : Binary32) : Binary32 :=
  if decide ((0x7f800000#32).toNat < (wAbs x).toNat) then qnan
  else if decide ((0x7f800000#32).toNat < (wAbs y).toNat) then qnan
  else if decide (wAbs x = 0#32) then ExecFloat.Binary.ofNatBits (0#32).toNat
  else if decide (wd y = 0x7f800000#32) then sInf x
  else if decide (wd y = 0xff800000#32) then qnan
  else if decide (y < lo) then qnan
  else if decide (y < pt) then nInf x
  else if decide (pt < y) then sInf x
  else qnan

/-- The whole function. -/
def shell (lo pt : Binary32) (kr : Binary32 → Binary32 → Binary32) (x y : Binary32) : Binary32 :=
  if decide ((wAbs x - 1#32).toNat < (0x7f7fffff#32).toNat) then
    if decide ((wAbs y).toNat < (0x7f800000#32).toNat) then
      if decide (lo < y) then kr x y else cold lo pt x y
    else cold lo pt x y
  else cold lo pt x y

/-! ## The program -/

/-- `rsign` on a variable. -/
def rsignIR {Γ : List Ty} (P : Var Γ .f64) : Exp Γ .f32 :=
  .ite (.lt64 (.var P) (.f64 0)) (.neg (.rnd (.neg64 (.var P)))) (.rnd (.var P))

/-- `ker` on `[y, x]`; `nm` is the C name of `l`. -/
def kerIR (nm : String) (l : Exp [.f64] .f64) : Exp [.f32, .f32] .f32 :=
  .let_ "" (.mul64 (.ext (v# 1)) (.call (ps := [.f64]) nm .hot l (.tcons (.ext (v# 0)) .tnil)))
    (rsignIR .zero)

def sInfIR {Γ : List Ty} (x : Var Γ .f32) : Exp Γ .f32 :=
  .ite (.ult (.bits (.var x)) (.word 0x80000000#32)) (.ofBits (.word 0x7f800000#32))
    (.ofBits (.word 0xff800000#32))
def nInfIR {Γ : List Ty} (x : Var Γ .f32) : Exp Γ .f32 :=
  .ite (.ult (.bits (.var x)) (.word 0x80000000#32)) (.ofBits (.word 0xff800000#32))
    (.ofBits (.word 0x7f800000#32))

/-- `cold` on `[y, x]`; `lo` and `pt` by their words. -/
def coldIR (lo pt : Nat) : Exp [.f32, .f32] .f32 :=
  -- wx, wy: [wy, wx, y, x]
  .let_ "" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
  (.let_ "" (.and (.bits (v# 1)) (.word 0x7fffffff#32))
    (.ite (.ult (.word 0x7f800000#32) (v# 1)) (.ofBits (.word 0x7fc00000#32))
    (.ite (.ult (.word 0x7f800000#32) (v# 0)) (.ofBits (.word 0x7fc00000#32))
    (.ite (.eq (v# 1) (.word 0#32)) (.ofBits (.word 0#32))
    (.ite (.eq (.bits (v# 2)) (.word 0x7f800000#32)) (sInfIR (.succ (.succ (.succ .zero))))
    (.ite (.eq (.bits (v# 2)) (.word 0xff800000#32)) (.ofBits (.word 0x7fc00000#32))
    (.ite (.lt (v# 2) (.f32 lo)) (.ofBits (.word 0x7fc00000#32))
    (.ite (.lt (v# 2) (.f32 pt)) (nInfIR (.succ (.succ (.succ .zero))))
    (.ite (.lt (.f32 pt) (v# 2)) (sInfIR (.succ (.succ (.succ .zero))))
      (.ofBits (.word 0x7fc00000#32)))))))))))

/-- The program around a kernel; `nm` begins the names of its C functions, and `sfx` ends that of the
kernel, which depends on `l`. -/
def shellIR (nm sfx : String) (lo pt : Nat) (kr : Exp [.f32, .f32] .f32) : Exp [.f32, .f32] .f32 :=
  let c {Γ : List Ty} (x y : Exp Γ .f32) : Exp Γ .f32 :=
    .call (ps := [.f32, .f32]) (nm ++ "_cold") .cold (coldIR lo pt) (.tcons x (.tcons y .tnil))
  .ite (.ult (.isub (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 1#32)) (.word 0x7f7fffff#32))
    (.ite (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
      (.ite (.lt (.f32 lo) (v# 0))
        (.call (ps := [.f32, .f32]) (nm ++ "_ker" ++ sfx) .hot kr (.tcons (v# 1) (.tcons (v# 0) .tnil)))
        (c (v# 1) (v# 0)))
      (c (v# 1) (v# 0)))
    (c (v# 1) (v# 0))

/-- The function around a binary64 logarithm `l`. -/
def xlFn (nm sfx : String) (lo pt : Nat) (l : Fn1D) (name : String) : Fn2 :=
  ⟨name, shellIR nm sfx lo pt (kerIR (nm ++ "_log" ++ sfx) l.body)⟩

private theorem ite_eval {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ)
    {c' : Bool} {a' b' : t.denote} (hc : c.eval ρ = c') (ha : a.eval ρ = a') (hb : b.eval ρ = b') :
    (Exp.ite c a b).eval ρ = if c' then a' else b' := by
  subst hc ha hb; rfl

private theorem kerIR_eval (nm : String) (l : Fn1D) (x y : Binary32) :
    (kerIR nm l.body).eval (.cons y (.cons x .nil)) = ker l.run x y := by
  simp only [kerIR, ker, rsignIR, rsign, Fn1D.run, Exp.eval, Exp.evalP, Env.get, Env.pushT, extF, rndF,
    d64]
  rfl

private theorem coldIR_eval (lo pt : Nat) (x y : Binary32) :
    (coldIR lo pt).eval (.cons y (.cons x .nil)) =
      cold (ExecFloat.Binary.ofNatBits lo) (ExecFloat.Binary.ofNatBits pt) x y := by
  generalize hlo : (ExecFloat.Binary.ofNatBits lo : Binary32) = lo'
  generalize hpt : (ExecFloat.Binary.ofNatBits pt : Binary32) = pt'
  subst hlo hpt
  rfl

theorem xlFn_run (nm sfx : String) (lo pt : Nat) (l : Fn1D) (name : String) (x y : Binary32) :
    (xlFn nm sfx lo pt l name).run x y =
      shell (ExecFloat.Binary.ofNatBits lo) (ExecFloat.Binary.ofNatBits pt) (ker l.run) x y := by
  rw [Fn2.run, show (xlFn nm sfx lo pt l name).body =
    shellIR nm sfx lo pt (kerIR (nm ++ "_log" ++ sfx) l.body) from rfl]
  have hc := coldIR_eval lo pt x y
  have hk := kerIR_eval (nm ++ "_log" ++ sfx) l x y
  unfold shellIR shell
  exact ite_eval _ _ _ _ rfl (ite_eval _ _ _ _ rfl (ite_eval _ _ _ _ rfl hk hc) hc) hc

end Mathri.F32.XLog
