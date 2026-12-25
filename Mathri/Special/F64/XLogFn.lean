/-
The programs of `x·g(y)` in binary64, `g` a logarithm (`Mathri.Special.F64.XLog`), on finite `x ≠ 0` and
finite `y > lo`:

    P = |x|·|L|,  L ≈ g(y)                 an overflow of the product is the infinity asked for
    the result is P with the sign of x·L

Every other input goes to a cold function (`coldIR`).
-/
module

public import Mathri.Special.F64.XLog
public import Mathri.Special.F64.Pair

@[expose] public section

namespace Mathri.F64.XLog

open Mathri.IR Mathri.F64 Mathri.F64.Pair FloatLib.Floats

/-! ## The model -/

/-- `x·L`, by the magnitudes. -/
def sprod (x L : Binary64) : Binary64 :=
  let P := (if decide (x < d64 0) then -x else x) * (if decide (L < d64 0) then -L else L)
  if decide (x < d64 0) then (if decide (L < d64 0) then P else -P)
  else if decide (L < d64 0) then -P else P

/-- `+∞` or `-∞`: with the sign of `x`, or against it. -/
def sInf (x : Binary64) : Binary64 :=
  if decide ((wd x).toNat < (0x8000000000000000#64).toNat)
      then ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat
def nInf (x : Binary64) : Binary64 :=
  if decide ((wd x).toNat < (0x8000000000000000#64).toNat)
      then ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat

/-- A quiet NaN. -/
def qnan : Binary64 := ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The special inputs, with `lo` and `pt` as binary64. -/
def cold (lo pt x y : Binary64) : Binary64 :=
  if decide ((0x7ff0000000000000#64).toNat < (wAbs x).toNat) then qnan
  else if decide ((0x7ff0000000000000#64).toNat < (wAbs y).toNat) then qnan
  else if decide (wAbs x = 0#64) then ExecFloat.Binary.ofNatBits (0#64).toNat
  else if decide (wd y = 0x7ff0000000000000#64) then sInf x
  else if decide (wd y = 0xfff0000000000000#64) then qnan
  else if decide (y < lo) then qnan
  else if decide (y < pt) then nInf x
  else if decide (pt < y) then sInf x
  else qnan

/-- The whole function. -/
def shell (lo pt : Binary64) (kr : Binary64 → Binary64 → Binary64) (x y : Binary64) : Binary64 :=
  if decide ((wAbs x - 1#64).toNat < (0x7fefffffffffffff#64).toNat) then
    if decide ((wAbs y).toNat < (0x7ff0000000000000#64).toNat) then
      if decide (lo < y) then kr x y else cold lo pt x y
    else cold lo pt x y
  else cold lo pt x y

/-! ## The program -/

/-- `sprod` on `[L, x]`. -/
def sprodIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .let_ "" (.mul64 (.ite (.lt64 (v# 1) (.f64 0)) (.neg64 (v# 1)) (v# 1))
      (.ite (.lt64 (v# 0) (.f64 0)) (.neg64 (v# 0)) (v# 0)))
    (.ite (.lt64 (v# 2) (.f64 0)) (.ite (.lt64 (v# 1) (.f64 0)) (v# 0) (.neg64 (v# 0)))
      (.ite (.lt64 (v# 1) (.f64 0)) (.neg64 (v# 0)) (v# 0)))

/-- `x·L(y)` on `[y, x]`; `nm` is the C name of `L`. -/
def kerIR (nm : String) (l : Exp [.f64] .f64) : Exp [.f64, .f64] .f64 :=
  .let_ "" (.call (ps := [.f64]) nm .hot l (.tcons (v# 0) .tnil))
    (.unpack (ts := [.f64, .f64]) (.tcons (v# 2) (.tcons (v# 0) .tnil)) sprodIR)

def sInfIR {Γ : List Ty} (x : Var Γ .f64) : Exp Γ .f64 :=
  .ite (.ult (.bits64 (.var x)) (.word 0x8000000000000000#64))
      (.ofBits64 (.word 0x7ff0000000000000#64))
    (.ofBits64 (.word 0xfff0000000000000#64))
def nInfIR {Γ : List Ty} (x : Var Γ .f64) : Exp Γ .f64 :=
  .ite (.ult (.bits64 (.var x)) (.word 0x8000000000000000#64))
      (.ofBits64 (.word 0xfff0000000000000#64))
    (.ofBits64 (.word 0x7ff0000000000000#64))

/-- `cold` on `[y, x]`; `lo` and `pt` by their words. -/
def coldIR (lo pt : Nat) : Exp [.f64, .f64] .f64 :=
  -- wx, wy: [wy, wx, y, x]
  .let_ "" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
  (.let_ "" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
    (.ite (.ult (.word 0x7ff0000000000000#64) (v# 1)) (.ofBits64 (.word 0x7ff8000000000000#64))
    (.ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (.ofBits64 (.word 0x7ff8000000000000#64))
    (.ite (.eq (v# 1) (.word 0#64)) (.ofBits64 (.word 0#64))
    (.ite (.eq (.bits64 (v# 2)) (.word 0x7ff0000000000000#64))
        (sInfIR (.succ (.succ (.succ .zero))))
    (.ite (.eq (.bits64 (v# 2)) (.word 0xfff0000000000000#64))
        (.ofBits64 (.word 0x7ff8000000000000#64))
    (.ite (.lt64 (v# 2) (.f64 lo)) (.ofBits64 (.word 0x7ff8000000000000#64))
    (.ite (.lt64 (v# 2) (.f64 pt)) (nInfIR (.succ (.succ (.succ .zero))))
    (.ite (.lt64 (.f64 pt) (v# 2)) (sInfIR (.succ (.succ (.succ .zero))))
      (.ofBits64 (.word 0x7ff8000000000000#64)))))))))))

/-- The program around a kernel; `nm` begins the names of its C functions, and `sfx` ends that of
the
kernel, which depends on the logarithm. -/
def shellIR (nm sfx : String) (lo pt : Nat) (kr : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  let c {Γ : List Ty} (x y : Exp Γ .f64) : Exp Γ .f64 :=
    .call (ps := [.f64, .f64]) (nm ++ "_cold") .cold (coldIR lo pt) (.tcons x (.tcons y .tnil))
  .ite (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 1#64))
      (.word 0x7fefffffffffffff#64))
    (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x7ff0000000000000#64))
      (.ite (.lt64 (.f64 lo) (v# 0))
        (.call (ps := [.f64, .f64]) (nm ++ "_ker" ++ sfx) .hot kr (.tcons (v# 1) (.tcons (v# 0)
            .tnil)))
        (c (v# 1) (v# 0)))
      (c (v# 1) (v# 0)))
    (c (v# 1) (v# 0))

/-- The function around a logarithm `l`, a program on `[y]`. -/
def xlFn (nm sfx : String) (lo pt : Nat) (l : Exp [.f64] .f64) (name : String) : Fn2D :=
  ⟨name, shellIR nm sfx lo pt (kerIR (nm ++ "_log" ++ sfx) l)⟩

theorem sprodIR_eval {Γ : List Ty} (pool : Nat → Binary32) (x L : Binary64) (ρ : Env Γ) :
    sprodIR.evalP pool (.cons L (.cons x ρ)) = sprod x L := by
  simp only [sprodIR, sprod, Exp.evalP, Env.get, d64]

private theorem kerIR_eval (nm : String) (l : Exp [.f64] .f64) (x y : Binary64) :
    (kerIR nm l).eval (.cons y (.cons x .nil)) = sprod x (l.eval (.cons y .nil)) := by
  simp only [kerIR, Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux, sprodIR_eval]

private theorem ite_eval {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ)
    {c' : Bool} {a' b' : t.denote} (hc : c.eval ρ = c') (ha : a.eval ρ = a') (hb : b.eval ρ = b') :
    (Exp.ite c a b).eval ρ = if c' then a' else b' := by
  subst hc ha hb; rfl

private theorem coldIR_eval (lo pt : Nat) (x y : Binary64) :
    (coldIR lo pt).eval (.cons y (.cons x .nil)) =
      cold (ExecFloat.Binary.ofNatBits lo) (ExecFloat.Binary.ofNatBits pt) x y := by
  generalize hlo : (ExecFloat.Binary.ofNatBits lo : Binary64) = lo'
  generalize hpt : (ExecFloat.Binary.ofNatBits pt : Binary64) = pt'
  subst hlo hpt
  rfl

/-- The function around a kernel `kr` on `[y, x]`. -/
def krFn (nm sfx : String) (lo pt : Nat) (kr : Exp [.f64, .f64] .f64) (name : String) : Fn2D :=
  ⟨name, shellIR nm sfx lo pt kr⟩

theorem krFn_run (nm sfx : String) (lo pt : Nat) {kr : Exp [.f64, .f64] .f64}
    {f : Binary64 → Binary64 → Binary64} (name : String) (x y : Binary64)
    (hk : kr.eval (.cons y (.cons x .nil)) = f x y) :
    (krFn nm sfx lo pt kr name).run x y =
      shell (ExecFloat.Binary.ofNatBits lo) (ExecFloat.Binary.ofNatBits pt) f x y := by
  rw [Fn2D.run, show (krFn nm sfx lo pt kr name).body = shellIR nm sfx lo pt kr from rfl]
  have hc := coldIR_eval lo pt x y
  unfold shellIR shell
  exact ite_eval _ _ _ _ rfl (ite_eval _ _ _ _ rfl (ite_eval _ _ _ _ rfl hk hc) hc) hc

theorem xlFn_run (nm sfx : String) (lo pt : Nat) (l : Exp [.f64] .f64) (name : String)
    (x y : Binary64) :
    (xlFn nm sfx lo pt l name).run x y =
      shell (ExecFloat.Binary.ofNatBits lo) (ExecFloat.Binary.ofNatBits pt)
        (fun x y => sprod x (l.eval (.cons y .nil))) x y := by
  rw [Fn2D.run, show (xlFn nm sfx lo pt l name).body =
    shellIR nm sfx lo pt (kerIR (nm ++ "_log" ++ sfx) l) from rfl]
  have hc := coldIR_eval lo pt x y
  have hk := kerIR_eval (nm ++ "_log" ++ sfx) l x y
  unfold shellIR shell
  exact ite_eval _ _ _ _ rfl (ite_eval _ _ _ _ rfl (ite_eval _ _ _ _ rfl hk hc) hc) hc

end Mathri.F64.XLog
