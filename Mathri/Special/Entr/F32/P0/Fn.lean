/-
The program of `entrf`: `-(x·log(x))` in binary64, rounded to binary32 by its magnitude, on finite
`x > 0`; a NaN gives NaN, `±0` give `+0`, and every other input `-∞`.
-/
module

public import Mathri.Special.Entr.Spec
public import Mathri.Special.F32.XLogFn

@[expose] public section

namespace Mathri.Special.Entr.F32

open Mathri.IR Mathri.F32 Mathri.F32.Pair Mathri.F32.XLog FloatLib.Floats
open Mathri.F64 (extF rndF d64)

/-- `-(x·l(x))`. -/
def eker (l : Binary64 → Binary64) (x : Binary32) : Binary32 := rsign (-(extF x * l (extF x)))

/-- The whole function: the words `1` to `0x7f7fffff` are the finite `x > 0`. -/
def shell (kr : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if decide ((wd x - 1#32).toNat < (0x7f7fffff#32).toNat) then kr x
  else if decide ((0x7f800000#32).toNat < (wAbs x).toNat) then qnan
  else if decide (wAbs x = 0#32) then ExecFloat.Binary.ofNatBits (0#32).toNat
  else ExecFloat.Binary.ofNatBits (0xff800000#32).toNat

/-- `eker` on `[x]`. -/
def ekerIR (sfx : String) (l : Exp [.f64] .f64) : Exp [.f32] .f32 :=
  .let_ "" (.ext (v# 0))
  (.let_ "" (.neg64 (.mul64 (v# 0) (.call (ps := [.f64]) ("entrf_log" ++ sfx) .hot l
      (.tcons (v# 0) .tnil))))
    (rsignIR .zero))

/-- The program around a kernel. -/
def shellIR (sfx : String) (kr : Exp [.f32] .f32) : Exp [.f32] .f32 :=
  .ite (.ult (.isub (.bits (v# 0)) (.word 1#32)) (.word 0x7f7fffff#32))
    (.call (ps := [.f32]) ("entrf_ker" ++ sfx) .hot kr (.tcons (v# 0) .tnil))
    (.ite (.ult (.word 0x7f800000#32) (.and (.bits (v# 0)) (.word 0x7fffffff#32)))
      (.ofBits (.word 0x7fc00000#32))
      (.ite (.eq (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0#32)) (.ofBits (.word 0#32))
        (.ofBits (.word 0xff800000#32))))

/-- The function around a binary64 `log`. -/
def entrFn (sfx : String) (l : Fn1D) (name : String) : Fn1 := ⟨name, shellIR sfx (ekerIR sfx l.body)⟩

private theorem ite_eval {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ)
    {c' : Bool} {a' b' : t.denote} (hc : c.eval ρ = c') (ha : a.eval ρ = a') (hb : b.eval ρ = b') :
    (Exp.ite c a b).eval ρ = if c' then a' else b' := by
  subst hc ha hb; rfl

private theorem ekerIR_eval (sfx : String) (l : Fn1D) (x : Binary32) :
    (ekerIR sfx l.body).eval (.cons x .nil) = eker l.run x := by
  simp only [ekerIR, eker, rsignIR, rsign, Fn1D.run, Exp.eval, Exp.evalP, Env.get, Env.pushT, extF,
    rndF, d64]
  rfl

theorem entrFn_run (sfx : String) (l : Fn1D) (name : String) (x : Binary32) :
    (entrFn sfx l name).run x = shell (eker l.run) x := by
  rw [Fn1.run, show (entrFn sfx l name).body = shellIR sfx (ekerIR sfx l.body) from rfl]
  unfold shellIR shell
  exact ite_eval _ _ _ _ rfl (ekerIR_eval sfx l x)
    (ite_eval _ _ _ _ rfl rfl (ite_eval _ _ _ _ rfl rfl rfl))

end Mathri.Special.Entr.F32
