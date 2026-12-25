/-
The program of the binary64 `entr`: `(-x)·L` with `L = log(x)` as in the binary64 `xlogy`
(`Mathri.Xlogy.F64.lnIR`), by the signed product of `Mathri.F64.XLog`, on finite `x > 0`; a NaN gives
NaN, `±0` give `+0`, and every other input `-∞`.
-/
module

public import Mathri.Entr.Spec
public import Mathri.F64.XLogFn

@[expose] public section

namespace Mathri.Entr.F64

open Mathri.IR Mathri.F64 Mathri.F64.Pair Mathri.F64.XLog FloatLib.Floats

/-- The whole function: the words `1` to `0x7fefffffffffffff` are the finite `x > 0`. -/
def shell (kr : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  if decide ((wd x - 1#64).toNat < (0x7fefffffffffffff#64).toNat) then kr x
  else if decide ((0x7ff0000000000000#64).toNat < (wAbs x).toNat) then qnan
  else if decide (wAbs x = 0#64) then ExecFloat.Binary.ofNatBits (0#64).toNat
  else ExecFloat.Binary.ofNatBits (0xfff0000000000000#64).toNat

/-- `(-x)·l(x)` on `[x]`. -/
def ekerIR (sfx : String) (l : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .let_ "" (.call (ps := [.f64]) ("entr_log" ++ sfx) .hot l (.tcons (v# 0) .tnil))
    (.unpack (ts := [.f64, .f64]) (.tcons (.neg64 (v# 1)) (.tcons (v# 0) .tnil)) sprodIR)

/-- The program around a kernel. -/
def shellIR (sfx : String) (kr : Exp [.f64] .f64) : Exp [.f64] .f64 :=
  .ite (.ult (.isub (.bits64 (v# 0)) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    (.call (ps := [.f64]) ("entr_ker" ++ sfx) .hot kr (.tcons (v# 0) .tnil))
    (.ite (.ult (.word 0x7ff0000000000000#64) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
      (.ofBits64 (.word 0x7ff8000000000000#64))
      (.ite (.eq (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64)) (.ofBits64 (.word 0#64))
        (.ofBits64 (.word 0xfff0000000000000#64))))

/-- The function around a logarithm `l`, a program on `[x]`. -/
def entrFn (sfx : String) (l : Exp [.f64] .f64) (name : String) : Fn1D :=
  ⟨name, shellIR sfx (ekerIR sfx l)⟩

private theorem ite_eval {Γ : List Ty} {t : Ty} (c : Exp Γ .bool) (a b : Exp Γ t) (ρ : Env Γ)
    {c' : Bool} {a' b' : t.denote} (hc : c.eval ρ = c') (ha : a.eval ρ = a') (hb : b.eval ρ = b') :
    (Exp.ite c a b).eval ρ = if c' then a' else b' := by
  subst hc ha hb; rfl

private theorem ekerIR_eval (sfx : String) (l : Exp [.f64] .f64) (x : Binary64) :
    (ekerIR sfx l).eval (.cons x .nil) = sprod (-x) (l.eval (.cons x .nil)) := by
  simp only [ekerIR, Exp.eval, Exp.evalP, Env.get, Env.pushT, List.reverseAux, sprodIR_eval]

theorem entrFn_run (sfx : String) (l : Exp [.f64] .f64) (name : String) (x : Binary64) :
    (entrFn sfx l name).run x = shell (fun x => sprod (-x) (l.eval (.cons x .nil))) x := by
  rw [Fn1D.run, show (entrFn sfx l name).body = shellIR sfx (ekerIR sfx l) from rfl]
  unfold shellIR shell
  exact ite_eval _ _ _ _ rfl (ekerIR_eval sfx l x)
    (ite_eval _ _ _ _ rfl rfl (ite_eval _ _ _ _ rfl rfl rfl))

end Mathri.Entr.F64
