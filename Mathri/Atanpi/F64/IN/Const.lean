/-
The slow path of the binary64 `atanpi_in` and `acospi_in` around constants: where the value lies within an ulp
of `±1/2`, the ends are the two binary64 values around it (`constF64`, `constSlow64IR`), without a call, since
in SPMD code a call runs once per lane.

`Rest64 S s`: `S` is a program of the slow path `s`, constants included.
-/
module

public import Mathri.F64.Word
public import Mathri.IR.Cold
import Mathri.Atan.F64.FnEval

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats

/-- `S` computes the slow path `s`. -/
def Rest64 (S : {Γ : List Ty} → Exp Γ .f64 → Exp Γ (.tup [.f64, .f64])) (s : Binary64 → Binary64 × Binary64) :
    Prop :=
  ∀ {Γ : List Ty} (e : Exp Γ .f64) (ρ : Env Γ) (x : Binary64),
    e.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = x →
      (S e).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ = ((s x).1, (s x).2, ())

theorem rest64_cold (slow : Fn1DI) (cold : String) : Rest64 (slow.cold cold) slow.run := by
  intro Γ e ρ x h
  subst h; rfl

/-- The pair of words `a` for a negative word, `b` for the others. -/
def constPair64 (a b : BitVec 64 × BitVec 64) (ux : BitVec 64) : Binary64 × Binary64 :=
  if (0x7fffffffffffffff#64).toNat < ux.toNat then
    (ExecFloat.Binary.ofNatBits a.1.toNat, ExecFloat.Binary.ofNatBits a.2.toNat) else
    (ExecFloat.Binary.ofNatBits b.1.toNat, ExecFloat.Binary.ofNatBits b.2.toNat)

/-- `slow` with the constants `a`, `b` on the words `[lo, lo + len)` of `|x|`. -/
def constF64 (lo len : BitVec 64) (a b : BitVec 64 × BitVec 64) (slow : Binary64 → Binary64 × Binary64)
    (x : Binary64) : Binary64 × Binary64 :=
  if (absW x - lo).toNat < len.toNat then constPair64 a b (bits64 x) else slow x

section
variable {Γ : List Ty}

/-- `constPair64`. -/
def constPair64IR (a b : BitVec 64 × BitVec 64) (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ "ux" (.note (.rem "Within an ulp of +-1/2: constant ends, by the sign of x.") (.bits64 x))
    (.tcons (.ofBits64 (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 0)) (.word a.1) (.word b.1)))
      (.tcons (.ofBits64 (.ite (.ult (.word 0x7fffffffffffffff#64) (v# 0)) (.word a.2) (.word b.2))) .tnil))

/-- `constF64` around the slow path, called cold. -/
def constSlow64IR (lo len : BitVec 64) (a b : BitVec 64 × BitVec 64) (slow : Fn1DI) (cold : String)
    (x : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .ite (.expect (.ult (.isub (.and (.bits64 x) (.word 0x7fffffffffffffff#64)) (.word lo)) (.word len)) true)
    (constPair64IR a b x) (slow.cold cold x)

end

theorem rest64_const (lo len : BitVec 64) (a b : BitVec 64 × BitVec 64) (slow : Fn1DI) (cold : String) :
    Rest64 (constSlow64IR lo len a b slow cold) (constF64 lo len a b slow.run) := by
  intro Γ e ρ x h
  unfold constSlow64IR constF64 constPair64IR
  subst h
  by_cases h : (absW (e.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) - lo).toNat < len.toNat
  · rw [ite_eq_left h]
    refine (a64ite_T _ (by exact decide_eq_true h)).trans ?_
    unfold constPair64
    simp only [Exp.evalP, Env.get, decide_eq_true_eq]
    split_ifs <;> rfl
  · rw [ite_eq_right h]
    refine (a64ite_F _ (by exact decide_eq_false h)).trans ?_
    rfl

end Mathri.Atanpi
