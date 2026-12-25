/-
MathriIR in any rounding mode: `Exp.evalM m` is `Exp.evalP` with every rounded operation (the
arithmetic, `fma`, `sqrt`, the conversions) rounding in the IEEE mode `m`, as the C program does
when the dynamic rounding mode is `m`, and `isRn` tells whether `m` is round-to-nearest-even.
Words, comparisons, tables and constants do not depend on it. `evalM_nearest`: in round-to-nearest
it is `evalP`.
-/
module

public import Mathri.IR

@[expose] public section

namespace Mathri.IR

open FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange (FloatFormat)

/-- The IEEE rounding mode of an evaluation. -/
abbrev Mode := Formats.BinaryInterchange.Model.IEEERoundingMode

set_option maxHeartbeats 400000 in
/-- The meaning of an expression when every rounded operation rounds in `m`. -/
def Exp.evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} : Exp Γ t → Env Γ → t.denote
  | .var i, ρ => ρ.get i
  | .f32 w, _ => pool w
  | .word w, _ => w
  | .add a b, ρ => ExecFloat.Binary.add (a.evalM m pool ρ : Binary32) (b.evalM m pool ρ) m
  | .sub a b, ρ => ExecFloat.Binary.sub (a.evalM m pool ρ : Binary32) (b.evalM m pool ρ) m
  | .mul a b, ρ => ExecFloat.Binary.mul (a.evalM m pool ρ : Binary32) (b.evalM m pool ρ) m
  | .div a b, ρ => ExecFloat.Binary.div (a.evalM m pool ρ : Binary32) (b.evalM m pool ρ) m
  | .fma a b c, ρ =>
      ExecFloat.Binary.fma (a.evalM m pool ρ : Binary32) (b.evalM m pool ρ) (c.evalM m pool ρ) m
  | .neg a, ρ => -(a.evalM m pool ρ : Binary32)
  | .abs a, ρ => ExecFloat.Binary.abs (a.evalM m pool ρ : Binary32)
  | .bits a, ρ => BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (a.evalM m pool ρ : Binary32))
  | .ofBits a, ρ => (ExecFloat.Binary.ofNatBits (a.evalM m pool ρ : BitVec 32).toNat : Binary32)
  | .xor a b, ρ => a.evalM m pool ρ ^^^ b.evalM m pool ρ
  | .and a b, ρ => a.evalM m pool ρ &&& b.evalM m pool ρ
  | .or a b, ρ => a.evalM m pool ρ ||| b.evalM m pool ρ
  | .iadd a b, ρ => a.evalM m pool ρ + b.evalM m pool ρ
  | .isub a b, ρ => a.evalM m pool ρ - b.evalM m pool ρ
  | .imul a b, ρ => a.evalM m pool ρ * b.evalM m pool ρ
  | @Exp.umulhi _ n a b, ρ =>
      BitVec.ofNat n
        ((a.evalM m pool ρ : BitVec n).toNat * (b.evalM m pool ρ : BitVec n).toNat / 2 ^ n)
  | .shl a s, ρ => a.evalM m pool ρ <<< s
  | .shr a s, ρ => a.evalM m pool ρ >>> s
  | @Exp.shlv _ n a s, ρ => a.evalM m pool ρ <<< ((s.evalM m pool ρ : BitVec n).toNat % n)
  | @Exp.shrv _ n a s, ρ => a.evalM m pool ρ >>> ((s.evalM m pool ρ : BitVec n).toNat % n)
  | .ult a b, ρ => decide ((a.evalM m pool ρ).toNat < (b.evalM m pool ρ).toNat)
  | .eq a b, ρ => decide (a.evalM m pool ρ = b.evalM m pool ρ)
  | .bconst b, _ => b
  | .isRn, _ => decide (m = .nearest)
  | .expect c _, ρ => c.evalM m pool ρ
  | .zext a, ρ => (a.evalM m pool ρ : BitVec 32).setWidth 64
  | .trunc a, ρ => (a.evalM m pool ρ : BitVec 64).setWidth 32
  | .table _ ws i, ρ => ws.getD ((i.evalM m pool ρ : BitVec 32).toNat % ws.length) 0
  | .cvt a, ρ => ExecFloat.Binary.ofModel
      (Formats.BinaryInterchange.ExecDType.convertFromInt Formats.BinaryInterchange.FloatFormat.binary32
        (⟨a.evalM m pool ρ⟩ : FloatLib.Numerics.Representations.FixedInt 64) m)
  | .lt a b, ρ => decide ((a.evalM m pool ρ : Binary32) < b.evalM m pool ρ)
  | .lt64 a b, ρ => decide ((a.evalM m pool ρ : Binary64) < b.evalM m pool ρ)
  | .ite c a b, ρ => if c.evalM m pool ρ then a.evalM m pool ρ else b.evalM m pool ρ
  | .let_ _ e body, ρ => body.evalM m pool (.cons (e.evalM m pool ρ) ρ)
  | .f64 w, _ => (ExecFloat.Binary.ofNatBits w : Binary64)
  | .add64 a b, ρ => ExecFloat.Binary.add (a.evalM m pool ρ : Binary64) (b.evalM m pool ρ) m
  | .sub64 a b, ρ => ExecFloat.Binary.sub (a.evalM m pool ρ : Binary64) (b.evalM m pool ρ) m
  | .mul64 a b, ρ => ExecFloat.Binary.mul (a.evalM m pool ρ : Binary64) (b.evalM m pool ρ) m
  | .div64 a b, ρ => ExecFloat.Binary.div (a.evalM m pool ρ : Binary64) (b.evalM m pool ρ) m
  | .ext a, ρ => ExecFloat.Binary.ofModel
      (Formats.BinaryInterchange.Model.cast Formats.BinaryInterchange.FloatFormat.binary32
        Formats.BinaryInterchange.FloatFormat.binary64
        (ExecFloat.Binary.toModel (a.evalM m pool ρ : Binary32)) m)
  | .rnd a, ρ => ExecFloat.Binary.ofModel
      (Formats.BinaryInterchange.Model.cast Formats.BinaryInterchange.FloatFormat.binary64
        Formats.BinaryInterchange.FloatFormat.binary32
        (ExecFloat.Binary.toModel (a.evalM m pool ρ : Binary64)) m)
  | .bits64 a, ρ => BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a.evalM m pool ρ : Binary64))
  | .ofBits64 a, ρ => (ExecFloat.Binary.ofNatBits (a.evalM m pool ρ : BitVec 64).toNat : Binary64)
  | .cvt64 a, ρ => ExecFloat.Binary.ofModel
      (Formats.BinaryInterchange.ExecDType.convertFromInt Formats.BinaryInterchange.FloatFormat.binary64
        (⟨a.evalM m pool ρ⟩ : FloatLib.Numerics.Representations.FixedInt 64) m)
  | .fma64 a b c, ρ =>
      ExecFloat.Binary.fma (a.evalM m pool ρ : Binary64) (b.evalM m pool ρ) (c.evalM m pool ρ) m
  | .neg64 a, ρ => -(a.evalM m pool ρ : Binary64)
  | .sqrt a, ρ => ExecFloat.Binary.sqrt (a.evalM m pool ρ : Binary32) m
  | .sqrt64 a, ρ => ExecFloat.Binary.sqrt (a.evalM m pool ρ : Binary64) m
  | .opq64 a, ρ => a.evalM m pool ρ
  | .flag _ _ e, ρ => e.evalM m pool ρ
  | .tnil, _ => ()
  | .tcons a b, ρ => (a.evalM m pool ρ, b.evalM m pool ρ)
  | .unpack e body _, ρ => body.evalM m pool (Env.pushT (e.evalM m pool ρ) ρ)
  | .call _ _ body args _, ρ => body.evalM m pool (Env.pushT (args.evalM m pool ρ) .nil)
  | .prim p args, ρ => p.sem (args.evalM m pool ρ)
  | .note _ e, ρ => e.evalM m pool ρ
  | @Exp.fail _ _ t _, _ => t.dflt

-- The linter misses that `rfl` closes the goals `simp_all` leaves.
set_option linter.unusedTactic false in
/-- **In round-to-nearest, `evalM` is `evalP`.** -/
theorem Exp.evalM_nearest (pool : Nat → Binary32) {Γ : List Ty} {t : Ty} (e : Exp Γ t) (ρ : Env Γ) :
    e.evalM .nearest pool ρ = e.evalP pool ρ := by
  induction e with
  | _ => simp_all [Exp.evalM, Exp.evalP] <;> rfl

/-- Run a one-argument function in the rounding mode `m`. -/
def Fn1.runM (f : Fn1) (m : Mode) (x : Binary32) : Binary32 :=
  f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons x .nil)

theorem Fn1.runM_nearest (f : Fn1) (x : Binary32) : f.runM .nearest x = f.run x :=
  Exp.evalM_nearest _ _ _

/-- Run a function of two binary32 arguments in the rounding mode `m`. -/
def Fn2.runM (f : Fn2) (m : Mode) (x y : Binary32) : Binary32 :=
  f.body.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil))

theorem Fn2.runM_nearest (f : Fn2) (x y : Binary32) : f.runM .nearest x y = f.run x y :=
  Exp.evalM_nearest _ _ _

end Mathri.IR
