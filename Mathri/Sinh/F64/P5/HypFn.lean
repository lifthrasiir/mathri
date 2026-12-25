/-
The binary64 `sinh` and `cosh` within 32 ulp (`p5`), as MathriIR programs and their Lean models: one
table lookup for each exponential and a cubic in the reduced argument, all in plain binary64.

    if lo ≤ |x| < 40                          lo = 17/256 (sinh), 2^-26 (cosh)
      s = fma(x, INV, SH);  k = s - SH        SH = 1.5·2^52 - 512, which halves both exponentials
      r = fma(-k, L2L, fma(-k, L2H, x))       `Mathri.Exp.quickERed`
      v = bits(s);  u = -1024 - v             end in n - 512 and -n - 512
      tp, tm = 2^(±n/512)/2                   the table of `mathri_exp_cr`, to nearest
      a = tp - tm, b = tp + tm (sinh)         sinh and cosh of n·log 2/512, exchanged for cosh
      y = fma(r, fma(r, fma(b·r, 1/6, a·C2), b), a)      ≈ a·cosh r + b·sinh r
    else slow(x)

`C2`, a little above `1/2`, spreads the error of `cosh r ≈ 1 + C2·r²`, which has no term `r⁴/24`,
evenly: it is below `1.51·10^-15`. `slow` is a whole faithful program, called cold.
-/
module

public import Mathri.Sinh.F64.P0.Hyp
public import Mathri.Promise.Far
public import Mathri.Exp.F64.CR.QuickFn
public import Mathri.Sinh.F64.CR.HypQuickFn

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 Mathri.Exp FloatLib.Floats
open Mathri.F64 (d64 absW)

/-- The words of `17/256` and `40`. -/
def wH5LoS : BitVec 64 := 0x3fb1000000000000#64
def wH5Hi : BitVec 64 := 0x4044000000000000#64
/-- `1/2 + 17·2^-30` and `1/6`. -/
def wH5C2 : Nat := 0x3fe0000008800000
def wH5C3 : Nat := 0x3fc5555555555555

/-! ## The Lean model -/

/-- The rounded multiple `s` of the reduction. -/
def h5S (x : Binary64) : Binary64 := ExecFloat.Binary.fma x (d64 wQInv) (d64 wQSHb)

/-- The reduced argument. -/
def h5R (x : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (-(h5S x - d64 wQSHb)) (d64 wQL2L)
    (ExecFloat.Binary.fma (-(h5S x - d64 wQSHb)) (d64 wQL2H) x)

/-- `2^(n/512)/2`. -/
def h5P (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  quickTF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h5S x)))

/-- `2^(-n/512)/2`. -/
def h5M (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  quickTF T (0xfffffffffffffc00#64 - BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h5S x)))

/-- `a·cosh r + b·sinh r`. -/
def h5Y (r a b : Binary64) : Binary64 :=
  ExecFloat.Binary.fma r (ExecFloat.Binary.fma r
    (ExecFloat.Binary.fma (b * r) (d64 wH5C3) (a * d64 wH5C2)) b) a

/-- `sinh` on the fast path. -/
def h5Sinh (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  h5Y (h5R x) (h5P T x - h5M T x) (h5P T x + h5M T x)

/-- `cosh` on the fast path. -/
def h5Cosh (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  h5Y (h5R x) (h5P T x + h5M T x) (h5P T x - h5M T x)

/-! ## The programs -/

/-- `2^(±n/512)/2` from the table by the word of variable 0. -/
def h5TabIR (T : List (BitVec 64)) {Γ : List Ty} (v : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.iadd (.table "" T (.trunc (.shl (.and v (.word 511#64)) 1))) (.shl v 43))

/-- The fast path on `x`. -/
def h5IR (sinh : Bool) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "x = k log2/512 + r; tp, tm = 2^(+-k/512)/2") <|
  .let_ "s" (.fma64 (v# 0) (.f64 wQInv) (.f64 wQSHb))
  -- k: [k, s, x]
  (.let_ "k" (.sub64 (v# 0) (.f64 wQSHb))
  -- r: [r, k, s, x]
  (.let_ "r" (.fma64 (.neg64 (v# 0)) (.f64 wQL2L) (.fma64 (.neg64 (v# 0)) (.f64 wQL2H) (v# 2)))
  -- v: [v, r, k, s, x]
  (.let_ "v" (.bits64 (v# 2))
  -- u: [u, v, r, k, s, x]
  (.let_ "u" (.isub (.word 0xfffffffffffffc00#64) (v# 0))
  -- tp: [tp, u, v, r, k, s, x]
  (.let_ "tp" (h5TabIR T (v# 1))
  -- tm: [tm, tp, u, v, r, k, s, x]
  (.let_ "tm" (h5TabIR T (v# 1))
  -- a: [a, tm, tp, u, v, r, k, s, x]
  (.note (.rem "sinh x = a cosh r + b sinh r with a = tp - tm, b = tp + tm; the reverse for cosh") <|
  .let_ "a" (if sinh then .sub64 (v# 1) (v# 0) else .add64 (v# 1) (v# 0))
  -- b: [b, a, tm, tp, u, v, r, k, s, x]
  (.let_ "b" (if sinh then .add64 (v# 2) (v# 1) else .sub64 (v# 2) (v# 1))
    (.fma64 (v# 6) (.fma64 (v# 6)
      (.fma64 (.mul64 (v# 0) (v# 6)) (.f64 wH5C3) (.mul64 (v# 1) (.f64 wH5C2))) (v# 0)) (v# 1))))))))))

/-- `sinh`. -/
def sinhP5Fn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, quickShellIR wH5LoS wH5Hi (h5IR true T) (slow.far slowName (v# 0))⟩

/-- `cosh`'s test: `fast` below 40, no lower end. -/
def h5ShellF {α : Type} (fast slow : Binary64 → α) (x : Binary64) : α :=
  if (absW x).toNat < wH5Hi.toNat then fast x else slow x

/-- `cosh`, on `max(|x|, 2^-40)`. -/
def coshP5Fn (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) : Fn1D :=
  ⟨name, .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wH5Hi))
    (.note (.rem "the kernel on max(|x|, 2^-40)") <|
    .let_ "a" (.ite (.lt64 (absIR64 (v# 0)) (.f64 wTinyC)) (.f64 wTinyC) (absIR64 (v# 0)))
      (h5IR false T))
    (slow.far slowName (v# 0))⟩

theorem sinhP5Fn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (sinhP5Fn T slow slowName name).run x =
      quickShellF wH5LoS wH5Hi (h5Sinh T) slow.run x := by
  unfold sinhP5Fn h5IR h5TabIR quickShellIR quickShellF Fn1D.far Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, ite_true]
  rfl

theorem coshP5Fn_run (T : List (BitVec 64)) (slow : Fn1D) (slowName name : String) (x : Binary64) :
    (coshP5Fn T slow slowName name).run x =
      h5ShellF (fun x => h5Cosh T (coshArg x)) slow.run x := by
  unfold h5ShellF coshArg coshP5Fn h5IR h5TabIR Fn1D.far Fn1D.run Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, Bool.false_eq_true,
    ite_false]
  rfl

end Mathri.Sinh
