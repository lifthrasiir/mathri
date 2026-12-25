/-
The binary64 `exp2_p1` as a MathriIR program, and its Lean model.

    if (bits(x) & 0x7fffffffffffffff) < 0x408fa00000000000     -- |x| < 1012, also excludes NaN, ±∞
      s  = x + SH                       SH = 1.5·2^44: s = SH + n/256
      r  = x - (s - SH)                 exactly x - n/256, |r| ≤ 2^-9
      sb = bits(s)                      n = 256·k + j: j = sb mod 256, k·2^52 = (sb >>> 8) <<< 52
      t  = ofBits(T[sb mod 256] + ((sb >>> 8) <<< 52))      = 2^k·T[j], T[j] ≈ 2^(j/256)
      q  = fma(r, fma(r, fma(r, C4, C3), C2), C1)
      y  = fma(t, r·q, t)
    else
      the faithful `exp2_p0` (`Mathri.Exp2.e64F`), on the same `x`

`C1 … C4` are `p0`'s coefficient words (`E64Words`). The program needs FMA.
-/
module

public import Mathri.Exp2.F64.Fn

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- `1.5·2^44`: adding it to `|x| < 2^43` rounds `x` to a multiple of `2^-8`. -/
def wSH44 : Nat := 0x42b8000000000000
/-- The word of `1012`: the fast path runs below it. -/
def wP1 : BitVec 64 := 0x408fa00000000000#64

/-! ## The Lean model -/

/-- `2^k·T[j]` by the word, for the word `sb` of `s`: `T[sb mod #T]` plus `(sb >>> 8) <<< 52`. -/
def p1TF (T : List (BitVec 64)) (sb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (T.getD ((sb.setWidth 32).toNat % T.length) 0 + ((sb >>> 8) <<< 52)).toNat

/-- The polynomial `q ≈ (2^r - 1)/r`. -/
def p1Q (W : E64Words) (r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 W.wC4) (d64 W.wC3))
    (d64 W.wC2)) (d64 W.wC1)

/-- The fast path. -/
def p1Fast (W : E64Words) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  let s := x + d64 wSH44
  let r := x - (s - d64 wSH44)
  let t := p1TF T (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s))
  ExecFloat.Binary.fma t (r * p1Q W r) t

/-- The whole function: the fast path below `1012` in magnitude, `p0` otherwise. -/
def e64p1F (W : E64Words) (T : List (BitVec 64)) (x : Binary64) : Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wP1.toNat
  then p1Fast W T x
  else e64F W x

/-! ## The program -/

/-- The fast path on `x` (variable 0). -/
def p1FastIR (W : E64Words) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "Fast exp2 for |x| < 1012. SH = 1.5 * 2^44, so s - SH is x rounded to n/256") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH44))
  -- r: [r, s, x]
  (.note (.rem "r = x - n/256, exact, |r| <= 2^-9") <|
    .let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH44)))
  -- sb: [sb, r, s, x]
  (.let_ "sb" (.bits64 (v# 1))
  -- t: [t, sb, r, s, x]
  (.note (.rem "t = 2^k * T[j] ~ 2^(n/256), with n = 256 k + j: k is added to the exponent") <|
  .note (.rem "field") <|
    .let_ "t" (.ofBits64 (.iadd (.table "" T (.trunc (v# 0))) (.shl (.shr (v# 0) 8) 52)))
  -- q: [q, t, sb, r, s, x]
  (.note (.rem "\nq ~ (2^r - 1) / r, degree 3; 2^x ~ t * (1 + r * q)") <|
    .let_ "q" (.fma64 (v# 2)
      (.fma64 (v# 2)
        (.fma64 (v# 2) (.f64 W.wC4) (.f64 W.wC3)) (.f64 W.wC2))
      (.f64 W.wC1))
    (.fma64 (v# 1) (.mul64 (v# 3) (v# 0))
      (v# 1))))))

/-- The whole program. -/
def e64p1IR (W : E64Words) (T : List (BitVec 64)) : Exp [.f64] .f64 :=
  .note (.rem "|x| < 1012 takes the fast path; larger inputs, NaN and infinity take exp2_p0") <|
  .ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wP1))
    (p1FastIR W T) (e64ShellIRG wHi64 wLo64 (e64MainIR W) true)

/-- The function an instance names. -/
def e64p1Fn (W : E64Words) (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, e64p1IR W T⟩

theorem e64p1Fn_run (W : E64Words) (T : List (BitVec 64)) (name : String) (x : Binary64) :
    (e64p1Fn W T name).run x = e64p1F W T x := by
  have h0 := e64Fn_run W name x
  unfold e64Fn Fn1D.run Exp.eval at h0
  unfold e64p1Fn Fn1D.run Exp.eval e64p1IR p1FastIR
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, h0]
  rfl

end Mathri.Exp2
