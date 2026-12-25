/-
`sinhf` and `coshf` without a table and without a branch, for SPMD code: one reduction by `log 2` serves
`e^x/2` and `e^-x/2`, in binary64.

    s = fma(x, 1/log 2, SH);  n = s - SH;  r = fma(n, -log 2, x)             |r| ≤ 0.3467
    tp, tm = 2^(n-1), 2^(-n-1)                         by the word of s;  A, B = tp + tm, tp - tm
    S = r + r³·(S3 + S5·r²)                            sinh r, within 2^-26·|r|
    C = r²·(1/2 + r²·(1/24 + C6·r²))                   cosh r - 1, within 2^-29
    sinhf:  RN(A·S + (B·C + B)),  x for |x| < 2^-12
    coshf:  RN(B·S + (A·C + A))

From the overflow threshold up the result is `RN(x·2^122)` (`coshf`: its absolute value): `±∞`, or NaN. All
of it is computed in every lane, so what a lane does not answer must raise no flag, and must not be a
product or a rounding with a subnormal operand or result, which goes through microcode on x86: the kernel
takes 1 in place of the `x` it does not answer (after the conversion, which a select in parallel
with it does not delay much), and `x·2^122` takes a constant in place of the others. The condition of that
select differs from the condition of the last one, or a compiler folds the two.
-/
module

public import Mathri.Exp2.F64.CR.QuickFn
public import Mathri.F32.Word
public import Mathri.F64.Word
public import Mathri.IR

@[expose] public section

namespace Mathri.Sinh.Sel

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64 extF rndF)

/-- `1/log 2`, `1.5·2^52` and `-log 2`. -/
def wInv : Nat := 0x3ff71547652b82fe
def wSH : Nat := 0x4338000000000000
def wNL : Nat := 0xbfe62e42fefa39ef
/-- `S3`, `S5`, `C6`, `1/24` and `1/2`. -/
def wS3 : Nat := 0x3fc5554af5187698
def wS5 : Nat := 0x3f8122801c4107e0
def wC6 : Nat := 0x3f56ccdd71ae2520
def wC4 : Nat := 0x3fa5555555555555
def wC2 : Nat := 0x3fe0000000000000
/-- 1. -/
def wOne : Nat := 0x3ff0000000000000
/-- The words of `2^-12` and of the overflow threshold. -/
def wLo : BitVec 32 := 0x39800000#32
def wOv : BitVec 32 := 0x42b2d4fd#32
/-- `2^122` and `2^-20` in binary32. -/
def wUp : Nat := 0x7c800000
def wSm : Nat := 0x35800000

/-! ## The models -/

/-- `s`, `r` and the powers, from `x` in binary64. -/
def sF (d : Binary64) : Binary64 := ExecFloat.Binary.fma d (d64 wInv) (d64 wSH)
def rF (d : Binary64) : Binary64 := ExecFloat.Binary.fma (sF d - d64 wSH) (d64 wNL) d
def uF (d : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sF d)) <<< 52
def tpF (d : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (0x3fe0000000000000#64 + uF d).toNat
def tmF (d : Binary64) : Binary64 := ExecFloat.Binary.ofNatBits (0x3fe0000000000000#64 - uF d).toNat

/-- `S` and `C`. -/
def polS (r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (r * (r * r)) (ExecFloat.Binary.fma (r * r) (d64 wS5) (d64 wS3)) r
def polC (r : Binary64) : Binary64 :=
  r * r * ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.fma (r * r) (d64 wC6) (d64 wC4)) (d64 wC2)

/-- `A·S + (B·C + B)`. -/
def comb (A B r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma A (polS r) (ExecFloat.Binary.fma B (polC r) B)

/-- The word of `|x|`. -/
def axF (x : Binary32) : BitVec 32 := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32

/-- `RN(x·2^122)`, with a constant for `x` while `c`. -/
def upF (c : Prop) [Decidable c] (x : Binary32) : Binary32 :=
  (if c then ExecFloat.Binary.ofNatBits wSm else x) * ExecFloat.Binary.ofNatBits wUp

/-- `sinhf`'s kernel, unrounded. -/
def sinhK (d : Binary64) : Binary64 := comb (tpF d + tmF d) (tpF d - tmF d) (rF d)

/-- `coshf`'s kernel, unrounded. -/
def coshK (d : Binary64) : Binary64 := comb (tpF d - tmF d) (tpF d + tmF d) (rF d)

/-- `sinhf`. -/
def sinhF (x : Binary32) : Binary32 :=
  if (axF x - wLo).toNat < (wOv - wLo).toNat then
    rndF (sinhK (if (axF x - wLo).toNat < (wOv - wLo).toNat then extF x else d64 wOne))
  else if (axF x).toNat < wLo.toNat then x else upF ((axF x).toNat < wOv.toNat) x

/-- `coshf`. -/
def coshF (x : Binary32) : Binary32 :=
  if (axF x).toNat < wOv.toNat then rndF (coshK (if (axF x).toNat < wOv.toNat then extF x else d64 wOne))
  else ExecFloat.Binary.ofNatBits (axF (upF ((axF x - 1#32).toNat < (wOv - 1#32).toNat) x)).toNat

/-! ## The programs -/

/-- What the kernel leaves in scope: `[C, S, r², B, A, …, ax, x]`. -/
abbrev Ctx : List Ty := [.f64, .f64, .f64, .f64, .f64, .f64, .f64, .u64, .f64, .f64, .f64, .u32, .f32]

/-- The kernel where `ok` (on `[ax, x]`), then `k`. -/
def kerIR {τ : Ty} (ok : Exp [.u32, .f32] .bool) (k : Exp Ctx τ) : Exp [.f32] τ :=
  -- ax: [ax, x], d: [d, ax, x], s: [s, d, ax, x], r: [r, s, d, ax, x]
  .note (.rem "|x| = d where the kernel applies, else 1: d = k log2 + r, tp = 2^k/2, tm = 2^-k/2") <|
  .let_ "ax" (.and (.bits (v# 0)) (.word 0x7fffffff#32))
  (.let_ "d" (.ite ok (.ext (v# 1)) (.f64 wOne))
  (.let_ "s" (.fma64 (v# 0) (.f64 wInv) (.f64 wSH))
  (.let_ "r" (.fma64 (.sub64 (v# 0) (.f64 wSH)) (.f64 wNL) (v# 1))
  -- u: [u, r, s, d, ax, x], tp: [tp, u, …], tm: [tm, tp, u, r, s, d, ax, x]
  (.let_ "u" (.shl (.bits64 (v# 1)) 52)
  (.let_ "tp" (.ofBits64 (.iadd (.word 0x3fe0000000000000#64) (v# 0)))
  (.let_ "tm" (.ofBits64 (.isub (.word 0x3fe0000000000000#64) (v# 1)))
  -- A: [A, tm, tp, u, r, s, d, ax, x], B: [B, A, tm, tp, u, r, s, d, ax, x]
  (.note (.rem "A = tp + tm and B = tp - tm; S = sinh r and C = cosh r - 1 by polynomials in w = r^2") <|
  .let_ "A" (.add64 (v# 1) (v# 0))
  (.let_ "B" (.sub64 (v# 2) (v# 1))
  -- w: [w, B, A, …, r, s, d, ax, x], S: [S, w, B, A, …], C: [C, S, w, B, A, tm, tp, u, r, s, d, ax, x]
  (.let_ "w" (.mul64 (v# 5) (v# 5))
  (.let_ "S" (.fma64 (.mul64 (v# 6) (v# 0)) (.fma64 (v# 0) (.f64 wS5) (.f64 wS3)) (v# 6))
  (.let_ "C" (.mul64 (v# 1) (.fma64 (v# 1) (.fma64 (v# 1) (.f64 wC6) (.f64 wC4)) (.f64 wC2)))
    k)))))))))))

/-- `sinhf`. -/
def sinhFn (name : String) : Fn1 :=
  ⟨name, kerIR (.ult (.isub (v# 0) (.word wLo)) (.word (wOv - wLo)))
    -- y: [y, C, …], b: [b, y, …], o: [o, b, y, C, …, ax, x]
    (.note (.rem "y = B + B C + A S; o: x itself if tiny, else overflow, infinity or NaN") <|
    .let_ "y" (.rnd (.fma64 (v# 4) (v# 1) (.fma64 (v# 3) (v# 0) (v# 3))))
    (.let_ "b" (.mul (.ite (.ult (v# 12) (.word wOv)) (.f32 wSm) (v# 13)) (.f32 wUp))
    (.let_ "o" (.ite (.ult (v# 13) (.word wLo)) (v# 14) (v# 0))
      (.ite (.ult (.isub (v# 14) (.word wLo)) (.word (wOv - wLo))) (v# 2) (v# 0)))))⟩

/-- `coshf`. -/
def coshFn (name : String) : Fn1 :=
  ⟨name, kerIR (.ult (v# 0) (.word wOv))
    -- y: [y, C, …], b: [b, y, C, …, ax, x]
    (.note (.rem "y = A + A C + B S; b: overflow, infinity or NaN") <|
    .let_ "y" (.rnd (.fma64 (v# 3) (v# 1) (.fma64 (v# 4) (v# 0) (v# 4))))
    (.let_ "b" (.ofBits (.and (.bits (.mul (.ite (.ult (.isub (v# 12) (.word 1#32)) (.word (wOv - 1#32)))
        (.f32 wSm) (v# 13)) (.f32 wUp))) (.word 0x7fffffff#32)))
      (.ite (.ult (v# 13) (.word wOv)) (v# 1) (v# 0))))⟩

set_option maxRecDepth 4000 in
theorem sinhFn_run (name : String) (x : Binary32) : (sinhFn name).run x = sinhF x := by
  unfold sinhFn kerIR Fn1.run Exp.eval sinhF sinhK upF comb polS polC tpF tmF uF rF sF axF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

set_option maxRecDepth 4000 in
theorem coshFn_run (name : String) (x : Binary32) : (coshFn name).run x = coshF x := by
  unfold coshFn kerIR Fn1.run Exp.eval coshF coshK upF comb polS polC tpF tmF uF rF sF axF
  simp only [Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Sinh.Sel
