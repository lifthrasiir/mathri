/-
The binary64 `exp2` program of every rounding mode (with and without FMA), as MathriIR programs
and their Lean models, every operation rounding in the mode `m`. It runs on `|x| < 1000`, which
the C entry checks before it (`Mathri.AltMode64`):

    s  = x + SH                        SH = 1.5·2^43: s = SH + n/512, |x - n/512| ≤ 2^-9
    r  = x - (s - SH)                  x - n/512, rounded
    sb = bits(s)                       n = 512·k + j
    t  = ofBits(T[2·j] + ((sb >>> 9) <<< 52))       = 2^k·Th[j]
    tr = ofBits(T[2·j + 1])                         = Trel[j], Th[j]·(1 + Trel[j]) ≈ 2^(j/512)
    with FMA:    P = fma(r², fma(r, C4, C3), fma(r, C2, C1)),  q = fma(r, P, tr)
                 y = fma(t, q, t),  d = t - y,  e = fma(t, q, d),  result fma(2, e, y)
    without FMA: p = r·C1 + r²·((C2 + r·C3) + r²·C4),          q = p + tr
                 a = t·q,  y = t + a,  d = t - y,  e = d + a,  result y + (e + e)

The last three operations correct the rounding of `V = t + t·q` (with FMA) or `V = t + a` (without):
`Mathri.F64.fixR`, faithful in the directed modes where one rounding of `V` is not. The reduction
to multiples of `1/512` keeps `|r| ≤ 2^-9`, the bound of `exp2_p0`'s polynomial, in every mode:
`x + SH` in a directed mode lands on either neighbour of `x` in that grid.
-/
module

public import Mathri.Exp2.F64.Fn
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)

/-- The word of `1.5·2^43`. -/
def wSH43 : Nat := 0x42a8000000000000
/-- The word of `2`. -/
def wTwo : Nat := 0x4000000000000000
/-- The word of `1000`: the program runs below it. -/
def wAny : BitVec 64 := 0x408f400000000000#64

/-! ## The Lean models -/

/-- `2^k·Th[j]` from an interleaved 1024-word table `T` and the word `sb` of `s`. -/
noncomputable def anyTF (T : List (BitVec 64)) (sb : BitVec 64) : Binary64 :=
  let i := (sb &&& 511#64) <<< 1
  ExecFloat.Binary.ofNatBits
    (T.getD ((i.setWidth 32).toNat % T.length) 0 + ((sb >>> 9) <<< 52)).toNat

/-- `Trel[j]` from an interleaved 1024-word table `T` and the word `sb` of `s`. -/
noncomputable def anyTrF (T : List (BitVec 64)) (sb : BitVec 64) : Binary64 :=
  let i := ((sb &&& 511#64) <<< 1) + 1#64
  ExecFloat.Binary.ofNatBits (T.getD ((i.setWidth 32).toNat % T.length) 0).toNat

/-- The reduced argument `r` in the mode `m`. -/
noncomputable def anyR (m : Mode) (x : Binary64) : Binary64 :=
  ExecFloat.Binary.sub x (ExecFloat.Binary.sub (ExecFloat.Binary.add x (d64 wSH43) m) (d64 wSH43) m) m

/-- The word of `s` in the mode `m`. -/
noncomputable def anySB (m : Mode) (x : Binary64) : BitVec 64 :=
  BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.add x (d64 wSH43) m))

/-- Estrin FMA polynomial `P ≈ (2^r - 1)/r` in the mode `m`. -/
noncomputable def anyPF (W : E64Words) (m : Mode) (r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul r r m)
    (ExecFloat.Binary.fma r (d64 W.wC4) (d64 W.wC3) m) (ExecFloat.Binary.fma r (d64 W.wC2) (d64 W.wC1) m) m

/-- Estrin FMA-free polynomial `p ≈ 2^r - 1` in the mode `m`. -/
noncomputable def anynPF (W : E64Words) (m : Mode) (r : Binary64) : Binary64 :=
  let r2 := ExecFloat.Binary.mul r r m
  ExecFloat.Binary.add (ExecFloat.Binary.mul r (d64 W.wC1) m)
    (ExecFloat.Binary.mul r2 (ExecFloat.Binary.add
      (ExecFloat.Binary.add (d64 W.wC2) (ExecFloat.Binary.mul r (d64 W.wC3) m) m)
      (ExecFloat.Binary.mul r2 (d64 W.wC4) m) m) m) m

/-- The program with FMA in the mode `m`, before the correction: `t` and `q`. -/
noncomputable def anyTQ (W : E64Words) (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let r := anyR m x
  let sb := anySB m x
  (anyTF T sb, ExecFloat.Binary.fma r (anyPF W m r) (anyTrF T sb) m)

/-- The program without FMA in the mode `m`, before the correction: `t` and `q`. -/
noncomputable def anynTQ (W : E64Words) (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let r := anyR m x
  let sb := anySB m x
  (anyTF T sb, ExecFloat.Binary.add (anynPF W m r) (anyTrF T sb) m)

/-- The correction with FMA: `fma(2, fma(t, q, t - y), y)` for `y = fma(t, q, t)`. -/
noncomputable def fixFma (m : Mode) (t q : Binary64) : Binary64 :=
  let y := ExecFloat.Binary.fma t q t m
  let d := ExecFloat.Binary.sub t y m
  ExecFloat.Binary.fma (d64 wTwo) (ExecFloat.Binary.fma t q d m) y m

/-- The correction without FMA: `y + (e + e)` for `a = t·q`, `y = t + a`, `e = (t - y) + a`. -/
noncomputable def fixNoFma (m : Mode) (t q : Binary64) : Binary64 :=
  let a := ExecFloat.Binary.mul t q m
  let y := ExecFloat.Binary.add t a m
  let e := ExecFloat.Binary.add (ExecFloat.Binary.sub t y m) a m
  ExecFloat.Binary.add y (ExecFloat.Binary.add e e m) m

/-- The program with FMA in the mode `m`. -/
noncomputable def anyFast (W : E64Words) (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  fixFma m (anyTQ W T m x).1 (anyTQ W T m x).2

/-- The program without FMA in the mode `m`. -/
noncomputable def anynFast (W : E64Words) (T : List (BitVec 64)) (m : Mode) (x : Binary64) : Binary64 :=
  fixNoFma m (anynTQ W T m x).1 (anynTQ W T m x).2

/-! ## The programs -/

/-- `t` and `tr` from `x` (variable 0), then `k`. -/
def anyHeadIR (T : List (BitVec 64)) {Γ : List Ty} {t : Ty}
    (k : Exp (.f64 :: .f64 :: .bv 64 :: .u64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: Γ) t :=
  -- s: [s, x]
  .note (.rem "Reduction in the current rounding mode: s = x + 1.5*2^43") <|
  .note (.rem "has k = round(512*x) in its low bits; r = x - k/512.") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH43))
  -- r: [r, s, x]
  (.let_ "r" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH43)))
  -- sb: [sb, r, s, x]
  (.let_ "sb" (.bits64 (v# 1))
  -- idx = (sb & 511) << 1: [idx, sb, r, s, x]
  (.note (.rem "t = 2^floor(k/512) times the high word of 2^(j/512), j = k") <|
    .note (.rem "mod 512, and tr its relative tail; the table holds pairs.") <|
    .let_ "idx" (.shl (.and (v# 0) (.word 511#64)) 1)
  -- t: [t, idx, sb, r, s, x]
  (.let_ "t" (.ofBits64 (.iadd (.table "" T (.trunc (v# 0))) (.shl (.shr (v# 1) 9) 52)))
  -- tr: [tr, t, idx, sb, r, s, x]
  (.let_ "tr" (.ofBits64 (.table "" T (.trunc (.iadd (v# 1) (.word 1#64))))) k)))))

/-- The program with FMA on `x` (variable 0). -/
def anyFastIR (W : E64Words) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  anyHeadIR T
  -- r2: [r2, tr, t, idx, sb, r, s, x]
  (.note (.rem "P = (2^r - 1)/r by Estrin, q = tr + r*P, so that t + t*q approximates 2^x.") <|
    .let_ "r2" (.mul64 (v# 4) (v# 4))
  -- P: [P, r2, tr, t, idx, sb, r, s, x]
  (.let_ "P" (.fma64 (v# 0) (.fma64 (v# 5) (.f64 W.wC4) (.f64 W.wC3))
      (.fma64 (v# 5) (.f64 W.wC2) (.f64 W.wC1)))
  -- q: [q, P, r2, tr, t, idx, sb, r, s, x]
  (.let_ "q" (.fma64 (v# 6) (v# 0) (v# 2))
  -- y: [y, q, P, r2, tr, t, ...]
  (.note (.rem "Correction: y = t + t*q by FMA, e its error; y + 2e") <|
    .note (.rem "makes the rounding in the directed modes come out right.") <|
    .let_ "y" (.fma64 (v# 4) (v# 0) (v# 4))
    (.fma64 (.f64 wTwo) (.fma64 (v# 5) (v# 1) (.sub64 (v# 5) (v# 0))) (v# 0))))))

/-- The program without FMA on `x` (variable 0). -/
def anynFastIR (W : E64Words) (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  anyHeadIR T
  -- r2: [r2, tr, t, idx, sb, r, s, x]
  (.note (.rem "Without FMA: P = 2^r - 1 by Estrin, q = P") <|
    .note (.rem "+ tr, so that t + t*q approximates 2^x.") <|
    .let_ "r2" (.mul64 (v# 4) (v# 4))
  -- p: [p, r2, tr, t, idx, sb, r, s, x]
  (.let_ "P" (.add64 (.mul64 (v# 5) (.f64 W.wC1))
      (.mul64 (v# 0) (.add64 (.add64 (.f64 W.wC2) (.mul64 (v# 5) (.f64 W.wC3)))
        (.mul64 (v# 0) (.f64 W.wC4)))))
  -- q: [q, p, r2, tr, t, ...]
  (.note (.rem "y = t + a with a = t*q, and e = (t - y)") <|
    .note (.rem "+ a the error of the sum; return y + 2e.") <|
    .let_ "q" (.add64 (v# 0) (v# 2))
  -- a: [a, q, p, r2, tr, t, ...]
  (.let_ "a" (.mul64 (v# 4) (v# 0))
  -- y: [y, a, q, p, r2, tr, t, ...]
  (.let_ "y" (.add64 (v# 5) (v# 0))
  -- e: [e, y, a, q, p, r2, tr, t, ...]
  (.let_ "e" (.add64 (.sub64 (v# 6) (v# 0)) (v# 1))
    (.add64 (v# 1) (.add64 (v# 0) (v# 0)))))))))

/-- The program with FMA, named `name`. -/
def anyFastFn (W : E64Words) (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, anyFastIR W T⟩

/-- The program without FMA, named `name`. -/
def anynFastFn (W : E64Words) (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, anynFastIR W T⟩

theorem anyFastFn_runM (W : E64Words) (T : List (BitVec 64)) (name : String) (m : Mode)
    (x : Binary64) : (anyFastFn W T name).runM m x = anyFast W T m x := by
  unfold anyFastFn anyFast anyTQ anyR anySB anyTF anyTrF anyPF fixFma Fn1D.runM anyFastIR anyHeadIR
  simp only [Exp.evalM, Env.get]

theorem anynFastFn_runM (W : E64Words) (T : List (BitVec 64)) (name : String) (m : Mode)
    (x : Binary64) : (anynFastFn W T name).runM m x = anynFast W T m x := by
  unfold anynFastFn anynFast anynTQ anyR anySB anyTF anyTrF anynPF fixNoFma Fn1D.runM anynFastIR
    anyHeadIR
  simp only [Exp.evalM, Env.get]

end Mathri.Exp2
