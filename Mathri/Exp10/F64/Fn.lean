/-
The binary64 `exp10` as MathriIR programs, and their Lean models.

    ux = bits(x), ax = ux without its sign
    x not finite              → +∞ for +∞, +0 for -∞, NaN for NaN
    x ≥ 0x1.34413509f79ffp8   → +∞    (the least binary64 above 1024·log10 2)
    x ≤ -0x1.439b746e36b53p8  → +0    (the greatest binary64 below -1075·log10 2)
    |x| < 2^-56               → 1
    otherwise                 → the main path of `exp2` (`Mathri.Exp2.e64MainG`)
                                around the kernel below, on 2^(x·log2 10)

The kernel splits `x·log2 10 = k/4096 + z·log2 10` with `|z| ≤ 0.51·log10 2/4096` (Cody–Waite):

    t  = x·INV;  s = t + SH;  kd = s - SH          INV ≈ 4096·log2 10, SH = 1.5·2^52: kd = k
    zh = fma(-kd, L2H, x)                           exact; L2H + L2L ≈ log10 2/4096
    z  = fma(-kd, L2L, zh)
    th + tl = T0[i0]·T1[i1]                         the tables of `exp2`, k = 4096·ie + 64·i0 + i1
    p  = C1 + z·(C2 + z·(C3 + z·C4))                ≈ (10^z - 1)/z, C1 ≈ log 10
    tz = th·z;  fl = fma(tz, p, tl)

and the word of `s` ends in `k` as that of `exp2`'s `s` does, so `exp2`'s main path scales
`th + fl ≈ 2^(x·log2 10 - ie)` by `2^ie` the same way. The programs need FMA.
-/
module

public import Mathri.Exp2.F64.Fn
public import Mathri.Exp.F64.Fn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)
open Mathri.Exp (wSH52)

/-- The words of the kernel: `exp2`'s (only its tables are read), `INV`, `L2H`, `L2L` and the
coefficients. -/
structure E10Words where
  W : E64Words
  wInv : Nat
  wL2H : Nat
  wL2L : Nat
  wC1 : Nat
  wC2 : Nat
  wC3 : Nat
  wC4 : Nat

/-- The least binary64 above `1024·log10 2`. -/
def wHiT64 : BitVec 64 := 0x40734413509f79ff#64
/-- The word of the least binary64 above `1075·log10 2`, negated: from it up,
`x < -1075·log10 2`. -/
def wLoT64 : BitVec 64 := 0xc07439b746e36b53#64
/-- The word after that of the greatest binary64 below `1022·log10 2`, negated: below it,
`x > -1022·log10 2` (or `x` is nonnegative). -/
def wSubT64 : BitVec 64 := 0xc0733a7146f72a42#64

/-- The kernel: `(th, fl, sb)`. -/
def e10Ker64 (E : E10Words) (x : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let s := x * d64 E.wInv + d64 wSH52
  let kd := s - d64 wSH52
  let zh := ExecFloat.Binary.fma (-kd) (d64 E.wL2H) x
  let z := ExecFloat.Binary.fma (-kd) (d64 E.wL2L) zh
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t0h := tabF E.W.T0h (sb >>> 6)
  let t0l := tabF E.W.T0l (sb >>> 6)
  let t1h := tabF E.W.T1h sb
  let t1l := tabF E.W.T1l sb
  let th := t0h * t1h
  let tl := ExecFloat.Binary.fma t0h t1h (-th) + (t0h * t1l + t0l * t1h)
  let p := d64 E.wC1 + z * (d64 E.wC2 + z * (d64 E.wC3 + z * d64 E.wC4))
  let tz := th * z
  (th, ExecFloat.Binary.fma tz p tl, sb)

/-- `p0`. -/
def e10F64 (E : E10Words) : Binary64 → Binary64 :=
  e64ShellG wHiT64 wLoT64 (e64MainG wSubT64 (e10Ker64 E))

/-! ## The programs -/

/-- The kernel on `x` on top of the context: the tuple `(th, fl, sb)`. -/
def e10Ker64IR (E : E10Words) : Ker64IR := fun {_} =>
  -- s: [s, x]
  .note (.rem "Kernel for 10^x: s = 1.5*2^52 + k with k about x*4096*log2(10).") <|
  .let_ "s" (.add64 (.mul64 (v# 0) (.f64 E.wInv)) (.f64 wSH52))
  -- kd: [kd, s, x]
  (.let_ "kd" (.sub64 (v# 0) (.f64 wSH52))
  -- zh: [zh, kd, s, x]
  (.note (.rem "Cody-Waite reduction: z = x - k*log10(2)/4096.") <|
    .let_ "zh" (.fma64 (.neg64 (v# 0)) (.f64 E.wL2H) (v# 2))
  -- z: [z, zh, kd, s, x]
  (.let_ "z" (.fma64 (.neg64 (v# 1)) (.f64 E.wL2L) (v# 0))
  -- sb: [sb, z, zh, kd, s, x]
  (.note (.rem "T0[i0]*T1[i1] = th + tl is 2^(j/4096), the indices from the low bits of s.") <|
    .let_ "sb" (.bits64 (v# 3))
  -- t0h, t0l, t1h, t1l: [sb, z, …]
  (.let_ "t0h" (tabIR E.W.T0h (.shr (v# 0) 6))
  (.let_ "t0l" (tabIR E.W.T0l (.shr (v# 1) 6))
  (.let_ "t1h" (tabIR E.W.T1h (v# 2))
  (.let_ "t1l" (tabIR E.W.T1l (v# 3))
  -- th: [t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ "th" (.mul64 (v# 3) (v# 1))
  -- tl: [th, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ "tl" (.add64
      (.fma64 (v# 4) (v# 2)
        (.neg64 (v# 0)))
      (.add64 (.mul64 (v# 4) (v# 1))
        (.mul64 (v# 3) (v# 2))))
  -- p: [tl, th, t1l, t1h, t0l, t0h, sb, z, …]
  (.note (.rem "p is about (10^z - 1)/z.") <|
    .let_ "p" (.add64 (.f64 E.wC1)
      (.mul64 (v# 7)
        (.add64 (.f64 E.wC2)
          (.mul64 (v# 7)
            (.add64 (.f64 E.wC3)
              (.mul64 (v# 7)
                (.f64 E.wC4)))))))
  -- tz: [p, tl, th, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ "tz" (.mul64 (v# 2)
      (v# 8))
  -- [tz, p, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.note (.rem "Return (th, fl, sb): th + fl is about the value before scaling by 2^ie.") <|
    .tcons (v# 3)
    (.tcons (.fma64 (v# 0) (v# 1) (v# 2))
    (.tcons (v# 8) .tnil)))))))))))))))

theorem e10Ker64IR_Eval (E : E10Words) : Ker64IR.Eval (e10Ker64IR E) (e10Ker64 E) := by
  intro pool Γ x ρ
  simp only [e10Ker64IR, tabIR, Exp.evalP, Env.get]
  rfl

/-- `p0` as a function. -/
def e10Fn64 (E : E10Words) (name : String) : Fn1D :=
  ⟨name, e64ShellIRG wHiT64 wLoT64 (e64MainIRG wSubT64 (e10Ker64IR E))⟩

theorem e10Fn64_run (E : E10Words) (name : String) (x : Binary64) :
    (e10Fn64 E name).run x = e10F64 E x :=
  e64ShellIRG_eval wHiT64 wLoT64
    (fun x ax => e64MainIRG_eval wSubT64 (e10Ker64IR_Eval E) _ x ax) x

end Mathri.Exp10
