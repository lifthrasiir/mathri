/-
The fast path of the binary64 `exp10_cr` in the caller's rounding mode (`Mathri.AltDir64`), as a
MathriIR program and its Lean model, every operation rounding in the mode `m`. The reduction is
`exp_cr`'s (`Mathri.Exp.acZ`) with the constants of `exp10`:

    s  = fma(x, INV, SH)          SH = 1.5·2^52: s = SH + k, k within 1 of x·4096·log2 10
    kd = s - SH                   k, exactly
    zh = fma(-kd, L2H, x);  z = fma(-kd, L2L, zh)        x - k·log10 2/4096, rounded twice
    th + tl = T0[k/64 mod 64]·T1[k mod 64]               `exp2`'s tables, 2^(j/4096)
    p  = fma(z, fma(z, fma(z, C4, C3), C2), C1)          ≈ (10^z - 1)/z
    fl = fma(th·z, p, tl)                                th + fl ≈ 2^(j/4096)·10^z
and the test of `exp_cr`'s fast path (`Mathri.Exp.acTest`): `e = th·2^-61`, NaN when
`th + (fl - e)` and `th + (fl + e)` differ, else the first scaled by `2^(k div 4096)`.
-/
module

public import Mathri.Exp.F64.CR.AnyFn
public import Mathri.Exp10.F64.Fn

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.Exp (acTT acTest wE61 acS acKd acZh acZ acSB wSH52)

/-- The word of `307`: the C entry runs the program on `|x|` below it. -/
def wAny10CR : BitVec 64 := 0x4073300000000000#64

/-- The words of the reduction as those of `exp`'s (`Mathri.Exp.acZ` reads `W`, `INV`, `L2H`,
`L2L`). -/
def a10E (E : E10Words) : Mathri.Exp.E64eWords := ⟨E.W, E.wInv, E.wL2H, E.wL2L, E.wC2, E.wC3, E.wC4⟩

/-! ## The Lean model -/

/-- `p = fma(z, fma(z, fma(z, C4, C3), C2), C1)` in the mode `m`. -/
noncomputable def a10P (E : E10Words) (m : Mode) (z : Binary64) : Binary64 :=
  ExecFloat.Binary.fma z (ExecFloat.Binary.fma z
    (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3) m) (d64 E.wC2) m) (d64 E.wC1) m

/-- `fl = fma(th·z, p, tl)` in the mode `m`. -/
noncomputable def a10Fl (m : Mode) (th tl z p : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.mul th z m) p tl m

/-- The kernel in the mode `m`: `(th, fl, sb)`. -/
noncomputable def a10Ker (E : E10Words) (m : Mode) (x : Binary64) :
    Binary64 × Binary64 × BitVec 64 :=
  let sb := acSB (a10E E) m x
  let tt := acTT m (tabF E.W.T0h (sb >>> 6)) (tabF E.W.T0l (sb >>> 6)) (tabF E.W.T1h sb)
    (tabF E.W.T1l sb)
  (tt.1, a10Fl m tt.1 tt.2 (acZ (a10E E) m x) (a10P E m (acZ (a10E E) m x)), sb)

/-- The program in the mode `m`. -/
noncomputable def a10F (E : E10Words) (m : Mode) (x : Binary64) : Binary64 :=
  acTest m (a10Ker E m x)

/-! ## The program -/

/-- The program on `x` (variable 0). -/
def a10IR (E : E10Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "s = 1.5*2^52 + k with k about x*4096*log2(10).") <|
  .let_ "s" (.fma64 (v# 0) (.f64 E.wInv) (.f64 wSH52))
  -- kd: [kd, s, x]
  (.let_ "kd" (.sub64 (v# 0) (.f64 wSH52))
  -- zh: [zh, kd, s, x]
  (.note (.rem "Reduction z = x - k*log10(2)/4096 in two steps.") <|
    .let_ "zh" (.fma64 (.neg64 (v# 0)) (.f64 E.wL2H) (v# 2))
  -- z: [z, zh, kd, s, x]
  (.let_ "z" (.fma64 (.neg64 (v# 1)) (.f64 E.wL2L) (v# 0))
  -- sb: [sb, z, zh, kd, s, x]
  (.note (.rem "2^(k/4096) = th + tl, the product of two table entries picked by the bits of s.") <|
    .let_ "sb" (.bits64 (v# 3))
  -- t0h, t0l, t1h, t1l: [sb, z, …]
  (.let_ "t0h" (tabIR E.W.T0h (.shr (v# 0) 6))
  (.let_ "t0l" (tabIR E.W.T0l (.shr (v# 1) 6))
  (.let_ "t1h" (tabIR E.W.T1h (v# 2))
  (.let_ "t1l" (tabIR E.W.T1l (v# 3))
  -- th: [t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ "th" (.mul64 (v# 3) (v# 1))
  -- tl: [th, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ "tl" (.add64 (.fma64 (v# 4) (v# 2) (.neg64 (v# 0)))
      (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 2))))
  -- p: [tl, th, t1l, t1h, t0l, t0h, sb, z, …]
  (.note (.rem "p is about (10^z - 1)/z; th + fl is about 2^(j/4096)*10^z.") <|
    .let_ "p" (.fma64 (v# 7) (.fma64 (v# 7) (.fma64 (v# 7) (.f64 E.wC4) (.f64 E.wC3)) (.f64 E.wC2))
      (.f64 E.wC1))
  -- fl: [p, tl, th, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ "fl" (.fma64 (.mul64 (v# 2) (v# 8)) (v# 0) (v# 1))
  -- e: [fl, p, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.note (.rem "\nRounding test: lb and ub are th + fl moved down and up by e = th*2^-61.") <|
    .let_ "e" (.mul64 (v# 3) (.f64 wE61))
  -- lb: [e, fl, p, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  -- ub: [lb, e, fl, p, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
  -- [ub, lb, e, fl, p, tl, th, t1l, t1h, t0l, t0h, sb, …]
    (.note (.rem "If they round differently, return NaN (undecided), else scale lb by 2^ie.") <|
      .ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
      (.ofBits64 (.word 0x7ff8000000000000#64))
      (scaleIR (v# 1) (v# 11))))))))))))))))))

/-- The program, named `name`. -/
def a10Fn (E : E10Words) (name : String) : Fn1D := ⟨name, a10IR E⟩

theorem a10Fn_runM (E : E10Words) (name : String) (m : Mode) (x : Binary64) :
    (a10Fn E name).runM m x = a10F E m x := by
  unfold a10Fn a10F acTest a10Ker a10Fl a10P acTT acSB acZ acZh acKd acS a10E Fn1D.runM a10IR
    tabIR scaleIR scaleF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Exp10
