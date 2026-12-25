/-
The fast path of the binary64 `exp_cr` in the caller's rounding mode (`Mathri.AltDir64`), as a
MathriIR program and its Lean model, every operation rounding in the mode `m`. The C entry runs it
in the directed modes on `|x| < 708` and takes the existing cold path (the interval version in
round-to-nearest) when it returns NaN:

    s  = fma(x, INV, SH)          SH = 1.5·2^52: s = SH + k, k within 1 of x·4096/log 2
    kd = s - SH                   k, exactly
    zh = fma(-kd, L2H, x);  z = fma(-kd, L2L, zh)        x - k·log 2/4096, rounded twice
    th + tl = T0[k/64 mod 64]·T1[k mod 64]               the tables of `exp_cr`, 2^(j/4096)
    q  = z·fma(z, fma(z, C4, C3), C2)                    ≈ (e^z - 1 - z)/z
    tz = th·z;  fl = fma(tz, q, tz) + tl                 th + fl ≈ 2^(j/4096)·e^z
    e  = th·2^-61;  lb = th + (fl - e);  ub = th + (fl + e)
    lb and ub differ  → NaN (undecided)
    otherwise         → lb·2^(k div 4096), by the word

Rounding is monotone in every mode, so equal `lb` and `ub` are the rounding of any real between the
two sums they round (`Mathri.F64.roundAtM_squeeze`), `e^x/2^ie` among them (`Mathri.Exp.anyCR_spec`).
-/
module

public import Mathri.Exp.F64.Fn
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64)

/-- `2^-61`: the half-width of the test, relative to `th`. -/
def wE61 : Nat := 0x3c20000000000000
/-- The word of `708`: the C entry runs the program on `|x|` below it. -/
def wAnyCR : BitVec 64 := 0x4086200000000000#64

/-! ## The Lean model -/

section
variable (E : E64eWords) (m : Mode) (x : Binary64)

/-- `s = fma(x, INV, SH)`. -/
noncomputable def acS : Binary64 := ExecFloat.Binary.fma x (d64 E.wInv) (d64 wSH52) m

/-- `kd = s - SH`. -/
noncomputable def acKd : Binary64 := ExecFloat.Binary.sub (acS E m x) (d64 wSH52) m

/-- `zh = fma(-kd, L2H, x)`. -/
noncomputable def acZh : Binary64 := ExecFloat.Binary.fma (-(acKd E m x)) (d64 E.wL2H) x m

/-- `z = fma(-kd, L2L, zh)`. -/
noncomputable def acZ : Binary64 :=
  ExecFloat.Binary.fma (-(acKd E m x)) (d64 E.wL2L) (acZh E m x) m

/-- The word of `s`. -/
noncomputable def acSB : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (acS E m x))

end

/-- The table product `(th, tl)` in the mode `m`, from the four table entries. -/
noncomputable def acTT (m : Mode) (t0h t0l t1h t1l : Binary64) : Binary64 × Binary64 :=
  let th := ExecFloat.Binary.mul t0h t1h m
  (th, ExecFloat.Binary.add (ExecFloat.Binary.fma t0h t1h (-th) m)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul t0h t1l m) (ExecFloat.Binary.mul t0l t1h m) m) m)

/-- `q = z·fma(z, fma(z, C4, C3), C2)` in the mode `m`. -/
noncomputable def acQ (E : E64eWords) (m : Mode) (z : Binary64) : Binary64 :=
  ExecFloat.Binary.mul z (ExecFloat.Binary.fma z
    (ExecFloat.Binary.fma z (d64 E.wC4) (d64 E.wC3) m) (d64 E.wC2) m) m

/-- `fl = fma(tz, q, tz) + tl` for `tz = th·z`, in the mode `m`. -/
noncomputable def acFl (m : Mode) (th tl z q : Binary64) : Binary64 :=
  let tz := ExecFloat.Binary.mul th z m
  ExecFloat.Binary.add (ExecFloat.Binary.fma tz q tz m) tl m

/-- The kernel in the mode `m`: `(th, fl, sb)`. -/
noncomputable def acKer (E : E64eWords) (m : Mode) (x : Binary64) :
    Binary64 × Binary64 × BitVec 64 :=
  let sb := acSB E m x
  let tt := acTT m (tabF E.W.T0h (sb >>> 6)) (tabF E.W.T0l (sb >>> 6)) (tabF E.W.T1h sb)
    (tabF E.W.T1l sb)
  (tt.1, acFl m tt.1 tt.2 (acZ E m x) (acQ E m (acZ E m x)), sb)

/-- The test and the result from a kernel's `(th, fl, sb)`, in the mode `m`. -/
noncomputable def acTest (m : Mode) (r : Binary64 × Binary64 × BitVec 64) : Binary64 :=
  let e := ExecFloat.Binary.mul r.1 (d64 wE61) m
  let lb := ExecFloat.Binary.add r.1 (ExecFloat.Binary.sub r.2.1 e m) m
  let ub := ExecFloat.Binary.add r.1 (ExecFloat.Binary.add r.2.1 e m) m
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else scaleF lb r.2.2

/-- The program in the mode `m`. -/
noncomputable def acF (E : E64eWords) (m : Mode) (x : Binary64) : Binary64 :=
  acTest m (acKer E m x)

/-! ## The program -/

/-- The program on `x` (variable 0). -/
def acIR (E : E64eWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "s = 1.5*2^52 + k with k about x*4096/log(2).") <|
  .let_ "s" (.fma64 (v# 0) (.f64 E.wInv) (.f64 wSH52))
  -- kd: [kd, s, x]
  (.let_ "kd" (.sub64 (v# 0) (.f64 wSH52))
  -- zh: [zh, kd, s, x]
  (.note (.rem "Reduction z = x - k*log(2)/4096 in two steps.") <|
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
  -- q: [tl, th, t1l, t1h, t0l, t0h, sb, z, …]
  (.note (.rem "q is about (e^z - 1 - z)/z; th + fl is about 2^(j/4096)*e^z.") <|
    .let_ "q" (.mul64 (v# 7) (.fma64 (v# 7) (.fma64 (v# 7) (.f64 E.wC4) (.f64 E.wC3)) (.f64 E.wC2)))
  -- tz: [q, tl, th, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ "tz" (.mul64 (v# 2) (v# 8))
  -- fl: [tz, q, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.let_ "fl" (.add64 (.fma64 (v# 0) (v# 1) (v# 0)) (v# 2))
  -- e: [fl, tz, q, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.note (.rem "\nRounding test: lb and ub are th + fl moved down and up by e = th*2^-61.") <|
    .let_ "e" (.mul64 (v# 4) (.f64 wE61))
  -- lb: [e, fl, tz, q, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.let_ "lb" (.add64 (v# 5) (.sub64 (v# 1) (v# 0)))
  -- ub: [lb, e, fl, tz, q, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.let_ "ub" (.add64 (v# 6) (.add64 (v# 2) (v# 1)))
  -- [ub, lb, e, fl, tz, q, tl, th, t1l, t1h, t0l, t0h, sb, …]
    (.note (.rem "If they round differently, return NaN (undecided), else scale lb by 2^ie.") <|
      .ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
      (.ofBits64 (.word 0x7ff8000000000000#64))
      (scaleIR (v# 1) (v# 12)))))))))))))))))))

/-- The kernel alone, `(th, fl, sb)` as a tuple: `acIR` up to `fl`, for programs around it. -/
def acKerIR (E : E64eWords) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  .note (.rem "s = 1.5*2^52 + k with k about x*4096/log(2).") <|
  .let_ "s" (.fma64 (v# 0) (.f64 E.wInv) (.f64 wSH52))
  (.let_ "kd" (.sub64 (v# 0) (.f64 wSH52))
  (.note (.rem "Reduction z = x - k*log(2)/4096 in two steps.") <|
    .let_ "zh" (.fma64 (.neg64 (v# 0)) (.f64 E.wL2H) (v# 2))
  (.let_ "z" (.fma64 (.neg64 (v# 1)) (.f64 E.wL2L) (v# 0))
  (.note (.rem "2^(k/4096) = th + tl, the product of two table entries picked by the bits of s.") <|
    .let_ "sb" (.bits64 (v# 3))
  (.let_ "t0h" (tabIR E.W.T0h (.shr (v# 0) 6))
  (.let_ "t0l" (tabIR E.W.T0l (.shr (v# 1) 6))
  (.let_ "t1h" (tabIR E.W.T1h (v# 2))
  (.let_ "t1l" (tabIR E.W.T1l (v# 3))
  (.let_ "th" (.mul64 (v# 3) (v# 1))
  (.let_ "tl" (.add64 (.fma64 (v# 4) (v# 2) (.neg64 (v# 0)))
      (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 2))))
  (.note (.rem "q is about (e^z - 1 - z)/z; th + fl is about 2^(j/4096)*e^z.") <|
    .let_ "q" (.mul64 (v# 7) (.fma64 (v# 7) (.fma64 (v# 7) (.f64 E.wC4) (.f64 E.wC3)) (.f64 E.wC2)))
  (.let_ "tz" (.mul64 (v# 2) (v# 8))
  (.let_ "fl" (.add64 (.fma64 (v# 0) (v# 1) (v# 0)) (v# 2))
  -- [fl, tz, q, tl, th, t1l, t1h, t0l, t0h, sb, …]
    (.tcons (v# 4) (.tcons (v# 0) (.tcons (v# 9) .tnil))))))))))))))))

theorem acKerIR_evalM (E : E64eWords) (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}
    (x : Binary64) (ρ : Env Γ) :
    (acKerIR E).evalM m pool (.cons x ρ) =
      ((acKer E m x).1, (acKer E m x).2.1, (acKer E m x).2.2, ()) := by
  unfold acKerIR acKer acFl acQ acTT acSB acZ acZh acKd acS tabIR
  simp only [Exp.evalM, Env.get]
  rfl

/-- The program, named `name`. -/
def acFn (E : E64eWords) (name : String) : Fn1D := ⟨name, acIR E⟩

theorem acFn_runM (E : E64eWords) (name : String) (m : Mode) (x : Binary64) :
    (acFn E name).runM m x = acF E m x := by
  unfold acFn acF acTest acKer acFl acQ acTT acSB acZ acZh acKd acS Fn1D.runM acIR tabIR scaleIR
    scaleF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Exp
