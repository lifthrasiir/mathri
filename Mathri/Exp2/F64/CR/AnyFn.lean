/-
The fast path of the binary64 `exp2_cr` in the caller's rounding mode (`Mathri.AltDir64`), as a
MathriIR program and its Lean model, every operation rounding in the mode `m`:

    s  = x + SH                   SH = 1.5·2^40: s = SH + k/4096, k within 1 of 4096·x
    z  = x - (s - SH)             x - k/4096, rounded once (exact unless |x| is tiny)
    th + tl = T0[k/64 mod 64]·T1[k mod 64]               `exp2`'s tables, 2^(j/4096)
    P  = C1 + (z·C2 + z²·(C3 + z·C4))                    ≈ (2^z - 1)/z
    fl = (th·z)·P + tl                                   th + fl ≈ 2^(j/4096)·2^z
and the test of `exp_cr`'s fast path (`Mathri.Exp.acTest`): `e = th·2^-61`, NaN when
`th + (fl - e)` and `th + (fl + e)` differ, else the first scaled by `2^(k div 4096)`.
-/
module

public import Mathri.Exp.F64.CR.AnyFn

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64)
open Mathri.Exp (acTT acTest wE61)

/-- The word of `1021`: the C entry runs the program on `|x|` below it. -/
def wAny2CR : BitVec 64 := 0x408fe80000000000#64

/-! ## The Lean model -/

section
variable (m : Mode) (x : Binary64)

/-- `s = x + SH`. -/
noncomputable def a2S : Binary64 := ExecFloat.Binary.add x (d64 wSH64) m

/-- `kd = s - SH`. -/
noncomputable def a2Kd : Binary64 := ExecFloat.Binary.sub (a2S m x) (d64 wSH64) m

/-- `z = x - kd`. -/
noncomputable def a2Z : Binary64 := ExecFloat.Binary.sub x (a2Kd m x) m

/-- The word of `s`. -/
noncomputable def a2SB : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (a2S m x))

end

/-- `P = C1 + (z·C2 + z²·(C3 + z·C4))` in the mode `m`. -/
noncomputable def a2P (W : E64Words) (m : Mode) (z : Binary64) : Binary64 :=
  ExecFloat.Binary.add (d64 W.wC1)
    (ExecFloat.Binary.add (ExecFloat.Binary.mul z (d64 W.wC2) m)
      (ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m)
        (ExecFloat.Binary.add (d64 W.wC3) (ExecFloat.Binary.mul z (d64 W.wC4) m) m) m) m) m

/-- `fl = (th·z)·P + tl` in the mode `m`. -/
noncomputable def a2Fl (m : Mode) (th tl z P : Binary64) : Binary64 :=
  ExecFloat.Binary.add (ExecFloat.Binary.mul (ExecFloat.Binary.mul th z m) P m) tl m

/-- The kernel in the mode `m`: `(th, fl, sb)`. -/
noncomputable def a2Ker (W : E64Words) (m : Mode) (x : Binary64) :
    Binary64 × Binary64 × BitVec 64 :=
  let sb := a2SB m x
  let tt := acTT m (tabF W.T0h (sb >>> 6)) (tabF W.T0l (sb >>> 6)) (tabF W.T1h sb) (tabF W.T1l sb)
  (tt.1, a2Fl m tt.1 tt.2 (a2Z m x) (a2P W m (a2Z m x)), sb)

/-- The program in the mode `m`. -/
noncomputable def a2F (W : E64Words) (m : Mode) (x : Binary64) : Binary64 :=
  acTest m (a2Ker W m x)

/-! ## The program -/

/-- The program on `x` (variable 0). -/
def a2IR (W : E64Words) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- s: [s, x]
  .note (.rem "Fast path in the caller's rounding mode: s = x + 1.5*2^40") <|
  .note (.rem "has k = about 4096*x in its low bits; z = x - k/4096.") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH64))
  -- z: [z, s, x]
  (.let_ "z" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH64)))
  -- sb: [sb, z, s, x]
  (.let_ "sb" (.bits64 (v# 1))
  -- t0h, t0l, t1h, t1l: [sb, z, …]
  (.note (.rem "2^(j/4096) as the product of two double-double table entries,") <|
    .note (.rem "T0 for the high 6 bits of j and T1 for the low 6 bits.") <|
    .let_ "t0h" (tabIR W.T0h (.shr (v# 0) 6))
  (.let_ "t0l" (tabIR W.T0l (.shr (v# 1) 6))
  (.let_ "t1h" (tabIR W.T1h (v# 2))
  (.let_ "t1l" (tabIR W.T1l (v# 3))
  -- th: [t1l, t1h, t0l, t0h, sb, z, …]
  (.note (.rem "th + tl = T0 * T1.") <|
    .let_ "th" (.mul64 (v# 3) (v# 1))
  -- tl: [th, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ "tl" (.add64 (.fma64 (v# 4) (v# 2) (.neg64 (v# 0)))
      (.add64 (.mul64 (v# 4) (v# 1)) (.mul64 (v# 3) (v# 2))))
  -- P: [tl, th, t1l, t1h, t0l, t0h, sb, z, …]
  (.note (.rem "P = (2^z - 1)/z, fl = th*z*P + tl, so that") <|
    .note (.rem "th + fl approximates 2^(j/4096) * 2^z.") <|
    .let_ "P" (.add64 (.f64 W.wC1)
      (.add64 (.mul64 (v# 7) (.f64 W.wC2))
        (.mul64 (.mul64 (v# 7) (v# 7)) (.add64 (.f64 W.wC3) (.mul64 (v# 7) (.f64 W.wC4))))))
  -- fl: [P, tl, th, t1l, t1h, t0l, t0h, sb, z, …]
  (.let_ "fl" (.add64 (.mul64 (.mul64 (v# 2) (v# 8)) (v# 0)) (v# 1))
  -- e: [fl, P, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.note (.rem "Test: round th + (fl - e) and th + (fl + e), e = th*2^-61. If they differ") <|
    .note (.rem "return NaN (the caller then takes another path), else scale by 2^(k div 4096).") <|
    .let_ "e" (.mul64 (v# 3) (.f64 wE61))
  -- lb: [e, fl, P, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.let_ "lb" (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
  -- ub: [lb, e, fl, P, tl, th, t1l, t1h, t0l, t0h, sb, …]
  (.let_ "ub" (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
  -- [ub, lb, e, fl, P, tl, th, t1l, t1h, t0l, t0h, sb, …]
    (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
      (.ofBits64 (.word 0x7ff8000000000000#64))
      (scaleIR (v# 1) (v# 11))))))))))))))))

/-- The program, named `name`. -/
def a2Fn (W : E64Words) (name : String) : Fn1D := ⟨name, a2IR W⟩

theorem a2Fn_runM (W : E64Words) (name : String) (m : Mode) (x : Binary64) :
    (a2Fn W name).runM m x = a2F W m x := by
  unfold a2Fn a2F acTest a2Ker a2Fl a2P acTT a2SB a2Z a2Kd a2S Fn1D.runM a2IR tabIR scaleIR
    scaleF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq]
  rfl

end Mathri.Exp2
