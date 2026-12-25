/-
The binary64 `cosh` program of every rounding mode (`Mathri.Sinh.chaFn`), with FMA, as a MathriIR
program and its Lean model, every operation rounding in the caller's mode `m`. It runs on
`|x| < 700`, which the C entry checks before it (`Mathri.AltMode64`). With `a = |x|`:

    a < 2^-26          fma(x, x, 1)
    a < 2^-11          fixDD(1, a²·fma(a², C24, 1/2))                 C24 ≈ 1/24
    a ≤ 22             (th, fl, sb), (th2, fl2, sb2): `exp_cr`'s kernel (`Mathri.Exp.acKer`) on
                       a and -a;  D = 2^(ie2 - ie) by the word,  N = th2·D (exact)
                       h = th + N,  e = (th - h) + N,  l = fma(fl2, D, fl) + e
                       fixDD(h, l)·2^ie·(1/2)
    otherwise          fixDD(th, fl)·2^ie·(1/2)                       e^-a below 2^-63·e^a

`fixDD` (`Mathri.F64.fixDD`) ends faithful a double-double within `2^-54 - 2^-60` relatively; the
scalings by `2^ie` (the word) and by `1/2` are exact.
-/
module

public import Mathri.Exp.F64.CR.AnyFn
public import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.Exp2 FloatLib.Floats
open Mathri.F64 (d64 fixDD)
open Mathri.Exp (E64eWords acKer acKerIR acKerIR_evalM)

/-- The mask of `|x|`'s word. -/
def wAbsMask : BitVec 64 := 0x7fffffffffffffff#64
/-- `2^-26`, `2^-11` and `22`: the thresholds of the paths on `|x|`'s word. -/
def wT26 : BitVec 64 := 0x3e50000000000000#64
def wT11 : BitVec 64 := 0x3f40000000000000#64
def wT22 : Nat := 0x4036000000000000
/-- `1`, `1/2` and `C24 ≈ 1/24`. -/
def wOneC : Nat := 0x3ff0000000000000
def wHalfC : Nat := 0x3fe0000000000000
def wC24 : Nat := 0x3fa5555555555555
/-- The word of `700`: the C entry runs the program on `|x|` below it. -/
def wCoshAny : BitVec 64 := 0x4085e00000000000#64

/-! ## The Lean model -/

/-- `2^(ie2 - ie)` from the words of the two kernels. -/
noncomputable def chaD (sb sb2 : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (0x3ff0000000000000#64 + (((sb2 >>> 12) <<< 52) -
    ((sb >>> 12) <<< 52))).toNat

/-- The small path: `fixDD(1, a²·fma(a², C24, 1/2))`. -/
noncomputable def chaSmall (m : Mode) (a : Binary64) : Binary64 :=
  let a2 := ExecFloat.Binary.mul a a m
  fixDD m (d64 wOneC)
    (ExecFloat.Binary.mul a2 (ExecFloat.Binary.fma a2 (d64 wC24) (d64 wHalfC) m) m)

/-- The double-double of the middle path, before `fixDD`. -/
noncomputable def chaMidHL (m : Mode) (k k2 : Binary64 × Binary64 × BitVec 64) :
    Binary64 × Binary64 :=
  let D := chaD k.2.2 k2.2.2
  let N := ExecFloat.Binary.mul k2.1 D m
  let h := ExecFloat.Binary.add k.1 N m
  let e := ExecFloat.Binary.add (ExecFloat.Binary.sub k.1 h m) N m
  (h, ExecFloat.Binary.add (ExecFloat.Binary.fma k2.2.1 D k.2.1 m) e m)

/-- The program in the mode `m` on `|x|` (`ax` its word). -/
noncomputable def chaF (E : E64eWords) (m : Mode) (x : Binary64) : Binary64 :=
  let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask
  if ax.toNat < wT26.toNat then ExecFloat.Binary.fma x x (d64 wOneC) m
  else
    let a : Binary64 := ExecFloat.Binary.ofNatBits ax.toNat
    if ax.toNat < wT11.toNat then chaSmall m a
    else
      let k := acKer E m a
      if (d64 wT22 : Binary64) < a then
        ExecFloat.Binary.mul (scaleF (fixDD m k.1 k.2.1) k.2.2) (d64 wHalfC) m
      else
        let k2 := acKer E m (-a)
        let hl := chaMidHL m k k2
        ExecFloat.Binary.mul (scaleF (fixDD m hl.1 hl.2) k.2.2) (d64 wHalfC) m

/-! ## The program -/

/-- `fixDD(h, l)` on `l` and `h` on top of the context. -/
def fixIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- y: [y, l, h, …]
  .note (.rem "y + 2e, with y = h + l and e its rounding error: a faithful double in every \
      rounding mode.") <|
    .let_ "y" (.add64 (v# 1) (v# 0))
  -- e: [e, y, l, h, …]
  (.let_ "e" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    (.add64 (v# 1) (.add64 (v# 0) (v# 0))))

/-- `exp_cr`'s kernel on the top of the context, then `body` on `[sb, fl, th, …]`. -/
def withKer (E : E64eWords) {Γ : List Ty} {t : Ty} (body : Exp (.u64 :: .f64 :: .f64 :: .f64 :: Γ) t) :
    Exp (.f64 :: Γ) t :=
  .unpack (names := ["th", "fl", "sb"]) (acKerIR E) body

/-- The program on `x` (variable 0). -/
def chaIR (E : E64eWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- ax: [ax, x]
  .note (.rem "cosh x on a = |x|, every operation in the caller's rounding mode.") <|
    .let_ "ax" (.and (.bits64 (v# 0)) (.word wAbsMask))
  (.ite (.ult (v# 0) (.word wT26))
    (.note (.rem "a < 2^-26: 1 + x*x.") (.fma64 (v# 1) (v# 1) (.f64 wOneC)))
  -- a: [a, ax, x]
  (.let_ "a" (.ofBits64 (v# 0))
  (.ite (.ult (v# 1) (.word wT11))
    -- a2: [a2, a, …]
    (.note (.rem "a < 2^-11: cosh a = 1 + a^2*(1/2 + a^2/24).") <| .let_ "a2" (.mul64 (v# 0) (v# 0))
      (.let_ "h" (.f64 wOneC) (.let_ "l" (.mul64 (v# 1) (.fma64 (v# 1) (.f64 wC24) (.f64 wHalfC)))
        fixIR)))
  -- [sb, fl, th, a, ax, x]
  (.note (.rem "\nElse th + fl, scaled by 2^ie (in sb), approximates e^a: the kernel of exp.") <|
      withKer E
  (.ite (.lt64 (.f64 wT22) (v# 3))
    (.note (.rem "a > 22: e^-a is negligible, cosh a = e^a/2.") <|
     .mul64 (scaleIR (.let_ "h" (v# 2) (.let_ "l" (v# 2) fixIR)) (v# 0)) (.f64 wHalfC))
  -- na: [na, sb, fl, th, a, …]
  (.note (.rem "\nElse the kernel again, on -a, for e^-a.") <|
      .let_ "na" (.neg64 (v# 3))
  -- [sb2, fl2, th2, na, sb, fl, th, a, …]
  (withKer E
  -- D: [D, sb2, fl2, th2, na, sb, fl, th, …]
  (.note (.rem "\nN = e^-a on the scale 2^ie of e^a, exact; then add it to e^a.") <|
    .let_ "D" (.ofBits64 (.iadd (.word 0x3ff0000000000000#64)
      (.isub (.shl (.shr (v# 0) 12) 52) (.shl (.shr (v# 4) 12) 52))))
  -- N: [N, D, sb2, fl2, th2, na, sb, fl, th, …]
  (.let_ "N" (.mul64 (v# 3) (v# 0))
  -- h: [h, N, D, sb2, fl2, th2, na, sb, fl, th, …]
  (.let_ "h" (.add64 (v# 8) (v# 0))
  -- e: [e, h, N, D, sb2, fl2, th2, na, sb, fl, th, …]
  (.let_ "e" (.add64 (.sub64 (v# 9) (v# 0)) (v# 1))
  -- l: [l, e, h, N, D, sb2, fl2, th2, na, sb, fl, th, …]
  (.let_ "l" (.add64 (.fma64 (v# 5) (v# 3) (v# 9)) (v# 0))
    (.mul64 (scaleIR (.let_ "hh" (v# 2) (.let_ "ll" (v# 1) fixIR)) (v# 9)) (.f64 wHalfC))))))))))))))

/-- The program, named `name`. -/
def chaFn (E : E64eWords) (name : String) : Fn1D := ⟨name, chaIR E⟩

theorem chaFn_runM (E : E64eWords) (name : String) (m : Mode) (x : Binary64) :
    (chaFn E name).runM m x = chaF E m x := by
  unfold chaFn chaF chaSmall chaMidHL chaD Fn1D.runM chaIR withKer fixIR scaleIR scaleF fixDD
  simp only [Exp.evalM, Env.get, Env.pushT, List.reverseAux,
    acKerIR_evalM, decide_eq_true_eq]


end Mathri.Sinh
