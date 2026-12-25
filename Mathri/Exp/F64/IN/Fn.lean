/-
The binary64 `exp_in` as a MathriIR program, and its Lean model: the shell and the main path of
`mathri_exp2_in` (`Mathri.Exp2.F64.IN.Fn`) on `x/log 2`, around the kernel and the accurate path of
`mathri_exp_cr` (`Mathri.Exp.F64.Fn`), with a tiny path in front.

    ux = bits(x), ax = ux without its sign
    x not finite             → [+∞, +∞] for +∞, [+0, +0] for -∞, [NaN, NaN] for NaN
    x ≥ 0x1.62e42fefa39fp9   → [MAX, +∞]      (the least binary64 above 1024·log 2)
    x < -0x1.74385446d71c3p9 → [+0, 2^-1074]  (the greatest binary64 up to 1074·log 2)
    |x| < 2^-56              → endsF(1, ux): e^x - 1 has the sign of x
    |x| < 2^-38              → endsF(c, e) from the tiny path below
    otherwise                → endsF(c, e) from the main path of `exp2_in`, with its fast path
                               from `-1021·log 2` up

The tiny path takes `c = RN(1 + x)` and the sign of `e^x - c` from a Taylor polynomial, exactly
enough that the strict axiom decides it (`Mathri.Exp.F64.IN.TinyErr`):

    c  = 1 + x;  D = x - (c - 1)              D = 1 + x - c, exact
    p  = |x|·|x|;  pl = fma(|x|, |x|, -p)     pl = x² - p, exact (Dekker's square without FMA)
    m  = x·(p·(C3 + x·C4))                    ≈ x³/6 + x⁴/24
    e  = (D + p·0.5) + (pl·0.5 + m)
-/
module

public import Mathri.Exp.F64.Fn
public import Mathri.Exp2.F64.IN.Fn
public import Mathri.F64.Dekker

@[expose] public section

namespace Mathri.Exp

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats

/-- The word after that of `0x1.74385446d71c3p9`, the greatest binary64 up to `1074·log 2`,
negated: a negative finite `x` is at least `-1074·log 2` iff its word is below it. -/
def wLoInE : BitVec 64 := 0xc0874385446d71c4#64
/-- The word after that of `0x1.61da04cbafe43p9`, the greatest binary64 up to `1021·log 2`, negated:
below it, `x ≥ -1021·log 2` (or `x` is nonnegative). -/
def wSubInE : BitVec 64 := 0xc0861da04cbafe44#64
/-- `2^-38`: below it the tiny path. -/
def wT38 : BitVec 64 := 0x3d90000000000000#64
/-- `RN(1/6)`. -/
def wC3t : Nat := 0x3fc5555555555555
/-- `RN(1/24)`. -/
def wC4t : Nat := 0x3fa5555555555555
/-- `1/2`. -/
def wHalf : Nat := 0x3fe0000000000000

/-! ## The Lean model -/

/-- `a² - p` for `p = a·a`: by FMA, or by Dekker's square (`nf`). -/
def sqErrF : Bool → Binary64 → Binary64 → Binary64
  | false, a, p => ExecFloat.Binary.fma a a (-p)
  | true, a, _ => dkE a

/-- The tiny path: `(c, e)`. -/
def tinyF (nf : Bool) (x : Binary64) : Binary64 × BitVec 64 :=
  let c := d64 wOne64 + x
  let D := x - (c - d64 wOne64)
  let p := absF x * absF x
  let pl := sqErrF nf (absF x) p
  let m := x * (p * (d64 wC3t + x * d64 wC4t))
  (c, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ((D + p * d64 wHalf) + (pl * d64 wHalf + m))))

/-- The main path: the tiny path below `2^-38`, and `exp2_in`'s main path above. -/
def expInMain (nf : Bool) (ker : Ker64) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × BitVec 64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat < wT38.toNat then
    tinyF nf x
  else e64InMainG wSubInE ker acc x

/-- The enclosure around a kernel and an accurate path. -/
def expInF (nf : Bool) (ker : Ker64) (acc : BitVec 64 → Binary64) : Binary64 → Binary64 × Binary64 :=
  e64InShellG wHiE64 wLoInE (expInMain nf ker acc)

/-! ## The program -/

/-- Dekker's square of `a`, given `p = a·a`, in a context `[p, a, …]`: `dkE a`. -/
def dkIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- ah: [ah, p, a]
  .note (.rem "Dekker's exact square without FMA: a = ah + al, ah rounded to 26 bits.") <|
  .let_ "ah" (.ofBits64 (.shl (.shr (.iadd (.bits64 (v# 1)) (.word 0x4000000#64)) 27) 27))
  -- al: [al, ah, p, a]
  (.let_ "al" (.sub64 (v# 2) (v# 0))
    (.add64 (.add64 (.sub64 (.mul64 (v# 1) (v# 1)) (v# 2))
        (.mul64 (.add64 (v# 1) (v# 1)) (v# 0)))
      (.mul64 (v# 0) (v# 0))))

/-- `a² - p` in a context `[p, a, …]` (`sqErrF`). -/
def sqErrIR {Γ : List Ty} : Bool → Exp (.f64 :: .f64 :: Γ) .f64
  | false => .fma64 (v# 1) (v# 1) (.neg64 (v# 0))
  | true => dkIR

private theorem sqErrIR_eval {Γ : List Ty} (nf : Bool) (a : Binary64) (ρ : Env Γ) :
    (sqErrIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons (a * a) (.cons a ρ)) =
      sqErrF nf a (a * a) := by
  cases nf
  · simp only [sqErrIR, sqErrF, Exp.evalP, Env.get]
  · simp only [sqErrIR, sqErrF, dkIR, Exp.evalP, Env.get]
    rfl

/-- The tiny path, in the context `[x, ax, ux, x]`. -/
def tinyIR (nf : Bool) : Exp MainCtx (.tup [.f64, .u64]) :=
  -- c: [c, x, ax, ux, x]
  .note (.rem "Tiny path (|x| < 2^-38): c = 1 + x rounded; D = 1 + x - c exactly.") <|
  .let_ "c" (.add64 (.f64 wOne64) (v# 0))
  -- D: [D, c, x, ax, ux, x]
  (.let_ "D" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wOne64)))
  -- a = |x| (from `ux`: the shell's lemma leaves `ax` free): [a, D, c, x, ax, ux, x]
  (.let_ "a" (.ofBits64 (.and (v# 4) (.word 0x7fffffffffffffff#64)))
  -- p: [p, a, D, c, x, …]
  (.note (.rem "x^2 = p + pl exactly.") <|
    .let_ "p" (.mul64 (v# 0) (v# 0))
  -- pl: [pl, p, a, D, c, x, …]
  (.let_ "pl" (sqErrIR nf)
    (.note (.rem "Return c and the bits of e, about e^x - c: (D + x^2/2) + x^3/6 + x^4/24.") <|
      .tcons (v# 4)
      (.tcons (.bits64 (.add64 (.add64 (v# 3) (.mul64 (v# 1) (.f64 wHalf)))
          (.add64 (.mul64 (v# 0) (.f64 wHalf))
            (.mul64 (v# 5) (.mul64 (v# 1) (.add64 (.f64 wC3t) (.mul64 (v# 5) (.f64 wC4t))))))))
        .tnil))))))

private theorem tinyIR_eval (nf : Bool) (x : Binary64) (ax : BitVec 64) :
    (tinyIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x (.cons ax (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) =
      ((tinyF nf x).1, (tinyF nf x).2, ()) := by
  simp only [tinyIR, Exp.evalP, Env.get]
  rw [show (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat : Binary64) =
      absF x from rfl, sqErrIR_eval]
  rfl

/-- The main path, in the context `[x, ax, ux, x]`. -/
def expInMainIR (nf : Bool) (kerIR : Ker64IR) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp MainCtx (.tup [.f64, .u64]) :=
  .note (.rem "|x| < 2^-38: the tiny path, else the main path of exp2's interval version.") <|
  .ite (.ult (.and (v# 2) (.word 0x7fffffffffffffff#64)) (.word wT38)) (tinyIR nf)
    (e64InMainIRG wSubInE kerIR acc)

private theorem expInMainIR_eval (nf : Bool) {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF)
    (x : Binary64) (ax : BitVec 64) :
    (expInMainIR nf kerIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x (.cons ax (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) =
      ((expInMain nf ker accF x).1, (expInMain nf ker accF x).2, ()) := by
  simp only [expInMainIR, Exp.evalP, Env.get, decide_eq_true_eq]
  unfold expInMain
  split
  · exact tinyIR_eval nf x ax
  · exact e64InMainIRG_eval wSubInE hk hacc x ax

/-- The function of a kernel program and an accurate path program. -/
def expInFn (nf : Bool) (kerIR : Ker64IR) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (name : String) : Fn1DI :=
  ⟨name, e64InShellIRG wHiE64 wLoInE (expInMainIR nf kerIR acc)⟩

theorem expInFn_run (nf : Bool) {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF)
    (name : String) (x : Binary64) :
    (expInFn nf kerIR acc name).run x = expInF nf ker accF x := by
  rw [Fn1DI.run, show (expInFn nf kerIR acc name).body = e64InShellIRG wHiE64 wLoInE
    (expInMainIR nf kerIR acc) from rfl,
    e64InShellIRG_eval wHiE64 wLoInE (fun x ax => expInMainIR_eval nf hk hacc x ax) x]
  rfl

end Mathri.Exp
