/-
The program of the correctly rounded binary64 `hypot` (`Mathri.Hypot.F64.CR.Spec`), with FMA or
without (`nf`): the cases inside the shell of `Mathri.Hypot.F64.Fn`, and its run (`crFn_run`).

The kernel (`Mathri.Hypot.F64.CR.KernelFn`) is inlined at its three uses; the subnormal path
`hypot_den` (`denK`) is a cold function.
-/
module

public import Mathri.Hypot.F64.CR.KernelFn
public import Mathri.Hypot.F64.CR.Spec

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats

/-- The subnormal path, of the parameters `[wM, wm]`. -/
def denIR : Exp [.u64, .u64] .f64 :=
  -- [wm, wM]; A: [A, wm, wM]
  .note (.rem
    "Both inputs are subnormal: wM, wm are |x|, |y| in units of 2^-1074.") <|
  .note (.rem
    "k = round(sqrt(A^2 + B^2)) may be off by one.") <|
  .let_ "A" (.cvt64 (v# 1))
  -- B: [B, A, wm, wM]
  (.let_ "B" (.cvt64 (v# 1))
  -- th: [th, B, A, wm, wM]
  (.let_ "th" (.sqrt64 (.add64 (.mul64 (v# 1) (v# 1))
      (.mul64 (v# 0) (v# 0))))
  -- k: [k, th, B, A, wm, wM]
  (.note (.rem "k: th rounded to an integer, read off the word of th + 2^52 (or of th).") <|
    .let_ "k" (.ite (.lt64 (v# 0) (.f64 w52.toNat))
      (.isub (.bits64 (.add64 (v# 0) (.f64 w52.toNat))) (.word w52))
      (.isub (.bits64 (v# 0)) (.word 0x4320000000000000#64)))
  -- N4: [N4, k, th, B, A, wm, wM]
  (.note (.rem
     "\nCorrect k exactly. N4 = 4 (wM^2 + wm^2) modulo 2^64: compare it with") <|
   .note (.rem
     "(2k + 1)^2 and (2k - 1)^2, the squares of the midpoints around k.") <|
    .let_ "N4" (.iadd (.imul (.imul (.word 4#64) (v# 5))
        (v# 5))
      (.imul (.imul (.word 4#64) (v# 4))
        (v# 4)))
    (.ite (.ult (.isub (v# 0)
          (.imul (.iadd (.iadd (v# 1) (v# 1)) (.word 1#64))
            (.iadd (.iadd (v# 1) (v# 1)) (.word 1#64))))
        (.word 0x8000000000000000#64))
      (.ofBits64 (.iadd (v# 1) (.word 1#64)))
      (.ite (.ult (.isub (v# 0)
            (.imul (.isub (.iadd (v# 1) (v# 1)) (.word 1#64))
              (.isub (.iadd (v# 1) (v# 1)) (.word 1#64))))
          (.word 0x8000000000000000#64))
        (.ofBits64 (v# 1))
        (.ofBits64 (.isub (v# 1) (.word 1#64)))))))))

/-- A call of the subnormal path. -/
def denCall {Γ : List Ty} (wM wm : Exp Γ .u64) : Exp Γ .f64 :=
  .call (ps := [.u64, .u64]) (params := ["wM", "wm"]) "hypot_den" .cold denIR
    (.tcons wM (.tcons wm .tnil))

/-- The kernel in the context `[wy, wx, y, x]`. -/
def kerIR (nf : Bool) : Exp KCtx .f64 :=
  -- c: [c, wy, wx, y, x]
  .note (.rem "Order the pair: X = max(|x|, |y|), Y = min(|x|, |y|); wM, wm are their words.") <|
  .let_ "swap" (.ult (v# 1) (v# 0))
  -- wM: [wM, c, wy, wx, y, x]
  (.let_ "wM" (.ite (v# 0) (v# 1) (v# 2))
  -- wm: [wm, wM, c, wy, wx, y, x]
  (.let_ "wm" (.ite (v# 1) (v# 3)
      (v# 2))
  -- X: [X, wm, wM, …]
  (.let_ "X" (.ofBits64 (v# 1))
  -- Y: [Y, X, wm, wM, …]
  (.let_ "Y" (.ofBits64 (v# 1))
  -- fx: [fx, Y, X, wm, wM, …]
  (.let_ "fx" (.shr (v# 3) 52)
    (.note (.rem "\nY = 0: the result is X.") <|
     .ite (.ult (v# 3) (.word 1#64)) (v# 2)
      (.note (.rem "X is subnormal, so both are.") <|
       .ite (.ult (v# 4) (.word 0x10000000000000#64))
        (denCall (v# 4) (v# 3))
        (.note (.rem "Exponents 27 or more apart: sqrt(X^2 + Y^2) rounds to X.") <|
         .ite (.ult (.isub (v# 0) (.shr (v# 3) 52)) (.word 27#64))
          (.note (.rem "X >= 2^401: scale both by 2^-600 so that the squares do not overflow.") <|
           .ite (.ult (.word 1423#64) (v# 0))
            (.mul64 (hkCall nf (.mul64 (v# 2) (.f64 0x1A70000000000000))
                (.mul64 (v# 1) (.f64 0x1A70000000000000)))
              (.f64 0x6570000000000000))
            (.note (.rem "X < 2^-400: scale both by 2^600 so that the squares do not underflow.") <|
             .ite (.ult (v# 0) (.word 623#64))
              -- Xs: [Xs, fx, Y, X, …]
              (.let_ "Xs" (.mul64 (v# 2) (.f64 0x6570000000000000))
              -- Ys: [Ys, Xs, fx, Y, X, …]
              (.let_ "Ys" (.mul64 (v# 2) (.f64 0x6570000000000000))
                (.note (.rem
                  "Test the gap again: the field of a subnormal Y did not give its exponent.") <|
                 .ite (.ult (.isub (.shr (.bits64 (v# 1)) 52)
                      (.shr (.bits64 (v# 0)) 52)) (.word 27#64))
                  (.mul64 (hkCall nf (v# 1) (v# 0)) (.f64 0x1A70000000000000))
                  (v# 4))))
              (.note (.rem "Middle range: the kernel on X, Y as they are.") <|
               hkCall nf (v# 2) (v# 1))))
          (v# 2)))))))))

private theorem denIR_eval (wM wm : BitVec 64) :
    denIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons wm (.cons wM .nil)) = denK wM wm := by
  simp only [denIR, denK, roundW, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

theorem denCall_eval {Γ : List Ty} (wM wm : Exp Γ .u64) (ρ : Env Γ) :
    (denCall wM wm).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      denK (wM.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (wm.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [denCall, Exp.evalP, Env.pushT]
  exact denIR_eval _ _

theorem kerIR_eval (nf : Bool) (x y : Binary64) :
    (kerIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = crK nf x y := by
  simp only [kerIR, crK, crCore, up, dn, Exp.evalP, Env.get, decide_eq_true_eq, hkCall_eval,
    denCall_eval]
  by_cases hc : (wAbs x).toNat < (wAbs y).toNat
  · simp only [hc, ↓reduceIte]; rfl
  · simp only [hc, ↓reduceIte]; rfl

/-- The program, under the name `name`. -/
def crFn (nf : Bool) (name : String) : Fn2D := ⟨name, hShellIR (kerIR nf)⟩

private theorem crFn_run (nf : Bool) (name : String) : (crFn nf name).run = hypotCR nf := by
  funext x y
  rw [Fn2D.run, show (crFn nf name).body = hShellIR (kerIR nf) from rfl]
  exact hShellIR_run (kerIR_eval nf) x y

theorem crFn_spec (nf : Bool) (name : String) : HypotSpec64CR (crFn nf name).run := by
  rw [crFn_run]; exact hypotCR_spec nf

end Mathri.Hypot.F64
