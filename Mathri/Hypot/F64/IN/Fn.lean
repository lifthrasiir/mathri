/-
The program of the binary64 `hypot_in` (`Mathri.Hypot.F64.IN.Spec`), with FMA or without (`nf`):
the cases of `mathri_hypot_cr` (`Mathri.Hypot.F64.CR.Fn`), each returning `c` and the sign word of
`h - c`, then the ends from them, and its run (`inFn_run`).

The kernel computes `δ = (th - c) + tl` from its own `th`, `tl` (`hkPre`); the exact test at `c`
is the cold function `hypot_sgn`, beside `hypot_hard` and the subnormal path `hypot_den`.
-/
module

import Mathri.Hypot.F64.EvalStep
public import Mathri.Hypot.F64.IN.Spec
public import Mathri.Hypot.F64.CR.Fn

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats

/-- The exact test at `c`, of the parameters `[X, Y, c]`: `hardDk 0`. -/
def sgnIR : Exp [.f64, .f64, .f64] .u64 :=
  -- [c, Y, X]; wX: [wX, c, Y, X]
  .note (.rem
    "Exact test of h - c, h = sqrt(X^2 + Y^2), in integers modulo 2^64.") <|
  .note (.rem
    "The sign of the returned word is that of h - c; 0 means h = c.") <|
  .let_ "wX" (.bits64 (v# 2))
  -- wY: [wY, wX, c, Y, X]
  (.let_ "wY" (.bits64 (v# 2))
  -- wc: [wc, wY, wX, c, Y, X]
  (.let_ "wc" (.bits64 (v# 2))
  -- N = 2·sc·(dc + 1): [N, wc, wY, wX, c, Y, X]
  (.let_ "N" (.imul (.iadd (sigIR (v# 0)) (sigIR (v# 0)))
      (.iadd (.isub (.shr (v# 0) 52) (.shr (v# 2) 52)) (.word 1#64)))
    (.iadd
      (.shlv
        (.isub (.imul (.imul (.word 4#64) (sigIR (v# 3))) (sigIR (v# 3)))
          (.imul (v# 0) (v# 0)))
        (.shl (.and (.isub (.shr (v# 3) 52) (.shr (v# 2) 52)) (.word 31#64)) 1))
      (.imul (.imul (.word 4#64) (sigIR (v# 2))) (sigIR (v# 2)))))))

set_option maxRecDepth 8000 in
private theorem sgnIR_eval (X Y c : Binary64) :
    sgnIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons c (.cons Y (.cons X .nil))) =
      hardDk 0#64 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X))
        (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits Y)) (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits c)) := by
  simp only [sgnIR, sigIR, hardDk, hardSh, sigW, Exp.evalP, Env.get, BitVec.add_zero]

/-- The word of `2^-100`. -/
def wT : Nat := 0x39B0000000000000

/-- The kernel's rounding and the sign word, from its two ends: `(c, e)`. -/
def hkSTail {Γ : List Ty} : Exp (PreCtx Γ) (.tup [.f64, .u64]) :=
  -- c: [c, hi, lo, eps, tl, th, e, r, Q, P, Y, X]
  .note (.rem "\nc is h rounded to nearest; e is a word with the sign of h - c (0 if exact).") <|
  .let_ "c" hkTail
  -- δ: [δ, c, hi, lo, eps, tl, th, …]
  (.note (.rem "delta approximates h - c; its sign is safe if |delta| > c * 2^-100.") <|
    .let_ "delta" (.add64 (.sub64 (v# 5) (v# 0)) (v# 4))
    (.tcons (v# 1)
      (.tcons
        (.ite (.lt64 (.mul64 (v# 1) (.f64 wT))
            (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
          (.bits64 (v# 0))
          (.call (ps := [.f64, .f64, .f64]) (params := ["X", "Y", "c"]) "hypot_sgn" .cold sgnIR
            (.tcons (v# 12) (.tcons (v# 11) (.tcons (v# 1) .tnil)))))
        .tnil)))

/-- The kernel with the sign word, in a context `[Y, X, …]`. -/
def hkSIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .u64]) := hkPre nf hkSTail

/-- The kernel with the sign word at `X`, `Y`, inline. -/
def hkSCall (nf : Bool) {Γ : List Ty} (X Y : Exp Γ .f64) : Exp Γ (.tup [.f64, .u64]) :=
  .unpack (names := ["X", "Y"]) (ts := [.f64, .f64]) (.tcons X (.tcons Y .tnil)) (hkSIR nf)

set_option maxRecDepth 8000 in
private theorem hkSIR_eval (nf : Bool) {Γ : List Ty} (X Y : Binary64) (ρ : Env Γ) :
    (hkSIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons Y (.cons X ρ)) =
      (hkF nf X Y, hkSgn nf X Y (hkF nf X Y), ()) := by
  rw [hkSIR, hkPre_eval]
  have hc : hkTail.evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (rHi nf X Y) (.cons (rLo nf X Y) (.cons (rEps X Y) (.cons (rTl nf X Y)
        (.cons (rTh X Y) (.cons (sqE nf X Y) (.cons (sqR X Y) (.cons (Y * Y) (.cons (X * X)
          (.cons Y (.cons X ρ))))))))))) = hkF nf X Y := by
    simp only [hkTail, hkF, Exp.evalP, Env.get, Env.pushT]
    split
    · exact hardIR_eval _ _ _ _
    · rfl
  simp only [hkSTail, Exp.evalP, Env.get, Env.pushT, hc, hkSgn, hkDel, absW, wAbs, tW, wT]
  split <;> split
  · rfl
  · next h1 h2 => exact absurd h1 h2
  · next h1 h2 => exact absurd h2 h1
  · exact congrArg (fun e => (hkF nf X Y, e, ())) (sgnIR_eval _ _ _)

private theorem hkSCall_eval (nf : Bool) {Γ : List Ty} (X Y : Exp Γ .f64) (ρ : Env Γ) :
    (hkSCall nf X Y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (hkF nf (X.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) (Y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ),
        hkSgn nf (X.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) (Y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (hkF nf (X.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) (Y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)),
        ()) := by
  simp only [hkSCall, Exp.evalP, Env.pushT]
  exact hkSIR_eval nf _ _ _

/-- The sign word of the subnormal path, from the words and `c`. -/
def denEIR {Γ : List Ty} (wM wm c : Exp Γ .u64) : Exp Γ .u64 :=
  .isub (.iadd (.imul (.imul (.word 4#64) wM) wM) (.imul (.imul (.word 4#64) wm) wm))
    (.imul (.imul (.word 4#64) c) c)

/-- The ends from `[e, c, …]` (`endsF`). -/
def endsIR {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- wc: [wc, e, c]
  .note (.rem
    "\nEnds from c and the sign word e of h - c: c itself, or c and its neighbor on the") <|
  .note (.rem
    "side of h.") <|
  .let_ "wc" (.bits64 (v# 1))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      -- nz: [nz, wc, e, c]
      (.let_ "nz" (.shr (.iadd (.and (v# 1) (.word 0x7fffffffffffffff#64)) (.word 0x7fffffffffffffff#64)) 63)
      -- dn: [dn, nz, wc, e, c]
      (.let_ "dn" (.shr (.iadd (v# 0) (.shr (v# 2) 63)) 1)
        (.tcons (.ofBits64 (.isub (v# 2) (v# 0)))
          (.tcons (.ofBits64 (.iadd (v# 2) (.isub (v# 1) (v# 0)))) .tnil))))
      (.note (.rem "c overflowed to +inf: the lower end is the largest finite number.") <|
       .tcons (.ofBits64 (.isub (v# 0) (.word 1#64))) (.tcons (v# 2) .tnil)))

theorem endsIR_eval {Γ : List Ty} (c : Binary64) (e : BitVec 64) (ρ : Env Γ) :
    endsIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons e (.cons c ρ)) =
      ((endsF c e).1, (endsF c e).2, ()) := by
  simp only [endsIR, endsF, Exp.evalP, Env.get, decide_eq_true_eq]
  split <;> rfl

/-- The ends of an evaluated pair `(c, e)`. -/
private theorem endsIR_push {Γ : List Ty} (q : Binary64 × BitVec 64 × Unit) (ρ : Env Γ) :
    endsIR.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons q.2.1 (.cons q.1 ρ)) =
      ((endsF q.1 q.2.1).1, (endsF q.1 q.2.1).2, ()) :=
  endsIR_eval q.1 q.2.1 ρ

/-- The cases as a triple. -/
private theorem inCore_triple (nf : Bool) (wM wm : BitVec 64) :
    ((inCore nf wM wm).1, (inCore nf wM wm).2, ()) =
      if wm.toNat < (1#64).toNat then (ExecFloat.Binary.ofNatBits wM.toNat, 0#64, ())
      else if wM.toNat < (0x10000000000000#64).toNat then (denK wM wm, denE wM wm (denK wM wm), ())
      else if ((wM >>> 52) - (wm >>> 52)).toNat < (27#64).toNat then
        if (1423#64).toNat < (wM >>> 52).toNat then
          (hkF nf (ExecFloat.Binary.ofNatBits wM.toNat * dn) (ExecFloat.Binary.ofNatBits wm.toNat * dn) * up,
            hkSgn nf (ExecFloat.Binary.ofNatBits wM.toNat * dn) (ExecFloat.Binary.ofNatBits wm.toNat * dn)
              (hkF nf (ExecFloat.Binary.ofNatBits wM.toNat * dn) (ExecFloat.Binary.ofNatBits wm.toNat * dn)), ())
        else if (wM >>> 52).toNat < (623#64).toNat then
          if ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits wM.toNat * up)) >>> 52) -
              (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits wm.toNat * up)) >>> 52)).toNat <
              (27#64).toNat then
            (hkF nf (ExecFloat.Binary.ofNatBits wM.toNat * up) (ExecFloat.Binary.ofNatBits wm.toNat * up) * dn,
              hkSgn nf (ExecFloat.Binary.ofNatBits wM.toNat * up) (ExecFloat.Binary.ofNatBits wm.toNat * up)
                (hkF nf (ExecFloat.Binary.ofNatBits wM.toNat * up) (ExecFloat.Binary.ofNatBits wm.toNat * up)), ())
          else (ExecFloat.Binary.ofNatBits wM.toNat, 1#64, ())
        else (hkF nf (ExecFloat.Binary.ofNatBits wM.toNat) (ExecFloat.Binary.ofNatBits wm.toNat),
          hkSgn nf (ExecFloat.Binary.ofNatBits wM.toNat) (ExecFloat.Binary.ofNatBits wm.toNat)
            (hkF nf (ExecFloat.Binary.ofNatBits wM.toNat) (ExecFloat.Binary.ofNatBits wm.toNat)), ())
      else (ExecFloat.Binary.ofNatBits wM.toNat, 1#64, ()) := by
  unfold inCore
  split_ifs <;> rfl

/-- A pair `(c, e)`. -/
def pairIR {Γ : List Ty} (c : Exp Γ .f64) (e : Exp Γ .u64) : Exp Γ (.tup [.f64, .u64]) :=
  .tcons c (.tcons e .tnil)

/-- The cases, in a context `[fx, Y, X, wm, wM, …]`: `(c, e)`. -/
def pathsIR (nf : Bool) {Γ : List Ty} :
    Exp (.u64 :: .f64 :: .f64 :: .u64 :: .u64 :: Γ) (.tup [.f64, .u64]) :=
  .note (.rem "Y = 0: the result is X, exactly.") <|
  .ite (.ult (v# 3) (.word 1#64)) (pairIR (v# 2) (.word 0#64))
    (.note (.rem "X is subnormal, so both are; the sign word is computed exactly.") <|
     .ite (.ult (v# 4) (.word 0x10000000000000#64))
      -- c: [c, fx, Y, X, wm, wM, …]
      (.let_ "c" (denCall (v# 4) (v# 3))
        (pairIR (v# 0) (denEIR (v# 5) (v# 4) (.bits64 (v# 0)))))
      (.note (.rem "Exponents 27 or more apart: X rounded to nearest, and h > X.") <|
       .ite (.ult (.isub (v# 0) (.shr (v# 3) 52)) (.word 27#64))
        (.note (.rem "X >= 2^401: scale both by 2^-600 so that the squares do not overflow.") <|
         .ite (.ult (.word 1423#64) (v# 0))
          -- [e, cs, fx, …]
          (.unpack (names := ["cs", "e"]) (hkSCall nf (.mul64 (v# 2) (.f64 0x1A70000000000000))
              (.mul64 (v# 1) (.f64 0x1A70000000000000)))
            (pairIR (.mul64 (v# 1) (.f64 0x6570000000000000)) (v# 0)))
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
                -- [e, cs, Ys, Xs, …]
                (.unpack (names := ["cs", "e"]) (hkSCall nf (v# 1) (v# 0))
                  (pairIR (.mul64 (v# 1) (.f64 0x1A70000000000000)) (v# 0)))
                (pairIR (v# 4) (.word 1#64)))))
            (hkSCall nf (v# 2) (v# 1))))
        (pairIR (v# 2) (.word 1#64))))

set_option maxRecDepth 8000 in
private theorem pathsIR_eval (nf : Bool) {Γ : List Ty} (wM wm : BitVec 64) (ρ : Env Γ) :
    (pathsIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wM >>> 52) (.cons (ExecFloat.Binary.ofNatBits wm.toNat) (.cons (ExecFloat.Binary.ofNatBits wM.toNat)
        (.cons wm (.cons wM ρ))))) = ((inCore nf wM wm).1, (inCore nf wM wm).2, ()) := by
  rw [inCore_triple]
  unfold pathsIR
  refine note_step (ite_step rfl rfl (note_step (ite_step rfl ?_ (note_step (ite_step rfl ?_ rfl)))))
  · exact let_step (v := denK wM wm) (denCall_eval _ _ _) rfl
  · refine note_step (ite_step rfl ?_ (note_step (ite_step rfl ?_ (hkSCall_eval nf _ _ _))))
    · simp only [Exp.evalP, Env.pushT, hkSCall_eval]; rfl
    · refine let_step (v := ExecFloat.Binary.ofNatBits wM.toNat * up) rfl ?_
      refine let_step (v := ExecFloat.Binary.ofNatBits wm.toNat * up) rfl ?_
      refine note_step (ite_step rfl ?_ rfl)
      simp only [Exp.evalP, Env.pushT, hkSCall_eval]; rfl

/-- The kernel in the context `[wy, wx, y, x]`. -/
def inKerIR (nf : Bool) : Exp KCtx (.tup [.f64, .f64]) :=
  -- c: [c, wy, wx, y, x]
  .note (.rem "Order the pair: X = max(|x|, |y|), Y = min(|x|, |y|); wM, wm are their words.") <|
  .let_ "swap" (.ult (v# 1) (v# 0))
  -- wM: [wM, c, wy, wx, y, x]
  (.let_ "wM" (.ite (v# 0) (v# 1) (v# 2))
  -- wm: [wm, wM, c, wy, wx, y, x]
  (.let_ "wm" (.ite (v# 1) (v# 3) (v# 2))
  -- X: [X, wm, wM, …]
  (.let_ "X" (.ofBits64 (v# 1))
  -- Y: [Y, X, wm, wM, …]
  (.let_ "Y" (.ofBits64 (v# 1))
  -- fx: [fx, Y, X, wm, wM, …]
  (.let_ "fx" (.shr (v# 3) 52)
  -- (c, e): [e, c, fx, Y, X, wm, wM, …]
  (.unpack (names := ["c", "e"]) (pathsIR nf) endsIR))))))

theorem inKerIR_eval (nf : Bool) (x y : Binary64) :
    (inKerIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons (wAbs y) (.cons (wAbs x) (.cons y (.cons x .nil)))) = inKer nf x y := by
  simp only [inKerIR, inKer, inK, Exp.evalP, Env.get, decide_eq_true_eq]
  by_cases hc : (wAbs x).toNat < (wAbs y).toNat
  · simp only [hc, ↓reduceIte, pathsIR_eval, Env.pushT]
    exact endsIR_eval _ _ _
  · simp only [hc, ↓reduceIte, pathsIR_eval, Env.pushT]
    exact endsIR_eval _ _ _

/-- The program, under the name `name`. -/
def inFn (nf : Bool) (name : String) : Fn2DI := ⟨name, hShellIRI (inKerIR nf)⟩

private theorem inFn_run (nf : Bool) (name : String) :
    (inFn nf name).run = fun x y => ((hypotIn nf x y).1, (hypotIn nf x y).2.1) := by
  funext x y
  rw [Fn2DI.run, show (inFn nf name).body = hShellIRI (inKerIR nf) from rfl,
    hShellIRI_run (inKerIR_eval nf) x y]
  rfl

theorem inFn_spec (nf : Bool) (name : String) : HypotSpec64In (inFn nf name).run := by
  rw [inFn_run]; exact hypotIn_spec nf

end Mathri.Hypot.F64
