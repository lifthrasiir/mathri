/-
The kernel of the correctly rounded binary64 `hypot` as a program (`hkIR`), with FMA or without
(`nf`), and its run (`hkCall_eval`): the steps of `Mathri.Hypot.F64.CR.Root`, Dekker's square
(`dkIR`) inline where there is no FMA, and the midpoint test `hypot_hard`
(`Mathri.Hypot.F64.CR.HardFn`) as a cold function.
-/
module

public import Mathri.Hypot.F64.CR.HardFn

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats

/-- Dekker's square of `a`, given `p = a·a`, in a context `[p, a, …]`: `dkE a`. -/
def dkIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  -- ah: [ah, p, a]
  .note (.rem
    "Dekker square without FMA: the exact error a^2 - p of p = a*a.") <|
  .note (.rem
    "ah has 26 significant bits, al = a - ah.") <|
  .let_ "ah" (.ofBits64 (.shl (.shr (.iadd (.bits64 (v# 1)) (.word 0x4000000#64)) 27) 27))
  -- al: [al, ah, p, a]
  (.let_ "al" (.sub64 (v# 2) (v# 0))
    (.add64 (.add64 (.sub64 (.mul64 (v# 1) (v# 1)) (v# 2))
        (.mul64 (.add64 (v# 1) (v# 1)) (v# 0)))
      (.mul64 (v# 0) (v# 0))))

/-- `dkIR` at `a`, `p`, inline. -/
def dkCall {Γ : List Ty} (a p : Exp Γ .f64) : Exp Γ .f64 :=
  .unpack (names := ["a", "p"]) (ts := [.f64, .f64]) (.tcons a (.tcons p .tnil)) dkIR

/-- `a² - a·a`, given `p = a·a` (`sqErr`). -/
def sqErrIR {Γ : List Ty} : Bool → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64
  | false, a, p => .fma64 a a (.neg64 p)
  | true, a, p => dkCall a p

/-- `RN(a² - r)` (`rhoF`). -/
def rhoIR {Γ : List Ty} : Bool → Exp Γ .f64 → Exp Γ .f64 → Exp Γ .f64
  | false, a, r => .fma64 a a (.neg64 r)
  | true, a, r => .add64 (.sub64 (.mul64 a a) r) (dkCall a (.mul64 a a))

/-- The context after the steps of the kernel: `[hi, lo, eps, tl, th, e, r, Q, P, Y, X, …]`. -/
abbrev PreCtx (Γ : List Ty) : List Ty :=
  .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ

/-- The steps of the kernel up to its two ends, in a context `[Y, X, …]`, then `k`. -/
def hkPre (nf : Bool) {Γ : List Ty} {t : Ty} (k : Exp (PreCtx Γ) t) : Exp (.f64 :: .f64 :: Γ) t :=
  -- [Y, X]; P: [P, Y, X]
  .note (.rem "\nSum of squares X^2 + Y^2 = r + e: r = P + Q rounded, e its error.") <|
  .let_ "P" (.mul64 (v# 1) (v# 1))
  -- Q: [Q, P, Y, X]
  (.let_ "Q" (.mul64 (v# 1) (v# 1))
  -- r: [r, Q, P, Y, X]
  (.let_ "r" (.add64 (v# 1) (v# 0))
  -- e: [e, r, Q, P, Y, X]
  (.let_ "e" (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2)))
      (.add64 (sqErrIR nf (v# 4) (v# 2))
        (sqErrIR nf (v# 3) (v# 1))))
  -- th: [th, e, r, Q, P, Y, X]
  (.note (.rem "\nsqrt(r + e) = th + tl: th = sqrt(r), tl from the exact residual th^2 - r.") <|
    .let_ "th" (.sqrt64 (v# 1))
  -- tl: [tl, th, e, r, Q, P, Y, X]
  (.let_ "tl" (.div64 (.sub64 (v# 1)
        (rhoIR nf (v# 0) (v# 2)))
      (.add64 (v# 0) (v# 0)))
  -- eps: [eps, tl, th, e, r, Q, P, Y, X]
  (.note (.rem
    "th + tl is within 45 * 2^-106 of the root (relative). Round both ends, +- th * 2^-101.") <|
    .let_ "eps" (.mul64 (v# 1) (.f64 wEps))
  -- lo: [lo, eps, tl, th, e, r, Q, P, Y, X]
  (.let_ "lo" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  -- hi: [hi, lo, eps, tl, th, e, r, Q, P, Y, X]
  (.let_ "hi" (.add64 (v# 3)
      (.add64 (v# 2) (v# 1)))
    k))))))))

/-- The rounding of the kernel from its two ends. -/
def hkTail {Γ : List Ty} : Exp (PreCtx Γ) .f64 :=
  .note (.rem "lo = hi is the correctly rounded result; else run the exact midpoint test.") <|
  .ite (.lt64 (v# 1) (v# 0))
    (.call (ps := [.f64, .f64, .f64, .f64]) (params := ["X", "Y", "lo", "hi"]) "hypot_hard" .cold
      hardIR
      (.tcons (v# 10)
        (.tcons (v# 9)
          (.tcons (v# 1) (.tcons (v# 0) .tnil)))))
    (v# 1)

/-- The kernel, in a context `[Y, X, …]`. -/
def hkIR (nf : Bool) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 := hkPre nf hkTail

/-- The kernel at `X`, `Y`, inline: its FMAs belong to the program that uses it. -/
def hkCall (nf : Bool) {Γ : List Ty} (X Y : Exp Γ .f64) : Exp Γ .f64 :=
  .unpack (names := ["X", "Y"]) (ts := [.f64, .f64]) (.tcons X (.tcons Y .tnil)) (hkIR nf)

theorem dkCall_eval {Γ : List Ty} (a p : Exp Γ .f64) (ρ : Env Γ)
    (hp : p.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ * a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) :
    (dkCall a p).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      dkE (a.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [dkCall, dkIR, Exp.evalP, Env.pushT, hp]
  rfl

set_option maxRecDepth 100000 in
/-- The steps of the kernel leave `rHi`, `rLo`, `rEps`, `rTl` and `rTh` at the top. -/
theorem hkPre_eval (nf : Bool) {Γ : List Ty} {t : Ty} (k : Exp (PreCtx Γ) t) (X Y : Binary64)
    (ρ : Env Γ) :
    (hkPre nf k).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons Y (.cons X ρ)) =
      k.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (rHi nf X Y) (.cons (rLo nf X Y) (.cons (rEps X Y) (.cons (rTl nf X Y)
          (.cons (rTh X Y) (.cons (sqE nf X Y) (.cons (sqR X Y) (.cons (Y * Y) (.cons (X * X)
            (.cons Y (.cons X ρ))))))))))) := by
  cases nf
  · simp only [hkPre, rLo, rHi, rTh, rTl, rEps, sqR, sqE, sqEW, sqErrIR, sqErr, rhoIR, rhoF,
      Exp.evalP, Env.get]
  · simp only [hkPre, rLo, rHi, rTh, rTl, rEps, sqR, sqE, sqEW, sqErrIR, sqErr, rhoIR, rhoF,
      dkCall_eval, Exp.evalP, Env.get]

private theorem hkIR_eval (nf : Bool) {Γ : List Ty} (X Y : Binary64) (ρ : Env Γ) :
    (hkIR nf).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons Y (.cons X ρ)) = hkF nf X Y := by
  rw [hkIR, hkPre_eval]
  simp only [hkTail, hkF, Exp.evalP, Env.get, Env.pushT]
  split
  · exact hardIR_eval _ _ _ _
  · rfl

theorem hkCall_eval (nf : Bool) {Γ : List Ty} (X Y : Exp Γ .f64) (ρ : Env Γ) :
    (hkCall nf X Y).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      hkF nf (X.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (Y.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  simp only [hkCall, Exp.evalP, Env.pushT]
  exact hkIR_eval nf _ _ _

end Mathri.Hypot.F64
