/-
The faithful programs of `x·g(y)` in binary64, `g` a logarithm (`Mathri.Special.F64.XLog`). They write
`g(y) = log(1 + t)`, `t` a binary64 (`y - 1`, or `y`):

    |t| < 2^-58:           x·t, rounded once
    2^-58 ≤ |t| < 2^-30:   (h, l) = (t, t²·(t/3 - 1/2))
    else:                  (h, l) = log 2·log2(ah + al), by the double-double kernel `ddLog2N` of
    the binary64
                           `log2`, for ah + al ≈ 1 + t (`Arg`)
    x' = x·2^∓600 for |x| ≥ 2^400 or |x| < 2^-400
    P + e = x'·h exactly;  R = P + (e + x'·l)       one rounding of x'·g(y)
    the result is R·2^±600.

No FMA: the products `H·LH` and `x'·h` are Dekker's.
-/
module

public import Mathri.Special.F64.XLogFn
public import Mathri.F64.TwoProd
public import Mathri.F64.TwoSum
public import Mathri.Log2.F64.Dd.NoFma
public import Mathri.Log.F64.Fn

@[expose] public section

namespace Mathri.F64.XLog

open Mathri.IR Mathri.F64 Mathri.F64.Pair FloatLib.Floats
open Mathri.Log (wLnH wLnL)
open Mathri.Log2 (L64Words DdWords ddLog2N ddLog2NIR ddLog2NIR_eval w1024 w1076)

/-- The words of `2^-58`, `-2^-58`, `2^-30`, `-2^-30`, `1/3`, `1/2`. -/
def wP58 : Nat := 0x3c50000000000000
def wM58 : Nat := 0xbc50000000000000
def wP30 : Nat := 0x3e10000000000000
def wM30 : Nat := 0xbe10000000000000
def wThird : Nat := 0x3fd5555555555555
def wHalf : Nat := 0x3fe0000000000000

/-- The words of `2^400`, `-2^400`, `2^-400`, `-2^-400`, `2^600`, `2^-600`. -/
def wP400 : Nat := 0x58f0000000000000
def wN400 : Nat := 0xd8f0000000000000
def wQ400 : Nat := 0x26f0000000000000
def wR400 : Nat := 0xa6f0000000000000
def wP600 : Nat := 0x6570000000000000
def wQ600 : Nat := 0x1a70000000000000

/-! ## The model -/

/-- `log(1 + t)` near 0. -/
def lnNear (t : Binary64) : Binary64 × Binary64 := (t, (t * t) * (t * d64 wThird - d64 wHalf))

/-- `log 2·(log2(ah + al) + 1024 - a)`. -/
noncomputable def lnFar (W : L64Words) (Q : DdWords) (ah al a : Binary64) : Binary64 × Binary64 :=
  let r := ddLog2N W Q ah al a
  let p := r.1 * d64 wLnH
  (p, dkP r.1 (d64 wLnH) p + (r.1 * d64 wLnL + r.2 * d64 wLnH))

/-- `|t|` below the constant of words `p`, `m = -p`. -/
def near (p m : Nat) (t : Binary64) : Bool :=
  if decide (t < d64 p) then decide (d64 m < t) else false

/-- `R·C`, an overflow by the magnitude. -/
def sscale (R C : Binary64) : Binary64 :=
  if decide (R < d64 0) then -(-R * C) else R * C

/-- `x·(h + l)`, rounded once. -/
def mulDd (x h l : Binary64) : Binary64 :=
  let P := x * h
  P + (dkP x h P + x * l)

/-- `x·(h + l)` for every `x`. -/
def scaled (x h l : Binary64) : Binary64 :=
  if near wP400 wN400 x then
    if near wQ400 wR400 x then sscale (mulDd (x * d64 wP600) h l) (d64 wQ600) else mulDd x h l
  else sscale (mulDd (x * d64 wQ600) h l) (d64 wP600)

/-- `x·log(1 + t)`, with `far` the double-double off 0. -/
noncomputable def dcore (x t : Binary64) (far : Binary64 × Binary64) : Binary64 :=
  if near wP58 wM58 t then sprod x t
  else
    let q := if near wP30 wM30 t then lnNear t else far
    scaled x q.1 q.2

/-! ## The program -/

/-- `lnNear` on `[t]`. -/
def lnNearIR : Exp [.f64] (.tup [.f64, .f64]) :=
  .tcons (v# 0) (.tcons (.mul64 (.mul64 (v# 0) (v# 0))
    (.sub64 (.mul64 (v# 0) (.f64 wThird)) (.f64 wHalf))) .tnil)

/-- `lnFar` on `[a, al, ah]`. -/
def lnFarIR (W : L64Words) (Q : DdWords) : Exp [.f64, .f64, .f64] (.tup [.f64, .f64]) :=
  -- [ah, al, a, …]
  .let_ "ah" (v# 1)
  (.let_ "" (v# 3)
  -- [L, H, ah, al, a, al, ah]
  (.unpack (ddLog2NIR W Q)
  -- p: [p, L, H, …]
  (.let_ "p" (.mul64 (v# 1) (.f64 wLnH))
    (.tcons (v# 0) (.tcons (.add64 (dkPCall (v# 2) (.f64 wLnH) (v# 0))
      (.add64 (.mul64 (v# 2) (.f64 wLnL)) (.mul64 (v# 1) (.f64 wLnH)))) .tnil)))))

def nearIR (p m : Nat) {Γ : List Ty} (t : Exp Γ .f64) : Exp Γ .bool :=
  .ite (.lt64 t (.f64 p)) (.lt64 (.f64 m) t) (.bconst false)

/-- `sscale` by the constant of word `c`. -/
def sscaleIR (c : Nat) {Γ : List Ty} (R : Exp Γ .f64) : Exp Γ .f64 :=
  .let_ "" R (.ite (.lt64 (v# 0) (.f64 0)) (.neg64 (.mul64 (.neg64 (v# 0)) (.f64 c)))
    (.mul64 (v# 0) (.f64 c)))

/-- `mulDd` on `[l, h, x]`. -/
def mulDdIR : Exp [.f64, .f64, .f64] .f64 :=
  .let_ "" (.mul64 (v# 2) (v# 1))
    (.add64 (v# 0) (.add64 (dkPCall (v# 3) (v# 2) (v# 0)) (.mul64 (v# 3) (v# 1))))

/-- `scaled` on `[l, h, x]`; `nm` begins the names of its C functions. -/
def scaledIR (nm : String) : Exp [.f64, .f64, .f64] .f64 :=
  let m {Γ : List Ty} (x h l : Exp Γ .f64) : Exp Γ .f64 :=
    .call (ps := [.f64, .f64, .f64]) (nm ++ "_muldd") .dontCare mulDdIR
      (.tcons x (.tcons h (.tcons l .tnil)))
  .ite (.expect (nearIR wP400 wN400 (v# 2)) true)
    (.ite (.expect (nearIR wQ400 wR400 (v# 2)) false)
      (sscaleIR wQ600 (m (.mul64 (v# 2) (.f64 wP600)) (v# 1) (v# 0))) (m (v# 2) (v# 1) (v# 0)))
    (sscaleIR wP600 (m (.mul64 (v# 2) (.f64 wQ600)) (v# 1) (v# 0)))

/-- `dcore` on `[y, t, x]`, with `far` a program on `[y]`; `nm` begins the names of its C functions.
-/
def dcoreIR (nm : String) (far : Exp [.f64] (.tup [.f64, .f64])) : Exp [.f64, .f64, .f64] .f64 :=
  .ite (nearIR wP58 wM58 (v# 1))
    (.unpack (ts := [.f64, .f64]) (.tcons (v# 2) (.tcons (v# 1) .tnil)) sprodIR)
    (.unpack (.ite (nearIR wP30 wM30 (v# 1))
        (.call (ps := [.f64]) (nm ++ "_near") .hot lnNearIR (.tcons (v# 1) .tnil))
        (.call (ps := [.f64]) (nm ++ "_far") .dontCare far (.tcons (v# 0) .tnil)))
      (.call (ps := [.f64, .f64, .f64]) (nm ++ "_scaled") .hot (scaledIR nm)
        (.tcons (v# 4) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))

theorem nearIR_eval (p m : Nat) {Γ : List Ty} (t : Exp Γ .f64) (pool : Nat → Binary32) (ρ : Env Γ) :
    (nearIR p m t).evalP pool ρ = near p m (t.evalP pool ρ) := by
  simp only [nearIR, near, Exp.evalP, d64]
  rfl

attribute [local irreducible] ddLog2N ddLog2NIR ExecFloat.Binary.ofNatBits in
theorem lnFarIR_eval (W : L64Words) (Q : DdWords) (pool : Nat → Binary32) (ah al a : Binary64) :
    (lnFarIR W Q).evalP pool (.cons a (.cons al (.cons ah .nil))) =
      ((lnFar W Q ah al a).1, (lnFar W Q ah al a).2, ()) := by
  simp only [lnFarIR, lnFar, ddLog2NIR_eval, dkPCall_eval, Exp.evalP, Env.get, Env.pushT,
    List.reverseAux, d64]

private theorem mulDdIR_eval (pool : Nat → Binary32) (x h l : Binary64) :
    mulDdIR.evalP pool (.cons l (.cons h (.cons x .nil))) = mulDd x h l := by
  simp only [mulDdIR, mulDd, dkPCall_eval, Exp.evalP, Env.get]

attribute [local irreducible] mulDd mulDdIR near ExecFloat.Binary.ofNatBits in
private theorem scaledIR_eval (nm : String) (pool : Nat → Binary32) (x h l : Binary64) :
    (scaledIR nm).evalP pool (.cons l (.cons h (.cons x .nil))) = scaled x h l := by
  simp only [scaledIR, scaled, sscaleIR, sscale, nearIR_eval, mulDdIR_eval, Exp.evalP, Env.get,
    Env.pushT, List.reverseAux, d64]

attribute [local irreducible] scaled scaledIR sprod near ExecFloat.Binary.ofNatBits in
theorem dcoreIR_eval (nm : String) (far : Exp [.f64] (.tup [.f64, .f64]))
    {farF : Binary64 → Binary64 × Binary64} {pool : Nat → Binary32}
    (hf : ∀ y, far.evalP pool (.cons y .nil) = ((farF y).1, (farF y).2, ())) (x t y : Binary64) :
    (dcoreIR nm far).evalP pool (.cons y (.cons t (.cons x .nil))) = dcore x t (farF y) := by
  simp only [dcoreIR, dcore, nearIR_eval, sprodIR_eval, Exp.evalP, Env.get, Env.pushT,
      List.reverseAux]
  split_ifs
  · rfl
  · simp only [lnNearIR, lnNear, scaledIR_eval, Exp.evalP, Env.get, d64]
  · simp only [hf, scaledIR_eval]

end Mathri.F64.XLog
