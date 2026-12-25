/-
The binary64 `exp2` as MathriIR programs, and their Lean models.

    ux = bits(x), ax = ux without its sign
    x not finite        → +∞ for +∞, +0 for -∞, NaN for NaN
    x ≥ 1024            → +∞
    x ≤ -1075           → +0
    |x| < 2^-56         → 1
    otherwise           → the main path

The main path splits `x = k/4096 + z` with `|z| ≤ 2^-13`, and `k = 4096·ie + 64·i0 + i1`:

    s  = x + SH;  z = x - (s - SH)              SH = 1.5·2^40; the word of s ends in k
    th + tl = T0[i0]·T1[i1]                     T0[i] ≈ 2^(i/64), T1[i] ≈ 2^(i/4096), double-doubles
      th = t0h·t1h;  tl = fma(t0h, t1h, -th) + (t0h·t1l + t0l·t1h)
    P  = C1 + (z·C2 + z²·(C3 + z·C4))            ≈ (2^z - 1)/z
    fl = (th·z)·P + tl
    y  = th + fl                                ≈ 2^(x - ie)

and the result is `y·2^ie`, by adding `ie·2^52` to the word of `y` (`ie` from the word of `s`).

* `p0` (`e64F`): below `-1022` the result is subnormal: the word of `y` gets `(ie + 64)·2^52`, a
  normal number, which is then multiplied by `2^-64`, rounding once.
* `cr` (`e64CRF`): below `-1022` it runs the accurate path `acc` on `ux`. Above, Ziv's test:
  `e = th·2^-63`, `lb = th + (fl - e)`, `ub = th + (fl + e)`; if they are the same word, `lb`
  scaled by `2^ie`, else the accurate path.

The programs need FMA (in `tl`).
-/
module

public import Mathri.Exp2.Spec
import Mathri.IR

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR FloatLib.Floats
open Mathri.F64 (d64 f64w wOne64 bits64)

/-- The words of the fast path: the coefficients of `P` and the four tables. -/
structure E64Words where
  wC1 : Nat
  wC2 : Nat
  wC3 : Nat
  wC4 : Nat
  T0h : List (BitVec 64)
  T0l : List (BitVec 64)
  T1h : List (BitVec 64)
  T1l : List (BitVec 64)

/-- `2^-64`. -/
def wM64 : Nat := 0x3bf0000000000000
/-- `2^-63`, the width of Ziv's test. -/
def wE63 : Nat := 0x3c00000000000000
/-- `|x| < 2^-56` is `ax < wTiny64`. -/
def wTiny64 : BitVec 64 := 0x3c70000000000000#64

/-- `1.5·2^40`: adding it to `|x| < 2^39` rounds `x` to a multiple of `2^-12`. -/
def wSH64 : Nat := 0x4278000000000000
/-- The word of `1024`: a nonnegative finite `x` is below `1024` iff its word is below it. -/
def wHi64 : BitVec 64 := 0x4090000000000000#64
/-- The word of `-1075`: a negative finite `x` is above `-1075` iff its word is below it. -/
def wLo64 : BitVec 64 := 0xc090cc0000000000#64
/-- The word after that of `-1022`: below it, `x ≥ -1022` (or `x` is nonnegative). -/
def wSub64 : BitVec 64 := 0xc08ff00000000001#64
/-! ## The Lean model -/

/-- The table entry at `i mod #T`. -/
def tabF (T : List (BitVec 64)) (i : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD ((i.setWidth 32).toNat % T.length) 0).toNat

/-- The kernel: `(th, fl, sb)`. -/
def e64Ker (W : E64Words) (x : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let s := x + d64 wSH64
  let z := x - (s - d64 wSH64)
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t0h := tabF W.T0h (sb >>> 6)
  let t0l := tabF W.T0l (sb >>> 6)
  let t1h := tabF W.T1h sb
  let t1l := tabF W.T1l sb
  let th := t0h * t1h
  let tl := ExecFloat.Binary.fma t0h t1h (-th) + (t0h * t1l + t0l * t1h)
  let P := d64 W.wC1 + (z * d64 W.wC2 + z * z * (d64 W.wC3 + z * d64 W.wC4))
  (th, th * z * P + tl, sb)

/-- `y` times `2^ie`, by the word: `ie·2^52` modulo `2^64` is `(sb >>> 12) <<< 52`. -/
def scaleF (y : Binary64) (sb : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + ((sb >>> 12) <<< 52)).toNat

/-- The kernels of the main paths: `x ↦ (th, fl, sb)`. -/
abbrev Ker64 := Binary64 → Binary64 × Binary64 × BitVec 64

/-- `p0`'s main path around a kernel `ker`, with normal results when `ux < sub`. -/
def e64MainG (sub : BitVec 64) (ker : Ker64) (x : Binary64) : Binary64 :=
  let r := ker x
  let y := r.1 + r.2.1
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < sub.toNat then scaleF y r.2.2
  else
    ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) + ((r.2.2 >>> 12) <<< 52) +
        0x0400000000000000#64).toNat * d64 wM64

/-- `p0`'s main path. -/
abbrev e64MainF (W : E64Words) : Binary64 → Binary64 := e64MainG wSub64 (e64Ker W)

/-- The fast path of `cr` around a kernel, with Ziv's test: the result, or NaN when the test
fails. -/
def e64FastG (ker : Ker64) (x : Binary64) : Binary64 :=
  let r := ker x
  let e := r.1 * d64 wE63
  let lb := r.1 + (r.2.1 - e)
  let ub := r.1 + (r.2.1 + e)
  if 0 < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits lb) ^^^
      BitVec.ofNat 64 (ExecFloat.Binary.toNatBits ub)).toNat then
    ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat
  else scaleF lb r.2.2

/-- The fast path of `cr`. -/
abbrev e64FastF (W : E64Words) : Binary64 → Binary64 := e64FastG (e64Ker W)

/-- Whether a word is that of a finite binary64. -/
def finW (w : BitVec 64) : Bool :=
  decide ((w &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat)

/-- The whole function around a main path `main`, with the thresholds `hi` (a nonnegative `x`
from it up gives `+∞`) and `lo` (a negative one from it up gives `+0`): `main` runs on finite `x`
between them with `|x| ≥ 2^-56`. The first test is on `|x|` against `hi` (`lo` is the larger in
magnitude), so that the common case does not branch on the sign of `x`. -/
def e64ShellG (hi lo : BitVec 64) (main : Binary64 → Binary64) (x : Binary64) : Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  let tm := if ax.toNat < wTiny64.toNat then d64 wOne64 else main x
  if ax.toNat < (0x7ff0000000000000#64).toNat then
    if ax.toNat < hi.toNat then tm
    else if ux.toNat < (0x8000000000000000#64).toNat then
      ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
    else if ux.toNat < lo.toNat then tm
    else d64 0
  else
    if ux = 0x7ff0000000000000#64 then
      ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat
    else if ux = 0xfff0000000000000#64 then d64 0
    else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

/-- The whole function around a main path, on `-1075 < x < 1024` and `|x| ≥ 2^-56`. -/
abbrev e64Shell : (Binary64 → Binary64) → Binary64 → Binary64 := e64ShellG wHi64 wLo64

/-- `p0`. -/
def e64F (W : E64Words) : Binary64 → Binary64 := e64Shell (e64MainF W)

/-- `cr`'s main path around a kernel, for an accurate path `acc` on the word of `x`, with the
fast path when `ux < sub`. -/
def e64CRMainG (sub : BitVec 64) (ker : Ker64) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < sub.toNat then
    let y := e64FastG ker x
    if finW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)) then y
    else acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
  else acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))

/-- `cr`'s main path. -/
abbrev e64CRMainF (W : E64Words) : (BitVec 64 → Binary64) → Binary64 → Binary64 :=
  e64CRMainG wSub64 (e64Ker W)

/-- `cr`. -/
def e64CRF (W : E64Words) (acc : BitVec 64 → Binary64) : Binary64 → Binary64 :=
  e64Shell (e64CRMainF W acc)

/-! ## The programs -/

/-- A table read at the word `i`. -/
def tabIR {Γ : List Ty} (T : List (BitVec 64)) (i : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.table "" T (.trunc i))

/-- The kernel on `x` on top of the context: the tuple `(th, fl, sb)`. -/
def e64KerIR (W : E64Words) {Γ : List Ty} : Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64]) :=
  -- s
  .note (.rem "Kernel: 2^x = 2^floor(k/4096) * (th + fl), with k = about") <|
  .note (.rem "4096*x in the low bits of s = x + big constant; z = x - k/4096.") <|
  .let_ "s" (.add64 (v# 0) (.f64 wSH64))
  -- z: [s, x]
  (.let_ "z" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wSH64)))
  -- sb: [z, s, x]
  (.let_ "sb" (.bits64 (v# 1))
  -- t0h, t0l, t1h, t1l: [sb, z, s, x]
  (.note (.rem "th + tl = 2^(j/4096), j = k mod 4096, as the product of") <|
    .note (.rem "two double-double table entries (high and low 6 bits).") <|
    .let_ "t0h" (tabIR W.T0h (.shr (v# 0) 6))
  (.let_ "t0l" (tabIR W.T0l (.shr (v# 1) 6))
  (.let_ "t1h" (tabIR W.T1h (v# 2))
  (.let_ "t1l" (tabIR W.T1l (v# 3))
  -- th: [t1l, t1h, t0l, t0h, sb, z, s, x]
  (.let_ "th" (.mul64 (v# 3) (v# 1))
  -- tl: [th, t1l, t1h, t0l, t0h, sb, z, s, x]
  (.let_ "tl" (.add64
      (.fma64 (v# 4) (v# 2)
        (.neg64 (v# 0)))
      (.add64 (.mul64 (v# 4) (v# 1))
        (.mul64 (v# 3) (v# 2))))
  -- P: [tl, th, t1l, t1h, t0l, t0h, sb, z, s, x]
  (.note (.rem "P = (2^z - 1)/z; fl = th*z*P + tl.") <|
    .let_ "P" (.add64 (.f64 W.wC1)
      (.add64 (.mul64 (v# 7)
          (.f64 W.wC2))
        (.mul64 (.mul64 (v# 7)
            (v# 7))
          (.add64 (.f64 W.wC3)
            (.mul64 (v# 7)
              (.f64 W.wC4))))))
  -- [P, tl, th, t1l, t1h, t0l, t0h, sb, z, s, x]
  (.tcons (v# 2)
    (.tcons (.add64 (.mul64 (.mul64 (v# 2)
        (v# 8))
        (v# 0)) (v# 1))
    (.tcons (v# 7) .tnil))))))))))))

theorem e64KerIR_eval (W : E64Words) (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) :
    (e64KerIR W).evalP pool (.cons x ρ) =
      ((e64Ker W x).1, (e64Ker W x).2.1, (e64Ker W x).2.2, ()) := by
  simp only [e64KerIR, tabIR, Exp.evalP, Env.get]
  rfl

/-- `ofBits(bits(y) + ((sb >>> 12) <<< 52))`. -/
def scaleIR {Γ : List Ty} (y : Exp Γ .f64) (sb : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.iadd (.bits64 y) (.shl (.shr sb 12) 52))

/-- The context of a main path: `x`, then `ax`, `ux` and `x`. -/
abbrev MainCtx : List Ty := [.f64, .u64, .u64, .f64]

/-- The kernel programs: `x` on top of the context, the tuple `(th, fl, sb)`. -/
abbrev Ker64IR := {Γ : List Ty} → Exp (.f64 :: Γ) (.tup [.f64, .f64, .u64])

/-- A kernel program computes the kernel `ker`. -/
def Ker64IR.Eval (kerIR : Ker64IR) (ker : Ker64) : Prop :=
  ∀ (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64) (ρ : Env Γ),
    kerIR.evalP pool (.cons x ρ) = ((ker x).1, (ker x).2.1, (ker x).2.2, ())

/-- `p0`'s main path around a kernel program. -/
def e64MainIRG (sub : BitVec 64) (kerIR : Ker64IR) : Exp MainCtx .f64 :=
  .unpack (names := ["th", "fl", "sb"]) kerIR
  -- [sb, fl, th, x, ax, ux, x]
  (.note (.rem "y = th + fl, then scale by 2^floor(k/4096): by adding to the exponent") <|
    .note (.rem "field, or in the far range by a product (subnormal and huge results).") <|
    .let_ "y" (.add64 (v# 2) (v# 1))
  -- [y, sb, fl, th, x, ax, ux, x]
    (.ite (.ult (v# 6) (.word sub))
      (scaleIR (v# 0) (v# 1))
      (.mul64 (.ofBits64 (.iadd (.iadd (.bits64 (v# 0))
          (.shl (.shr (v# 1) 12) 52)) (.word 0x0400000000000000#64)))
        (.f64 wM64))))

/-- `p0`'s main path. -/
abbrev e64MainIR (W : E64Words) : Exp MainCtx .f64 := e64MainIRG wSub64 (e64KerIR W)

/-- The words of a main path's context. -/
private def MainEnv (ρ : Env MainCtx) (x : Binary64) : Prop :=
  ∃ ax : BitVec 64, ρ = .cons x (.cons ax (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x))
    (.cons x .nil)))

theorem e64MainIRG_eval (sub : BitVec 64) {kerIR : Ker64IR} {ker : Ker64}
    (hk : kerIR.Eval ker) (pool : Nat → Binary32) (x : Binary64) (ax : BitVec 64) :
    (e64MainIRG sub kerIR).evalP pool (.cons x (.cons ax (.cons (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) = e64MainG sub ker x := by
  unfold Ker64IR.Eval at hk
  simp only [e64MainIRG, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq]
  rfl

theorem e64KerIR_Eval (W : E64Words) : Ker64IR.Eval (e64KerIR W) (e64Ker W) :=
  fun pool _ x ρ => e64KerIR_eval W pool x ρ

/-- `cr`'s fast path around a kernel program, `x` on top of the context. -/
def e64FastIRG (kerIR : Ker64IR) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .unpack (names := ["th", "fl", "sb"]) kerIR
  -- [sb, fl, th, x]
  (.note (.rem "Test: round th + (fl - e) and th + (fl + e), e = th*2^-63.") <|
    .note (.rem "If they differ return NaN, else scale by the exponent.") <|
    .let_ "e" (.mul64 (v# 2) (.f64 wE63))
  -- [e, sb, fl, th, x]
  (.let_ "lb" (.add64 (v# 3)
      (.sub64 (v# 2) (v# 0)))
  -- [lb, e, sb, fl, th, x]
  (.let_ "ub" (.add64 (v# 4)
      (.add64 (v# 3) (v# 1)))
  -- [ub, lb, e, sb, fl, th, x]
    (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
      (.ofBits64 (.word 0x7ff8000000000000#64))
      (scaleIR (v# 1) (v# 3))))))

private theorem e64FastIRG_eval {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker)
    (pool : Nat → Binary32) {Γ : List Ty} (x : Binary64)
    (ρ : Env Γ) : (e64FastIRG kerIR).evalP pool (.cons x ρ) = e64FastG ker x := by
  unfold Ker64IR.Eval at hk
  simp only [e64FastIRG, scaleIR, Exp.evalP, hk, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq]
  rfl

/-- Whether a result `r` (on top of `[r, x, ax, ux, x]`) raises underflow: below `2^-1022`, the
result is tiny, and inexact but for `exp2` at an integer `x` (`intExact`), where the program's
own operations may well be exact where the true value is not. -/
def e64TinyIR (intExact : Bool) : Exp [.f64, .f64, .u64, .u64, .f64] .bool :=
  let tiny : Exp [.f64, .f64, .u64, .u64, .f64] .bool :=
    .ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x0010000000000000#64)
  if intExact then
    -- x is not an integer: a fraction bit is set, `1075 - e` of them (`|x| ≥ 512` here)
    .ite tiny
      (.ult (.word 0#64) (.and (v# 3) (.isub (.shlv (.word 1#64)
        (.isub (.word 1075#64) (.and (.shr (v# 3) 52) (.word 0x7ff#64)))) (.word 1#64))))
      tiny
  else tiny

/-- The whole program around a main path (on `x` on top of `[ax, ux, x]`), as `e64ShellG`. The main
path runs only where the result is its own: below `hi`, or for a negative `x` below `lo` (on a
larger `x` its operations would raise invalid or overflow). Beyond, the infinity and the zero raise
overflow and underflow (`Flag`), and a tiny result of the main path underflow (`e64TinyIR`). -/
def e64ShellIRG (hi lo : BitVec 64) (main : Exp MainCtx .f64) (intExact : Bool := false) :
    Exp [.f64] .f64 :=
  .note (.rem "Special values and range ends around the main path,") <|
  .note (.rem "on the word ux of x and ax = ux without the sign.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    -- `ax < hi`, or `ux < lo` for a negative `x` (test `ax < hi` first to avoid branching on sign)
    (.ite (.ite (.ult (v# 0) (.word hi)) (.ult (v# 0) (.word hi))
        (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.ult (v# 0) (.word hi)) (.ult (v# 1) (.word lo))))
      (.note (.rem "\nFinite x in the range of the main path.") <|
        .note (.rem "Very small |x|: the result rounds to 1.") <|
        .ite (.ult (v# 0) (.word wTiny64)) (.f64 wOne64)
        (.let_ "x" (v# 2) (.let_ "y" main
          (.ite (e64TinyIR intExact) (.flag .underflow (.f64 1) (v# 0)) (v# 0)))))
      (.note (.rem "\nOut of range: overflow to +inf, or underflow to 0.") <|
        .ite (.ult (v# 1) (.word 0x8000000000000000#64))
        (.flag .overflow (.f64 0x7fe0000000000000) (.ofBits64 (.word 0x7ff0000000000000#64)))
        (.flag .underflow (.f64 1) (.f64 0))))
    (.note (.rem "\n+inf, -inf and NaN.") <|
      .ite (.eq (v# 1) (.word 0x7ff0000000000000#64))
      (.ofBits64 (.word 0x7ff0000000000000#64))
      (.ite (.eq (v# 1) (.word 0xfff0000000000000#64))
        (.f64 0)
        (.ofBits64 (.word 0x7ff8000000000000#64))))))

theorem e64ShellIRG_eval (hi lo : BitVec 64) {main : Exp MainCtx .f64} {intExact : Bool}
    {mainF : Binary64 → Binary64}
    (hm : ∀ (x : Binary64) (ax : BitVec 64),
      main.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons ax (.cons (BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) = mainF x)
    (x : Binary64) :
    (e64ShellIRG hi lo main intExact).eval (.cons x .nil) = e64ShellG hi lo mainF x := by
  unfold e64ShellIRG e64ShellG Exp.eval
  simp only [Exp.evalP, Env.get, decide_eq_true_eq, hm, ite_self]
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = ux
  by_cases h1 : (ux &&& 0x7fffffffffffffff#64).toNat < hi.toNat <;>
  by_cases h2 : ux.toNat < (0x8000000000000000#64).toNat <;>
  by_cases h3 : ux.toNat < lo.toNat <;>
  simp only [h1, h2, h3, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true]

/-- `p0` as a function. -/
def e64Fn (W : E64Words) (name : String) : Fn1D :=
  ⟨name, e64ShellIRG wHi64 wLo64 (e64MainIR W) true⟩

theorem e64Fn_run (W : E64Words) (name : String) (x : Binary64) :
    (e64Fn W name).run x = e64F W x :=
  e64ShellIRG_eval wHi64 wLo64 (fun x ax => e64MainIRG_eval wSub64 (e64KerIR_Eval W) _ x ax) x

/-- `cr`'s main path around a kernel program, for an accurate path program on the word on top of
the context. -/
def e64CRMainIRG (sub : BitVec 64) (kerIR : Ker64IR) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp MainCtx .f64 :=
  .note (.rem "Correct rounding: the fast path where the result is normal, the") <|
  .note (.rem "accurate path where it gives NaN or x is out of that range.") <|
  .ite (.ult (v# 2) (.word sub))
    (.let_ "y" (e64FastIRG kerIR)
      -- [y, x, ax, ux, x]
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
          (.word 0x7ff0000000000000#64))
        (v# 0)
        (.let_ "ux" (v# 3) (acc _))))
    (.let_ "ux" (v# 2) (acc _))

/-- An accurate path program that computes `accF` of the word on top of its context. -/
def AccIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (accF : BitVec 64 → Binary64) : Prop :=
  ∀ (Γ : List Ty) (ρ : Env Γ) (w : BitVec 64),
    (acc Γ).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = accF w

theorem e64CRMainIRG_eval (sub : BitVec 64) {kerIR : Ker64IR} {ker : Ker64}
    (hk : kerIR.Eval ker) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) (x : Binary64) (ax : BitVec 64) :
    (e64CRMainIRG sub kerIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x (.cons ax (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) =
      e64CRMainG sub ker accF x := by
  unfold AccIR at hacc
  simp only [e64CRMainIRG, e64CRMainG, Exp.evalP, Env.get, decide_eq_true_eq, hacc,
    e64FastIRG_eval hk, finW]

/-- `cr` as a function. -/
def e64CRFn (W : E64Words) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1D :=
  ⟨name, e64ShellIRG wHi64 wLo64 (e64CRMainIRG wSub64 (e64KerIR W) acc) true⟩

theorem e64CRFn_run (W : E64Words) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) (name : String) (x : Binary64) :
    (e64CRFn W acc name).run x = e64CRF W accF x :=
  e64ShellIRG_eval wHi64 wLo64 (fun x ax => e64CRMainIRG_eval wSub64 (e64KerIR_Eval W) hacc x ax) x

end Mathri.Exp2
