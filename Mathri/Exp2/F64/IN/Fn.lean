/-
The binary64 `exp2_in` as a MathriIR program, and its Lean model: the kernel and the accurate path
of `mathri_exp2_cr` (`Mathri.Exp2.F64.Fn`) without their last rounding, each returning a binary64
`c` and a word `e` of the sign of `2^x - c`, and the ends `endsF c e` (`Mathri.F64.Interval`).

    ux = bits(x), ax = ux without its sign
    x not finite        → [+∞, +∞] for +∞, [+0, +0] for -∞, [NaN, NaN] for NaN
    x ≥ 1024            → [MAX, +∞]
    x < -1074           → [+0, 2^-1074]
    |x| < 2^-56         → endsF(1, ux): 2^x - 1 has the sign of x
    otherwise           → endsF(c, e) from the main path

The main path, from `-1021` up:

    (th, fl, sb) = the kernel of `cr`           th + fl ≈ T = 2^(x - ie)
    y = th + fl                                 RN(th + fl)
    d = (th - y) + fl                           RN(th + fl - y): th - y is exact
    |d| > th·2^-62  →  c = y·2^ie (the word of y plus ie·2^52), e = bits(d)

and otherwise, or below `-1021`, the accurate path `acc` on `ux`, which returns `c` in the low 63
bits of its word and `e` (`0` or `1`) in the top bit. The fast test needs no axiom: past it, `T` is
nearer to `th + fl` than `y` is. The accurate path truncates where `cr`'s rounds half up.
-/
module

public import Mathri.Exp2.F64.Fn
import Mathri.F64.Ends

@[expose] public section

namespace Mathri.Exp2

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The word after that of `-1021`: below it, `x ≥ -1021` (or `x` is nonnegative). -/
def wSubIn : BitVec 64 := 0xc08fe80000000001#64
/-- The word after that of `-1074`: a negative finite `x` is at least `-1074` iff its word is below
it. -/
def wLoIn : BitVec 64 := 0xc090c80000000001#64
/-- `2^-62`, the width of the fast path's test. -/
def wE62 : Nat := 0x3c10000000000000
/-- The largest finite binary64. -/
def wMax64 : BitVec 64 := 0x7fefffffffffffff#64

/-! ## The Lean model -/

/-- `|v|`, by the word. -/
def absF (v : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& 0x7fffffffffffffff#64).toNat

/-- A result of the accurate path: `c` in the low 63 bits, the sign word in the top bit. -/
def accSplit (r : Binary64) : Binary64 × BitVec 64 :=
  (absF r, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r) >>> 63)

/-- The main path around a kernel `ker` and an accurate path `acc` on the word of `x`, with the
fast path when `ux < sub`: `(c, e)`. -/
def e64InMainG (sub : BitVec 64) (ker : Ker64) (acc : BitVec 64 → Binary64) (x : Binary64) :
    Binary64 × BitVec 64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < sub.toNat then
    let r := ker x
    let y := r.1 + r.2.1
    let d := r.1 - y + r.2.1
    if r.1 * d64 wE62 < absF d then (scaleF y r.2.2, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits d))
    else accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))
  else accSplit (acc (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)))

/-- The whole function around a main path, with the thresholds `hi` (a nonnegative `x` from it up
gives `[MAX, +∞]`) and `lo` (a negative one from it up gives `[+0, 2^-1074]`). -/
def e64InShellG (hi lo : BitVec 64) (main : Binary64 → Binary64 × BitVec 64) (x : Binary64) :
    Binary64 × Binary64 :=
  let ux := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let ax := ux &&& 0x7fffffffffffffff#64
  let tm := if ax.toNat < wTiny64.toNat then endsF (d64 wOne64) ux else endsF (main x).1 (main x).2
  if ax.toNat < (0x7ff0000000000000#64).toNat then
    if ax.toNat < hi.toNat then tm
    else if ux.toNat < (0x8000000000000000#64).toNat then
      (ExecFloat.Binary.ofNatBits wMax64.toNat, ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)
    else if ux.toNat < lo.toNat then tm
    else (d64 0, d64 1)
  else
    if ux = 0x7ff0000000000000#64 then
      (ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat,
        ExecFloat.Binary.ofNatBits (0x7ff0000000000000#64).toNat)
    else if ux = 0xfff0000000000000#64 then (d64 0, d64 0)
    else (ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat,
      ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat)

/-- The enclosure around a kernel and an accurate path. -/
def e64InF (ker : Ker64) (acc : BitVec 64 → Binary64) : Binary64 → Binary64 × Binary64 :=
  e64InShellG wHi64 wLoIn (e64InMainG wSubIn ker acc)

/-! ## The program -/

/-- The split of an accurate result `r`: `(c, e)`. -/
def accSplitIR {Γ : List Ty} (r : Exp Γ .f64) : Exp Γ (.tup [.f64, .u64]) :=
  .note (.rem "Split r: c = the low 63 bits, e = the top bit (0 or 1)") <|
  .let_ "rb" (.bits64 r)
    (.tcons (.ofBits64 (.and (v# 0) (.word 0x7fffffffffffffff#64)))
      (.tcons (.shr (v# 0) 63) .tnil))

private theorem accSplitIR_eval {Γ : List Ty} (r : Exp Γ .f64) (ρ : Env Γ) :
    (accSplitIR r).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      ((accSplit (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).1,
        (accSplit (r.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)).2, ()) := by
  simp only [accSplitIR, accSplit, absF, Exp.evalP, Env.get]

/-- The main path around a kernel program and an accurate path program on the word on top of the
context: `(c, e)`. -/
def e64InMainIRG (sub : BitVec 64) (kerIR : Ker64IR) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp MainCtx (.tup [.f64, .u64]) :=
  .note (.rem "Main path from x = -1021 up (and x >= 0): 2^x = 2^ie * (th + fl)") <|
  .ite (.ult (v# 2) (.word sub))
    (.unpack (names := ["th", "fl", "sb"]) kerIR
    -- [sb, fl, th, x, ax, ux, x]
    (.note (.rem "y = RN(th + fl)") <|
      .let_ "y" (.add64 (v# 2) (v# 1))
    -- y: [y, sb, fl, th, x, ax, ux, x]
    (.note (.rem "d = RN(th + fl - y), where th - y is exact: the sign of the error of y") <|
      .let_ "d" (.add64 (.sub64 (v# 3) (v# 0)) (v# 2))
    -- d: [d, y, sb, fl, th, x, ax, ux, x]
      (.note (.rem "If |d| > th * 2^-62, the sign of 2^x - y is that of d: c = y * 2^ie, e =") <|
      .note (.rem "bits(d). Else run the accurate path") <|
        .ite (.lt64 (.mul64 (v# 4) (.f64 wE62))
          (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
        (.tcons (scaleIR (v# 1) (v# 2)) (.tcons (.bits64 (v# 0)) .tnil))
        (accSplitIR (.let_ "" (v# 7) (acc _)))))))
    (.note (.rem "Below -1021 (subnormal results): the accurate path") <|
      accSplitIR (.let_ "" (v# 2) (acc _)))

theorem e64InMainIRG_eval (sub : BitVec 64) {kerIR : Ker64IR} {ker : Ker64}
    (hk : kerIR.Eval ker) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF) (x : Binary64) (ax : BitVec 64) :
    (e64InMainIRG sub kerIR acc).evalP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons x (.cons ax (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) =
      ((e64InMainG sub ker accF x).1, (e64InMainG sub ker accF x).2, ()) := by
  unfold Ker64IR.Eval at hk
  unfold AccIR at hacc
  simp only [e64InMainIRG, Exp.evalP, Env.get, Env.pushT, List.reverseAux, hk, hacc,
    accSplitIR_eval, scaleIR, decide_eq_true_eq]
  unfold e64InMainG
  by_cases h1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < sub.toNat
  · simp only [h1, ↓reduceIte]
    by_cases h2 : (ker x).1 * d64 wE62 < absF ((ker x).1 - ((ker x).1 + (ker x).2.1) + (ker x).2.1)
    · have h2' := h2
      simp only [absF] at h2'
      simp only [h2, h2', ↓reduceIte, scaleF]
    · have h2' := h2
      simp only [absF] at h2'
      simp only [h2, h2', ↓reduceIte]
  · simp only [h1, ↓reduceIte]

/-- The ends from `[e, c, …]` (`endsF`). -/
def endsIR64 {Γ : List Ty} : Exp (.u64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- wc: [wc, e, c]
  .note (.rem "The interval ends [lo, hi] around 2^x from c and e: e = 0 means c is exact,") <|
  .note (.rem "else e has the sign of 2^x - c") <|
  .let_ "wc" (.bits64 (v# 1))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
      -- nz: [nz, wc, e, c]
      (.note (.rem "nz = 1 if e != +0 and e != -0 (the result is inexact)") <|
        .let_ "nz" (.shr (.iadd (.and (v# 1) (.word 0x7fffffffffffffff#64))
            (.word 0x7fffffffffffffff#64)) 63)
      -- dn: [dn, nz, wc, e, c]
      (.note (.rem "dn = 1 if e is negative and nonzero (2^x < c): then lo is the number") <|
      .note (.rem "below c") <|
        .let_ "dn" (.shr (.iadd (v# 0) (.shr (v# 2) 63)) 1)
        (.tcons (.ofBits64 (.isub (v# 2) (v# 0)))
          (.tcons (.ofBits64 (.iadd (v# 2) (.isub (v# 1) (v# 0)))) .tnil))))
      (.note (.rem "c is infinite: the ends are [MAX, +inf]") <|
        .tcons (.ofBits64 (.isub (v# 0) (.word 1#64))) (.tcons (v# 2) .tnil)))

private theorem endsIR64_eval {Γ : List Ty} (c : Binary64) (e : BitVec 64) (ρ : Env Γ) :
    endsIR64.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons e (.cons c ρ)) =
      ((endsF c e).1, (endsF c e).2, ()) := by
  simp only [endsIR64, endsF, Exp.evalP, Env.get, decide_eq_true_eq]
  split <;> rfl

/-- Two words as a pair. -/
def pairIR64 {Γ : List Ty} (l h : BitVec 64) : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.ofBits64 (.word l)) (.tcons (.ofBits64 (.word h)) .tnil)

/-- The whole program around a main path (on `x` on top of `[ax, ux, x]`), as `e64InShellG`. -/
def e64InShellIRG (hi lo : BitVec 64) (main : Exp MainCtx (.tup [.f64, .u64])) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "exp2 rounded down and up: returns [lo, hi] around 2^x") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, x]
  (.note (.rem "x finite") <|
    .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.note (.rem "x < 1024 and x >= -1074: the result has a normal or subnormal enclosure") <|
      .ite (.ite (.ult (v# 0) (.word hi)) (.ult (v# 0) (.word hi))
        (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.ult (v# 0) (.word hi)) (.ult (v# 1) (.word lo))))
      (.ite (.ult (v# 0) (.word wTiny64))
        (.note (.rem "|x| < 2^-56: 2^x is just off 1, on the side given by the sign of x") <|
          .let_ "c" (.f64 wOne64) (.let_ "" (v# 2) endsIR64))
        (.let_ "" (v# 2) (.unpack (names := ["c", "e"]) main endsIR64)))
      (.note (.rem "x >= 1024: [MAX, +inf]. x < -1074: [+0, 2^-1074]") <|
        .ite (.ult (v# 1) (.word 0x8000000000000000#64))
        (pairIR64 wMax64 0x7ff0000000000000#64)
        (pairIR64 0#64 1#64)))
    (.note (.rem "Not finite: [+inf, +inf] for +inf, [+0, +0] for -inf, [NaN, NaN] for NaN") <|
      .ite (.eq (v# 1) (.word 0x7ff0000000000000#64))
      (pairIR64 0x7ff0000000000000#64 0x7ff0000000000000#64)
      (.ite (.eq (v# 1) (.word 0xfff0000000000000#64))
        (pairIR64 0#64 0#64)
        (pairIR64 0x7ff8000000000000#64 0x7ff8000000000000#64)))))

theorem e64InShellIRG_eval (hi lo : BitVec 64) {main : Exp MainCtx (.tup [.f64, .u64])}
    {mainF : Binary64 → Binary64 × BitVec 64}
    (hm : ∀ (x : Binary64) (ax : BitVec 64),
      main.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons ax (.cons (BitVec.ofNat 64
        (ExecFloat.Binary.toNatBits x)) (.cons x .nil)))) = ((mainF x).1, (mainF x).2, ()))
    (x : Binary64) :
    (e64InShellIRG hi lo main).eval (.cons x .nil) =
      ((e64InShellG hi lo mainF x).1, (e64InShellG hi lo mainF x).2, ()) := by
  unfold e64InShellIRG e64InShellG Exp.eval
  simp only [Exp.evalP, Env.get, Env.pushT, List.reverseAux, decide_eq_true_eq, hm, endsIR64_eval,
    pairIR64]
  generalize BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) = ux
  by_cases h0 : (ux &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat <;>
  by_cases h1 : (ux &&& 0x7fffffffffffffff#64).toNat < hi.toNat <;>
  by_cases h2 : ux.toNat < (0x8000000000000000#64).toNat <;>
  by_cases h3 : ux.toNat < lo.toNat <;>
  by_cases h4 : (ux &&& 0x7fffffffffffffff#64).toNat < wTiny64.toNat <;>
  by_cases h5 : ux = 0x7ff0000000000000#64 <;>
  by_cases h6 : ux = 0xfff0000000000000#64 <;>
  simp only [h0, h1, h2, h3, h4, h5, h6, ↓reduceIte, decide_true, decide_false, Bool.false_eq_true] <;>
  rfl

/-- The function of a kernel program and an accurate path program. -/
def e64InFn (kerIR : Ker64IR) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (name : String) : Fn1DI :=
  ⟨name, e64InShellIRG wHi64 wLoIn (e64InMainIRG wSubIn kerIR acc)⟩

theorem e64InFn_run {kerIR : Ker64IR} {ker : Ker64} (hk : kerIR.Eval ker)
    {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64} {accF : BitVec 64 → Binary64} (hacc : AccIR acc accF)
    (name : String) (x : Binary64) :
    (e64InFn kerIR acc name).run x = e64InF ker accF x := by
  rw [Fn1DI.run, show (e64InFn kerIR acc name).body = e64InShellIRG wHi64 wLoIn
    (e64InMainIRG wSubIn kerIR acc) from rfl,
    e64InShellIRG_eval wHi64 wLoIn (fun x ax => e64InMainIRG_eval wSubIn hk hacc x ax) x]
  rfl

end Mathri.Exp2
