/-
The binary32 `sinh`, `cosh` and `tanh` with one polynomial each, correctly rounded in every
rounding mode (CellPoly, docs/cellpoly.md and docs/sinhf.md), as MathriIR programs and their Lean
models in the mode `m`. With `ux` the word of `x` and `ax = ux & 0x7fffffff`:

    ax < 2^-12           sinh: rnd(x·(1 + 2^-28)),  tanh: rnd(x·(1 - 2^-28)),
                         cosh: 1 at ±0, rnd(1 + 2^-28) otherwise
    ax below the limit   (0x42b2d4fd for sinh and cosh, 10 for tanh)
                         the exceptions (`cpExc`), then rnd(y) with y the kernel below
    ax finite            sinh: rnd(±2^200), cosh: rnd(2^200), tanh: rnd(±(1 - 2^-27))
    ±∞                   sinh: ±∞, cosh: +∞, tanh: ±1;  NaN: NaN

The kernel computes `em ≈ e^z - 1` on `z = |x|` (sinh, cosh) or `z = 2|x|` (tanh), every
operation in the mode `m`:

    ad = |x|                     t = ad·IH (exact)
    sx = t + SH,  r0 = t - (sx - SH),  k = (word(sx) & (2^52 - 1)) - 2^51
    r0 < 0: r0 + 2^-6, k - 1     t < 2^-6: r0 = t, k = 0       (k = ⌊64t⌋, r0 = t - k/64 exactly)
    r  = r0 + ad·IL
    q  = r·(c1 + r·(c2 + … + r·c6))           without FMA (`HCPWords.fma = false`)
    q  = r·fma(r, fma(r2, fma(r2, c6, fma(r, c5, c4)), fma(r, c3, c2)), c1),  r2 = r·r   with FMA
    sc = 2^⌊k/64⌋,  tm = M[k mod 64]·sc,  te = tm + sc,  tq = te·q
    sinh: em = (tm + (sc - 1)) + tq,  y = h·(em + em/(em + 1)),  h = ±1/2
    cosh: e = te + tq,  y = 0.5·(e + 1/e)
    tanh: em = (tm + (sc - 1)) + tq,  y = (±em)/(em + 2)
-/
module

public import Mathri.F32.CellPoly
public import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats

/-- The three functions of the family. -/
inductive HKind where
  | sinh
  | cosh
  | tanh
  deriving DecidableEq, Repr

/-- The words of a program: the coefficients of the polynomial, and the table
`M[j] = RN(2^(j/64) - 1)`. -/
structure HCPWords where
  wC1 : Nat
  wC2 : Nat
  wC3 : Nat
  wC4 : Nat
  wC5 : Nat
  wC6 : Nat
  M : List (BitVec 64)
  /-- The polynomial with FMA (Estrin's scheme inside, Horner's last step), else without. -/
  fma : Bool := false

/-! ## The constants -/

/-- `1/log 2` to 29 bits (doubled for `tanh`, which runs on `2|x|`). -/
def hcpIH : HKind → Nat
  | .tanh => 0x4007154765000000
  | _ => 0x3ff7154765000000

/-- The rest of `1/log 2` (doubled for `tanh`). -/
def hcpIL : HKind → Nat
  | .tanh => 0x3e15c17f0bbbe880
  | _ => 0x3e05c17f0bbbe880

/-- The shifter `1.5·2^46` and its word. -/
def wHSH : Nat := 0x42d8000000000000

/-- `2^-6`. -/
def wH2m6 : Nat := 0x3f90000000000000

/-- `0`, `1`, `2`, `1/2`, `-1/2`. -/
def wH0 : Nat := 0
def wH1 : Nat := 0x3ff0000000000000
def wH2 : Nat := 0x4000000000000000
def wHHalf : Nat := 0x3fe0000000000000
def wHNHalf : Nat := 0xbfe0000000000000

/-- `1 + 2^-28` and `1 - 2^-28`: the factors of the tiny inputs of `sinh` and `tanh`. -/
def wHUp : Nat := 0x3ff0000001000000
def wHDn : Nat := 0x3feffffffe000000

/-- `±2^200` (overflow) and `±(1 - 2^-27)` (`tanh` from 10 up). -/
def wHBig : Nat := 0x4c70000000000000
def wHNBig : Nat := 0xcc70000000000000
def wHSat : Nat := 0x3feffffffc000000
def wHNSat : Nat := 0xbfeffffffc000000

/-- `2^-12`: below it in magnitude, the tiny path. -/
def wHTiny : Nat := 0x39800000

/-- The limit of the kernel: the overflow threshold of `sinh` and `cosh`, `10` for `tanh`. -/
def hcpLim : HKind → Nat
  | .tanh => 0x41200000
  | _ => 0x42b2d4fd

/-! ## The model -/

section
variable (m : Mode)

/-- The polynomial `q = r·(c1 + r·(c2 + … + r·c6))` in the mode `m` without FMA (Horner's
scheme). -/
def hcpPolyNM (W : HCPWords) (r : Binary64) : Binary64 :=
  mul64M m r (add64M m (f64w W.wC1) (mul64M m r (add64M m (f64w W.wC2) (mul64M m r
    (add64M m (f64w W.wC3) (mul64M m r (add64M m (f64w W.wC4) (mul64M m r
      (add64M m (f64w W.wC5) (mul64M m r (f64w W.wC6)))))))))))

/-- The same polynomial with FMA: `Q = c2 + r·c3 + r2·(c4 + r·c5 + r2·c6)` by Estrin's scheme,
then `q = r·(c1 + r·Q)`, `r2 = r·r`. -/
def hcpPolyFM (W : HCPWords) (r : Binary64) : Binary64 :=
  let r2 := mul64M m r r
  let q := fma64M m r2 (fma64M m r2 (f64w W.wC6) (fma64M m r (f64w W.wC5) (f64w W.wC4)))
    (fma64M m r (f64w W.wC3) (f64w W.wC2))
  mul64M m r (fma64M m r q (f64w W.wC1))

/-- The polynomial of `W` in the mode `m`. -/
def hcpPolyM (W : HCPWords) (r : Binary64) : Binary64 :=
  if W.fma then hcpPolyFM m W r else hcpPolyNM m W r

/-- `2^⌊k/64⌋` from the word `k`. -/
def hcpScale (k : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (((k >>> 6) <<< 52) + 0x3ff0000000000000#64).toNat

/-- The table entry `M[k mod 64]`. -/
def hcpTab (W : HCPWords) (k : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (W.M.getD (((k &&& 63#64).setWidth 32).toNat % W.M.length) 0).toNat

/-- The last steps of the kernel, from `neg` (the sign of `x`), `tm`, `sc`, `te` and `tq`. -/
def hcpFinM (kind : HKind) (neg : Bool) (tm sc te tq : Binary64) : Binary64 :=
  match kind with
  | .sinh =>
    let em := add64M m (add64M m tm (sub64M m sc (f64w wH1))) tq
    mul64M m (if neg then f64w wHNHalf else f64w wHHalf)
      (add64M m em (div64M m em (add64M m em (f64w wH1))))
  | .cosh =>
    let e := add64M m te tq
    mul64M m (f64w wHHalf) (add64M m e (div64M m (f64w wH1) e))
  | .tanh =>
    let em := add64M m (add64M m tm (sub64M m sc (f64w wH1))) tq
    div64M m (if neg then -em else em) (add64M m em (f64w wH2))

/-- The core of the kernel from `k` and `r`. -/
def hcpCoreM (W : HCPWords) (kind : HKind) (neg : Bool) (k : BitVec 64) (r : Binary64) :
    Binary64 :=
  let q := hcpPolyM m W r
  let sc := hcpScale k
  let tm := mul64M m (hcpTab W k) sc
  let te := add64M m tm sc
  let tq := mul64M m te q
  hcpFinM m kind neg tm sc te tq

/-- The reduction, from `ad = |x|`: the word `k` and `r`. -/
def hcpRedM (kind : HKind) (ad : Binary64) : BitVec 64 × Binary64 :=
  let t := mul64M m ad (f64w (hcpIH kind))
  let sx := add64M m t (f64w wHSH)
  let r0a := sub64M m t (sub64M m sx (f64w wHSH))
  let k1 := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits sx) &&& 0xfffffffffffff#64) -
    0x8000000000000#64
  let back := decide (r0a < f64w wH0)
  let r0b := if back then add64M m r0a (f64w wH2m6) else r0a
  let k2 := if back then k1 - 1#64 else k1
  let small := decide (t < f64w wH2m6)
  let r0 := if small then t else r0b
  let k := if small then 0#64 else k2
  (k, add64M m r0 (mul64M m ad (f64w (hcpIL kind))))

/-- The binary64 kernel on the word `ux` of `x`. -/
def hcpKerM (W : HCPWords) (kind : HKind) (ux : BitVec 32) : Binary64 :=
  let neg := decide ((0x7fffffff#32).toNat < ux.toNat)
  let ad := extM m (ExecFloat.Binary.ofNatBits (ux &&& 0x7fffffff#32).toNat)
  let kr := hcpRedM m kind ad
  hcpCoreM m W kind neg kr.1 kr.2

/-- The tiny inputs, `ax < 2^-12`. -/
def hcpTinyM (kind : HKind) (x : Binary32) (ux : BitVec 32) : Binary32 :=
  match kind with
  | .sinh => rndM m (mul64M m (extM m x) (f64w wHUp))
  | .tanh => rndM m (mul64M m (extM m x) (f64w wHDn))
  | .cosh =>
    if ux &&& 0x7fffffff#32 = 0#32 then ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat
    else rndM m (f64w wHUp)

/-- The finite inputs from the limit up. -/
def hcpBigM (kind : HKind) (ux : BitVec 32) : Binary32 :=
  let neg := decide ((0x7fffffff#32).toNat < ux.toNat)
  match kind with
  | .sinh => rndM m (if neg then f64w wHNBig else f64w wHBig)
  | .cosh => rndM m (f64w wHBig)
  | .tanh => rndM m (if neg then f64w wHNSat else f64w wHSat)

end

/-- `±∞` and NaN. -/
def hcpInf (kind : HKind) (x : Binary32) (ux : BitVec 32) : Binary32 :=
  if ux &&& 0x7fffffff#32 = 0x7f800000#32 then
    match kind with
    | .sinh => x
    | .cosh => ExecFloat.Binary.ofNatBits (0x7f800000#32).toNat
    | .tanh =>
      if decide ((0x7fffffff#32).toNat < ux.toNat) then
        ExecFloat.Binary.ofNatBits (0xbf800000#32).toNat
      else ExecFloat.Binary.ofNatBits (0x3f800000#32).toNat
  else ExecFloat.Binary.ofNatBits (0x7fc00000#32).toNat

/-- **The model of the program** in the mode `m`. -/
def hcpF (m : Mode) (W : HCPWords) (kind : HKind) (E : List (Nat × Nat)) (x : Binary32) :
    Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 wHTiny).toNat then hcpTinyM m kind x ux
  else if (ux &&& 0x7fffffff#32).toNat < (BitVec.ofNat 32 (hcpLim kind)).toNat then
    cpExc m E ux (rndM m (hcpKerM m W kind ux))
  else if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then hcpBigM m kind ux
  else hcpInf kind x ux

/-! ## The MathriIR -/

/-- The polynomial on `r` (`v# 0`). -/
def hcpPolyIR {Γ : List Ty} (W : HCPWords) : Exp (.f64 :: Γ) .f64 :=
  if W.fma then
    -- r2: [r, …]
    .let_ "r2" (.mul64 (v# 0) (v# 0))
      (.mul64 (v# 1) (.fma64 (v# 1)
        (.fma64 (v# 0) (.fma64 (v# 0) (.f64 W.wC6) (.fma64 (v# 1) (.f64 W.wC5) (.f64 W.wC4)))
          (.fma64 (v# 1) (.f64 W.wC3) (.f64 W.wC2)))
        (.f64 W.wC1)))
  else
    .mul64 (v# 0) (.add64 (.f64 W.wC1) (.mul64 (v# 0) (.add64 (.f64 W.wC2) (.mul64 (v# 0)
      (.add64 (.f64 W.wC3) (.mul64 (v# 0) (.add64 (.f64 W.wC4) (.mul64 (v# 0)
        (.add64 (.f64 W.wC5) (.mul64 (v# 0) (.f64 W.wC6)))))))))))

/-- The last steps, in the context `[tq, te, tm, sc, q, r, k, neg, …]`. -/
def hcpFinIR {Γ : List Ty} (kind : HKind) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .bool :: Γ) .f64 :=
  match kind with
  | .sinh =>
    .note (.rem "em = e^|x| - 1 = tm + (sc - 1) + tq; sinh |x| = (em + em/(em + 1))/2, with the \
        sign of x.") <|
      .let_ "em" (.add64 (.add64 (v# 2) (.sub64 (v# 3) (.f64 wH1))) (v# 0))
      (.mul64 (.ite (v# 8) (.f64 wHNHalf) (.f64 wHHalf))
        (.add64 (v# 0) (.div64 (v# 0) (.add64 (v# 0) (.f64 wH1)))))
  | .cosh =>
    .note (.rem "e = e^|x|; cosh x = (e + 1/e)/2.") <| .let_ "e" (.add64 (v# 1) (v# 0))
      (.mul64 (.f64 wHHalf) (.add64 (v# 0) (.div64 (.f64 wH1) (v# 0))))
  | .tanh =>
    .note (.rem "em = e^(2|x|) - 1; tanh |x| = em/(em + 2), with the sign of x.") <|
      .let_ "em" (.add64 (.add64 (v# 2) (.sub64 (v# 3) (.f64 wH1))) (v# 0))
      (.div64 (.ite (v# 8) (.neg64 (v# 0)) (v# 0)) (.add64 (v# 0) (.f64 wH2)))

/-- The core, in the context `[r, k, neg, …]`. -/
def hcpCoreIR {Γ : List Ty} (W : HCPWords) (kind : HKind) :
    Exp (.f64 :: .u64 :: .bool :: Γ) .f64 :=
  -- q
  .note (.rem "\nq ~ 2^r - 1, a polynomial on 0 <= r <= 1/64 (slightly more).") <|
    .let_ "q" (hcpPolyIR W)
  -- sc: [q, r, k, neg, …]
  (.note (.rem "\nsc = 2^floor(k/64); tm = sc*(2^((k mod 64)/64) - 1) from the table; te = \
      sc*2^((k mod 64)/64); tq = te*q.") <|
    .let_ "sc" (.ofBits64 (.iadd (.shl (.shr (v# 2) 6) 52) (.word 0x3ff0000000000000#64)))
  -- tm: [sc, q, r, k, neg, …]
  (.let_ "tm" (.mul64 (.ofBits64 (.table "" W.M (.trunc (.and (v# 3) (.word 63#64))))) (v# 0))
  -- te: [tm, sc, q, r, k, neg, …]
  (.let_ "te" (.add64 (v# 0) (v# 1))
  -- tq: [te, tm, sc, q, r, k, neg, …]
  (.let_ "tq" (.mul64 (v# 0) (v# 3))
    (hcpFinIR kind)))))

/-- The kernel, in the context `[ux, x]`. -/
def hcpKerIR (W : HCPWords) (kind : HKind) : Exp [.u32, .f32] .f64 :=
  -- neg
  .note (.rem "Reduction. z = |x| (2|x| for tanh, through the constant), and e^z = 2^(k/64 + \
      r).") <|
    .let_ "neg" (.ult (.word 0x7fffffff#32) (v# 0))
  -- ad: [neg, ux, x]
  (.let_ "ad" (.ext (.ofBits (.and (v# 1) (.word 0x7fffffff#32))))
  -- t: [ad, neg, …]
  (.note (.rem "t = z/log 2, the product exact with the leading bits of 1/log 2.") <|
    .let_ "t" (.mul64 (v# 0) (.f64 (hcpIH kind)))
  -- sx: [t, ad, neg, …]
  (.note (.rem "Adding 1.5*2^46 rounds t to a multiple of 1/64: r0 = t - k/64 exactly, k from the \
      bits of sx.") <|
    .let_ "sx" (.add64 (v# 0) (.f64 wHSH))
  -- r0a: [sx, t, ad, neg, …]
  (.let_ "r0a" (.sub64 (v# 1) (.sub64 (v# 0) (.f64 wHSH)))
  -- k1: [r0a, sx, t, ad, neg, …]
  (.let_ "k1" (.isub (.and (.bits64 (v# 1)) (.word 0xfffffffffffff#64)) (.word 0x8000000000000#64))
  -- back: [k1, r0a, sx, t, ad, neg, …]
  (.note (.rem "\nMake k = floor(64*t): if the rounding went up (r0 < 0), step back one cell.") <|
    .let_ "back" (.lt64 (v# 1) (.f64 wH0))
  -- r0b: [back, k1, r0a, sx, t, ad, neg, …]; both arms named, so that the C selects (`?:`)
  (.let_ "r0b" (.let_ "r0up" (.add64 (v# 2) (.f64 wH2m6)) (.ite (v# 1) (v# 0) (v# 3)))
  -- k2: [r0b, back, k1, r0a, sx, t, ad, neg, …]
  (.let_ "k2" (.let_ "km" (.isub (v# 2) (.word 1#64)) (.ite (v# 2) (v# 0) (v# 3)))
  -- small: [k2, r0b, back, k1, r0a, sx, t, ad, neg, …]
  (.note (.rem "Below t = 2^-6 take r0 = t and k = 0.") <| .let_ "small" (.lt64 (v# 6) (.f64 wH2m6))
  -- r0: [small, k2, r0b, back, k1, r0a, sx, t, ad, neg, …]
  (.let_ "r0" (.ite (v# 0) (v# 7) (v# 2))
  -- k: [r0, small, k2, r0b, back, k1, r0a, sx, t, ad, neg, …]
  (.let_ "k" (.ite (v# 1) (.word 0#64) (v# 2))
  -- neg': [k, r0, small, k2, r0b, back, k1, r0a, sx, t, ad, neg, …]
  (.let_ "neg_" (v# 11)
  -- k': [neg', k, r0, …, ad (v# 11), …]
  (.let_ "k_" (v# 1)
  -- r: [k', neg', k, r0, small, k2, r0b, back, k1, r0a, sx, t, ad, …]
  (.note (.rem "Add |x| times the rest of 1/log 2 (doubled for tanh).") <|
    .let_ "r" (.add64 (v# 3) (.mul64 (v# 12) (.f64 (hcpIL kind))))
    (hcpCoreIR W kind)))))))))))))))

/-- The tiny inputs, in the context `[ux, x]`. -/
def hcpTinyIR (kind : HKind) : Exp [.u32, .f32] .f32 :=
  match kind with
  | .sinh => .rnd (.mul64 (.ext (v# 1)) (.f64 wHUp))
  | .tanh => .rnd (.mul64 (.ext (v# 1)) (.f64 wHDn))
  | .cosh =>
    .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0#32))
      (.ofBits (.word 0x3f800000#32)) (.rnd (.opq64 (.f64 wHUp)))

/-- The finite inputs from the limit up, in the context `[ux, x]`. -/
def hcpBigIR (kind : HKind) : Exp [.u32, .f32] .f32 :=
  match kind with
  | .sinh => .rnd (.opq64 (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (.f64 wHNBig) (.f64 wHBig)))
  | .cosh => .rnd (.opq64 (.f64 wHBig))
  | .tanh => .rnd (.opq64 (.ite (.ult (.word 0x7fffffff#32) (v# 0)) (.f64 wHNSat) (.f64 wHSat)))

/-- `±∞` and NaN, in the context `[ux, x]`. -/
def hcpInfIR (kind : HKind) : Exp [.u32, .f32] .f32 :=
  .ite (.eq (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
    (match kind with
     | .sinh => v# 1
     | .cosh => .ofBits (.word 0x7f800000#32)
     | .tanh =>
       .ite (.ult (.word 0x7fffffff#32) (v# 0)) (.ofBits (.word 0xbf800000#32))
         (.ofBits (.word 0x3f800000#32)))
    (.ofBits (.word 0x7fc00000#32))

/-- The MathriIR of the program. -/
def hcpIR (W : HCPWords) (kind : HKind) (E : List (Nat × Nat)) (H : ExHash) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0))
  (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 wHTiny)))
    (.note (.rem "|x| < 2^-12: the result follows from x alone, rounded in the current mode.")
      (hcpTinyIR kind))
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word (BitVec.ofNat 32 (hcpLim kind))))
      (.note (.rem "\nInputs too close to a rounding boundary are answered from a list; else the \
          kernel in binary64, rounded once.")
      (cpExcIR H E (.rnd (hcpKerIR W kind))))
      (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x7f800000#32))
        (.note (.rem "\nFinite x from the limit up: overflow, or tanh next to +-1.")
      (hcpBigIR kind)) (.note (.rem "\nInfinity or NaN.")
      (hcpInfIR kind)))))

/-- The program. -/
def hcpFn (W : HCPWords) (kind : HKind) (E : List (Nat × Nat)) (H : ExHash) (name : String) :
    Fn1 :=
  ⟨name, hcpIR W kind E H⟩

/-! ## The program is the model -/

private theorem hcpKerIR_evalM (m : Mode) (W : HCPWords) (kind : HKind) (ux : BitVec 32)
    (x : Binary32) :
    (hcpKerIR W kind).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
      hcpKerM m W kind ux := by
  cases kind <;> cases hW : W.fma <;>
  · simp only [hcpKerIR, hcpCoreIR, hcpFinIR, hcpPolyIR, hcpKerM, hcpRedM, hcpCoreM, hcpFinM,
      hcpPolyM, hcpPolyFM, hcpPolyNM, hW, Exp.evalM, Env.get, Bool.false_eq_true, ite_true,
      ite_false]
    rfl

/-- **The program in the mode `m` is the model**, given the check of the exceptions' hash (none
when there are no exceptions). -/
theorem hcpFn_runM (m : Mode) (W : HCPWords) (kind : HKind) {E : List (Nat × Nat)} {H : ExHash}
    (hok : E = [] ∨ cpHashOK H E = true) (name : String) (x : Binary32) :
    (hcpFn W kind E H name).runM m x = hcpF m W kind E x := by
  have hE : ∀ (k : Exp [.u32, .f32] .f32) (ux : BitVec 32) (x : Binary32),
      (cpExcIR H E k).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil)) =
        cpExc m E ux (k.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons ux (.cons x .nil))) := by
    rcases hok with rfl | hok
    · intro k ux x; rfl
    · exact cpExcIR_evalM m hok
  unfold hcpFn Fn1.runM hcpIR hcpF
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, hE, hcpKerIR_evalM]
  cases kind <;>
  · simp only [hcpTinyIR, hcpBigIR, hcpInfIR, hcpTinyM, hcpBigM, hcpInf, Exp.evalM, Env.get,
      decide_eq_true_eq]
    rfl

end Mathri.Sinh
