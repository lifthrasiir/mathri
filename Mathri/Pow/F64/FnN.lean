/-
The binary64 `pown`: the Lean models and the programs of its core (`pnMagWord`, `pnMagIR`) on the
magnitude word `ax` of `x` and the exponent's word `n`, and of its shell (`pownG`, `pownIR`).

The core splits `n` as `nh = RN(n)` and `nl = n - nh` (`Mathri.Pow.pnNl`), then runs `pnMag`:
`pdMag`'s steps with `nl·hn` added to the head and its rounding error to the tail.
-/
module

public import Mathri.Pow.F64.CoreN

@[expose] public section

namespace Mathri.Pow

open Mathri.Log2 (l64KerN l64KerNIR l64KerNIR_eval l64KerN_main)
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Exp2 (E64Words e64Ker wM64 e64KerIR e64KerIR_eval)
open Mathri.Log2 (L64Words l64Ker l64Pre l64KerIR l64KerIR_eval wMinN w1076 w1024 w2p52)

variable {nf : Bool}

/-! ## The models -/

/-- `pnMag` on words, step by step as its program (`pnMagIR`). -/
def pnMagWord (nf : Bool) (L : L64Words) (E : E64Words) (ax n : BitVec 64) : BitVec 64 :=
  let a := if decide (ax.toNat < wMinN.toNat) then d64 w1076 else d64 w1024
  let x' := if decide (ax.toNat < wMinN.toNat) then ofW64 ax * d64 w2p52 else ofW64 ax
  let r := l64KerN nf L x' a
  let hn := r.1 + r.2
  let ln := (r.1 - hn) + r.2
  let nh := cvt64F n
  let nl := pnNl n
  let th0 := nh * hn
  let c := nl * hn
  let th := th0 + c
  let tl := (pdTP nf nh hn th0 + nh * ln) + ((th0 - th) + c)
  if decide (th < d64 w1024q) then
    (if decide (d64 wM1075 < th) then
      let k := pdEK nf E th
      let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
      let W := word64 (k.1 + fl') + ((k.2.2 >>> 12) <<< 52)
      if decide (th < d64 wM1020) then word64 (ofW64 (W + 0x0400000000000000#64) * d64 wM64)
      else if decide (th < d64 w1022) then W
      else word64 (ofW64 (W + 0xfff0000000000000#64) * d64 wTwo64)
    else 0#64)
  else 0x7ff0000000000000#64

/-- **The core's word**: `|x|^n` for the magnitude word `ax` of a finite nonzero `x`, below `2^63`
(the mask clears the sign of a zero the scaling may round to). -/
def pnMagW (nf : Bool) (L : L64Words) (E : E64Words) (ax n : BitVec 64) : BitVec 64 :=
  pnMagWord nf L E ax n &&& 0x7fffffffffffffff#64

/-- `pown(x, n)` around the core `mag ax n`. -/
def pownG (mag : BitVec 64 → BitVec 64 → BitVec 64) (x : Binary64) (n : BitVec 64) : Binary64 :=
  let ux := word64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if decide (n = 0#64) then ofW64 0x3ff0000000000000#64
  else if decide ((0x7ff0000000000000#64).toNat < ax.toNat) then ofW64 0x7ff8000000000000#64
  else
    let nneg := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
    let odd := decide ((n &&& 1#64) = 1#64)
    let sx := ux &&& 0x8000000000000000#64
    if decide (ax.toNat < (1#64).toNat) then
      (if nneg then (if odd then ofW64 (sx ||| 0x7ff0000000000000#64) else ofW64 0x7ff0000000000000#64)
        else (if odd then x else ofW64 0#64))
    else if decide (ax = 0x7ff0000000000000#64) then
      (if nneg then (if odd then ofW64 sx else ofW64 0#64)
        else (if odd then x else ofW64 0x7ff0000000000000#64))
    else ofW64 (mag ax n ||| (if odd then sx else 0#64))

/-! ## The programs -/

/-- The core, context `[n, ax]`. -/
def pnMagIR (nf : Bool) (L : L64Words) (E : E64Words) : Exp [.u64, .u64] .u64 :=
  -- a: [n, ax]
  .note (.rem "|x|^n = 2^(n log2|x|) for finite nonzero x. A subnormal |x| is scaled by 2^52,") <|
  .note (.rem "and the exponent offset a of the log2 kernel is adjusted") <|
  .let_ "a" (.ite (.ult (v# 1) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  -- x': [a, n, ax]
  (.let_ "xp" (.ite (.ult (v# 2) (.word wMinN)) (.mul64 (.ofBits64 (v# 2)) (.f64 w2p52)) (.ofBits64 (v# 2)))
  -- [x', a, n, ax]
  (.note (.rem "(h, l) ~ log2|x| as a double-double") <|
   .unpack (names := ["h", "l"]) (l64KerNIR nf L)
  -- hn: [l, h, x', a, n, ax]
  (.note (.rem "Renormalize: hn + ln = h + l") <| .let_ "hn" (.add64 (v# 1) (v# 0))
  -- ln: [hn, l, h, x', a, n, ax]
  (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- nh: [ln, hn, l, h, x', a, n, ax]
  (.note (.rem "\nSplit n = nh + nl exactly: nh = (binary64) n, nl = n - nh. nl is nonzero only") <|
   .note (.rem "for |n| > 2^53, and comes from the integer significand of nh") <|
   .let_ "nh" (.cvt64 (v# 6))
  -- u: [nh, ln, hn, l, h, x', a, n, ax]
  (.let_ "u" (.bits64 (v# 0))
  -- be: [u, nh, ln, hn, l, h, x', a, n, ax]
  (.let_ "be" (.and (.shr (v# 0) 52) (.word 0x7ff#64))
  -- nl: [be, u, nh, ln, hn, l, h, x', a, n, ax]
  (.let_ "nl" (.ite (.ult (.word 1075#64) (v# 0))
      (.cvt64 (.isub (v# 9)
        (.ite (.eq (.shr (v# 1) 63) (.word 1#64))
          (.isub (.word 0#64) (.shlv (.or (.and (v# 1) (.word 0xfffffffffffff#64))
            (.word 0x10000000000000#64)) (.isub (v# 0) (.word 1075#64))))
          (.shlv (.or (.and (v# 1) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
            (.isub (v# 0) (.word 1075#64))))))
      (.ofBits64 (.word 0#64)))
  -- th0: [nl, be, u, nh, ln, hn, l, h, x', a, n, ax]
  (.note (.rem "\nProduct: th + tl ~ n log2|x|, with nl*hn added to") <|
   .note (.rem "the head and its rounding error to tl") <|
   .let_ "th0" (.mul64 (v# 3) (v# 5))
  -- c: [th0, nl, be, u, nh, ln, hn, …]
  (.let_ "c" (.mul64 (v# 1) (v# 6))
  -- th: [c, th0, nl, be, u, nh, ln, hn, …]
  (.let_ "th" (.add64 (v# 1) (v# 0))
  -- tl: [th, c, th0, nl, be, u, nh, ln, hn, …]
  (.let_ "tl" (.add64 (.add64 (pdTPIR nf (v# 6) (v# 8) (v# 2)) (.mul64 (v# 6) (v# 7)))
    (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)))
  -- [tl, th, …]
  (.note (.rem "\nth >= 1024 + 2^-40 overflows; th <= -1075 underflows to +0") <|
   .ite (.lt64 (v# 1) (.f64 w1024q))
    (.ite (.lt64 (.f64 wM1075) (v# 1))
      -- [th, tl, th, …], then the kernel: [sb, fl, th', th, tl, th, …]
      (.let_ "" (v# 1)
      (.note (.rem "exp2 kernel on th: 2^th = 2^ie (thp + fl), ie held in sb above bit 12") <|
       .unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, …]
      (.note (.rem "Apply tl: 2^(th + tl) ~ 2^th (1 + tl log 2)") <|
       .let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- W: [fl', sb, fl, th', th, tl, …]
      (.note (.rem "Word of thp + flp rounded, with ie added to its exponent field") <|
       .let_ "W" (.iadd (.bits64 (.add64 (v# 3) (v# 0))) (.shl (.shr (v# 1) 12) 52))
      -- [W, fl', sb, fl, th', th, tl, …]
      (.note (.rem "\nBelow -1020: build 2^(ie + 64),") <|
       .note (.rem "then scale by 2^-64 (the result may be subnormal)") <|
       .ite (.lt64 (v# 5) (.f64 wM1020))
        (.let_ "z" (.mul64 (.ofBits64 (.iadd (v# 0) (.word 0x0400000000000000#64))) (.f64 wM64))
          -- a result below `2^-1022` raises underflow (its operations may be exact)
          (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wMinN))
            (.flag .underflow (.f64 1) (.bits64 (v# 0))) (.bits64 (v# 0))))
        (.note (.rem "From 1022 up: build 2^(ie - 1), then double (it may overflow)") <|
         .ite (.lt64 (v# 5) (.f64 w1022)) (v# 0)
          (.bits64 (.mul64 (.ofBits64 (.iadd (v# 0) (.word 0xfff0000000000000#64)))
            (.f64 wTwo64)))))))))
      (.flag .underflow (.f64 1) (.word 0#64)))
    (.flag .overflow (.f64 0x7fe0000000000000) (.word 0x7ff0000000000000#64)))))))))))))))

/-- The whole core, context `[n, ax]`. -/
def pnMagWIR (nf : Bool) (L : L64Words) (E : E64Words) : Exp [.u64, .u64] .u64 :=
  .and (pnMagIR nf L E) (.word 0x7fffffffffffffff#64)

/-- The call of the core on `(ax, n)`, as the C function `name`. -/
def pnCallIR (nf : Bool) (name : String) (L : L64Words) (E : E64Words) {Γ : List Ty} (ax : Exp Γ .u64)
    (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64]) (params := ["ax", "n"]) name .hot (pnMagWIR nf L E)
    (.tcons ax (.tcons n .tnil))

/-- `pown`, in the context `[n, x]`, with the core `mag` on `(ax, n)`. -/
def pownIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64) :
    Exp [.u64, .f64] .f64 :=
  -- ux: [n, x]; ax: [ux, n, x]
  .note (.rem "pown(x, n), the special cases of C's Annex F first. ax = |x| as a word") <|
  .let_ "ux" (.bits64 (v# 1))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, n, x]
  (.note (.rem "pown(x, 0) = 1, even for NaN; else NaN stays") <|
   .ite (.eq (v# 2) (.word 0#64)) (.ofBits64 (.word 0x3ff0000000000000#64))
  (.ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (.ofBits64 (.word 0x7ff8000000000000#64))
  -- nneg: [ax, ux, n, x]; odd: [nneg, …]; sx: [odd, nneg, …]
  (.note (.rem "nneg: n < 0. odd: n is odd. sx: the sign bit of x") <|
   .let_ "nneg" (.ult (.word 0x7fffffffffffffff#64) (v# 2))
  (.let_ "odd" (.eq (.and (v# 3) (.word 1#64)) (.word 1#64))
  (.let_ "sx" (.and (v# 3) (.word 0x8000000000000000#64))
  -- [sx, odd, nneg, ax, ux, n, x]
  (.note (.rem "\nx = +-0: infinity for n < 0, else 0; the sign of x for odd n") <|
   .ite (.ult (v# 3) (.word 1#64))
    (.ite (v# 2)
      (.flag .divByZero (v# 6)
        (.ite (v# 1) (.ofBits64 (.or (v# 0) (.word 0x7ff0000000000000#64)))
          (.ofBits64 (.word 0x7ff0000000000000#64))))
      (.ite (v# 1) (v# 6) (.ofBits64 (.word 0#64))))
  (.note (.rem "x = +-inf: 0 for n < 0, else infinity; the sign of x for odd n") <|
   .ite (.eq (v# 3) (.word 0x7ff0000000000000#64))
    (.ite (v# 2)
      (.ite (v# 1) (.ofBits64 (v# 0)) (.ofBits64 (.word 0#64)))
      (.ite (v# 1) (v# 6) (.ofBits64 (.word 0x7ff0000000000000#64))))
  (.note (.rem "Otherwise |x|^n from the core, with the sign of x for odd n") <|
   .ofBits64 (.or (mag (v# 3) (v# 5)) (.ite (v# 1) (v# 0) (.word 0#64))))))))))))

/-! ## The programs compute the models -/

/-- The core's model, for the shell. -/
abbrev PnMagOK (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64)
    (magF : BitVec 64 → BitVec 64 → BitVec 64) : Prop :=
  ∀ {Γ' : List Ty} (ax : Exp Γ' .u64) (n : Exp Γ' .u64) (ρ : Env Γ'),
    (mag ax n).evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      magF (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
        (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)

set_option maxRecDepth 100000 in
private theorem pnMagIR_eval (L : L64Words) (E : E64Words) (ax n : BitVec 64) :
    (pnMagIR nf L E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ax .nil)) =
      pnMagWord nf L E ax n := by
  simp only [pnMagIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdEKIR_eval, ite_self, pdTPIR_eval, pdMAIR_eval]
  rfl

private theorem pnMagWIR_eval (L : L64Words) (E : E64Words) (ax n : BitVec 64) :
    (pnMagWIR nf L E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ax .nil)) =
      pnMagW nf L E ax n := by
  simp only [pnMagWIR, Exp.evalP, pnMagIR_eval]
  rfl

theorem pnCallIR_ok (name : String) (L : L64Words) (E : E64Words) :
    PnMagOK (fun ax n => pnCallIR nf name L E ax n) (pnMagW nf L E) := by
  intro Γ' ax n ρ
  unfold pnCallIR
  rw [show ∀ (B : Exp [.u64, .u64] .u64),
      (Exp.call (ps := [.u64, .u64]) (params := ["ax", "n"]) name .hot B
          (.tcons ax (.tcons n .tnil))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      B.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (.cons (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil)) from fun _ => rfl,
    pnMagWIR_eval]

theorem pownIR_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64}
    {magF : BitVec 64 → BitVec 64 → BitVec 64} (hm : PnMagOK mag magF) (x : Binary64) (n : BitVec 64) :
    (pownIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pownG magF x n := by
  simp only [pownIR, Exp.evalP, Env.get, hm]
  rfl

end Mathri.Pow
