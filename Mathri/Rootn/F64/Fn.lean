/-
The binary64 `rootn`: the Lean models and the programs of its core (`rtMagWord`, `rtMagIR`) on the
magnitude word `ax` of `x` and the word `n`, and of its shell (`rootnG`, `rootnIR`).

The core is `pown`'s (`Mathri.Pow.pnMag`) with the exponent `log2|x|/n` in place of `n·log2|x|`:
with `hn + ln ≈ log2|x|` and `n = nh + nl` (`nh = RN(n)`, `nl` exact, `Mathri.Pow.pnNl`),

    th = hn/nh
    p  = th·nh,  e = th·nh - p          (`pdTP`: by FMA, or Dekker's product)
    tl = (((hn - p) - e) + (ln - th·nl))/nh

so that `th + tl` is `(hn + ln)/n` but for the roundings of the remainder (`Mathri.Rootn.rt_t`).
The power of two `2^(th + tl)` is `pown`'s (`Mathri.Pow.pdScale`), with its tests on `th`: the
result leaves the normal range only for `n = -1`.

The shell (`rootnG`), F.10.4.8, as `Mathri.Rootn.rootnfG`.
-/
module

public import Mathri.Pow.F64.FnN

@[expose] public section

namespace Mathri.Rootn

variable {nf : Bool}

open Mathri.Pow
open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (l64KerN l64KerNIR l64KerNIR_eval L64Words wMinN w1076 w1024 w2p52)
open Mathri.Exp2 (E64Words wM64)

/-! ## The models -/

/-- `th = hn/nh`. -/
def rtTh (nf : Bool) (L : L64Words) (ax : BitVec 64) (nh : Binary64) : Binary64 := pdHn nf L ax / nh

/-- `tl = (((hn - p) - e) + (ln - th·nl))/nh`, `p = th·nh`, `e = th·nh - p`. -/
def rtTl (nf : Bool) (L : L64Words) (ax : BitVec 64) (nh nl : Binary64) : Binary64 :=
  (((pdHn nf L ax - rtTh nf L ax nh * nh) - pdTP nf (rtTh nf L ax nh) nh (rtTh nf L ax nh * nh)) +
    (pdLn nf L ax - rtTh nf L ax nh * nl)) / nh

/-- **The core of `rootn`**: `|x|^(1/(nh + nl))`, for the magnitude word `ax` of a finite nonzero `x`. -/
def rtMag (nf : Bool) (L : L64Words) (E : E64Words) (ax : BitVec 64) (nh nl : Binary64) : Binary64 :=
  if decide (rtTh nf L ax nh < d64 w1024q) then
    (if decide (d64 wM1075 < rtTh nf L ax nh) then pdScale nf E (rtTh nf L ax nh) (rtTl nf L ax nh nl)
      else ofW64 0#64)
  else ofW64 0x7ff0000000000000#64

/-- `rtMag` on words, step by step as its program (`rtMagIR`). -/
def rtMagWord (nf : Bool) (L : L64Words) (E : E64Words) (ax n : BitVec 64) : BitVec 64 :=
  let a := if decide (ax.toNat < wMinN.toNat) then d64 w1076 else d64 w1024
  let x' := if decide (ax.toNat < wMinN.toNat) then ofW64 ax * d64 w2p52 else ofW64 ax
  let r := l64KerN nf L x' a
  let hn := r.1 + r.2
  let ln := (r.1 - hn) + r.2
  let nh := cvt64F n
  let nl := pnNl n
  let th := hn / nh
  let p := th * nh
  let tl := (((hn - p) - pdTP nf th nh p) + (ln - th * nl)) / nh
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

/-- **The core's word**: `|x|^(1/n)`, below `2^63`. -/
def rtMagW (nf : Bool) (L : L64Words) (E : E64Words) (ax n : BitVec 64) : BitVec 64 :=
  rtMagWord nf L E ax n &&& 0x7fffffffffffffff#64

/-- `rootn(x, n)` around the core `mag ax n`. -/
def rootnG (mag : BitVec 64 → BitVec 64 → BitVec 64) (x : Binary64) (n : BitVec 64) : Binary64 :=
  let ux := word64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if decide (n = 0#64) then ofW64 0x7ff8000000000000#64
  else if decide ((0x7ff0000000000000#64).toNat < ax.toNat) then ofW64 0x7ff8000000000000#64
  else
    let nneg := decide ((0x7fffffffffffffff#64).toNat < n.toNat)
    let odd := decide ((n &&& 1#64) = 1#64)
    let sx := ux &&& 0x8000000000000000#64
    let rest := if decide (ax = 0x7ff0000000000000#64) then (if nneg then ofW64 sx else x)
      else ofW64 (mag ax n ||| sx)
    if decide (ax.toNat < (1#64).toNat) then
      (if nneg then (if odd then ofW64 (sx ||| 0x7ff0000000000000#64) else ofW64 0x7ff0000000000000#64)
        else (if odd then x else ofW64 0#64))
    else if odd then rest
    else if decide (sx = 0x8000000000000000#64) then ofW64 0x7ff8000000000000#64
    else rest

/-! ## The programs -/

/-- The core, context `[n, ax]`. -/
def rtMagIR (nf : Bool) (L : L64Words) (E : E64Words) : Exp [.u64, .u64] .u64 :=
  -- a: [n, ax]
  .note (.rem "rootn core: |x|^(1/n) = 2^(th + tl), th + tl = log2|x|/n in double-double") <|
  .note (.rem "ax = bits of |x|, n != 0") <|
  .note (.rem "Subnormal |x| is scaled by 2^52; a is the matching exponent offset") <|
  .let_ "a" (.ite (.ult (v# 1) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  -- x': [a, n, ax]
  (.let_ "xp" (.ite (.ult (v# 2) (.word wMinN)) (.mul64 (.ofBits64 (v# 2)) (.f64 w2p52)) (.ofBits64 (v# 2)))
  -- [x', a, n, ax]
  (.unpack (names := ["h", "l"]) (l64KerNIR nf L)
  -- hn: [l, h, x', a, n, ax]
  (.note (.rem "hn + ln ~ log2|x|")
  (.let_ "hn" (.add64 (v# 1) (v# 0))
  -- ln: [hn, l, h, x', a, n, ax]
  (.let_ "ln" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
  -- nh: [ln, hn, l, h, x', a, n, ax]
  (.note (.rem "\nn = nh + nl: nh = (double)n rounded, nl the exact rest (0 if |n| < 2^53)")
  (.let_ "nh" (.cvt64 (v# 6))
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
  -- th: [nl, be, u, nh, ln, hn, …]
  (.note (.rem "\nth = hn/nh, tl = its error: ((hn - th*nh) + ln - th*nl)/nh")
  (.let_ "th" (.div64 (v# 5) (v# 3))
  -- p: [th, nl, be, u, nh, ln, hn, …]
  (.let_ "p" (.mul64 (v# 0) (v# 4))
  -- tl: [p, th, nl, be, u, nh, ln, hn, …]
  (.let_ "tl" (.div64 (.add64 (.sub64 (.sub64 (v# 7) (v# 0)) (pdTPIR nf (v# 1) (v# 5) (v# 0)))
      (.sub64 (v# 6) (.mul64 (v# 1) (v# 2)))) (v# 5))
  -- [tl, p, th, …]: th, then tl again, as `pnMagIR`'s `[tl, th, …]`
  (.let_ "th" (v# 2)
  (.let_ "tl" (v# 1)
  -- [tl, th, tl, p, th, …]
  (.note (.rem "\n2^(th + tl) unless th is out of range (only n = -1 leaves the normal range)")
  (.ite (.lt64 (v# 1) (.f64 w1024q))
    (.ite (.lt64 (.f64 wM1075) (v# 1))
      -- [th, tl, th, …], then the kernel: [sb, fl, th', th, tl, th, …]
      (.let_ "" (v# 1)
      (.note (.rem "Kernel of exp2 on th: table word thp with its correction fl, and the bits sb")
      (.unpack (names := ["thp", "fl", "sb"]) (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, …]
      (.let_ "flp" (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- W: [fl', sb, fl, th', th, tl, …]
      (.let_ "W" (.iadd (.bits64 (.add64 (v# 3) (v# 0))) (.shl (.shr (v# 1) 12) 52))
      -- [W, fl', sb, fl, th', th, tl, …]
      (.note (.rem "Apply the exponent; near the ends of the range scale in two steps")
      (.ite (.lt64 (v# 5) (.f64 wM1020))
        (.let_ "r" (.mul64 (.ofBits64 (.iadd (v# 0) (.word 0x0400000000000000#64))) (.f64 wM64))
          -- a result below `2^-1022` raises underflow (its operations may be exact)
          (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wMinN))
            (.flag .underflow (.f64 1) (.bits64 (v# 0))) (.bits64 (v# 0))))
        (.ite (.lt64 (v# 5) (.f64 w1022)) (v# 0)
          (.bits64 (.mul64 (.ofBits64 (.iadd (v# 0) (.word 0xfff0000000000000#64)))
            (.f64 wTwo64)))))))))))
      (.flag .underflow (.f64 1) (.word 0#64)))
    (.flag .overflow (.f64 0x7fe0000000000000) (.word 0x7ff0000000000000#64))))))))))))))))))))

/-- The whole core, context `[n, ax]`. -/
def rtMagWIR (nf : Bool) (L : L64Words) (E : E64Words) : Exp [.u64, .u64] .u64 :=
  .and (rtMagIR nf L E) (.word 0x7fffffffffffffff#64)

/-- The call of the core on `(ax, n)`, as the C function `name`. -/
def rtCallIR (nf : Bool) (name : String) (L : L64Words) (E : E64Words) {Γ : List Ty} (ax : Exp Γ .u64)
    (n : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64]) (params := ["ax", "n"]) name .hot (rtMagWIR nf L E) (.tcons ax
    (.tcons n .tnil))

/-- The rest of the shell, in the context `[sx, odd, nneg, ax, ux, n, x]`. -/
def rootnRestIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64) :
    Exp [.u64, .bool, .bool, .u64, .u64, .u64, .f64] .f64 :=
  .ite (.eq (v# 3) (.word 0x7ff0000000000000#64)) (.ite (v# 2) (.ofBits64 (v# 0)) (v# 6))
    (.ofBits64 (.or (mag (v# 3) (v# 5)) (v# 0)))

/-- `rootn`, in the context `[n, x]`. -/
def rootnIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64) :
    Exp [.u64, .f64] .f64 :=
  -- ux: [n, x]; ax: [ux, n, x]
  .note (.rem "rootn(x, n) with all special cases; the core computes |x|^(1/n) for finite") <|
  .note (.rem "|x| > 0") <|
  .let_ "ux" (.bits64 (v# 1))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  -- [ax, ux, n, x]
  (.ite (.eq (v# 2) (.word 0#64)) (.flag .invalid (v# 3) (.ofBits64 (.word 0x7ff8000000000000#64)))
  (.ite (.ult (.word 0x7ff0000000000000#64) (v# 0)) (.ofBits64 (.word 0x7ff8000000000000#64))
  -- nneg: [ax, ux, n, x]; odd: [nneg, …]; sx: [odd, nneg, …]
  (.note (.rem "n != 0 and x not a NaN: sign of n, parity of n, sign of x")
  (.let_ "nneg" (.ult (.word 0x7fffffffffffffff#64) (v# 2))
  (.let_ "odd" (.eq (.and (v# 3) (.word 1#64)) (.word 1#64))
  (.let_ "sx" (.and (v# 3) (.word 0x8000000000000000#64))
  -- [sx, odd, nneg, ax, ux, n, x]
  (.note (.rem "x = +-0")
  (.ite (.ult (v# 3) (.word 1#64))
    (.ite (v# 2)
      (.flag .divByZero (v# 6)
        (.ite (v# 1) (.ofBits64 (.or (v# 0) (.word 0x7ff0000000000000#64)))
          (.ofBits64 (.word 0x7ff0000000000000#64))))
      (.ite (v# 1) (v# 6) (.ofBits64 (.word 0#64))))
  (.note (.rem "odd n keeps the sign of x; even n rejects x < 0")
  (.ite (v# 1) (rootnRestIR mag)
  (.ite (.eq (v# 0) (.word 0x8000000000000000#64)) (.flag .invalid (v# 6) (.ofBits64 (.word 0x7ff8000000000000#64)))
    (rootnRestIR mag)))))))))))))

/-! ## The programs compute the models -/

set_option maxRecDepth 100000 in
private theorem rtMagIR_eval (L : L64Words) (E : E64Words) (ax n : BitVec 64) :
    (rtMagIR nf L E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ax .nil)) =
      rtMagWord nf L E ax n := by
  simp only [rtMagIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdEKIR_eval, ite_self, pdTPIR_eval, pdMAIR_eval]
  rfl

private theorem rtMagWIR_eval (L : L64Words) (E : E64Words) (ax n : BitVec 64) :
    (rtMagWIR nf L E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons ax .nil)) =
      rtMagW nf L E ax n := by
  simp only [rtMagWIR, Exp.evalP, rtMagIR_eval]
  rfl

theorem rtCallIR_ok (nf : Bool) (name : String) (L : L64Words) (E : E64Words) :
    PnMagOK (fun ax n => rtCallIR nf name L E ax n) (rtMagW nf L E) := by
  intro Γ' ax n ρ
  unfold rtCallIR
  rw [show ∀ (B : Exp [.u64, .u64] .u64),
      (Exp.call (ps := [.u64, .u64]) (params := ["ax", "n"]) name .hot B (.tcons ax (.tcons n
        .tnil))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      B.evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons (n.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ)
          (.cons (ax.evalP (fun w => ExecFloat.Binary.ofNatBits w) ρ) .nil)) from fun _ => rfl,
    rtMagWIR_eval]

theorem rootnIR_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64}
    {magF : BitVec 64 → BitVec 64 → BitVec 64} (hm : PnMagOK mag magF) (x : Binary64) (n : BitVec 64) :
    (rootnIR mag).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      rootnG magF x n := by
  simp only [rootnIR, rootnRestIR, Exp.evalP, Env.get, hm]
  rfl

end Mathri.Rootn
