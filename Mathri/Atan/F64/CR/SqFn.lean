/-
The binary64 `asin_cr`, `acos_cr`, `asin_in`, `acos_in` fast paths on the square-root reduction,
both with FMA (`fm = true`) and without (`fm = false`), as Lean models and MathriIR programs,
together with their `evalP` equivalence theorems.

With `a = |x|`:
* `a < 1/2`: `w = RN(a²)`, `wl = TwoProd_err(a, a, w)`, `ku = ±a`, `kl = 0`, `C = 0` or `π/2`.
* `a ≥ 1/2`: `w = (1 - a)·1/2` (exact), `wl = 0`, `zh = RN(√w)`, `q = RN(1/w)`,
  `d = w - zh²` (exact), `ku = ±2·zh`, `kl = ±d·(zh·q)`, `C = 0`, `π/2` or `π`.

A single shared branchless tail `sqCrTail` computes `(H, L)` around `C + K·arcsin z` using the
degree-17 minimax polynomial `Mathri.Atan.F64.CR.SqData` (double-double leading terms `c₀, c₁, c₂, c₃`,
Estrin binary64 tail `c₄ … c₁₇`, and degree-5 derivative correction `wl·Q(w)`). Being branchless,
the same fast path serves both scalar and SPMD versions.
-/
module

public import Mathri.Atan.F64.CR.FnRun
public import Mathri.Atan.F64.CR.SqData
public import Mathri.Atan.F64.IN.FnAsin
public import Mathri.Atan.F64.P0.SqFn
public import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats Mathri.Atan.F64.CR.SqData

/-! ## FMA / NoFma primitives -/

/-- `fma a b c` with FMA, `RN(RN(a·b) + c)` without. -/
def sqCrMA (fm : Bool) (a b c : Binary64) : Binary64 :=
  if fm then ExecFloat.Binary.fma a b c else a * b + c

/-- Exact product error `a·b - p` for `p = RN(a·b)`: `fma a b (-p)` with FMA, Dekker `dkP` without. -/
def sqCrTP (fm : Bool) (a b p : Binary64) : Binary64 :=
  if fm then ExecFloat.Binary.fma a b (-p) else dkP a b p

/-- Residual `w - zh²`: `fma (-zh) zh w` with FMA, `(w - zh²) - dkP zh zh (zh²)` without. -/
def sqCrRes (fm : Bool) (w zh : Binary64) : Binary64 :=
  if fm then ExecFloat.Binary.fma (-zh) zh w
  else
    let z2 := zh * zh
    (w - z2) - dkP zh zh z2

section
variable {Γ : List Ty}

def sqCrMAIR (fm : Bool) (a b c : Exp Γ .f64) : Exp Γ .f64 :=
  if fm then .fma64 a b c else .add64 (.mul64 a b) c

def sqCrTPIR (fm : Bool) (a b p : Exp Γ .f64) : Exp Γ .f64 :=
  if fm then .fma64 a b (.neg64 p) else dkPCall a b p

def sqCrResIR (fm : Bool) (w zh : Exp Γ .f64) : Exp Γ .f64 :=
  if fm then .fma64 (.neg64 zh) zh w
  else
    .unpack (names := ["w", "zh"]) (ts := [.f64, .f64]) (.tcons w (.tcons zh .tnil))
      (.let_ "z2" (.mul64 (v# 0) (v# 0))
        (.sub64 (.sub64 (v# 2) (v# 0)) (dkPCall (v# 1) (v# 1) (v# 0))))

end

/-! ## Lean models -/

/-- The Estrin binary64 tail `c₄ + w·(c₅ + c₆·w + … + c₁₇·w¹²)` on `w`, `w2h`, `w4`, `w8`. -/
def sqCrTail4 (fm : Bool) (w w2h w4 w8 : Binary64) : Binary64 :=
  let p0 := sqCrMA fm w (d64 wC6) (d64 wC5)
  let p1 := sqCrMA fm w (d64 wC8) (d64 wC7)
  let p2 := sqCrMA fm w (d64 wC10) (d64 wC9)
  let p3 := sqCrMA fm w (d64 wC12) (d64 wC11)
  let p4 := sqCrMA fm w (d64 wC14) (d64 wC13)
  let p5 := sqCrMA fm w (d64 wC16) (d64 wC15)
  let q0 := sqCrMA fm w2h p1 p0
  let q1 := sqCrMA fm w2h p3 p2
  let q2 := sqCrMA fm w2h p5 p4
  let r0 := sqCrMA fm w4 q1 q0
  let r1 := sqCrMA fm w4 (d64 wC17) q2
  let tail5 := sqCrMA fm w8 r1 r0
  sqCrMA fm w tail5 (d64 wC4)

/-- The degree-5 derivative polynomial `Q(w)` for the `wl` correction when `a < 1/2`. -/
def sqCrQEval (fm : Bool) (w w2h w4 : Binary64) : Binary64 :=
  let s0 := sqCrMA fm w (d64 wQ1) (d64 wQ0)
  let s1 := sqCrMA fm w (d64 wQ3) (d64 wQ2)
  let s2 := sqCrMA fm w (d64 wQ5) (d64 wQ4)
  sqCrMA fm w4 s2 (sqCrMA fm w2h s1 s0)

/-- The polynomial `P(w)` as a double-double `(ph, pl)` (`ph` from `c₀..c₃`, `pl` carries the
double-double tails plus `w⁴·tail4(w)`). -/
def sqCrPoly (fm : Bool) (w : Binary64) : Binary64 × Binary64 :=
  let w2h := w * w
  let w2l := sqCrTP fm w w w2h
  let w4 := w2h * w2h
  let w8 := w4 * w4
  let tail4 := sqCrTail4 fm w w2h w4 w8
  let t1h := w * d64 wC1h
  let t1l := sqCrTP fm w (d64 wC1h) t1h + w * d64 wC1l
  let wc3 := w * d64 wC3
  let wc3l := sqCrTP fm w (d64 wC3) wc3
  let u2h := d64 wC2h + wc3
  let u2l := ((d64 wC2h - u2h) + wc3) + (d64 wC2l + wc3l)
  let t2h := w2h * u2h
  let t2l := (sqCrTP fm w2h u2h t2h + w2h * u2l) + w2l * u2h
  let p01h := d64 wC0h + t1h
  let p01e := (d64 wC0h - p01h) + t1h
  let p012h := p01h + t2h
  let p012e := (p01h - p012h) + t2h
  let w4t4 := w4 * tail4
  let ph := p012h + w4t4
  let pe := (p012h - ph) + w4t4
  let pl := pe + (((d64 wC0l + t1l) + p01e) + (t2l + p012e))
  (ph, pl)

/-- The unified double-double tail `(H, L)` around `C + K·arcsin z`. -/
def sqCrTail (fm : Bool) (w wl ku kl ch cl : Binary64) : Binary64 × Binary64 :=
  let w2h := w * w
  let w4 := w2h * w2h
  let pp := sqCrPoly fm w
  let qd := sqCrQEval fm w w2h w4
  let mw := ku * w
  let mwl := sqCrTP fm ku w mw + kl * w
  let prodh := mw * pp.1
  let prodl := sqCrTP fm mw pp.1 prodh + sqCrMA fm mw pp.2 (mwl * pp.1)
  let s0 := ch + ku
  let e0 := (ch - s0) + ku
  let H := s0 + prodh
  let e1 := (s0 - H) + prodh
  let L := e1 + (prodl + ((cl + kl) + (e0 + (ku * wl) * qd)))
  (H, L)

/-- Fast path of `arcsin a` for `2^-26 ≤ a < 1`, returning `(H, L)`. -/
def sqAsinCRF (fm : Bool) (a : Binary64) : Binary64 × Binary64 :=
  let lo := decide ((bits64 a).toNat < (0x3fe0000000000000#64).toNat)
  let wA := a * a
  let wB := (d64 wOne64 - a) * d64 wHalf64
  let w := if lo = true then wA else wB
  let wlA := sqCrTP fm a a wA
  let wl := if lo = true then wlA else d64 wZero64
  let zh := ExecFloat.Binary.sqrt w
  let q := d64 wOne64 / w
  let d := sqCrRes fm w zh
  let klB := -(d * (zh * q))
  let kuB := zh * d64 wMTwo64
  let ku := if lo = true then a else kuB
  let kl := if lo = true then d64 wZero64 else klB
  let ch := if lo = true then d64 wZero64 else d64 wPI2h
  let cl := if lo = true then d64 wZero64 else d64 wPI2l
  sqCrTail fm w wl ku kl ch cl

/-- Fast path of `arccos (±a)` for `2^-55 ≤ a < 1`, returning `(H, L)`. -/
def sqAcosCRF (fm : Bool) (a : Binary64) (neg : Bool) : Binary64 × Binary64 :=
  let lo := decide ((bits64 a).toNat < (0x3fe0000000000000#64).toNat)
  let wA := a * a
  let wB := (d64 wOne64 - a) * d64 wHalf64
  let w := if lo = true then wA else wB
  let wlA := sqCrTP fm a a wA
  let wl := if lo = true then wlA else d64 wZero64
  let zh := ExecFloat.Binary.sqrt w
  let q := d64 wOne64 / w
  let d := sqCrRes fm w zh
  let klP := d * (zh * q)
  let klN := -klP
  let z2 := zh * d64 wTwo64
  let nz2 := -z2
  let na := -a
  let kuA := if neg = true then a else na
  let kuB := if neg = true then nz2 else z2
  let ku := if lo = true then kuA else kuB
  let klB := if neg = true then klN else klP
  let kl := if lo = true then d64 wZero64 else klB
  let chB := if neg = true then d64 wPIh else d64 wZero64
  let ch := if lo = true then d64 wPI2h else chB
  let clB := if neg = true then d64 wPIl else d64 wZero64
  let cl := if lo = true then d64 wPI2l else clB
  sqCrTail fm w wl ku kl ch cl

/-- `asin_cr` on the square-root fast path, around `acc`. -/
def asin64SqCRF (fm : Bool) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3e50000000000000 then x
    else a64Sel (sqAsinCRF fm (d64 (absW x).toNat)) acc x true
  else if (absW x).toNat < wOne64 + 1 then a64Sgn (d64 wPI2h) x
  else d64 wNaN64

/-- `acos_cr` on the square-root fast path, around `acc`. -/
def acos64SqCRF (fm : Bool) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3c80000000000000 then d64 wPI2h
    else a64Sel (sqAcosCRF fm (d64 (absW x).toNat) (!decide ((bits64 x).toNat < 2 ^ 63))) acc x false
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then d64 wZero64 else d64 wPIh
  else d64 wNaN64

/-- `asin_in` main path on the square-root fast path. -/
def asin64SqInMainF (fm : Bool) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 × BitVec 64 :=
  arc64InSel (arcSgnPair (sqAsinCRF fm (d64 (absW x).toNat)) x) (acc (bits64 x))

/-- `asin_in` on the square-root fast path, around `acc`. -/
def asin64SqInF (fm : Bool) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3e50000000000000 then endsSF x (bits64 x)
    else endsSF (asin64SqInMainF fm acc x).1 (asin64SqInMainF fm acc x).2
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then (d64 wPI2h, d64 wPI2hU) else (d64 wNPI2hU, d64 wNPI2h)
  else (d64 wNaN64, d64 wNaN64)

/-- `acos_in` main path on the square-root fast path. -/
def acos64SqInMainF (fm : Bool) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 × BitVec 64 :=
  arc64InSel (sqAcosCRF fm (d64 (absW x).toNat) (!decide ((bits64 x).toNat < 2 ^ 63))) (acc (bits64 x))

/-- `acos_in` on the square-root fast path, around `acc`. -/
def acos64SqInF (fm : Bool) (acc : BitVec 64 → Binary64) (x : Binary64) : Binary64 × Binary64 :=
  if (absW x).toNat < wOne64 then
    if (absW x).toNat < 0x3c80000000000000 then (d64 wPI2h, d64 wPI2hU)
    else endsSF (acos64SqInMainF fm acc x).1 (acos64SqInMainF fm acc x).2
  else if (absW x).toNat < wOne64 + 1 then
    if (bits64 x).toNat < 2 ^ 63 then (d64 wZero64, d64 wZero64) else (d64 wPIh, d64 wPIhU)
  else (d64 wNaN64, d64 wNaN64)

/-! ## MathriIR programs -/

/-- `sqCrPoly`, on `[w]`. -/
def sqCrPolyB (fm : Bool) : Exp [.f64] (.tup [.f64, .f64]) :=
  -- [w2h, w]
  .note (.rem "P(w), minimax polynomial of arcsin(sqrt w)/sqrt w, as ph + pl; w^2 = w2h + w2l.") <|
  .let_ "w2h" (.mul64 (v# 0) (v# 0))
  -- [w2l, w2h, w]
  (.let_ "w2l" (sqCrTPIR fm (v# 1) (v# 1) (v# 0))
  -- [w4, w2l, w2h, w]
  (.let_ "w4" (.mul64 (v# 1) (v# 1))
  -- [w8, w4, w2l, w2h, w]
  (.let_ "w8" (.mul64 (v# 0) (v# 0))
  -- tail5: [p0..p5]
  (.note (.rem "tail4 = c4 + w*(c5 + c6 w + ... + c17 w^12) in binary64, by Estrin's scheme.") <|
  .let_ "p0" (sqCrMAIR fm (v# 4) (.f64 wC6) (.f64 wC5))
  (.let_ "p1" (sqCrMAIR fm (v# 5) (.f64 wC8) (.f64 wC7))
  (.let_ "p2" (sqCrMAIR fm (v# 6) (.f64 wC10) (.f64 wC9))
  (.let_ "p3" (sqCrMAIR fm (v# 7) (.f64 wC12) (.f64 wC11))
  (.let_ "p4" (sqCrMAIR fm (v# 8) (.f64 wC14) (.f64 wC13))
  (.let_ "p5" (sqCrMAIR fm (v# 9) (.f64 wC16) (.f64 wC15))
  -- [q0, p5..p0, w8 (7), w4 (8), w2l (9), w2h (10), w (11)]
  (.let_ "q0" (sqCrMAIR fm (v# 9) (v# 4) (v# 5))
  -- [q1, q0, p5..p0, w8 (8), w4 (9), w2l (10), w2h (11), w (12)]
  (.let_ "q1" (sqCrMAIR fm (v# 10) (v# 3) (v# 4))
  -- [q2, q1, q0, p5..p0, w8 (9), w4 (10), w2l (11), w2h (12), w (13)]
  (.let_ "q2" (sqCrMAIR fm (v# 11) (v# 2) (v# 3))
  -- [r0, q2, q1, q0, p5..p0, w8 (10), w4 (11), w2l (12), w2h (13), w (14)]
  (.let_ "r0" (sqCrMAIR fm (v# 10) (v# 1) (v# 2))
  -- [r1, r0, q2, q1, q0, p5..p0, w8 (11), w4 (12), w2l (13), w2h (14), w (15)]
  (.let_ "r1" (sqCrMAIR fm (v# 11) (.f64 wC17) (v# 1))
  -- [tail5, r1, r0, q2, q1, q0, p5..p0, w8 (12), w4 (13), w2l (14), w2h (15), w (16)]
  (.let_ "tail5" (sqCrMAIR fm (v# 11) (v# 0) (v# 1))
  -- [tail4, tail5, r1, r0, q2, q1, q0, p5..p0, w8 (13), w4 (14), w2l (15), w2h (16), w (17)]
  (.let_ "tail4" (sqCrMAIR fm (v# 16) (v# 0) (.f64 wC4))
  -- [t1h, tail4, ..., w4 (15), w2l (16), w2h (17), w (18)]
  (.note (.rem "Leading terms c0 + c1 w + c2 w^2 + c3 w^3 in double-double, then add w^4*tail4.") <|
  .let_ "t1h" (.mul64 (v# 17) (.f64 wC1h))
  -- [t1l, t1h, tail4, ..., w4 (16), w2l (17), w2h (18), w (19)]
  (.let_ "t1l" (.add64 (sqCrTPIR fm (v# 18) (.f64 wC1h) (v# 0)) (.mul64 (v# 18) (.f64 wC1l)))
  -- [wc3, t1l, t1h, tail4, ..., w4 (17), w2l (18), w2h (19), w (20)]
  (.let_ "wc3" (.mul64 (v# 19) (.f64 wC3))
  -- [wc3l, wc3, t1l, t1h, tail4, ..., w4 (18), w2l (19), w2h (20), w (21)]
  (.let_ "wc3l" (sqCrTPIR fm (v# 20) (.f64 wC3) (v# 0))
  -- [u2h, wc3l, wc3, t1l, t1h, tail4, ..., w4 (19), w2l (20), w2h (21), w (22)]
  (.let_ "u2h" (.add64 (.f64 wC2h) (v# 1))
  -- [u2l, u2h, wc3l, wc3, t1l, t1h, tail4, ..., w4 (20), w2l (21), w2h (22), w (23)]
  (.let_ "u2l" (.add64 (.add64 (.sub64 (.f64 wC2h) (v# 0)) (v# 2)) (.add64 (.f64 wC2l) (v# 1)))
  -- [t2h, u2l, u2h, wc3l, wc3, t1l, t1h, tail4, ..., w4 (21), w2l (22), w2h (23), w (24)]
  (.let_ "t2h" (.mul64 (v# 22) (v# 1))
  -- [t2l, t2h, u2l, u2h, wc3l, wc3, t1l, t1h, tail4, ..., w4 (22), w2l (23), w2h (24), w (25)]
  (.let_ "t2l" (.add64 (.add64 (sqCrTPIR fm (v# 23) (v# 2) (v# 0)) (.mul64 (v# 23) (v# 1)))
      (.mul64 (v# 22) (v# 2)))
  -- [p01h, t2l, t2h, u2l, u2h, wc3l, wc3, t1l, t1h, tail4, ..., w4 (23), w2l (24), w2h (25), w (26)]
  (.let_ "p01h" (.add64 (.f64 wC0h) (v# 7))
  -- [p01e, p01h, t2l, t2h, u2l, u2h, wc3l, wc3, t1l, t1h, tail4, ..., w4 (24)]
  (.let_ "p01e" (.add64 (.sub64 (.f64 wC0h) (v# 0)) (v# 8))
  -- [p012h, p01e, p01h, t2l, t2h, u2l, u2h, wc3l, wc3, t1l, t1h, tail4, ..., w4 (25)]
  (.let_ "p012h" (.add64 (v# 1) (v# 3))
  -- [p012e, p012h, p01e, p01h, t2l, t2h, u2l, u2h, wc3l, wc3, t1l, t1h, tail4 (12), ..., w4 (26)]
  (.let_ "p012e" (.add64 (.sub64 (v# 2) (v# 0)) (v# 4))
  -- [w4t4, p012e, p012h, p01e, p01h, t2l, t2h, u2l, u2h, wc3l, wc3, t1l, t1h, tail4 (13), ..., w4 (27)]
  (.let_ "w4t4" (.mul64 (v# 26) (v# 12))
  -- [ph, w4t4, p012e, p012h, p01e, p01h, t2l, t2h, u2l, u2h, wc3l, wc3, t1l, t1h, tail4]
  (.let_ "ph" (.add64 (v# 2) (v# 0))
  -- [pe, ph, w4t4, p012e, p012h, p01e, p01h, t2l, t2h, u2l, u2h, wc3l, wc3, t1l, t1h]
  (.let_ "pe" (.add64 (.sub64 (v# 3) (v# 0)) (v# 1))
  (.tcons (v# 1)
    (.tcons (.add64 (v# 0) (.add64 (.add64 (.add64 (.f64 wC0l) (v# 13)) (v# 5))
        (.add64 (v# 7) (v# 3)))) .tnil)))))))))))))))))))))))))))))))))

/-- `sqCrTail`, on `[cl, ch, kl, ku, wl, w]`. -/
def sqCrTailB (fm : Bool) : Exp [.f64, .f64, .f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  -- [w2h, cl, ch, kl, ku, wl, w]
  .note (.rem "H + L = C + K*arcsin z, K z = (ku + kl)*(1 + w*P(w)), w = z^2, C = ch + cl.") <|
  .let_ "w2h" (.mul64 (v# 5) (v# 5))
  -- [w4, w2h, cl, ch, kl, ku, wl, w]
  (.let_ "w4" (.mul64 (v# 0) (v# 0))
  -- [pl, ph, w4, w2h, cl, ch, kl, ku, wl, w]
  (.unpack (names := ["ph", "pl"]) (.call (ps := [.f64]) (params := ["w"])
      (if fm then "sq_cr_poly_fma" else "sq_cr_poly") .hot
      (sqCrPolyB fm) (.tcons (v# 7) .tnil))
  -- [qd, pl, ph, w4, w2h, cl, ch, kl, ku, wl, w]
  (.note (.rem "qd: degree-5 polynomial for the first-order effect of the low part wl of w.") <|
  .let_ "qd" (sqCrMAIR fm (v# 2) (sqCrMAIR fm (v# 9) (.f64 wQ5) (.f64 wQ4))
      (sqCrMAIR fm (v# 3) (sqCrMAIR fm (v# 9) (.f64 wQ3) (.f64 wQ2))
        (sqCrMAIR fm (v# 9) (.f64 wQ1) (.f64 wQ0))))
  -- [mw, qd, pl, ph, w4, w2h, cl, ch, kl, ku, wl, w]
  (.note (.rem "mw + mwl = ku*w + kl*w; prodh + prodl is that times P.") <|
  .let_ "mw" (.mul64 (v# 8) (v# 10))
  -- [mwl, mw, qd, pl, ph, w4, w2h, cl, ch, kl, ku, wl, w]
  (.let_ "mwl" (.add64 (sqCrTPIR fm (v# 9) (v# 11) (v# 0)) (.mul64 (v# 8) (v# 11)))
  -- [prodh, mwl, mw, qd, pl, ph, w4, w2h, cl, ch, kl, ku, wl, w]
  (.let_ "prodh" (.mul64 (v# 1) (v# 4))
  -- [prodl, prodh, mwl, mw, qd, pl, ph, w4, w2h, cl, ch, kl, ku, wl, w]
  (.let_ "prodl" (.add64 (sqCrTPIR fm (v# 2) (v# 5) (v# 0))
      (sqCrMAIR fm (v# 2) (v# 4) (.mul64 (v# 1) (v# 5))))
  -- [s0, prodl, prodh, mwl, mw, qd, pl, ph, w4, w2h, cl, ch, kl, ku, wl, w]
  (.note (.rem "Add C + K to the product: H = s0 + prodh, errors collected into L.") <|
  .let_ "s0" (.add64 (v# 10) (v# 12))
  -- [e0, s0, prodl, prodh, mwl, mw, qd, pl, ph, w4, w2h, cl, ch, kl, ku, wl, w]
  (.let_ "e0" (.add64 (.sub64 (v# 11) (v# 0)) (v# 13))
  -- [H, e0, s0, prodl, prodh, mwl, mw, qd, pl, ph, w4, w2h, cl, ch, kl, ku, wl, w]
  (.let_ "H" (.add64 (v# 1) (v# 3))
  -- [e1, H, e0, s0, prodl, prodh, mwl, mw, qd, pl, ph, w4, w2h, cl, ch, kl, ku, wl, w]
  (.let_ "e1" (.add64 (.sub64 (v# 2) (v# 0)) (v# 4))
  (.tcons (v# 1)
    (.tcons (.add64 (v# 0) (.add64 (v# 4) (.add64 (.add64 (v# 13) (v# 15))
      (.add64 (v# 2) (.mul64 (.mul64 (v# 16) (v# 17)) (v# 8)))))) .tnil)))))))))))))

section
variable {Γ : List Ty}

/-- Call of `sqCrTail`. -/
def sqCrTailIR (fm : Bool) (w wl ku kl ch cl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64, .f64, .f64])
    (params := ["w", "wl", "ku", "kl", "ch", "cl"])
    (if fm then "sq_cr_tail_fma" else "sq_cr_tail") .hot (sqCrTailB fm)
    (.tcons w (.tcons wl (.tcons ku (.tcons kl (.tcons ch (.tcons cl .tnil))))))

/-- `sqAsinCRF` as IR, on `[a, …]`. -/
def sqAsinCRIR (fm : Bool) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [lo, a]
  .note (.rem "a < 1/2: w = a^2, C = 0; else w = (1-a)/2: arcsin a = pi/2 - 2 arcsin(sqrt w).") <|
  .let_ "lo" (.ult (.bits64 (v# 0)) (.word 0x3fe0000000000000#64))
  -- [wA, lo, a]
  (.let_ "wA" (.mul64 (v# 1) (v# 1))
  -- [wB, wA, lo, a]
  (.let_ "wB" (.mul64 (.sub64 (.f64 wOne64) (v# 2)) (.f64 wHalf64))
  -- [w, wB, wA, lo, a]
  (.let_ "w" (.ite (v# 2) (v# 1) (v# 0))
  -- [wlA, w, wB, wA, lo, a]
  (.let_ "wlA" (sqCrTPIR fm (v# 4) (v# 4) (v# 2))
  -- [wl, wlA, w, wB, wA, lo, a]
  (.let_ "wl" (.ite (v# 4) (v# 0) (.f64 wZero64))
  -- [zh, wl, wlA, w, wB, wA, lo, a]
  (.note (.rem "zh = sqrt w, q = 1/w; d = w - zh^2 gives the low part of z as d*zh*q/2.") <|
  .let_ "zh" (.sqrt64 (v# 2))
  -- [q, zh, wl, wlA, w, wB, wA, lo, a]
  (.let_ "q" (.div64 (.f64 wOne64) (v# 3))
  -- [d, q, zh, wl, wlA, w, wB, wA, lo, a]
  (.let_ "d" (sqCrResIR fm (v# 4) (v# 1))
  -- [klB, d, q, zh, wl, wlA, w, wB, wA, lo, a]
  (.let_ "klB" (.neg64 (.mul64 (v# 0) (.mul64 (v# 2) (v# 1))))
  -- [kuB, klB, d, q, zh, wl, wlA, w, wB, wA, lo, a]
  (.let_ "kuB" (.mul64 (v# 3) (.f64 wMTwo64))
  -- [ku, kuB, klB, d, q, zh, wl, wlA, w, wB, wA, lo, a]
  (.let_ "ku" (.ite (v# 10) (v# 11) (v# 0))
  -- [kl, ku, kuB, klB, d, q, zh, wl, wlA, w, wB, wA, lo, a]
  (.let_ "kl" (.ite (v# 11) (.f64 wZero64) (v# 2))
  -- [ch, kl, ku, kuB, klB, d, q, zh, wl, wlA, w, wB, wA, lo, a]
  (.let_ "ch" (.ite (v# 12) (.f64 wZero64) (.f64 wPI2h))
  -- [cl, ch, kl, ku, kuB, klB, d, q, zh, wl, wlA, w, wB, wA, lo, a]
  (.let_ "cl" (.ite (v# 13) (.f64 wZero64) (.f64 wPI2l))
  (sqCrTailIR fm (v# 11) (v# 9) (v# 3) (v# 2) (v# 1) (v# 0))))))))))))))))

/-- `sqAcosCRF` as IR, on `[a, ux, …]`. -/
def sqAcosCRIR (fm : Bool) : Exp (.f64 :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  -- [neg, a, ux]
  .note (.rem "a < 1/2: pi/2 - arcsin x; else 2 arcsin z or pi - 2 arcsin z, z^2 = (1-a)/2.") <|
  .let_ "neg" (.ult (.word 0x7fffffffffffffff#64) (v# 1))
  -- [lo, neg, a, ux]
  (.let_ "lo" (.ult (.bits64 (v# 1)) (.word 0x3fe0000000000000#64))
  -- [wA, lo, neg, a, ux]
  (.let_ "wA" (.mul64 (v# 2) (v# 2))
  -- [wB, wA, lo, neg, a, ux]
  (.let_ "wB" (.mul64 (.sub64 (.f64 wOne64) (v# 3)) (.f64 wHalf64))
  -- [w, wB, wA, lo, neg, a, ux]
  (.let_ "w" (.ite (v# 2) (v# 1) (v# 0))
  -- [wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "wlA" (sqCrTPIR fm (v# 5) (v# 5) (v# 2))
  -- [wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "wl" (.ite (v# 4) (v# 0) (.f64 wZero64))
  -- [zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.note (.rem "zh = sqrt w, q = 1/w; d = w - zh^2 gives the low part of z as d*zh*q/2.") <|
  .let_ "zh" (.sqrt64 (v# 2))
  -- [q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "q" (.div64 (.f64 wOne64) (v# 3))
  -- [d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "d" (sqCrResIR fm (v# 4) (v# 1))
  -- [klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "klP" (.mul64 (v# 0) (.mul64 (v# 2) (v# 1)))
  -- [klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "klN" (.neg64 (v# 0))
  -- [z2, klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "z2" (.mul64 (v# 4) (.f64 wTwo64))
  -- [nz2, z2, klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "nz2" (.neg64 (v# 0))
  -- [na, nz2, z2, klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "na" (.neg64 (v# 14))
  -- [kuA, na, nz2, z2, klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "kuA" (.ite (v# 14) (v# 15) (v# 0))
  -- [kuB, kuA, na, nz2, z2, klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "kuB" (.ite (v# 15) (v# 2) (v# 3))
  -- [ku, kuB, kuA, na, nz2, z2, klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "ku" (.ite (v# 15) (v# 1) (v# 0))
  -- [klB, ku, kuB, kuA, na, nz2, z2, klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "klB" (.ite (v# 17) (v# 6) (v# 7))
  -- [kl, klB, ku, kuB, kuA, na, nz2, z2, klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "kl" (.ite (v# 17) (.f64 wZero64) (v# 0))
  -- [chB, kl, klB, ku, kuB, kuA, na, nz2, z2, klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "chB" (.ite (v# 19) (.f64 wPIh) (.f64 wZero64))
  -- [ch, chB, kl, klB, ku, kuB, kuA, na, nz2, z2, klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "ch" (.ite (v# 19) (.f64 wPI2h) (v# 0))
  -- [clB, ch, chB, kl, klB, ku, kuB, kuA, na, nz2, z2, klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "clB" (.ite (v# 21) (.f64 wPIl) (.f64 wZero64))
  -- [cl, clB, ch, chB, kl, klB, ku, kuB, kuA, na, nz2, z2, klN, klP, d, q, zh, wl, wlA, w, wB, wA, lo, neg, a, ux]
  (.let_ "cl" (.ite (v# 21) (.f64 wPI2l) (v# 0))
  (sqCrTailIR fm (v# 19) (v# 17) (v# 6) (v# 4) (v# 2) (v# 0)))))))))))))))))))))))))

end

/-- `asin_cr` on the square-root fast path (serves both scalar and SPMD). -/
def asin64SqCRIR (fm : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-26 gives x, |x| = 1 gives +-pi/2, |x| > 1 gives NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3e50000000000000#64)) (.flag .underflow (v# 2) (v# 2))
      (.let_ "ux" (v# 1) (a64SelIR true acc (.let_ "a" (.ofBits64 (v# 1)) (sqAsinCRIR fm)))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64)) (a64SgnIR (.f64 wPI2h) (v# 1))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- `acos_cr` on the square-root fast path (serves both scalar and SPMD). -/
def acos64SqCRIR (fm : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-55 gives pi/2, x = 1 gives 0, x = -1 gives pi, |x| > 1 gives NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3c80000000000000#64)) (.f64 wPI2h)
      (.let_ "ux" (v# 1) (a64SelIR false acc (.let_ "a" (.ofBits64 (v# 1)) (sqAcosCRIR fm)))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wPIh))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- `asin_in` on the square-root fast path. -/
def asin64SqInIR (fm : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Interval asin (both directed roundings): tiny |x|, |x| = 1, NaN apart.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3e50000000000000#64))
      (arcEndsIR (.tcons (v# 2) (.tcons (v# 1) .tnil)))
      (.let_ "ux" (v# 1)
        (arcEndsIR (arc64InSelIR acc (sgnPairIR (.let_ "a" (.ofBits64 (v# 1)) (sqAsinCRIR fm)))))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (arcPairIR (.f64 wPI2h) (.f64 wPI2hU))
        (arcPairIR (.f64 wNPI2hU) (.f64 wNPI2h)))
      (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (arcPairIR (v# 0) (v# 0))))))

/-- `acos_in` on the square-root fast path. -/
def acos64SqInIR (fm : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) :
    Exp [.f64] (.tup [.f64, .f64]) :=
  .note (.rem "Interval acos (both directed roundings): tiny |x|, |x| = 1, NaN apart.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3c80000000000000#64)) (arcPairIR (.f64 wPI2h) (.f64 wPI2hU))
      (.let_ "ux" (v# 1) (arcEndsIR (arc64InSelIR acc (.let_ "a" (.ofBits64 (v# 1)) (sqAcosCRIR fm))))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (arcPairIR (.f64 wZero64) (.f64 wZero64))
        (arcPairIR (.f64 wPIh) (.f64 wPIhU)))
      (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (arcPairIR (v# 0) (v# 0))))))

/-! ## Evaluation theorems -/

section
variable {Γ : List Ty}

private theorem sqCrMAIR_eval (fm : Bool) (a b c : Exp Γ .f64) (ρ : Env Γ) :
    (sqCrMAIR fm a b c).evalP a64Pool ρ =
      sqCrMA fm (a.evalP a64Pool ρ) (b.evalP a64Pool ρ) (c.evalP a64Pool ρ) := by
  cases fm <;> rfl

private theorem sqCrTPIR_eval (fm : Bool) (a b p : Exp Γ .f64) (ρ : Env Γ) :
    (sqCrTPIR fm a b p).evalP a64Pool ρ =
      sqCrTP fm (a.evalP a64Pool ρ) (b.evalP a64Pool ρ) (p.evalP a64Pool ρ) := by
  cases fm
  · exact dkPCall_eval a b p a64Pool ρ
  · rfl

private theorem sqCrResIR_eval (fm : Bool) (w zh : Exp Γ .f64) (ρ : Env Γ) :
    (sqCrResIR fm w zh).evalP a64Pool ρ =
      sqCrRes fm (w.evalP a64Pool ρ) (zh.evalP a64Pool ρ) := by
  cases fm
  · simp only [sqCrResIR, sqCrRes, Bool.false_eq_true, ↓reduceIte, Exp.evalP, Env.get, Env.pushT,
      List.reverseAux, dkPCall_eval]
  · rfl

set_option maxRecDepth 20000 in
private theorem sqCrPolyB_eval (fm : Bool) (w : Binary64) :
    (sqCrPolyB fm).evalP a64Pool (.cons w .nil) = ((sqCrPoly fm w).1, (sqCrPoly fm w).2, ()) := by
  simp only [sqCrPolyB, sqCrPoly, sqCrTail4, Exp.evalP, Env.get, sqCrMAIR_eval, sqCrTPIR_eval]

set_option maxRecDepth 20000 in
private theorem sqCrTailB_eval (fm : Bool) (w wl ku kl ch cl : Binary64) :
    (sqCrTailB fm).evalP a64Pool (.cons cl (.cons ch (.cons kl (.cons ku (.cons wl (.cons w .nil)))))) =
      ((sqCrTail fm w wl ku kl ch cl).1, (sqCrTail fm w wl ku kl ch cl).2, ()) := by
  simp only [sqCrTailB, sqCrTail, sqCrQEval, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    sqCrPolyB_eval, sqCrMAIR_eval, sqCrTPIR_eval]

private theorem sqCrTailIR_eval (fm : Bool) (w wl ku kl ch cl : Exp Γ .f64) (ρ : Env Γ) :
    (sqCrTailIR fm w wl ku kl ch cl).evalP a64Pool ρ =
      ((sqCrTail fm (w.evalP a64Pool ρ) (wl.evalP a64Pool ρ) (ku.evalP a64Pool ρ)
        (kl.evalP a64Pool ρ) (ch.evalP a64Pool ρ) (cl.evalP a64Pool ρ)).1,
       (sqCrTail fm (w.evalP a64Pool ρ) (wl.evalP a64Pool ρ) (ku.evalP a64Pool ρ)
        (kl.evalP a64Pool ρ) (ch.evalP a64Pool ρ) (cl.evalP a64Pool ρ)).2, ()) :=
  sqCrTailB_eval fm _ _ _ _ _ _

set_option maxRecDepth 20000 in
theorem sqAsinCRIR_eval (fm : Bool) (a : Binary64) (ρ : Env Γ) :
    (sqAsinCRIR fm (Γ := Γ)).evalP a64Pool (.cons a ρ) =
      ((sqAsinCRF fm a).1, (sqAsinCRF fm a).2, ()) := by
  simp only [sqAsinCRIR, sqAsinCRF, Exp.evalP, Env.get, sqCrTPIR_eval, sqCrResIR_eval, sqCrTailIR_eval]

private theorem neg_flag_eq (ux : BitVec 64) :
    decide ((0x7fffffffffffffff#64).toNat < ux.toNat) = !decide (ux.toNat < 2 ^ 63) := by
  have h1 : (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 := rfl
  rw [h1]
  by_cases h : ux.toNat < 2 ^ 63
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

set_option maxRecDepth 20000 in
theorem sqAcosCRIR_eval (fm : Bool) (a : Binary64) (ux : BitVec 64) (ρ : Env Γ) :
    (sqAcosCRIR fm (Γ := Γ)).evalP a64Pool (.cons a (.cons ux ρ)) =
      ((sqAcosCRF fm a (!decide (ux.toNat < 2 ^ 63))).1,
       (sqAcosCRF fm a (!decide (ux.toNat < 2 ^ 63))).2, ()) := by
  simp only [sqAcosCRIR, sqAcosCRF, Exp.evalP, Env.get, sqCrTPIR_eval, sqCrResIR_eval,
    sqCrTailIR_eval, neg_flag_eq]

local macro "iteT " h:term : tactic =>
  `(tactic| (refine (a64ite_T _ ?_).trans ?_; exact decide_eq_true $h))

local macro "iteF " h:term : tactic =>
  `(tactic| (refine (a64ite_F _ ?_).trans ?_; exact decide_eq_false $h))

private theorem sqSelIR_eval (sgn : Bool) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF)
    (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) (x : Binary64) (ρ : Env Γ) {H L : Binary64}
    (hk : k.evalP a64Pool (.cons (bits64 x) ρ) = (H, L, ())) :
    (a64SelIR sgn acc k).evalP a64Pool (.cons (bits64 x) ρ) = a64Sel (H, L) accF x sgn := by
  unfold a64SelIR a64Sel a64Ziv
  rw [a64note_eval, a64unpack_eval, hk]
  unfold ArcAccIR at hacc
  by_cases hc : 0 < (bits64 (H + (L - H * d64 wE63A)) ^^^ bits64 (H + (L + H * d64 wE63A))).toNat
  · cases sgn <;> simp only [Exp.evalP, Env.pushT, List.reverseAux, Env.get, hacc,
      show ((0#64 : BitVec 64).toNat < (bits64 (H + (L - H * d64 wE63A)) ^^^
        bits64 (H + (L + H * d64 wE63A))).toNat) from hc, hc, decide_true, ↓reduceIte]
  · cases sgn <;> simp only [Exp.evalP, Env.pushT, List.reverseAux, Env.get, a64SgnIR, a64Sgn,
      show ¬ ((0#64 : BitVec 64).toNat < (bits64 (H + (L - H * d64 wE63A)) ^^^
        bits64 (H + (L + H * d64 wE63A))).toNat) from hc, hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem asin64SqCRIR_run (fm : Bool) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) :
    (⟨name, asin64SqCRIR fm acc⟩ : Fn1D).run = asin64SqCRF fm accF := by
  funext x
  unfold Fn1D.run Exp.eval asin64SqCRIR asin64SqCRF
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3e50000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval]
      exact sqSelIR_eval true hacc _ x _ ((a64let_eval _ _ _ _).trans (sqAsinCRIR_eval fm _ _))
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

theorem acos64SqCRIR_run (fm : Bool) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) :
    (⟨name, acos64SqCRIR fm acc⟩ : Fn1D).run = acos64SqCRF fm accF := by
  funext x
  unfold Fn1D.run Exp.eval acos64SqCRIR acos64SqCRF
  rw [a64note_eval, a64let_eval, a64let_eval]
  by_cases h1 : (absW x).toNat < wOne64
  · iteT h1; rw [ite_eq_left h1]
    by_cases h3 : (absW x).toNat < 0x3c80000000000000
    · iteT h3; rw [ite_eq_left h3]; rfl
    · iteF h3; rw [ite_eq_right h3, a64let_eval]
      exact sqSelIR_eval false hacc _ x _
        ((a64let_eval _ _ _ _).trans (sqAcosCRIR_eval fm _ (bits64 x) _))
  · iteF h1; rw [ite_eq_right h1]
    by_cases h2 : (absW x).toNat < wOne64 + 1
    · iteT h2; rw [ite_eq_left h2]
      by_cases hs : (bits64 x).toNat < 2 ^ 63
      · iteT hs; rw [ite_eq_left hs]; rfl
      · iteF hs; rw [ite_eq_right hs]; rfl
    · iteF h2; rw [ite_eq_right h2]; rfl

theorem asin64SqInIR_run (fm : Bool) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) :
    (⟨name, asin64SqInIR fm acc⟩ : Fn1DI).run = asin64SqInF fm accF := by
  funext x
  have hev : (asin64SqInIR fm acc).evalP a64Pool (.cons x .nil) =
      ((asin64SqInF fm accF x).1, (asin64SqInF fm accF x).2, ()) := by
    unfold asin64SqInIR asin64SqInF
    rw [a64note_eval, a64let_eval, a64let_eval]
    by_cases h1 : (absW x).toNat < wOne64
    · iteT h1; rw [ite_eq_left h1]
      by_cases h3 : (absW x).toNat < 0x3e50000000000000
      · iteT h3; rw [ite_eq_left h3]; exact arcEndsIR_eval _ _ rfl
      · iteF h3; rw [ite_eq_right h3, a64let_eval]
        exact arcEndsIR_eval _ _ (arc64InSelIR_eval hacc _ x _ (sgnPairIR_eval _ x _
          ((a64let_eval _ _ _ _).trans (sqAsinCRIR_eval fm _ _))))
    · iteF h1; rw [ite_eq_right h1]
      by_cases h2 : (absW x).toNat < wOne64 + 1
      · iteT h2; rw [ite_eq_left h2]
        by_cases hs : (bits64 x).toNat < 2 ^ 63
        · iteT hs; rw [ite_eq_left hs]; rfl
        · iteF hs; rw [ite_eq_right hs]; rfl
      · iteF h2; rw [ite_eq_right h2]; rfl
  rw [Fn1DI.run, show (⟨name, asin64SqInIR fm acc⟩ : Fn1DI).body = asin64SqInIR fm acc from rfl,
    Exp.eval, hev]

theorem acos64SqInIR_run (fm : Bool) {acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64}
    {accF : BitVec 64 → Binary64} (hacc : ArcAccIR acc accF) (name : String) :
    (⟨name, acos64SqInIR fm acc⟩ : Fn1DI).run = acos64SqInF fm accF := by
  funext x
  have hev : (acos64SqInIR fm acc).evalP a64Pool (.cons x .nil) =
      ((acos64SqInF fm accF x).1, (acos64SqInF fm accF x).2, ()) := by
    unfold acos64SqInIR acos64SqInF
    rw [a64note_eval, a64let_eval, a64let_eval]
    by_cases h1 : (absW x).toNat < wOne64
    · iteT h1; rw [ite_eq_left h1]
      by_cases h3 : (absW x).toNat < 0x3c80000000000000
      · iteT h3; rw [ite_eq_left h3]; rfl
      · iteF h3; rw [ite_eq_right h3, a64let_eval]
        exact arcEndsIR_eval _ _ (arc64InSelIR_eval hacc _ x _
          ((a64let_eval _ _ _ _).trans (sqAcosCRIR_eval fm _ (bits64 x) _)))
    · iteF h1; rw [ite_eq_right h1]
      by_cases h2 : (absW x).toNat < wOne64 + 1
      · iteT h2; rw [ite_eq_left h2]
        by_cases hs : (bits64 x).toNat < 2 ^ 63
        · iteT hs; rw [ite_eq_left hs]; rfl
        · iteF hs; rw [ite_eq_right hs]; rfl
      · iteF h2; rw [ite_eq_right h2]; rfl
  rw [Fn1DI.run, show (⟨name, acos64SqInIR fm acc⟩ : Fn1DI).body = acos64SqInIR fm acc from rfl,
    Exp.eval, hev]

end

end Mathri.Atan
