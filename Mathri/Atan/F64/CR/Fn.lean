/-
The fast paths of the binary64 `atan_cr`, `asin_cr` and `acos_cr` as MathriIR programs, around
an accurate path given as a program on the word of `x` (`ArcAccIR`). The reductions are the `p0`
programs' C functions (`Mathri.Atan.F64.Fn`); the core `K2` is a C function of its own.
-/
module

public import Mathri.Atan.F64.CR.Fast
public import Mathri.Atan.F64.Fn

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `1 + qh·t + ql·t` as `(dh, dl)`, on `[t, ql, qh]`. -/
def a64K2DB : Exp [.f64, .f64, .f64] (.tup [.f64, .f64]) :=
  -- [e, p, t, ql, qh]
  .note (.rem "1 + (qh + ql)*t as a double-double dh + dl.") <|
  .unpack (names := ["p", "e"]) (a64ProdIR (v# 2) (v# 0))
  -- [d0, e, p, t, ql, qh]
  (.let_ "d0" (.add64 (.f64 wOne64) (v# 1))
  -- [m, d0, e, p, t, ql, qh]
  (.let_ "m" (.add64 (.add64 (.sub64 (.f64 wOne64) (v# 0)) (v# 2)) (v# 1))
  -- [dh, m, d0, e, p, t, ql, qh]
  (.let_ "dh" (.add64 (v# 1) (v# 0))
  (.tcons (v# 0) (.tcons (.add64 (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) (.mul64 (v# 6) (v# 5)))
    .tnil)))))

/-- `(n + ql)/(dh + dl)` as `(hh, hl)`, on `[dl, dh, ql, n]`. -/
def a64K2HB : Exp [.f64, .f64, .f64, .f64] (.tup [.f64, .f64]) :=
  -- [hh, dl, dh, ql, n]
  .note (.rem "(n + ql)/(dh + dl) as a double-double hh + hl.") <|
  .let_ "hh" (.div64 (.add64 (v# 3) (v# 2)) (v# 1))
  -- [pe, pp, hh, dl, dh, ql, n]
  (.unpack (names := ["pp", "pe"]) (a64ProdIR (v# 0) (v# 2))
  (.tcons (v# 2) (.tcons (.div64 (.sub64 (.add64 (.sub64 (.sub64 (v# 6) (v# 1)) (v# 0)) (v# 5))
    (.mul64 (v# 2) (v# 3))) (v# 4)) .tnil)))

def a64K2DIR {Γ : List Ty} (qh ql t : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64]) (params := ["qh", "ql", "t"]) "a64_k2d" .hot a64K2DB
    (.tcons qh (.tcons ql (.tcons t .tnil)))

def a64K2HIR {Γ : List Ty} (n ql dh dl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64, .f64]) (params := ["n", "ql", "dh", "dl"]) "a64_k2h" .hot
    a64K2HB
    (.tcons n (.tcons ql (.tcons dh (.tcons dl .tnil))))

/-- The core `K2`, on `[ql, qh]`. -/
def a64K2Body (W : A64CRWords) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "arctan(qh + ql) as a double-double H + L, more accurate than the p0 core.") <|
  .ite (.ult (.bits64 (v# 1)) (.word 0x3f70200000000000#64))
    -- the Taylor branch: [S, ql, qh]
    (.note (.rem "qh below 2^-8 (1 + 2^-7): H = qh, L = ql + Taylor terms - S*ql.") <|
    .let_ "S" (.mul64 (v# 1) (v# 1))
      (.tcons (v# 2) (.tcons (.add64 (v# 1) (.sub64 (.mul64 (v# 2) (.mul64 (v# 0)
        (.add64 (.f64 W.wC3) (.mul64 (v# 0) (.add64 (.f64 W.wC5) (.mul64 (v# 0)
          (.add64 (.f64 W.wC7) (.mul64 (v# 0) (.f64 W.wC9))))))))) (.mul64 (v# 0) (v# 1)))) .tnil)))
    -- the table branch: [tw, ql, qh]
    (.note (.rem "Table branch: t is qh rounded to 7 significant bits.") <|
    .let_ "tw" (.and (.iadd (.bits64 (v# 1)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64))
    -- [t, tw, ql, qh]
    (.let_ "t" (.ofBits64 (v# 0))
    -- [j, t, tw, ql, qh]
    (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3f70000000000000#64)) 46))
    -- [dl, dh, j, t, tw, ql, qh]
    (.note (.rem "h = (qh - t + ql)/(1 + (qh + ql)*t) as hh + hl: arctan = arctan t + arctan h.") <|
    .unpack (names := ["dh", "dl"]) (a64K2DIR (v# 4) (v# 3) (v# 1))
    -- [hl, hh, dl, dh, j, t, tw, ql, qh]
    (.unpack (names := ["hh", "hl"]) (a64K2HIR (.sub64 (v# 6) (v# 3)) (v# 5) (v# 1) (v# 0))
    -- [S, hl, hh, dl, dh, j, …]
    (.let_ "S" (.mul64 (v# 1) (v# 1))
    -- [c, S, hl, hh, dl, dh, j, …]
    (.note (.rem "c: Taylor terms of arctan hh past hh. Th + hh = sH + se exactly.") <|
    .let_ "c" (.mul64 (v# 2) (.mul64 (v# 0) (.add64 (.f64 W.wC3) (.mul64 (v# 0)
      (.add64 (.f64 W.wC5) (.mul64 (v# 0) (.add64 (.f64 W.wC7) (.mul64 (v# 0)
        (.add64 (.f64 W.wC9) (.mul64 (v# 0) (.f64 W.wC11)))))))))))
    -- [th, c, S, hl, hh, dl, dh, j, …]
    (.let_ "th" (.ofBits64 (.table "" W.Th (v# 6)))
    -- [se, sH, th, c, S, hl, hh, dl, dh, j, …]
    (.unpack (names := ["sH", "se"]) (a64F2SIR (v# 0) (v# 4))
    (.tcons (v# 1) (.tcons (.add64 (v# 0) (.add64 (.ofBits64 (.table "" W.Tl (v# 9)))
      (.add64 (v# 5) (v# 3)))) .tnil)))))))))))

section
variable {Γ : List Ty}

def a64K2IR (W : A64CRWords) (qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["qh", "ql"]) "a64_k2" .hot (a64K2Body W)
    (.tcons qh (.tcons ql .tnil))

/-- `(h1, l1)` if `c`, else `(h2, l2)`, component by component (selects of variables). -/
def a64Sel2IR (c : Exp Γ .bool) (h1 l1 h2 l2 : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.ite c h1 h2) (.tcons (.ite c l1 l2) .tnil)

/-- `(Ch + Cl) - (H + L)` as `(s, l)`. -/
def a64Comb2SubIR (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  -- [L, H, …], then [s, L, H, …]
  .note (.rem "(ch + cl) - (H + L) as a double-double s + l.") <|
  .unpack (names := ["H", "L"]) k (.let_ "s" (.sub64 (.f64 ch) (v# 1))
    (.tcons (v# 0) (.tcons (.add64 (.sub64 (.sub64 (.f64 ch) (v# 0)) (v# 2)) (.sub64 (.f64 cl) (v# 1)))
      .tnil)))

/-- `(Ch + Cl) + (H + L)` as `(s, l)`. -/
def a64Comb2AddIR (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) : Exp Γ (.tup [.f64, .f64]) :=
  .note (.rem "(ch + cl) + (H + L) as a double-double s + l.") <|
  .unpack (names := ["H", "L"]) k (.let_ "s" (.add64 (.f64 ch) (v# 1))
    (.tcons (v# 0) (.tcons (.add64 (.add64 (.sub64 (.f64 ch) (v# 0)) (v# 2)) (.add64 (.f64 cl) (v# 1)))
      .tnil)))

/-! ### The scalar fast paths: one branch on the side, each arm with its own core -/

/-- `arctan a` as a double-double, on `[a, …]`. -/
def a64AtanFIR (fm : Bool) (W : A64CRWords) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "a <= 1: the core at a. a > 1: arctan a = pi/2 - arctan(1/a).") <|
  .ite (.ult (.bits64 (v# 0)) (.word 0x3ff0000000000001#64))
    (a64K2IR W (v# 0) (.f64 wZero64))
    -- [ql, qh, a, …]
    (.unpack (names := ["qh", "ql"]) (a64DivSIR fm (.f64 wOne64) (.f64 wZero64) (v# 0))
      (a64Comb2SubIR wPI2h wPI2l (a64K2IR W (v# 1) (v# 0))))

/-- `K2(a/√(1 - a²))`, on `[a, …]`. -/
def a64K2LoIR (fm : Bool) (W : A64CRWords) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [wl, wh, a, …]
  .note (.rem "arcsin a = arctan(a/sqrt(1 - a^2)), for a below 1/sqrt 2.") <|
  .unpack (names := ["wh", "wl"]) (a64WLoIR fm (v# 0))
  -- [sl, sh, wl, wh, a, …]
  (.unpack (names := ["sh", "sl"]) (a64SqrtIR fm (v# 1) (v# 0))
  -- [ql, qh, sl, sh, wl, wh, a, …]
  (.unpack (names := ["qh", "ql"]) (a64DivAIR fm (v# 4) (v# 1) (v# 0))
  (a64K2IR W (v# 1) (v# 0))))

/-- `K2(√(1 - a²)/a)`, on `[a, …]`. -/
def a64K2HiIR (fm : Bool) (W : A64CRWords) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "arccos a = arctan(sqrt(1 - a^2)/a), for a from 1/sqrt 2 up.") <|
  .unpack (names := ["wh", "wl"]) (a64WHiIR fm (v# 0))
  (.unpack (names := ["sh", "sl"]) (a64SqrtIR fm (v# 1) (v# 0))
  (.unpack (names := ["qh", "ql"]) (a64DivSIR fm (v# 1) (v# 0) (v# 4))
  (a64K2IR W (v# 1) (v# 0))))

/-- `arcsin a` as a double-double, on `[a, …]`. -/
def a64AsinFIR (fm : Bool) (W : A64CRWords) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Below 1/sqrt 2: arctan(a/sqrt(1-a^2)); else pi/2 - arctan(sqrt(1-a^2)/a).") <|
  .ite (.ult (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wISq2)))
    (a64K2LoIR fm W) (a64Comb2SubIR wPI2h wPI2l (a64K2HiIR fm W))

/-- `arccos x` as a double-double, on `[a, ux, …]`. -/
def a64AcosFIR (fm : Bool) (W : A64CRWords) : Exp (.f64 :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Below 1/sqrt 2: pi/2 -+ arcsin |x|. Above: the arctan, or pi - it for x < 0.") <|
  .ite (.ult (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wISq2)))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
      (a64Comb2SubIR wPI2h wPI2l (a64K2LoIR fm W)) (a64Comb2AddIR wPI2h wPI2l (a64K2LoIR fm W)))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
      (a64K2HiIR fm W) (a64Comb2SubIR wPIh wPIl (a64K2HiIR fm W)))

/-! ### The SPMD fast paths: one core (as `Mathri.Atan.a64AtanKVIR`) -/

/-- `arctan a` as a double-double, on `[a, …]`: `K2` once, on `(a, 0)` or `1/a`, then `(H, L)` or
`(π/2) - (H + L)`, both computed and chosen component by component. -/
def a64AtanFVIR (fm : Bool) (W : A64CRWords) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [L, H, a, …]
  .note (.rem "One core call for all lanes, on (a, 0) or 1/a; both results are then computed.") <|
  .unpack (names := ["H", "L"]) (.unpack (names := ["qh", "ql"])
      (.ite (.ult (.bits64 (v# 0)) (.word 0x3ff0000000000001#64))
      (a64PairIR (v# 0) (.f64 wZero64)) (a64DivSIR fm (.f64 wOne64) (.f64 wZero64) (v# 0)))
    (a64K2IR W (v# 1) (v# 0)))
  -- [l2, s2, L, H, a, …]
  (.unpack (names := ["s2", "l2"]) (a64Comb2SubIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0)))
  (a64Sel2IR (.ult (.bits64 (v# 4)) (.word 0x3ff0000000000001#64)) (v# 3) (v# 2) (v# 1) (v# 0)))

/-- `K2` on the reduction of `asin` and `acos` (`Mathri.Atan.a64RedIR`), on `[a, …]`. -/
def a64K2RedIR (fm : Bool) (W : A64CRWords) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["qh", "ql"]) (a64RedIR fm) (a64K2IR W (v# 1) (v# 0))

/-- `arcsin a` as a double-double, on `[a, …]`: `(H, L)` or `(π/2) - (H + L)`. -/
def a64AsinFVIR (fm : Bool) (W : A64CRWords) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [L, H, a, …]
  .unpack (names := ["H", "L"]) (a64K2RedIR fm W)
  -- [l2, s2, L, H, a, …]
  (.unpack (names := ["s2", "l2"]) (a64Comb2SubIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0)))
  (a64Sel2IR (.ult (.bits64 (v# 4)) (.word (BitVec.ofNat 64 wISq2))) (v# 3) (v# 2) (v# 1) (v# 0)))

/-- `arccos x` as a double-double, on `[a, ux, …]`: the four combinations of `(H, L)`, computed
and chosen by the side and the sign. -/
def a64AcosFVIR (fm : Bool) (W : A64CRWords) : Exp (.f64 :: .u64 :: Γ) (.tup [.f64, .f64]) :=
  -- [L, H, a, ux, …]
  .note (.rem "All four results, from the one core: below or above 1/sqrt 2, x > 0 or x < 0.") <|
  .unpack (names := ["H", "L"]) (a64K2RedIR fm W)
  -- [l1, s1, L, H, a, ux, …]: below 1/√2, x > 0
  (.unpack (names := ["s1", "l1"]) (a64Comb2SubIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0)))
  -- [l2, s2, l1, s1, L, H, a, ux, …]: below, x < 0
  (.unpack (names := ["s2", "l2"]) (a64Comb2AddIR wPI2h wPI2l (a64PairIR (v# 3) (v# 2)))
  -- [l3, s3, l2, s2, l1, s1, L, H, a, ux, …]: above, x < 0
  (.unpack (names := ["s3", "l3"]) (a64Comb2SubIR wPIh wPIl (a64PairIR (v# 5) (v# 4)))
  (.ite (.ult (.bits64 (v# 8)) (.word (BitVec.ofNat 64 wISq2)))
    (a64Sel2IR (.ult (v# 9) (.word 0x8000000000000000#64)) (v# 5) (v# 4) (v# 3) (v# 2))
    (a64Sel2IR (.ult (v# 9) (.word 0x8000000000000000#64)) (v# 7) (v# 6) (v# 1) (v# 0))))))

/-- Ziv's test on `k`, on `[ux, …]`: the fast path's answer (with `ux`'s sign flipped in for
`sgn`), or the accurate path `acc` on `ux`. -/
def a64SelIR (sgn : Bool) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64)
    (k : Exp (.u64 :: Γ) (.tup [.f64, .f64])) : Exp (.u64 :: Γ) .f64 :=
  -- [l, h, ux, …]
  .note (.rem "Rounding test, e = h*2^-63: do h+(l-e), h+(l+e) round alike?") <|
  .unpack (names := ["h", "l"]) k
  -- [e, l, h, ux, …]
  (.let_ "e" (.mul64 (v# 1) (.f64 wE63A))
  -- [lb, e, l, h, ux, …]
  (.let_ "lb" (.add64 (v# 2) (.sub64 (v# 1) (v# 0)))
  -- [ub, lb, e, l, h, ux, …]
  (.let_ "ub" (.add64 (v# 3) (.add64 (v# 2) (v# 1)))
  (.ite (.ult (.word 0#64) (.xor (.bits64 (v# 1)) (.bits64 (v# 0))))
    (.let_ "ux" (v# 5) (acc _))
    (if sgn then a64SgnIR (v# 1) (v# 5) else v# 1)))))

end

/-- An accurate path program that computes `accF` of the word on top of its context. -/
def ArcAccIR (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (accF : BitVec 64 → Binary64) : Prop :=
  ∀ (Γ : List Ty) (ρ : Env Γ) (w : BitVec 64),
    (acc Γ).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons w ρ) = accF w

/-! ## The functions -/

/-- `atan` `cr`: the scalar program, or with `spmd` the SPMD one. -/
def atan64CRIR (fm : Bool) (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (spmd : Bool := false) :
    Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "NaN gives NaN, |x| >= 2^54 gives +-pi/2, |x| < 2^-27 gives x, else use |x|.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x4350000000000000#64))
      (.ite (.ult (v# 0) (.word 0x3e40000000000000#64)) (.flag .underflow (v# 2) (v# 2))
        -- [ux, ax, ux, x], then [a, ux, ax, ux, x]
        (.let_ "ux" (v# 1) (a64SelIR true acc (.let_ "a" (.ofBits64 (v# 1)) (if spmd then a64AtanFVIR fm W else a64AtanFIR fm W)))))
      (a64SgnIR (.f64 wPI2h) (v# 1)))
    (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- `asin` `cr`: the scalar program, or with `spmd` the SPMD one. -/
def asin64CRIR (fm : Bool) (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (spmd : Bool := false) :
    Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-26 gives x, |x| = 1 gives +-pi/2, |x| > 1 gives NaN (invalid).") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3e50000000000000#64)) (.flag .underflow (v# 2) (v# 2))
      (.let_ "ux" (v# 1) (a64SelIR true acc (.let_ "a" (.ofBits64 (v# 1)) (if spmd then a64AsinFVIR fm W else a64AsinFIR fm W)))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64)) (a64SgnIR (.f64 wPI2h) (v# 1))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- `acos` `cr`: the scalar program, or with `spmd` the SPMD one. -/
def acos64CRIR (fm : Bool) (W : A64CRWords) (acc : (Γ : List Ty) → Exp (.u64 :: Γ) .f64) (spmd : Bool := false) :
    Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-55 gives pi/2, x = 1 gives 0, x = -1 gives pi, |x| > 1 gives NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3c80000000000000#64)) (.f64 wPI2h)
      (.let_ "ux" (v# 1) (a64SelIR false acc (.let_ "a" (.ofBits64 (v# 1)) (if spmd then a64AcosFVIR fm W else a64AcosFIR fm W)))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wPIh))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

end Mathri.Atan
