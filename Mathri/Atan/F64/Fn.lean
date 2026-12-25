/-
The binary64 `atan_p0`, `asin_p0` and `acos_p0` as MathriIR programs (the `cr`
programs, `Mathri.Atan.F64.CR.Fn`, call their reductions), and the proof that they
compute the Lean models of `Mathri.Atan.F64.Kernel`. Each step is a C function (`call`):
the product is inlined, the double-double steps and the core are functions of their own.
-/
module

public import Mathri.Atan.F64.Kernel

@[expose] public section

namespace Mathri.Atan

variable {fm : Bool}

open Mathri.IR Mathri.F64 FloatLib.Floats

section
variable {Γ : List Ty}

/-- The product without FMA. -/
def a64ProdIR (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .note (.rem "p + e is about a*b without FMA: the halves of a, b multiply exactly.") <|
  .tcons (.mul64 (NoFma.hiIR a 27) (NoFma.hiIR b 26))
    (.tcons (.add64 (.mul64 (NoFma.hiIR a 27) (.sub64 b (NoFma.hiIR b 26)))
      (.mul64 (.sub64 a (NoFma.hiIR a 27)) b)) .tnil)

/-- The product `a64ProdF`: with FMA (`fm`), `p = RN(a·b)` and `e = fma(a, b, -p)`. -/
def a64ProdFIR (fm : Bool) (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  if fm then .tcons (.mul64 a b) (.tcons (.fma64 a b (.neg64 (.mul64 a b))) .tnil)
  else a64ProdIR a b

/-- Fast2Sum. -/
def a64F2SIR (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.add64 a b) (.tcons (.sub64 b (.sub64 (.add64 a b) a)) .tnil)

end

/-! ## The steps, as function bodies -/

/-- `(sh + sl)/a`, on `[a, sl, sh]`. -/
def a64DivSB (fm : Bool) : Exp [.f64, .f64, .f64] (.tup [.f64, .f64]) :=
  -- [qh, a, sl, sh]
  .note (.rem "Double-double (sh + sl)/a: qh = sh/a, then ql from the residual sh - qh*a + sl.") <|
  .let_ "qh" (.div64 (v# 2) (v# 0))
  -- [e, p, qh, a, sl, sh]
  (.unpack (names := ["p", "e"]) (a64ProdFIR fm (v# 0) (v# 1))
  (.tcons (v# 2) (.tcons (.div64 (.add64 (.sub64 (.sub64 (v# 5) (v# 1)) (v# 0)) (v# 4)) (v# 3))
    .tnil)))

/-- `a/(sh + sl)`, on `[sl, sh, a]`. -/
def a64DivAB (fm : Bool) : Exp [.f64, .f64, .f64] (.tup [.f64, .f64]) :=
  -- [qh, sl, sh, a]
  .note (.rem "Double-double a/(sh + sl): qh = a/sh, ql from a - qh*(sh + sl).") <|
  .let_ "qh" (.div64 (v# 2) (v# 1))
  -- [e, p, qh, sl, sh, a]
  (.unpack (names := ["p", "e"]) (a64ProdFIR fm (v# 0) (v# 2))
  (.tcons (v# 2) (.tcons (.div64 (.sub64 (.sub64 (.sub64 (v# 5) (v# 1)) (v# 0))
    (.mul64 (v# 2) (v# 3))) (v# 4)) .tnil)))

/-- `√(wh + wl)`, on `[wl, wh]`. -/
def a64SqrtB (fm : Bool) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  -- [sh, wl, wh]
  .note (.rem "Double-double sqrt(wh + wl): sh = sqrt(wh), sl = (wh - sh^2 + wl)/(2 sh).") <|
  .let_ "sh" (.sqrt64 (v# 1))
  -- [e, p, sh, wl, wh]
  (.unpack (names := ["p", "e"]) (a64ProdFIR fm (v# 0) (v# 0))
  (.tcons (v# 2) (.tcons (.div64 (.add64 (.sub64 (.sub64 (v# 4) (v# 1)) (v# 0)) (v# 3))
    (.add64 (v# 2) (v# 2))) .tnil)))

/-- `1 - a²`, on `[a]`. -/
def a64WLoB (fm : Bool) : Exp [.f64] (.tup [.f64, .f64]) :=
  -- [e, p, a]
  .note (.rem "1 - a^2 as a double-double: a^2 as p + e, then 1 - p and its rounding error.") <|
  .unpack (names := ["p", "e"]) (a64ProdFIR fm (v# 0) (v# 0))
  -- [v, e, p, a]
  (.let_ "v" (.sub64 (.f64 wOne64) (v# 1))
  -- [w0, v, e, p, a]
  (.let_ "w0" (.sub64 (.sub64 (.sub64 (.f64 wOne64) (v# 0)) (v# 2)) (v# 1))
  (a64F2SIR (v# 1) (v# 0))))

/-- `(1 - a)(1 + a)`, on `[a]`. -/
def a64WHiB (fm : Bool) : Exp [.f64] (.tup [.f64, .f64]) :=
  -- [d, a]
  .note (.rem "(1 - a)(1 + a) as a double-double, for a near 1.") <|
  .let_ "d" (.sub64 (.f64 wOne64) (v# 0))
  -- [u, d, a]
  (.let_ "u" (.add64 (.f64 wOne64) (v# 1))
  -- [e, p, u, d, a]
  (.unpack (names := ["p", "e"]) (a64ProdFIR fm (v# 1) (v# 0))
  -- [w0, e, p, u, d, a]
  (.let_ "w0" (.add64 (v# 0) (.mul64 (v# 3) (.sub64 (v# 4) (.sub64 (v# 2) (.f64 wOne64)))))
  (a64F2SIR (v# 2) (v# 0)))))

/-- The core, on `[ql, qh]`. -/
def a64KerBody (W : A64Words) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .note (.rem "arctan(qh + ql) as a double-double H + L, for 0 <= qh + ql <= 1.") <|
  .ite (.ult (.bits64 (v# 1)) (.word 0x3fb0200000000000#64))
    -- the Taylor branch: [S, ql, qh]
    (.note (.rem "qh below 2^-4 (1 + 2^-7): H = qh, L = ql plus the Taylor terms in S = qh^2.") <|
    .let_ "S" (.mul64 (v# 1) (v# 1))
      (.tcons (v# 2) (.tcons (.add64 (v# 1) (.mul64 (v# 2) (.mul64 (v# 0)
        (.add64 (.f64 W.wC3) (.mul64 (v# 0) (.add64 (.f64 W.wC5) (.mul64 (v# 0)
          (.add64 (.f64 W.wC7) (.mul64 (v# 0) (.add64 (.f64 W.wC9) (.mul64 (v# 0)
            (.add64 (.f64 W.wC11) (.mul64 (v# 0) (.f64 W.wC13)))))))))))))) .tnil)))
    -- the table branch: [tw, ql, qh]
    (.note (.rem "Table branch: t is qh rounded to 7 significant bits.") <|
    .let_ "tw" (.and (.iadd (.bits64 (v# 1)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64))
    -- [t, tw, ql, qh]
    (.let_ "t" (.ofBits64 (v# 0))
    -- [j, t, tw, ql, qh]
    (.let_ "j" (.trunc (.shr (.isub (v# 1) (.word 0x3fb0000000000000#64)) 46))
    -- [h, j, t, tw, ql, qh]
    (.note (.rem "h = (qh - t + ql)/(1 + qh*t): arctan(qh+ql) = arctan t + arctan h.") <|
    .let_ "h" (.div64 (.add64 (.sub64 (v# 4) (v# 1)) (v# 3))
      (.add64 (.f64 wOne64) (.mul64 (v# 4) (v# 1))))
    -- [S, h, j, t, tw, ql, qh]
    (.let_ "S" (.mul64 (v# 0) (v# 0))
    (.tcons (.ofBits64 (.table "" W.Th (v# 2)))
      (.tcons (.add64 (.ofBits64 (.table "" W.Tl (v# 2))) (.add64 (v# 1) (.mul64 (v# 1)
        (.mul64 (v# 0) (.add64 (.f64 W.wC3) (.mul64 (v# 0)
          (.add64 (.f64 W.wC5) (.mul64 (v# 0) (.f64 W.wC7))))))))) .tnil)))))))

/-! ## Calls -/

section
variable {Γ : List Ty}

def a64DivSIR (fm : Bool) (sh sl a : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64]) (params := ["sh", "sl", "a"])
    (if fm then "a64_divs_fma" else "a64_divs") .hot (a64DivSB fm) (.tcons sh (.tcons sl (.tcons a .tnil)))

def a64DivAIR (fm : Bool) (a sh sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64]) (params := ["a", "sh", "sl"])
    (if fm then "a64_diva_fma" else "a64_diva") .hot (a64DivAB fm) (.tcons a (.tcons sh (.tcons sl .tnil)))

def a64SqrtIR (fm : Bool) (wh wl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["wh", "wl"]) (if fm then "a64_sqrt_fma" else "a64_sqrt") .hot (a64SqrtB fm) (.tcons wh (.tcons wl .tnil))

def a64WLoIR (fm : Bool) (a : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["a"]) (if fm then "a64_wlo_fma" else "a64_wlo") .hot
    (a64WLoB fm) (.tcons a .tnil)

def a64WHiIR (fm : Bool) (a : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) (params := ["a"]) (if fm then "a64_whi_fma" else "a64_whi") .hot
    (a64WHiB fm) (.tcons a .tnil)

def a64KerIR (W : A64Words) (qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) (params := ["qh", "ql"]) "a64_ker" .hot (a64KerBody W)
    (.tcons qh (.tcons ql .tnil))

/-- `(Ch + Cl) - (H + L)`. -/
def a64CombSubIR (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) : Exp Γ .f64 :=
  -- [L, H, …], then [s, L, H, …]
  .note (.rem "(ch + cl) - (H + L), with the rounding error of s = ch - H recovered.") <|
  .unpack (names := ["H", "L"]) k (.let_ "s" (.sub64 (.f64 ch) (v# 1))
    (.add64 (v# 0) (.add64 (.sub64 (.sub64 (.f64 ch) (v# 0)) (v# 2)) (.sub64 (.f64 cl) (v# 1)))))

/-- `(Ch + Cl) + (H + L)`. -/
def a64CombAddIR (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) : Exp Γ .f64 :=
  .note (.rem "(ch + cl) + (H + L), with the rounding error of s = ch + H recovered.") <|
  .unpack (names := ["H", "L"]) k (.let_ "s" (.add64 (.f64 ch) (v# 1))
    (.add64 (v# 0) (.add64 (.add64 (.sub64 (.f64 ch) (v# 0)) (v# 2)) (.add64 (.f64 cl) (v# 1)))))

/-- `H + L`. -/
def a64SumIR (k : Exp Γ (.tup [.f64, .f64])) : Exp Γ .f64 :=
  .unpack (names := ["H", "L"]) k (.add64 (v# 1) (v# 0))

/-- `r` with the sign bit of the word `ux` flipped in. -/
def a64SgnIR (r : Exp Γ .f64) (ux : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 r) (.and ux (.word 0x8000000000000000#64)))

/-! ### The scalar programs: one branch on the side, each arm with its own core -/

/-- `arctan a`, on `[a, …]`. -/
def a64AtanKIR (fm : Bool) (W : A64Words) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "a <= 1: the core at a. a > 1: arctan a = pi/2 - arctan(1/a).") <|
  .ite (.ult (.bits64 (v# 0)) (.word 0x3ff0000000000001#64))
    (a64SumIR (a64KerIR W (v# 0) (.f64 wZero64)))
    -- [ql, qh, a, …]
    (.unpack (names := ["qh", "ql"]) (a64DivSIR fm (.f64 wOne64) (.f64 wZero64) (v# 0))
      (a64CombSubIR wPI2h wPI2l (a64KerIR W (v# 1) (v# 0))))

/-- `K(a/√(1 - a²))`, on `[a, …]`. -/
def a64KLoIR (fm : Bool) (W : A64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [wl, wh, a, …]
  .note (.rem "arcsin a = arctan(a/sqrt(1 - a^2)), for a below 1/sqrt 2.") <|
  .unpack (names := ["wh", "wl"]) (a64WLoIR fm (v# 0))
  -- [sl, sh, wl, wh, a, …]
  (.unpack (names := ["sh", "sl"]) (a64SqrtIR fm (v# 1) (v# 0))
  -- [ql, qh, sl, sh, wl, wh, a, …]
  (.unpack (names := ["qh", "ql"]) (a64DivAIR fm (v# 4) (v# 1) (v# 0))
  (a64KerIR W (v# 1) (v# 0))))

/-- `K(√(1 - a²)/a)`, on `[a, …]`. -/
def a64KHiIR (fm : Bool) (W : A64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "arccos a = arctan(sqrt(1 - a^2)/a), for a from 1/sqrt 2 up.") <|
  .unpack (names := ["wh", "wl"]) (a64WHiIR fm (v# 0))
  (.unpack (names := ["sh", "sl"]) (a64SqrtIR fm (v# 1) (v# 0))
  (.unpack (names := ["qh", "ql"]) (a64DivSIR fm (v# 1) (v# 0) (v# 4))
  (a64KerIR W (v# 1) (v# 0))))

/-- `arcsin a`, on `[a, …]`. -/
def a64AsinKIR (fm : Bool) (W : A64Words) : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "Below 1/sqrt 2: arctan(a/sqrt(1 - a^2)); above: pi/2 - arctan(sqrt(1 - a^2)/a).") <|
  .ite (.ult (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wISq2)))
    (a64SumIR (a64KLoIR fm W)) (a64CombSubIR wPI2h wPI2l (a64KHiIR fm W))

/-- `arccos x`, on `[a, ux, …]`. -/
def a64AcosKIR (fm : Bool) (W : A64Words) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .note (.rem "Below 1/sqrt 2: pi/2 -+ arcsin |x|. Above: arctan(sqrt(1-a^2)/a), or pi - it.") <|
  .ite (.ult (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wISq2)))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
      (a64CombSubIR wPI2h wPI2l (a64KLoIR fm W)) (a64CombAddIR wPI2h wPI2l (a64KLoIR fm W)))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
      (a64SumIR (a64KHiIR fm W)) (a64CombSubIR wPIh wPIl (a64KHiIR fm W)))

/-! ### The SPMD programs: one core (`Member.spmd`)

The scalar arms each run the core; an SPMD version runs both arms where its lanes disagree, and
`acos` four. These run the core once, on operands chosen by selects; as scalar C they are slower
(more work on every path), so the scalar programs keep the branches. -/

/-- The pair `(H, L)` of two variables. -/
def a64PairIR (h l : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) := .tcons h (.tcons l .tnil)

/-- `arctan a`, on `[a, …]`. The core runs once, on `(a, 0)` or `1/a`, and the result is chosen
between `H + L` and `(π/2) - (H + L)` (both computed): an SPMD version whose lanes disagree on
`a ≤ 1` runs one core, not two. -/
def a64AtanKVIR (fm : Bool) (W : A64Words) : Exp (.f64 :: Γ) .f64 :=
  -- [L, H, a, …]
  .note (.rem "One core call for all lanes, on (a, 0) or 1/a; both results are then computed.") <|
  .unpack (names := ["H", "L"]) (.unpack (names := ["qh", "ql"])
      (.ite (.ult (.bits64 (v# 0)) (.word 0x3ff0000000000001#64))
      (a64PairIR (v# 0) (.f64 wZero64)) (a64DivSIR fm (.f64 wOne64) (.f64 wZero64) (v# 0)))
    (a64KerIR W (v# 1) (v# 0)))
  -- [r1, L, H, a, …]
  (.let_ "r1" (a64SumIR (a64PairIR (v# 1) (v# 0)))
  -- [r2, r1, L, H, a, …]
  (.let_ "r2" (a64CombSubIR wPI2h wPI2l (a64PairIR (v# 2) (v# 1)))
  (.ite (.ult (.bits64 (v# 4)) (.word 0x3ff0000000000001#64)) (v# 1) (v# 0))))

/-- The reduction of `asin` and `acos`, on `[a, …]`: `a/√(1 - a²)` below `1/√2` (`a64DivA`),
`√(1 - a²)/a` above (`a64DivS`), as one computation whose operands are chosen by the side
(`lo`): `1 - a²` is `a64WLo` or `a64WHi` (both computed), then `qh = n/d`, `(p, e) = prod(qh, d)`,
`ql = (((n - p) - e) - qh·sl)/d` or `(((n - p) - e) + sl)/d`, with `(n, d) = (a, sh)` or `(sh, a)`. -/
def a64RedIR (fm : Bool) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [lo, a, …]
  .note (.rem "One computation for both sides of 1/sqrt 2, the operands chosen by lo.") <|
  .let_ "lo" (.ult (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wISq2)))
  -- [wl1, wh1, lo, a, …]
  (.unpack (names := ["wh1", "wl1"]) (a64WLoIR fm (v# 1))
  -- [wl2, wh2, wl1, wh1, lo, a, …]
  (.unpack (names := ["wh2", "wl2"]) (a64WHiIR fm (v# 3))
  -- [sl, sh, wl2, wh2, wl1, wh1, lo, a, …]
  (.unpack (names := ["sh", "sl"]) (a64SqrtIR fm (.ite (v# 4) (v# 3) (v# 1)) (.ite (v# 4) (v# 2) (v# 0)))
  -- [n, sl, sh, wl2, wh2, wl1, wh1, lo, a, …]
  (.note (.rem "qh + ql = n/d: a/sqrt(1 - a^2) if lo, else sqrt(1 - a^2)/a.") <|
  .let_ "n" (.ite (v# 6) (v# 7) (v# 1))
  -- [d, n, sl, sh, wl2, wh2, wl1, wh1, lo, a, …]
  (.let_ "d" (.ite (v# 7) (v# 2) (v# 8))
  -- [qh, d, n, sl, sh, wl2, wh2, wl1, wh1, lo, a, …]
  (.let_ "qh" (.div64 (v# 1) (v# 0))
  -- [e, p, qh, d, n, sl, sh, wl2, wh2, wl1, wh1, lo, a, …]
  (.unpack (names := ["p", "e"]) (a64ProdFIR fm (v# 0) (v# 1))
  -- [nr, e, p, qh, d, n, sl, sh, wl2, wh2, wl1, wh1, lo, a, …]
  (.note (.rem "ql is the residual of n - qh*d, divided by d.") <|
  .let_ "nr" (.sub64 (.sub64 (v# 4) (v# 1)) (v# 0))
  -- [rlo, nr, e, p, qh, d, n, sl, …, lo(13), a, …]
  (.let_ "rlo" (.sub64 (v# 0) (.mul64 (v# 3) (v# 6)))
  -- [rhi, rlo, nr, e, p, qh, d, n, sl, …, lo(14), a, …]
  (.let_ "rhi" (.add64 (v# 1) (v# 7))
  (a64PairIR (v# 5) (.div64 (.ite (v# 14) (v# 1) (v# 0)) (v# 6)))))))))))))

/-- The core on the reduction, `(H, L)`, on `[a, …]`. -/
def a64KRedIR (fm : Bool) (W : A64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .unpack (names := ["qh", "ql"]) (a64RedIR fm) (a64KerIR W (v# 1) (v# 0))

/-- `arcsin a`, on `[a, …]`: `H + L` or `(π/2) - (H + L)`, both computed. -/
def a64AsinKVIR (fm : Bool) (W : A64Words) : Exp (.f64 :: Γ) .f64 :=
  -- [L, H, a, …]
  .unpack (names := ["H", "L"]) (a64KRedIR fm W)
  -- [r1, L, H, a, …]
  (.let_ "r1" (a64SumIR (a64PairIR (v# 1) (v# 0)))
  -- [r2, r1, L, H, a, …]
  (.let_ "r2" (a64CombSubIR wPI2h wPI2l (a64PairIR (v# 2) (v# 1)))
  (.ite (.ult (.bits64 (v# 4)) (.word (BitVec.ofNat 64 wISq2))) (v# 1) (v# 0))))

/-- `arccos x`, on `[a, ux, …]`: the four combinations of `(H, L)`, computed and chosen by the
side and the sign. -/
def a64AcosKVIR (fm : Bool) (W : A64Words) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  -- [L, H, a, ux, …]
  .note (.rem "All four results, from the one core: below or above 1/sqrt 2, x > 0 or x < 0.") <|
  .unpack (names := ["H", "L"]) (a64KRedIR fm W)
  -- [s1, L, H, a, ux, …]: below 1/√2, x > 0
  (.let_ "s1" (a64CombSubIR wPI2h wPI2l (a64PairIR (v# 1) (v# 0)))
  -- [a1, s1, L, H, a, ux, …]: below, x < 0
  (.let_ "a1" (a64CombAddIR wPI2h wPI2l (a64PairIR (v# 2) (v# 1)))
  -- [k1, a1, s1, L, H, a, ux, …]: above, x > 0
  (.let_ "k1" (a64SumIR (a64PairIR (v# 3) (v# 2)))
  -- [s2, k1, a1, s1, L, H, a, ux, …]: above, x < 0
  (.let_ "s2" (a64CombSubIR wPIh wPIl (a64PairIR (v# 4) (v# 3)))
  (.ite (.ult (.bits64 (v# 6)) (.word (BitVec.ofNat 64 wISq2)))
    (.ite (.ult (v# 7) (.word 0x8000000000000000#64)) (v# 3) (v# 2))
    (.ite (.ult (v# 7) (.word 0x8000000000000000#64)) (v# 1) (v# 0)))))))

end

/-! ## The functions -/

/-- `atan` around the function `K` on `a = |x|`. -/
def atan64IRk (K : (Γ : List Ty) → Exp (.f64 :: Γ) .f64) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "NaN gives NaN, |x| >= 2^54 gives +-pi/2, |x| < 2^-27 gives x, else use |x|.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x4350000000000000#64))
      (.ite (.ult (v# 0) (.word 0x3e40000000000000#64)) (.flag .underflow (v# 2) (v# 2))
        (a64SgnIR (.let_ "a" (.ofBits64 (v# 0)) (K _)) (v# 1)))
      (a64SgnIR (.f64 wPI2h) (v# 1)))
    (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- `asin` around the function `K` on `a = |x|`. -/
def asin64IRk (K : (Γ : List Ty) → Exp (.f64 :: Γ) .f64) : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-26 gives x, |x| = 1 gives +-pi/2, |x| > 1 gives NaN (invalid).") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3e50000000000000#64)) (.flag .underflow (v# 2) (v# 2))
      (a64SgnIR (.let_ "a" (.ofBits64 (v# 0)) (K _)) (v# 1)))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64)) (a64SgnIR (.f64 wPI2h) (v# 1))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- `acos` around the function `K` on `a = |x|` and `x`'s word. -/
def acos64IRk (K : (Γ : List Ty) → Exp (.f64 :: .u64 :: Γ) .f64) : Exp [.f64] .f64 :=
  .note (.rem "|x| < 2^-55 gives pi/2, x = 1 gives 0, x = -1 gives pi, |x| > 1 gives NaN.") <|
  .let_ "ux" (.bits64 (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3c80000000000000#64)) (.f64 wPI2h)
      (.let_ "a" (.ofBits64 (v# 0)) (.let_ "ux" (v# 2) (.let_ "a" (v# 1) (K _)))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wPIh))
      (.flag .invalid (v# 2) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- `atan`, the scalar program. -/
def atan64IR (fm : Bool) (W : A64Words) : Exp [.f64] .f64 := atan64IRk fun _ => a64AtanKIR fm W

/-- `atan`, the SPMD program. -/
def atan64VIR (fm : Bool) (W : A64Words) : Exp [.f64] .f64 := atan64IRk fun _ => a64AtanKVIR fm W

/-- `asin`, the scalar program. -/
def asin64IR (fm : Bool) (W : A64Words) : Exp [.f64] .f64 := asin64IRk fun _ => a64AsinKIR fm W

/-- `asin`, the SPMD program. -/
def asin64VIR (fm : Bool) (W : A64Words) : Exp [.f64] .f64 := asin64IRk fun _ => a64AsinKVIR fm W

/-- `acos`, the scalar program. -/
def acos64IR (fm : Bool) (W : A64Words) : Exp [.f64] .f64 := acos64IRk fun _ => a64AcosKIR fm W

/-- `acos`, the SPMD program. -/
def acos64VIR (fm : Bool) (W : A64Words) : Exp [.f64] .f64 := acos64IRk fun _ => a64AcosKVIR fm W

end Mathri.Atan
