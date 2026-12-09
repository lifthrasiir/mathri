/-
The binary64 `atan_p0`, `asin_p0` and `acos_p0` as MathriIR programs (the `cr`
programs, `Mathri.Atan.F64.CR.Fn`, call their reductions), and the proof that they
compute the Lean models of `Mathri.Atan.F64.Kernel`. Each step is a C function (`call`):
the product is inlined, the double-double steps and the core are functions of their own.
-/
import Mathri.Atan.F64.Kernel

namespace Mathri.Atan

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `v# n`: the variable `n` of the context. -/
local macro "v#" n:num : term => do
  let mut t ← `(Var.zero)
  for _ in [0:n.getNat] do t ← `(Var.succ $t)
  `(Exp.var $t)

section
variable {Γ : List Ty}

/-- The product without FMA. -/
def a64ProdIR (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.mul64 (NoFma.hiIR a 27) (NoFma.hiIR b 26))
    (.tcons (.add64 (.mul64 (NoFma.hiIR a 27) (.sub64 b (NoFma.hiIR b 26)))
      (.mul64 (.sub64 a (NoFma.hiIR a 27)) b)) .tnil)

/-- Fast2Sum. -/
def a64F2SIR (a b : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .tcons (.add64 a b) (.tcons (.sub64 b (.sub64 (.add64 a b) a)) .tnil)

end

/-! ## The steps, as function bodies -/

/-- `(sh + sl)/a`, on `[a, sl, sh]`. -/
def a64DivSB : Exp [.f64, .f64, .f64] (.tup [.f64, .f64]) :=
  -- [qh, a, sl, sh]
  .let_ (.div64 (v# 2) (v# 0))
  -- [e, p, qh, a, sl, sh]
  (.unpack (a64ProdIR (v# 0) (v# 1))
  (.tcons (v# 2) (.tcons (.div64 (.add64 (.sub64 (.sub64 (v# 5) (v# 1)) (v# 0)) (v# 4)) (v# 3))
    .tnil)))

/-- `a/(sh + sl)`, on `[sl, sh, a]`. -/
def a64DivAB : Exp [.f64, .f64, .f64] (.tup [.f64, .f64]) :=
  -- [qh, sl, sh, a]
  .let_ (.div64 (v# 2) (v# 1))
  -- [e, p, qh, sl, sh, a]
  (.unpack (a64ProdIR (v# 0) (v# 2))
  (.tcons (v# 2) (.tcons (.div64 (.sub64 (.sub64 (.sub64 (v# 5) (v# 1)) (v# 0))
    (.mul64 (v# 2) (v# 3))) (v# 4)) .tnil)))

/-- `√(wh + wl)`, on `[wl, wh]`. -/
def a64SqrtB : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  -- [sh, wl, wh]
  .let_ (.sqrt64 (v# 1))
  -- [e, p, sh, wl, wh]
  (.unpack (a64ProdIR (v# 0) (v# 0))
  (.tcons (v# 2) (.tcons (.div64 (.add64 (.sub64 (.sub64 (v# 4) (v# 1)) (v# 0)) (v# 3))
    (.add64 (v# 2) (v# 2))) .tnil)))

/-- `1 - a²`, on `[a]`. -/
def a64WLoB : Exp [.f64] (.tup [.f64, .f64]) :=
  -- [e, p, a]
  .unpack (a64ProdIR (v# 0) (v# 0))
  -- [v, e, p, a]
  (.let_ (.sub64 (.f64 wOne64) (v# 1))
  -- [w0, v, e, p, a]
  (.let_ (.sub64 (.sub64 (.sub64 (.f64 wOne64) (v# 0)) (v# 2)) (v# 1))
  (a64F2SIR (v# 1) (v# 0))))

/-- `(1 - a)(1 + a)`, on `[a]`. -/
def a64WHiB : Exp [.f64] (.tup [.f64, .f64]) :=
  -- [d, a]
  .let_ (.sub64 (.f64 wOne64) (v# 0))
  -- [u, d, a]
  (.let_ (.add64 (.f64 wOne64) (v# 1))
  -- [e, p, u, d, a]
  (.unpack (a64ProdIR (v# 1) (v# 0))
  -- [w0, e, p, u, d, a]
  (.let_ (.add64 (v# 0) (.mul64 (v# 3) (.sub64 (v# 4) (.sub64 (v# 2) (.f64 wOne64)))))
  (a64F2SIR (v# 2) (v# 0)))))

/-- The core, on `[ql, qh]`. -/
def a64KerBody (W : A64Words) : Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (.bits64 (v# 1)) (.word 0x3fb0200000000000#64))
    -- the Taylor branch: [S, ql, qh]
    (.let_ (.mul64 (v# 1) (v# 1))
      (.tcons (v# 2) (.tcons (.add64 (v# 1) (.mul64 (v# 2) (.mul64 (v# 0)
        (.add64 (.f64 W.wC3) (.mul64 (v# 0) (.add64 (.f64 W.wC5) (.mul64 (v# 0)
          (.add64 (.f64 W.wC7) (.mul64 (v# 0) (.add64 (.f64 W.wC9) (.mul64 (v# 0)
            (.add64 (.f64 W.wC11) (.mul64 (v# 0) (.f64 W.wC13)))))))))))))) .tnil)))
    -- the table branch: [tw, ql, qh]
    (.let_ (.and (.iadd (.bits64 (v# 1)) (.word 0x200000000000#64)) (.word 0xffffc00000000000#64))
    -- [t, tw, ql, qh]
    (.let_ (.ofBits64 (v# 0))
    -- [j, t, tw, ql, qh]
    (.let_ (.trunc (.shr (.isub (v# 1) (.word 0x3fb0000000000000#64)) 46))
    -- [h, j, t, tw, ql, qh]
    (.let_ (.div64 (.add64 (.sub64 (v# 4) (v# 1)) (v# 3))
      (.add64 (.f64 wOne64) (.mul64 (v# 4) (v# 1))))
    -- [S, h, j, t, tw, ql, qh]
    (.let_ (.mul64 (v# 0) (v# 0))
    (.tcons (.ofBits64 (.table W.Th (v# 2)))
      (.tcons (.add64 (.ofBits64 (.table W.Tl (v# 2))) (.add64 (v# 1) (.mul64 (v# 1)
        (.mul64 (v# 0) (.add64 (.f64 W.wC3) (.mul64 (v# 0)
          (.add64 (.f64 W.wC5) (.mul64 (v# 0) (.f64 W.wC7))))))))) .tnil)))))))

/-! ## Calls -/

section
variable {Γ : List Ty}

def a64DivSIR (sh sl a : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64]) "mathri_a64_divs" .hot a64DivSB (.tcons sh (.tcons sl (.tcons a .tnil)))

def a64DivAIR (a sh sl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64, .f64]) "mathri_a64_diva" .hot a64DivAB (.tcons a (.tcons sh (.tcons sl .tnil)))

def a64SqrtIR (wh wl : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) "mathri_a64_sqrt" .hot a64SqrtB (.tcons wh (.tcons wl .tnil))

def a64WLoIR (a : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) "mathri_a64_wlo" .hot a64WLoB (.tcons a .tnil)

def a64WHiIR (a : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64]) "mathri_a64_whi" .hot a64WHiB (.tcons a .tnil)

def a64KerIR (W : A64Words) (qh ql : Exp Γ .f64) : Exp Γ (.tup [.f64, .f64]) :=
  .call (ps := [.f64, .f64]) "mathri_a64_ker" .hot (a64KerBody W) (.tcons qh (.tcons ql .tnil))

/-- `(Ch + Cl) - (H + L)`. -/
def a64CombSubIR (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) : Exp Γ .f64 :=
  -- [L, H, …], then [s, L, H, …]
  .unpack k (.let_ (.sub64 (.f64 ch) (v# 1))
    (.add64 (v# 0) (.add64 (.sub64 (.sub64 (.f64 ch) (v# 0)) (v# 2)) (.sub64 (.f64 cl) (v# 1)))))

/-- `(Ch + Cl) + (H + L)`. -/
def a64CombAddIR (ch cl : Nat) (k : Exp Γ (.tup [.f64, .f64])) : Exp Γ .f64 :=
  .unpack k (.let_ (.add64 (.f64 ch) (v# 1))
    (.add64 (v# 0) (.add64 (.add64 (.sub64 (.f64 ch) (v# 0)) (v# 2)) (.add64 (.f64 cl) (v# 1)))))

/-- `H + L`. -/
def a64SumIR (k : Exp Γ (.tup [.f64, .f64])) : Exp Γ .f64 :=
  .unpack k (.add64 (v# 1) (v# 0))

/-- `r` with the sign bit of the word `ux` flipped in. -/
def a64SgnIR (r : Exp Γ .f64) (ux : Exp Γ .u64) : Exp Γ .f64 :=
  .ofBits64 (.xor (.bits64 r) (.and ux (.word 0x8000000000000000#64)))

/-- `arctan a`, on `[a, …]`. -/
def a64AtanKIR (W : A64Words) : Exp (.f64 :: Γ) .f64 :=
  .ite (.ult (.bits64 (v# 0)) (.word 0x3ff0000000000001#64))
    (a64SumIR (a64KerIR W (v# 0) (.f64 wZero64)))
    -- [ql, qh, a, …]
    (.unpack (a64DivSIR (.f64 wOne64) (.f64 wZero64) (v# 0))
      (a64CombSubIR wPI2h wPI2l (a64KerIR W (v# 1) (v# 0))))

/-- `K(a/√(1 - a²))`, on `[a, …]`. -/
def a64KLoIR (W : A64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  -- [wl, wh, a, …]
  .unpack (a64WLoIR (v# 0))
  -- [sl, sh, wl, wh, a, …]
  (.unpack (a64SqrtIR (v# 1) (v# 0))
  -- [ql, qh, sl, sh, wl, wh, a, …]
  (.unpack (a64DivAIR (v# 4) (v# 1) (v# 0))
  (a64KerIR W (v# 1) (v# 0))))

/-- `K(√(1 - a²)/a)`, on `[a, …]`. -/
def a64KHiIR (W : A64Words) : Exp (.f64 :: Γ) (.tup [.f64, .f64]) :=
  .unpack (a64WHiIR (v# 0))
  (.unpack (a64SqrtIR (v# 1) (v# 0))
  (.unpack (a64DivSIR (v# 1) (v# 0) (v# 4))
  (a64KerIR W (v# 1) (v# 0))))

/-- `arcsin a`, on `[a, …]`. -/
def a64AsinKIR (W : A64Words) : Exp (.f64 :: Γ) .f64 :=
  .ite (.ult (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wISq2)))
    (a64SumIR (a64KLoIR W)) (a64CombSubIR wPI2h wPI2l (a64KHiIR W))

/-- `arccos x`, on `[a, ux, …]`. -/
def a64AcosKIR (W : A64Words) : Exp (.f64 :: .u64 :: Γ) .f64 :=
  .ite (.ult (.bits64 (v# 0)) (.word (BitVec.ofNat 64 wISq2)))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
      (a64CombSubIR wPI2h wPI2l (a64KLoIR W)) (a64CombAddIR wPI2h wPI2l (a64KLoIR W)))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
      (a64SumIR (a64KHiIR W)) (a64CombSubIR wPIh wPIl (a64KHiIR W)))

end

/-! ## The functions -/

/-- `atan`. -/
def atan64IR (W : A64Words) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
    (.ite (.ult (v# 0) (.word 0x4350000000000000#64))
      (.ite (.ult (v# 0) (.word 0x3e40000000000000#64)) (v# 2)
        (a64SgnIR (.let_ (.ofBits64 (v# 0)) (a64AtanKIR W)) (v# 1)))
      (a64SgnIR (.f64 wPI2h) (v# 1)))
    (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- `asin`. -/
def asin64IR (W : A64Words) : Exp [.f64] .f64 :=
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3e50000000000000#64)) (v# 2)
      (a64SgnIR (.let_ (.ofBits64 (v# 0)) (a64AsinKIR W)) (v# 1)))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64)) (a64SgnIR (.f64 wPI2h) (v# 1))
      (.ofBits64 (.word 0x7ff8000000000000#64)))))

/-- `acos`. -/
def acos64IR (W : A64Words) : Exp [.f64] .f64 :=
  .let_ (.bits64 (v# 0))
  (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word 0x3ff0000000000000#64))
    (.ite (.ult (v# 0) (.word 0x3c80000000000000#64)) (.f64 wPI2h)
      (.let_ (.ofBits64 (v# 0)) (.let_ (v# 2) (.let_ (v# 1) (a64AcosKIR W)))))
    (.ite (.ult (v# 0) (.word 0x3ff0000000000001#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 wZero64) (.f64 wPIh))
      (.ofBits64 (.word 0x7ff8000000000000#64)))))

end Mathri.Atan
