/-
The binary32 `asinh`, `acosh` and `atanh` `p0` programs, in a rounding mode `m`: the programs of
`Mathri.Asinh.F32.AnyMode.Fn` around a binary64 `log2` kernel given as an argument, with the last
rounding `Mathri.F32.rndBIR` (the conversion in round-to-nearest, on the words in the other
modes). Around the kernel with FMA `l64fKerIR` (the FMA-free `Mathri.Log2.l64nKerIR` with an FMA
at each step of the polynomial and in `lo`) they are `mathri_asinhf_p0`, `mathri_acoshf_p0`,
`mathri_atanhf_p0` (`asinhfFnFma`, …); around `Mathri.Log2.l64nKerIR`, their FMA-free variants
(`asinhfFnB`, …). `…_runM`: the program run in `m` is the model, the shell `asinhfGB`, … around
the kernel `asinhKerGM`, … of `Mathri.Asinh.F32.P0.Kernel`.

    l64fKerIR: as l64nKerIR, but
      q  = fma(w2, fma(w2, fma(wh, C7, C6), fma(wh, C5, C4)), fma(wh, C3, C2)),  w2 = wh·wh
      lo = fma(wh·(wh + (zl + zl)), q, fma(wh, cl, zl·C1h))
-/
module

public import Mathri.Asinh.F32.P0.Kernel
public import Mathri.F32.RndB

@[expose] public section

namespace Mathri.Asinh

set_option maxRecDepth 4000

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats
open Mathri.F32 (nan32 sgnOr wordOf)
open Mathri.Sinh (sgnInf wHalf)

/-! ## The kernel with FMA -/

/-- The binary64 `log2` kernel with FMA on `x` on top of `a`: the tuple `(h, l)`. -/
def l64fKerIR (W : L64Words) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ix: [x, a]
  (.note (.rem "\nThe log2 kernel: h + l ~ log2 x + 1024 - a (x normal, a from the context). x") <|
  .note (.rem "= 2^(kk - 1024)*z, and the top 7 bits of the mantissa of z index r ~ 1/z and Lh") <|
  .note (.rem "+ Ll ~ -log2 r.") <|
  .let_ "ix" (.bits64 (v# 0))
  -- u: [ix, x, a]
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  -- kk: [u, ix, x, a]
  (.let_ "kk" (.shr (v# 0) 52)
  -- iw: [kk, u, ix, x, a]
  (.let_ "iw" (.shr (v# 1) 45)
  -- z: [iw, kk, u, ix, x, a]
  (.let_ "z" (.ofBits64 (.iadd (.isub (v# 3) (.shl (v# 1) 52)) (.word 0x4000000000000000#64)))
  -- r: [z, iw, kk, u, ix, x, a]
  (.let_ "r" (l64TabIR W.R (v# 1))
  -- s0: [r, z, iw, kk, u, ix, x, a]
  (.note (.rem "the result is (kk - a) + Lh + Ll + log2(1 + w), where w = z*r - 1") <|
  .let_ "s0" (.add64 (.sub64 (.cvt64 (v# 3)) (v# 7)) (l64TabIR W.Lh (v# 2)))
  -- ll: [s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "ll" (l64TabIR W.Ll (v# 3))
  -- zh: [ll, s0, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nw = z*r - 1 as wh + zl: z and r are split into high and low parts, so that") <|
  .note (.rem "the error of the product is computed too") <|
  .let_ "zh" (hiIR (v# 3) 29)
  -- zo: [zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "zo" (.sub64 (v# 4) (v# 0))
  -- rh: [zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "rh" (hiIR (v# 4) 31)
  -- A: [rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "A" (.sub64 (.mul64 (v# 2) (v# 5)) (.f64 wOne64))
  -- B: [A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "B" (.mul64 (v# 2) (v# 6))
  -- E: [B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "E" (.sub64 (.mul64 (v# 3) (.sub64 (v# 7) (v# 2))) (.sub64 (v# 0) (.mul64 (v# 3) (v# 2))))
  -- wh: [E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "wh" (.add64 (v# 2) (v# 1))
  -- zl: [wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "zl" (.add64 (.add64 (.sub64 (v# 3) (v# 0)) (v# 2)) (v# 1))
  -- w1: [zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nlog2(1 + w) ~ (c1a + c1b)*w + w^2*q(w): th = w1*c1a, from the top part w1 of") <|
  .note (.rem "wh, is the large term and the rest goes into the low part") <|
  .let_ "w1" (hiIR (v# 1) 27)
  -- th: [w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "th" (.mul64 (v# 0) (.f64 (wC1a W)))
  -- t1: [th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "t1" (.mul64 (.sub64 (v# 3) (v# 1)) (.f64 (wC1a W)))
  -- w2: [t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "w2" (.mul64 (v# 4) (v# 4))
  -- q: [w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "q" (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 5) (.f64 W.wC7) (.f64 W.wC6))
      (.fma64 (v# 5) (.f64 W.wC5) (.f64 W.wC4)))
    (.fma64 (v# 5) (.f64 W.wC3) (.f64 W.wC2h)))
  -- lo: [q, w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "lo" (.fma64 (.mul64 (v# 6) (.add64 (v# 6) (.add64 (v# 5) (v# 5)))) (v# 0)
    (.fma64 (v# 6) (.f64 (wC1b W)) (.mul64 (v# 5) (.f64 W.wC1h))))
  -- h: [lo, q, w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.note (.rem "\nFast2Sum of s0 + th: h is the result, e its rounding error") <|
  .let_ "h" (.add64 (v# 15) (v# 4))
  -- e: [h, lo, q, w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x, a]
  (.let_ "e" (.add64 (.sub64 (v# 16) (v# 0)) (v# 5))
  -- [e, h, lo, q, w2, t1, th, w1, zl, wh, E, B, A, rh, zo, zh, ll, s0, r, z, iw, kk, u, ix, x,
  --  a]
  (.tcons (v# 1) (.tcons (.add64 (.add64 (.add64 (v# 0) (v# 5)) (v# 2)) (v# 16))
    .tnil))))))))))))))))))))))))))

set_option maxRecDepth 8000 in
private theorem l64fKerIR_evalM (m : Mode) (pool : Nat → Binary32) (W : L64Words) {Γ : List Ty}
    (x a : Binary64) (ρ : Env Γ) :
    (l64fKerIR W).evalM m pool (.cons x (.cons a ρ)) =
      ((l64fKerM m W x a).1, (l64fKerM m W x a).2, ()) := by
  simp only [l64fKerIR, hiIR, l64TabIR, Exp.evalM, Env.get]
  rfl

set_option maxRecDepth 8000 in
private theorem l64nKerIR_evalM' (m : Mode) (pool : Nat → Binary32) (W : L64Words) {Γ : List Ty}
    (x a : Binary64) (ρ : Env Γ) :
    (l64nKerIR W).evalM m pool (.cons x (.cons a ρ)) =
      ((l64nKerM m W x a).1, (l64nKerM m W x a).2, ()) := by
  simp only [l64nKerIR, hiIR, l64TabIR, Exp.evalM, Env.get]
  rfl

/-! ## The shells -/

/-- `asinhf` around a kernel on `ax`, its last rounding `rndBF m`, with the tiny path. -/
def asinhfGB (m : Mode) (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then x
    else sgnOr (ExecFloat.Binary.abs (F32.rndBF m (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then sgnInf x
  else nan32

/-- `atanhf` around a kernel on `ax`, its last rounding `rndBF m`, with the tiny path. -/
def atanhfGB (m : Mode) (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800000#32).toNat then
    if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then x
    else sgnOr (ExecFloat.Binary.abs (F32.rndBF m (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x3f800001#32).toNat then sgnInf x
  else nan32

/-- `acoshf` around a kernel on `ux`, its last rounding `rndBF m`. -/
def acoshfGB (m : Mode) (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x - 0x3f800000#32).toNat < (0x40000000#32).toNat then
    F32.rndBF m (ker (wordOf x))
  else if (wordOf x - 0x3f800000#32).toNat < (0x40000001#32).toNat then
    ExecFloat.Binary.ofNatBits 0x7f800000
  else nan32

/-! ## The programs -/

section
variable (ker : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]))

/-- `L(u)` around `ker`, in a context `[u, …]`. -/
def lpGIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  -- [vh, u, …]
  .note (.rem "\nL(u) ~ log(1 + u): 1 + u = vh + vl, q = vl/vh corrects what vh loses, and") <|
  .note (.rem "log(1 + u) ~ h*LN2 + (l*LN2 + q), h + l ~ log2 vh, LN2 ~ log 2") <|
  .let_ "vh" (.add64 (.f64 wOne) (.var .zero))
  -- [q, vh, u, …]
  (.let_ "q" (.div64 (.sub64 (.var (.succ .zero)) (.sub64 (.var .zero) (.f64 wOne))) (.var .zero))
  -- [ux, q, vh, u, …]
  (.let_ "vb" (.bits64 (.var (.succ .zero)))
  -- [a, ux, q, vh, u, …]
  (.note (.rem "the scaling of a subnormal input by 2^52 with bias a = 1076 (vh >= 1 is never") <|
  .note (.rem "subnormal)") <|
  .let_ "a" (.ite (.ult (.var .zero) (.word wMinN)) (.f64 w1076) (.f64 w1024))
  -- [x', a, ux, q, vh, u, …]
  (.let_ "xp" (.ite (.ult (.var (.succ .zero)) (.word wMinN))
      (.mul64 (.var (.succ (.succ (.succ .zero)))) (.f64 w2p52))
      (.var (.succ (.succ (.succ .zero)))))
  -- [l, h, x', a, ux, q, vh, u, …]
  (.unpack (names := ["h", "l"]) ker
    (.add64 (.mul64 (.var (.succ .zero)) (.f64 wLn2))
      (.add64 (.mul64 (.var .zero) (.f64 wLn2))
        (.var (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))

/-- `asinh a` around `ker`, in a context `[ax, …]`. -/
def asinhKerGIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- [a, ax, …]
  .note (.rem "arsinh a = log(1 + u), u = a + a^2/(1 + sqrt(1 + a^2))") <|
  .let_ "a" (.ext (.ofBits (.var .zero)))
  -- [a2, a, ax, …]
  (.let_ "a2" (.mul64 (.var .zero) (.var .zero))
  (.let_ "u" (.add64 (.var (.succ .zero)) (.div64 (.var .zero)
      (.add64 (.f64 wOne) (.sqrt64 (.add64 (.f64 wOne) (.var .zero))))))
    (lpGIR ker)))

/-- `acosh x` around `ker`, in a context `[ux, …]`. -/
def acoshKerGIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- [t, ux, …]
  .note (.rem "arcosh x = log(1 + u), u = t + sqrt(t(t + 2)), t = x - 1") <|
  .let_ "t" (.sub64 (.ext (.ofBits (.var .zero))) (.f64 wOne))
  (.let_ "u" (.add64 (.var .zero) (.sqrt64 (.mul64 (.var .zero) (.add64 (.var .zero) (.f64 wTwo)))))
    (lpGIR ker))

/-- `atanh a` around `ker`, in a context `[ax, …]`. -/
def atanhKerGIR {Γ : List Ty} : Exp (.u32 :: Γ) .f64 :=
  -- [a, ax, …]
  .note (.rem "artanh a = log(1 + u)/2, u = 2a/(1 - a)") <|
  .let_ "a" (.ext (.ofBits (.var .zero)))
  (.mul64 (.let_ "u" (.div64 (.add64 (.var .zero) (.var .zero)) (.sub64 (.f64 wOne) (.var .zero)))
    (lpGIR ker)) (.f64 wHalf))

/-- `asinhf` around `ker`. -/
def asinhfIRB : Exp [.f32] .f32 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "asinhf, faithful in every rounding mode: the binary64 logarithm on a = |x|, one") <|
  .note (.rem "rounding to float (absolute value taken), then the sign of x") <|
  .let_ "ux" (.bits (.var .zero))
  (.let_ "ax" (.and (.var .zero) (.word 0x7fffffff#32))
  (.ite (.ult (.var .zero) (.word 0x7f800000#32))
    (.note (.rem "\nfinite x: |x| < 2^-12 returns x (underflow raised for a subnormal x)") <|
    .ite (.ult (.var .zero) (.word 0x39800000#32))
      (.flag .underflow (v# 2) (v# 2))
      (.ofBits (.xor (.bits (.abs (F32.rndBIR (asinhKerGIR ker))))
        (.and (.var (.succ .zero)) (.word 0x80000000#32)))))
    (.note (.rem "\n+-inf returns inf with the sign of x, NaN returns the quiet NaN") <|
    .ite (.ult (.var .zero) (.word 0x7f800001#32))
      (.ofBits (.xor (.word 0x7f800000#32) (.and (.var (.succ .zero)) (.word 0x80000000#32))))
      (.ofBits (.word 0x7fc00000#32)))))

/-- `atanhf` around `ker`. -/
def atanhfIRB : Exp [.f32] .f32 :=
  .note (.rem "atanhf, faithful in every rounding mode: the binary64 logarithm on a = |x|, one") <|
  .note (.rem "rounding to float (absolute value taken), then the sign of x") <|
  .let_ "ux" (.bits (.var .zero))
  (.let_ "ax" (.and (.var .zero) (.word 0x7fffffff#32))
  (.ite (.ult (.var .zero) (.word 0x3f800000#32))
    (.note (.rem "\n|x| < 1: |x| < 2^-12 returns x (underflow raised for a subnormal x)") <|
    .ite (.ult (.var .zero) (.word 0x39800000#32))
      (.flag .underflow (v# 2) (v# 2))
      (.ofBits (.xor (.bits (.abs (F32.rndBIR (atanhKerGIR ker))))
        (.and (.var (.succ .zero)) (.word 0x80000000#32)))))
    (.note (.rem "\n|x| = 1: inf with the sign of x, raising divide-by-zero; |x| > 1 or NaN:") <|
    .note (.rem "quiet NaN") <|
    .ite (.ult (.var .zero) (.word 0x3f800001#32))
      (.flag .divByZero (.f32 0)
        (.ofBits (.xor (.word 0x7f800000#32) (.and (.var (.succ .zero)) (.word 0x80000000#32)))))
      (.flag .invalid (v# 2) (.ofBits (.word 0x7fc00000#32))))))

/-- `acoshf` around `ker`. -/
def acoshfIRB : Exp [.f32] .f32 :=
  .note (.rem "acoshf, faithful in every rounding mode: for finite x >= 1 the binary64") <|
  .note (.rem "logarithm and one rounding to float. ux - bits(1) < 0x40000000 (unsigned)") <|
  .note (.rem "selects 1 <= x < inf.") <|
  .let_ "ux" (.bits (.var .zero))
  (.ite (.ult (.isub (.var .zero) (.word 0x3f800000#32)) (.word 0x40000000#32))
    (F32.rndBIR (acoshKerGIR ker))
    (.note (.rem "\n+inf returns +inf; x < 1 or NaN returns a quiet NaN") <|
    .ite (.ult (.isub (.var .zero) (.word 0x3f800000#32)) (.word 0x40000001#32))
      (.ofBits (.word 0x7f800000#32))
      (.flag .invalid (v# 1) (.ofBits (.word 0x7fc00000#32)))))

end

/-- `mathri_asinhf_p0`. -/
def asinhfFnFma (W : L64Words) (name : String) : Fn1 := ⟨name, asinhfIRB (l64fKerIR W)⟩
/-- `mathri_acoshf_p0`. -/
def acoshfFnFma (W : L64Words) (name : String) : Fn1 := ⟨name, acoshfIRB (l64fKerIR W)⟩
/-- `mathri_atanhf_p0`. -/
def atanhfFnFma (W : L64Words) (name : String) : Fn1 := ⟨name, atanhfIRB (l64fKerIR W)⟩
/-- `mathri_asinhf_p0` without FMA. -/
def asinhfFnB (W : L64Words) (name : String) : Fn1 := ⟨name, asinhfIRB (l64nKerIR W)⟩
/-- `mathri_acoshf_p0` without FMA. -/
def acoshfFnB (W : L64Words) (name : String) : Fn1 := ⟨name, acoshfIRB (l64nKerIR W)⟩
/-- `mathri_atanhf_p0` without FMA. -/
def atanhfFnB (W : L64Words) (name : String) : Fn1 := ⟨name, atanhfIRB (l64nKerIR W)⟩

/-! ## The programs in the mode `m` are the models -/

section
variable (m : Mode) (pool : Nat → Binary32)
  {ker : ∀ {Γ : List Ty}, Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64])}
  {K : Binary64 → Binary64 → Binary64 × Binary64}
  (hk : ∀ {Γ : List Ty} (x a : Binary64) (ρ : Env Γ),
    ker.evalM m pool (.cons x (.cons a ρ)) = ((K x a).1, (K x a).2, ()))
include hk

private theorem lpGIR_evalM {Γ : List Ty} (u : Binary64) (ρ : Env Γ) :
    (lpGIR ker).evalM m pool (.cons u ρ) = lpGM m K u := by
  simp only [lpGIR, lpGM, Exp.evalM, hk, Env.pushT, List.reverseAux, Env.get,
    decide_eq_true_eq]

private theorem asinhKerGIR_evalM {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (asinhKerGIR ker).evalM m pool (.cons ax ρ) = asinhKerGM m K ax := by
  simp only [asinhKerGIR, Exp.evalM, Env.get, lpGIR_evalM m pool hk]
  rfl

private theorem acoshKerGIR_evalM {Γ : List Ty} (ux : BitVec 32) (ρ : Env Γ) :
    (acoshKerGIR ker).evalM m pool (.cons ux ρ) = acoshKerGM m K ux := by
  simp only [acoshKerGIR, Exp.evalM, Env.get, lpGIR_evalM m pool hk]
  rfl

private theorem atanhKerGIR_evalM {Γ : List Ty} (ax : BitVec 32) (ρ : Env Γ) :
    (atanhKerGIR ker).evalM m pool (.cons ax ρ) = atanhKerGM m K ax := by
  simp only [atanhKerGIR, Exp.evalM, Env.get, lpGIR_evalM m pool hk]
  rfl

private theorem asinhfIRB_evalM (x : Binary32) :
    (asinhfIRB ker).evalM m pool (.cons x .nil) = asinhfGB m (asinhKerGM m K) x := by
  unfold asinhfIRB
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, asinhKerGIR_evalM m pool hk,
    decide_eq_true_eq]
  rfl

private theorem atanhfIRB_evalM (x : Binary32) :
    (atanhfIRB ker).evalM m pool (.cons x .nil) = atanhfGB m (atanhKerGM m K) x := by
  unfold atanhfIRB
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, atanhKerGIR_evalM m pool hk,
    decide_eq_true_eq]
  rfl

private theorem acoshfIRB_evalM (x : Binary32) :
    (acoshfIRB ker).evalM m pool (.cons x .nil) = acoshfGB m (acoshKerGM m K) x := by
  unfold acoshfIRB
  simp only [Exp.evalM, Env.get, F32.rndBIR_evalM, acoshKerGIR_evalM m pool hk,
    decide_eq_true_eq]
  rfl

end

section
variable (m : Mode) (W : L64Words) (name : String) (x : Binary32)

theorem asinhfFnFma_runM :
    (asinhfFnFma W name).runM m x = asinhfGB m (asinhKerGM m (l64fKerM m W)) x :=
  asinhfIRB_evalM m _ (l64fKerIR_evalM m _ W) x

theorem acoshfFnFma_runM :
    (acoshfFnFma W name).runM m x = acoshfGB m (acoshKerGM m (l64fKerM m W)) x :=
  acoshfIRB_evalM m _ (l64fKerIR_evalM m _ W) x

theorem atanhfFnFma_runM :
    (atanhfFnFma W name).runM m x = atanhfGB m (atanhKerGM m (l64fKerM m W)) x :=
  atanhfIRB_evalM m _ (l64fKerIR_evalM m _ W) x

theorem asinhfFnB_runM :
    (asinhfFnB W name).runM m x = asinhfGB m (asinhKerGM m (l64nKerM m W)) x :=
  asinhfIRB_evalM m _ (l64nKerIR_evalM' m _ W) x

theorem acoshfFnB_runM :
    (acoshfFnB W name).runM m x = acoshfGB m (acoshKerGM m (l64nKerM m W)) x :=
  acoshfIRB_evalM m _ (l64nKerIR_evalM' m _ W) x

theorem atanhfFnB_runM :
    (atanhfFnB W name).runM m x = atanhfGB m (atanhKerGM m (l64nKerM m W)) x :=
  atanhfIRB_evalM m _ (l64nKerIR_evalM' m _ W) x

end

end Mathri.Asinh
