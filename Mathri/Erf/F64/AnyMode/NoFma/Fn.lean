/-
The FMA-free binary64 `erf` in the caller's mode (docs/erf.md), the fast path of `mathri_erf_cr` and the
interval version `mathri_erf_in` outside round-to-nearest. On `a = |x|`:

    2^-30 ≤ a < 95/16        the rows of `erf_cr`'s first stage: j = the integer nearest to 16·a, z = a - j/16,
                             (h, r) = the kernel on the row j (`Mathri.Erf.rowKerM`)
    a < 2^-30                h + l = k·(c·x - (c/3)·x³), c = 2/√π, k = 2^600 below 2^-400 (else 1), the
                             product with c exact up to one short term; the result is scaled back by 1/k
    95/16 ≤ a                1 - 2^-1022 in the mode (`cr`), `[1 - 2^-53, 1]` (`in`)

The pair `(h, l)` gives a rounding test (`cr`) or the two ends (`in`), whose slow path is the integer accurate
path of `erf_in`.
-/
module

public import Mathri.Erf.F64.AnyMode.NoFma.Ker
public import Mathri.Erf.F64.IN.Fn
public import Mathri.Erf.F64.IN.Row.Fn
public import Mathri.F64.ModeEnds
public import Mathri.F64.TinyStep

@[expose] public section

namespace Mathri.Erf

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of `2^-1022`, `2^-400`, `2^-100`, `2^-6`. -/
def nfMin : ℕ := 0x0010000000000000
def nfSc : ℕ := 0x26f0000000000000
def nfCu : ℕ := 0x39b0000000000000
def nfJ0 : ℕ := 0x3f90000000000000
/-- `2^600`, `2^-600`. -/
def nfUp : ℕ := 0x6570000000000000
def nfDn : ℕ := 0x1a70000000000000
/-- `2/√π = nfC1 + nfC2`, `nfC1` of 26 bits; `nfC3 = 2/(3·√π)`. -/
def nfC1 : ℕ := 0x3ff20dd750000000
def nfC2 : ℕ := 0x3e10a6db446b8ea4
def nfC3 : ℕ := 0x3fd812746b0379e7
/-- The widths of the tests: of the tiny pair and of the rows'. -/
def nfEt : ℕ := 0x3c00000000000000
/-- `2^-40`, the argument of the tiny arm in lanes that do not need it. -/
def nfSan : ℕ := 0x3d70000000000000
/-- The width of the rows' tests is `(C - 1)·nfEk + nfE0`, `C` the constant of the row: `1.5·2^-53` and
`2^-62.75`. -/
def nfEk : ℕ := 0x3ca8000000000000
def nfE0 : ℕ := 0x3c03000000000000

section
variable {Γ : List Ty}

/-- `j`, the integer nearest to `16·a`, from the word `ax` of `a < 95.5/16`. -/
def nfJIR : Exp (.u64 :: Γ) .u64 :=
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 nfJ0))) (.word 0#64)
    (.shr (.iadd (.shrv (.or (.and (v# 0) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
      (.isub (.word 1070#64) (.shr (v# 0) 52))) (.word 1#64)) 1)

/-- The rounding test with the width `h·k`, on `[k, l, h, …]`. -/
def zivVIR : Exp (.f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "Rounding test: lb and ub are h + l moved down and up by more than its error. If they \
      differ, return NaN (undecided).") <|
    .let_ "w" (.mul64 (v# 2) (v# 0)) <| .let_ "lb" (.add64 (v# 3) (.sub64 (v# 2) (v# 0))) <|
    .let_ "ub" (.add64 (v# 4) (.add64 (v# 3) (v# 1))) <|
    .ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))

/-- The two ends with the width `h·k`, on `[k, l, h, …]`; `slow` on `[d, ub, lb, w, k, l, h, …]`. -/
def endsVIR (slow : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64])) :
    Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  .note (.rem "Rounding test: lb and ub are h + l moved down and up by w, more than its error. If they \
      are equal, no double lies strictly between lb and the result, whatever the rounding mode.") <|
    .let_ "w" (.mul64 (v# 2) (v# 0)) <| .let_ "lb" (.add64 (v# 3) (.sub64 (v# 2) (v# 0))) <|
    .let_ "ub" (.add64 (v# 4) (.add64 (v# 3) (v# 1))) <|
    .note (.rem "If d, what lb lacks of h + l, exceeds w too, its sign tells on which side of lb the \
        result lies. Else the accurate path decides.") <|
    .let_ "d" (.add64 (.sub64 (v# 5) (v# 1)) (v# 4))
      (.ite (.ult (.and (.bits64 (v# 3)) (.word 0x7fffffffffffffff#64))
          (.ite (.eq (.bits64 (v# 2)) (.bits64 (v# 1)))
            (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0#64)))
        (.let_ "c" (v# 2) (.let_ "e" (.bits64 (v# 1)) endsSIR)) slow)

/-- The pair `(h, r)` of the rows and the width's factor `k`, on `[am, …]`, `am` the word of an `a` in `[2^-30, 95.5/16)`,
`j` the integer nearest to `16·a`. -/
def nfRowOf (j : Exp (.u64 :: Γ) .u64) (f : Bool) (T : List (BitVec 64)) : Exp (.u64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  .note (.rem "The rows: j is the integer nearest to 16*a, z = a - j/16, exact.") <|
  .let_ "j" j <|
  -- [z, j, am]
  .let_ "z" (.sub64 (.ofBits64 (v# 1)) (.sub64 (.ofBits64 (.iadd (v# 0) (.word (BitVec.ofNat 64 rwM))))
    (.f64 rwM))) <|
  .let_ "r" (.shl (.trunc (v# 1)) 4) <|
  .let_ "rp" (v# 0) <|
  .let_ "zz" (v# 2) <|
  .let_ "zs" (v# 0) <|
  -- [l, h, zs, zz, rp, r, z, j, am]
  .unpack (names := ["h", "l"]) (rowKerMIR f T) <|
  .tcons (v# 1) (.tcons (v# 0) (.tcons (.add64 (.mul64 (.sub64 (rwIR T (v# 5) 12) (.f64 0x3ff0000000000000))
    (.f64 nfEk)) (.f64 nfE0)) .tnil))

/-- `nfRowOf` with `nfJIR`. -/
abbrev nfRowIR (f : Bool) (T : List (BitVec 64)) : Exp (.u64 :: Γ) (.tup [.f64, .f64, .f64]) := nfRowOf nfJIR f T

/-- The tiny pair `(h, l)` of `k·erf X/k`, on `[xt, …]`, `xt` an `x` with `|x| < 2^-30`, normal or zero;
the result's context after it is `[l, h, ik, …]`, `ik = 1/k`. -/
def nfTinyIR {t : Ty} (body : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .f64 :: Γ) t) :
    Exp (.f64 :: Γ) t :=
  .note (.rem
      "Tiny: erf x ~ c*x - c/3*x^3, c = 2/sqrt(pi). Below 2^-400 the pair is of 2^600*x, so that no \
          product underflows; ik scales the result back, exactly.") <|
  -- [ax, x]
  .let_ "at" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) <|
  -- [sc, at, x]
  .let_ "sc" (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 nfSc))) (.f64 nfUp) (.f64 0x3ff0000000000000)) <|
  -- [ik, k, ax, x]
  .let_ "ik" (.ite (.ult (v# 1) (.word (BitVec.ofNat 64 nfSc))) (.f64 nfDn) (.f64 0x3ff0000000000000)) <|
  -- [X, ik, k, ax, x]
  .let_ "X" (.mul64 (v# 3) (v# 1)) <|
  -- [a, X, ik, …]: x where x^3 does not underflow, else 0
  .let_ "u" (.ite (.ult (v# 3) (.word (BitVec.ofNat 64 nfCu))) (.f64 0) (v# 4)) <|
  -- [Xh, u, X, ik, …]
  .let_ "Xh" (.ofBits64 (.and (.bits64 (v# 1)) (.word 0xfffffffff8000000#64))) <|
  -- [h, Xh, u, X, ik, …]
  .let_ "h" (.mul64 (.f64 nfC1) (v# 0)) <|
  -- [l, h, Xh, u, X, ik, k, ax, x]
  .let_ "l" (.add64 (.mul64 (.f64 nfC1) (.sub64 (v# 3) (v# 1)))
    (.sub64 (.mul64 (.f64 nfC2) (v# 3)) (.mul64 (.mul64 (v# 2) (v# 2)) (.mul64 (v# 3) (.f64 nfC3))))) <|
  body

end

/-! ## `erf_cr`'s fast path -/

/-- The fast path, on `[ax, ux, x]`. -/
def erfNfDirIR (f : Bool) (T : List (BitVec 64)) : Exp [.u64, .u64, .f64] .f64 :=
  .ite (.expect (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 wTiny64)))
      (.word (BitVec.ofNat 64 (wBig64 - wTiny64)))) true)
    -- [am, ax, ux, x]: in lanes outside the range, the word of 1
    (.let_ "am" (.ite (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 wTiny64)))
        (.word (BitVec.ofNat 64 (wBig64 - wTiny64)))) (v# 0) (.word 0x3ff0000000000000#64)) <|
      -- [k, l, h, am, ax, ux, x]
      .unpack (names := ["h", "l", "k"]) (nfRowIR f T) <|
        -- the sign of x into both, before the rounding: [sh, k, l, h, …], [sl, sh, …], [k, sl, sh, …]
        .let_ "sh" (.ofBits64 (.xor (.bits64 (v# 2)) (.and (v# 5) (.word 0x8000000000000000#64)))) <|
        .let_ "sl" (.ofBits64 (.xor (.bits64 (v# 2)) (.and (v# 6) (.word 0x8000000000000000#64)))) <|
        .let_ "w" (v# 2) <|
        zivVIR)
    -- tiny or huge, both computed
    (.let_ "xt" (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wTiny64))) (v# 2) (.f64 nfSan)) <|
      -- [s, xt, ax, ux, x], s = ±1 with the sign of x, then the step
      .let_ "s" (.ofBits64 (.or (.and (v# 2) (.word 0x8000000000000000#64)) (.word 0x3ff0000000000000#64))) <|
      .let_ "b" (stepIR false (.bits64 (v# 0)) (v# 0)) <|
      .let_ "t" (.let_ "xt" (v# 2) <| nfTinyIR (.let_ "k" (.f64 nfEt) (.mul64 zivVIR (v# 6)))) <|
      .ite (.ult (v# 4) (.word (BitVec.ofNat 64 wTiny64))) (v# 0) (v# 1))

/-- The fast path of `mathri_erf_cr` outside round-to-nearest, on a finite `x` with `|x| ≥ 2^-1022`. -/
def erfNfDirFn (f : Bool) (T : List (BitVec 64)) (name : String) : Fn1D :=
  ⟨name, .note (.rem "erf x rounded in the caller's mode, or NaN.") <|
    .let_ "ux" (.bits64 (v# 0)) <| .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
    erfNfDirIR f T⟩

/-! ## `erf_in` -/

/-- The interval version, on `[ax, ux, x]`. -/
def erfNfInIR (f : Bool) (T : List (BitVec 64)) : Exp [.u64, .u64, .f64] (.tup [.f64, .f64]) :=
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wBig64)))
      (.ite (.expect (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 wTiny64)))
          (.word (BitVec.ofNat 64 (wBig64 - wTiny64)))) true)
        -- [am, ax, ux, x]
        (.let_ "am" (.ite (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 wTiny64)))
            (.word (BitVec.ofNat 64 (wBig64 - wTiny64)))) (v# 0) (.word 0x3ff0000000000000#64)) <|
          -- [k, l, h, am, ax, ux, x]
          .unpack (names := ["h", "l", "k"]) (nfRowIR f T) <|
          .note (.rem "The ends of erf |x|, then the sign of x.") <|
          .unpack (names := ["lo", "hi"]) (endsVIR
              -- [d, ub, lb, w, k, l, h, am, ax, ux, x]: the ends of erf |x| from those of erf x
              (.note (.rem "Undecided: the accurate path.") <|
                .let_ "n" (accNCall eaNBody (v# 10)) <| .let_ "sg" (.word 0#64) cellInIR)) <|
            .tcons (oddEndIR (.succ .zero) .zero (v# 7)) (.tcons (oddEndIR .zero (.succ .zero) (v# 7)) .tnil))
        -- tiny
        (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 nfMin)))
          (.ite (.eq (v# 0) (.word 0#64)) (.tcons (v# 2) (.tcons (v# 2) .tnil))
            (.let_ "n" (accNCall eaNBody (v# 2)) <|
              .let_ "sg" (.and (v# 2) (.word 0x8000000000000000#64)) cellInIR))
          -- [xt, ax, ux, x]
          (.let_ "xt" (.ite (.ult (.isub (v# 0) (.word (BitVec.ofNat 64 nfMin)))
              (.word (BitVec.ofNat 64 (wTiny64 - nfMin)))) (v# 2) (.f64 nfSan)) <|
            nfTinyIR
              -- [l, h, Xh, u, X, ik, sc, at, xt, ax, ux, x], then k
              (.let_ "k" (.f64 nfEt) <| .unpack (names := ["lo", "hi"]) (endsVIR
                  -- [d, ub, lb, w, k, l, h, Xh, u, X, ik, sc, at, xt, ax, ux, x]
                  (.note (.rem "Undecided: the accurate path, scaled like the pair.") <|
                    .let_ "n" (accNCall eaNBody (v# 16)) <|
                    .let_ "sg" (.and (.bits64 (v# 17)) (.word 0x8000000000000000#64)) <|
                    .unpack (names := ["a", "b"]) cellInIR <|
                    -- [b, a, sg, n, d, …]
                    .tcons (.mul64 (v# 1) (v# 15)) (.tcons (.mul64 (v# 0) (v# 15)) .tnil))) <|
                -- [hi, lo, k, l, h, Xh, u, X, ik, …]
                .tcons (.mul64 (v# 1) (v# 8)) (.tcons (.mul64 (v# 0) (v# 8)) .tnil)))))
      -- ±(1 - 2^-54, 1)
      (.note (.rem "95/16 <= |x|: [1 - 2^-53, 1] with the sign of x")
        (.let_ "sg" (.and (v# 1) (.word 0x8000000000000000#64)) bigEndsIR)))
    (.note (.rem "+-inf gives [+-1, +-1], NaN gives [NaN, NaN]")
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
        (.tcons (.f64 eOne64) (.tcons (.f64 eOne64) .tnil))
        (.tcons (.f64 eMOne64) (.tcons (.f64 eMOne64) .tnil)))
      (.let_ "nan" (.ofBits64 (.word 0x7ff8000000000000#64)) (.tcons (v# 0) (.tcons (v# 0) .tnil)))))

/-- `mathri_erf_in` outside round-to-nearest, on every `x`. -/
def erfNfInFn (f : Bool) (T : List (BitVec 64)) (name : String) : Fn1DI :=
  ⟨name, .note (.rem "Bounds lo, hi with erf(x) between them, in every rounding mode.") <|
    .let_ "ux" (.bits64 (v# 0)) <| .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
    erfNfInIR f T⟩

end Mathri.Erf
