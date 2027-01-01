/-
The binary64 `powm1` with FMA in the caller's rounding mode, as MathriIR and its Lean model, from the kernel of `pow` of
every mode (`Mathri.Pow.F64.AnyMode`): with `a = |x|` and `th + tl ≈ y·log2 a`,

    1/16 ≤ |th| < 896       (h + l) - 1, for h + l ≈ 2^(th + tl)                                      (`midM`)
    2^-57 ≤ |th| < 1/16     e^(yh + yl) - 1 by the polynomial path of `expm1`, yh + yl ≈ (th + tl)·log 2   (`nearM`)
    |th| < 2^-57            y·log a, a double-double, scaled by 2^600                                 (`tinyM`)
    |th| ≥ 1100             +∞ or -1

each faithful (`Mathri.F64.fixDD`), and NaN, undecided, elsewhere: outside a guard on words (`anyG`: a normal `a ≠ 1`, a normal
`y` below `2^1012`, and `x > 0` or `|y| ≥ 2^53`, an even integer), for `896 ≤ |th| < 1100` and for a result that can be subnormal. The last two
of the paths are the ends, without a branch between them: nearly all pairs of a log-uniform vector take them.
-/
module

public import Mathri.Pow.F64.AnyMode.Spec
public import Mathri.Expm1.F64.AnyMode.Base
public import Mathri.Log.F64.Fn

@[expose] public section

namespace Mathri.Special.Powm1.F64.Any

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Pow.F64.AnyMode
open Mathri.Pow.F64.Fs (wC1h wC2 ddInIR fsLoIR fsqIR)
open Mathri.Log (wLnH wLnL)
open Mathri.Expm1 (polyArm polyIR wNegFar wMOne)

/-- The words of `1/16`, `2^-57`, `1100` and `2^-1020`. -/
def wMidT : BitVec 64 := 0x3fb0000000000000#64
def wTinyT : BitVec 64 := 0x3c60000000000000#64
def wHugeT : BitVec 64 := 0x4091300000000000#64
def wLowT : BitVec 64 := 0x0030000000000000#64
/-- `2^600` and `2^-600`. -/
def wUp : ℕ := 0x6570000000000000
def wDn : ℕ := 0x1a70000000000000

/-! ## The guard -/

/-- `|x|` normal, `2^-1022 ≤ |y| < 2^1012` (the product with `log2 |x|` never overflows), `|x| ≠ 1`, and `x > 0` or `|y| ≥ 2^53`; on `[ay, ax, y, x]`. -/
def anyGIR : Exp [.u64, .u64, .f64, .f64] .bool :=
  .eq (.or
      (.or (.ite (.ult (.isub (v# 1) (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64)) (.word 0#64) (.word 1#64))
        (.ite (.ult (.isub (v# 0) (.word 0x0010000000000000#64)) (.word 0x7f20000000000000#64)) (.word 0#64) (.word 1#64)))
      (.or (.ite (.eq (v# 1) (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))
        (.and (.shr (.bits64 (v# 3)) 63)
          (.ite (.ult (v# 0) (.word 0x4340000000000000#64)) (.word 1#64) (.word 0#64)))))
    (.word 0#64)

/-! ## The endings -/

/-- `(h + l) - 1`. -/
noncomputable def midM (m : Mode) (h l : Binary64) : Binary64 :=
  let c := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits h)).toNat < (0x3ff0000000000000#64).toNat
  let a := if c then d64 wMOne else h
  let b := if c then h else d64 wMOne
  let s := ExecFloat.Binary.add a b m
  let e := ExecFloat.Binary.sub b (ExecFloat.Binary.sub s a m) m
  fixDD m s (ExecFloat.Binary.add e l m)

/-- `midM` on `[l, h, …]`. -/
def midIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "s + e = h - 1, the larger magnitude first.") <|
  .let_ "a" (.ite (.ult (.bits64 (v# 1)) (.word 0x3ff0000000000000#64)) (.f64 wMOne) (v# 1)) <|
  .let_ "b" (.ite (.ult (.bits64 (v# 2)) (.word 0x3ff0000000000000#64)) (v# 2) (.f64 wMOne)) <|
  .let_ "s" (.add64 (v# 1) (v# 0)) <|
  .let_ "e" (.sub64 (v# 1) (.sub64 (v# 0) (v# 2))) <|
  .let_ "le" (.add64 (v# 0) (v# 4)) <|
  .let_ "sh" (v# 2) (.let_ "tl" (v# 1) fixDDIR)

theorem midIR_evalM (m : Mode) (pool : ℕ → Binary32) {Γ : List Ty} (h l : Binary64) (ρ : Env Γ) :
    midIR.evalM m pool (.cons l (.cons h ρ)) = midM m h l := by
  simp only [midIR, Exp.evalM, Env.get, fixDDIR_evalM, decide_eq_true_eq]
  rfl

/-- The double-double `(yh, yl)` of `(th + tl)·log 2`, normalised. -/
noncomputable def lnDD (m : Mode) (th tl : Binary64) : Binary64 × Binary64 :=
  let p := ExecFloat.Binary.mul th (d64 wLnH) m
  let q := ExecFloat.Binary.add (ExecFloat.Binary.fma th (d64 wLnH) (-p) m)
    (ExecFloat.Binary.fma th (d64 wLnL) (ExecFloat.Binary.mul tl (d64 wLnH) m) m) m
  let yh := ExecFloat.Binary.add p q m
  (yh, ExecFloat.Binary.add (ExecFloat.Binary.sub p yh m) q m)

/-- `e^(yh + yl) - 1` on the polynomial path. -/
noncomputable def nearM (m : Mode) (th tl : Binary64) : Binary64 :=
  let y := lnDD m th tl
  let p := polyArm m y.1
  fixDD m p.1 (ExecFloat.Binary.add p.2.1 (ExecFloat.Binary.fma y.2 p.1 y.2 m) m)

/-- `nearM` on `[tl, th, …]`. -/
def nearIR {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "yh + yl = (th + tl)*log(2).") <|
  .let_ "p" (.mul64 (v# 1) (.f64 wLnH)) <|
  .let_ "q" (.add64 (.fma64 (v# 2) (.f64 wLnH) (.neg64 (v# 0))) (.fma64 (v# 2) (.f64 wLnL) (.mul64 (v# 1) (.f64 wLnH)))) <|
  .let_ "yh" (.add64 (v# 1) (v# 0)) <|
  .let_ "yl" (.add64 (.sub64 (v# 2) (v# 0)) (v# 1)) <|
  .let_ "y" (v# 1) <| polyIR <|
    .note (.rem "e^(yh+yl) - 1 = (e^yh - 1) + yl*(1 + s), about.") <|
    .let_ "c" (.fma64 (v# 13) (v# 8) (v# 13)) <|
    .let_ "lc" (.add64 (v# 2) (v# 0)) <|
    .let_ "sh" (v# 10) (.let_ "tl" (v# 1) fixDDIR)

theorem nearIR_evalM (m : Mode) (pool : ℕ → Binary32) {Γ : List Ty} (th tl : Binary64) (ρ : Env Γ) :
    nearIR.evalM m pool (.cons tl (.cons th ρ)) = nearM m th tl := by
  simp only [nearIR, Exp.evalM, Env.get, Mathri.Expm1.polyIR_evalM]
  rfl

/-- `y·log a` for `sh + lo ≈ log2 a`. -/
noncomputable def tinyM (m : Mode) (y sh lo : Binary64) : Binary64 :=
  let g := ExecFloat.Binary.mul sh (d64 wLnH) m
  let d := ExecFloat.Binary.add (ExecFloat.Binary.fma sh (d64 wLnH) (-g) m)
    (ExecFloat.Binary.fma sh (d64 wLnL) (ExecFloat.Binary.mul lo (d64 wLnH) m) m) m
  let Y := ExecFloat.Binary.mul y (d64 wUp) m
  let p := ExecFloat.Binary.mul Y g m
  ExecFloat.Binary.mul (fixDD m p (ExecFloat.Binary.fma Y d (ExecFloat.Binary.fma Y g (-p) m) m)) (d64 wDn) m

/-- The ends on `[tl, th, lo, r2, sh, ph, ll, s0, r, y, …]`. -/
def endsIR {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "A tiny or a huge exponent, without a branch between the two: y*log|x|, +inf or -1.") <|
  .let_ "w" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .flag .overflow (.ite (.ult (.isub (.bits64 (v# 2)) (.word wHugeT)) (.word 0x3f5ed00000000001#64))
    (.f64 0x7fe0000000000000) (.f64 0)) <|
  .let_ "far" (.ite (.ult (.xor (.bits64 (v# 10)) (.bits64 (v# 5))) (.word 0x8000000000000000#64))
    (.ofBits64 (.word 0x7ff0000000000000#64)) (.f64 wMOne)) <|
  .let_ "ys" (.ite (.ult (v# 1) (.word wTinyT)) (v# 11) (.f64 0)) <|
  -- [ys, far, w, tl, th, lo, r2, sh, …]
  .note (.rem "g + d = log|x|, Y*g + Y*d the product, Y = 2^600*y.") <|
  .let_ "g" (.mul64 (v# 7) (.f64 wLnH)) <|
  .let_ "d" (.add64 (.fma64 (v# 8) (.f64 wLnH) (.neg64 (v# 0))) (.fma64 (v# 8) (.f64 wLnL) (.mul64 (v# 6) (.f64 wLnH)))) <|
  .let_ "Y" (.mul64 (v# 2) (.f64 wUp)) <|
  .let_ "p" (.mul64 (v# 0) (v# 2)) <|
  .let_ "q" (.fma64 (v# 1) (v# 2) (.fma64 (v# 1) (v# 3) (.neg64 (v# 0)))) <|
  .let_ "t" (.mul64 (.let_ "sh" (v# 1) (.let_ "tl" (v# 1) fixDDIR)) (.f64 wDn)) <|
  -- [t, q, p, Y, d, g, ys, far, w, …]
  .ite (.ult (v# 8) (.word wTinyT)) (v# 0) (v# 7)

/-! ## The kernel -/

/-- The exponential of the kernel of `pow` (`Mathri.Pow.F64.AnyMode.kIRt`) on `[tl, th, lo, r2, sh, ph, ll, s0, r, y, …]`, then
`fin` on `[l, h, …]`. -/
def expIR (E : List (BitVec 64)) {Γ : List Ty} (fin : (Δ : List Ty) → Exp (.f64 :: .f64 :: Δ) .f64) :
    Exp (.f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  .note (.rem "v = 256*y*m + 1.5*2^36, m about sh + lo: its word rounds 256*y*m to the integer") <|
  .note (.rem "n in any mode. rr = th - n/256.") <|
  .let_ "v" (Mathri.F64.maIR true (.mul64 (v# 9) (.f64 w256)) (Mathri.F64.maIR true (v# 3) (.f64 wC2) (v# 4)) (.f64 wSh36)) <|
  .let_ "kb" (.iadd (.bits64 (v# 0)) (.word (0x8000#64))) <|
  .let_ "kd" (.mul64 (.sub64 (.ofBits64 (.and (v# 0) (.word (0xffffffffffff0000#64)))) (.f64 wSh36)) (.f64 wI256)) <|
  .let_ "rr" (.sub64 (v# 4) (v# 0)) <|
  .note (.rem "T*(1 + Tt) = 2^(n/256) from the table; the shift puts n's exponent into T.") <|
  .let_ "w" (.shr (v# 2) 16) <|
  .let_ "j" (.shl (.and (v# 0) (.word 255#64)) 1) <|
  .let_ "T" (.ofBits64 (.iadd (.shl (v# 1) 44) (.table "" E (.trunc (v# 0))))) <|
  .let_ "Tt" (.ofBits64 (.table "" E (.trunc (.iadd (v# 1) (.word 1#64))))) <|
  .note (.rem "q = (1 + Tt)*2^(rr + tl) - 1.") <|
  .let_ "re" (.add64 (v# 4) (v# 8)) <|
  .let_ "e2" (.mul64 (v# 0) (v# 0)) <|
  .let_ "q" (fsqIR false (v# 6) (v# 1) (v# 0) (v# 10) (v# 2)) <|
  .note (.rem "h + l = T + T*q, renormalised: the difference h - T is exact.") <|
  .let_ "h" (Mathri.F64.maIR true (v# 4) (v# 0) (v# 4)) <|
  .let_ "d" (.sub64 (v# 0) (v# 5)) <|
  .let_ "l" (lowIR true (v# 6) (v# 2) (v# 0)) <|
  .let_ "h1" (v# 2) (.let_ "l1" (v# 1) (fin _))

/-- On `[ll, s0, r, y, …]`. -/
def coreIR (E : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: .f64 :: Γ) .f64 :=
  let nan {Δ : List Ty} : Exp Δ .f64 := .ofBits64 (.word 0x7ff8000000000000#64)
  .note (.rem "Any rounding mode. sh = s0 + C1*r is about log2|x|, lo what it lacks.") <|
  .let_ "ph" (.mul64 (v# 2) (.f64 wC1h)) <|
  .let_ "sh" (.add64 (v# 2) (v# 0)) <|
  .let_ "r2" (.mul64 (v# 4) (v# 4)) <|
  .let_ "lo" (fsLoIR false (v# 0) (v# 5) (v# 1) (v# 4) (v# 2) (v# 3)) <|
  .note (.rem "th + tl = y*(sh + lo).") <|
  .let_ "th" (.mul64 (v# 7) (v# 2)) <|
  .let_ "tl" (Mathri.F64.maIR true (v# 8) (v# 1) (peIR true (v# 8) (v# 3) (v# 0))) <|
  .ite (.expect (.eq (.or
      (.ite (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wMidT)) (.word (wThA - wMidT)))
        (.word 0#64) (.word 1#64))
      (.ite (.ult (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word wTlA)) (.word 0#64) (.word 1#64)))
      (.word 0#64)) true)
    (expIR E fun _ => midIR) <|
  .ite (.ult (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wTinyT)) (.word (wHugeT - wTinyT)))
    (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wMidT)) nearIR nan)
    (.ite (.expect (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word wLowT)) false) nan endsIR)

/-- The program on `[y, x]`. -/
def anyIR (T E : List (BitVec 64)) : Exp [.f64, .f64] .f64 :=
  .let_ "ax" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .let_ "ay" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) <|
  .note (.rem "|x| and y normal, |y| < 2^1012, |x| not 1, and x > 0 or y an even integer from 2^53 up; else NaN (undecided).") <|
  .ite (.expect anyGIR true)
    (.let_ "a" (.ofBits64 (v# 1)) <|
      ddInIR false T <|
      .unpack (ts := [.f64, .f64, .f64, .f64]) (names := ["y", "r", "s0", "ll"])
        (.tcons (v# 9) (.tcons (v# 2) (.tcons (v# 1) (.tcons (v# 0) .tnil)))) (coreIR E))
    (.ofBits64 (.word 0x7ff8000000000000#64))

def anyFn (T E : List (BitVec 64)) (name : String) : Fn2D := ⟨name, anyIR T E⟩

end Mathri.Special.Powm1.F64.Any
