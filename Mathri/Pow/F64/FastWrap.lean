/-
Positive-normal fast-path wrappers for the binary64 powers (`pow`, `powr`, `pown`), for `p0`,
`cr`, and `in` (both FMA and FMA-free):

* On normal positive finite `x ≠ 1` and `2^-70 ≤ |y| < 2^64` (plus `y ≠ 1` for `in`), the fast
  path runs `l64KerNIR nf L` directly on `(x, 1024)` (no shell branches, no `yOddD`/`yNotIntD`,
  no subnormal scaling), checks `|th| < 1020` (`p0`) or `|th| < 1021` (`cr`/`in`) in one integer
  compare, and finishes `e64Ker` + Ziv / scaling straight-line, with a positive-only interval
  decoder (`magPosIR64`) for `in`.
* Everything else falls through to a `.cold` call of the existing full shell (`powIR`, `powrIR`,
  `pownIR`, `powIRI`, `powrIRI`, `pownIRI`).
* Every wrapper is proved bit-for-bit equal in both `evalP` and `failsP` to its slow program, so
  all existing accuracy, rounding, exception, and TMD theorems transfer directly.
-/
module

public import Mathri.Pow.F64.CR.FnEval
public import Mathri.Pow.F64.CR.FnN
public import Mathri.Pow.F64.CR.SpecN
public import Mathri.Pow.F64.CR.SpecR
public import Mathri.Pow.F64.IN.SpecN
import Mathri.F64.Class
import Mathri.F64.Scale
import Mathri.Pow.F64.Shell

@[expose] public section

namespace Mathri.Pow

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words l64KerN l64KerNIR l64KerNIR_eval wMinN w1024)
open Mathri.Exp2 (E64Words absF)

set_option exponentiation.threshold 2000
set_option maxRecDepth 16000

/-! ## Fast-path predicates -/

/-- `0x0010000000000000 ≤ ux < 0x7ff0000000000000` (positive normal finite `x`), `ux ≠ 1.0`,
and `0x3b90000000000000 ≤ ay < 0x43f0000000000000` (`2^-70 ≤ |y| < 2^64`). -/
def pq64FastW (ux ay : BitVec 64) : Bool :=
  decide ((((if decide ((ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat)
      then 0#64 else 1#64) |||
    (if decide ((ay - 0x3b90000000000000#64).toNat < (0x0860000000000000#64).toNat)
      then 0#64 else 1#64)) |||
    (if decide (ux = 0x3ff0000000000000#64) then 1#64 else 0#64)) = 0#64)

def pq64FastIR {Γ : List Ty} (ux ay : Exp Γ .u64) : Exp Γ .bool :=
  .eq (.or (.or
    (.ite (.ult (.isub ux (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
      (.word 0#64) (.word 1#64))
    (.ite (.ult (.isub ay (.word 0x3b90000000000000#64)) (.word 0x0860000000000000#64))
      (.word 0#64) (.word 1#64)))
    (.ite (.eq ux (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- Same as `pq64FastW`, plus `uy ≠ 1.0` (for `pow_in` / `powr_in`). -/
def pq64FastInW (ux uy ay : BitVec 64) : Bool :=
  decide (((((if decide ((ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat)
      then 0#64 else 1#64) |||
    (if decide ((ay - 0x3b90000000000000#64).toNat < (0x0860000000000000#64).toNat)
      then 0#64 else 1#64)) |||
    (if decide (ux = 0x3ff0000000000000#64) then 1#64 else 0#64)) |||
    (if decide (uy = 0x3ff0000000000000#64) then 1#64 else 0#64)) = 0#64)

def pq64FastInIR {Γ : List Ty} (ux uy ay : Exp Γ .u64) : Exp Γ .bool :=
  .eq (.or (.or (.or
    (.ite (.ult (.isub ux (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
      (.word 0#64) (.word 1#64))
    (.ite (.ult (.isub ay (.word 0x3b90000000000000#64)) (.word 0x0860000000000000#64))
      (.word 0#64) (.word 1#64)))
    (.ite (.eq ux (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64)))
    (.ite (.eq uy (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- Fast test for `pown_p0`: positive finite `x` and `n ≠ 0`. -/
def pq64FastNP0W (ux n : BitVec 64) : Bool :=
  decide (((if decide ((ux - 1#64).toNat < (0x7fefffffffffffff#64).toNat) then 0#64 else 1#64) |||
    (if decide (n = 0#64) then 1#64 else 0#64)) = 0#64)

def pq64FastNP0IR {Γ : List Ty} (ux n : Exp Γ .u64) : Exp Γ .bool :=
  .eq (.or
    (.ite (.ult (.isub ux (.word 1#64)) (.word 0x7fefffffffffffff#64)) (.word 0#64) (.word 1#64))
    (.ite (.eq n (.word 0#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- Fast test for `pown_cr`: positive normal `x ≠ 1`, `0 < |n| ≤ 2^53`. -/
def pq64FastNCRW (ux n : BitVec 64) : Bool :=
  decide (((((if decide ((ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat)
      then 0#64 else 1#64) |||
    (if decide ((n + 0x20000000000000#64).toNat < (0x40000000000001#64).toNat)
      then 0#64 else 1#64)) |||
    (if decide (ux = 0x3ff0000000000000#64) then 1#64 else 0#64)) |||
    (if decide (n = 0#64) then 1#64 else 0#64)) = 0#64)

def pq64FastNCRIR {Γ : List Ty} (ux n : Exp Γ .u64) : Exp Γ .bool :=
  .eq (.or (.or (.or
    (.ite (.ult (.isub ux (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
      (.word 0#64) (.word 1#64))
    (.ite (.ult (.iadd n (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
      (.word 0#64) (.word 1#64)))
    (.ite (.eq ux (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64)))
    (.ite (.eq n (.word 0#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-- Fast test for `pown_in`: positive normal `x ≠ 1`, `0 < |n| ≤ 2^53`, `n ≠ 1`. -/
def pq64FastNInW (ux n : BitVec 64) : Bool :=
  decide ((((((if decide ((ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat)
      then 0#64 else 1#64) |||
    (if decide ((n + 0x20000000000000#64).toNat < (0x40000000000001#64).toNat)
      then 0#64 else 1#64)) |||
    (if decide (ux = 0x3ff0000000000000#64) then 1#64 else 0#64)) |||
    (if decide (n = 0#64) then 1#64 else 0#64)) |||
    (if decide (n = 1#64) then 1#64 else 0#64)) = 0#64)

def pq64FastNInIR {Γ : List Ty} (ux n : Exp Γ .u64) : Exp Γ .bool :=
  .eq (.or (.or (.or (.or
    (.ite (.ult (.isub ux (.word 0x0010000000000000#64)) (.word 0x7fe0000000000000#64))
      (.word 0#64) (.word 1#64))
    (.ite (.ult (.iadd n (.word 0x20000000000000#64)) (.word 0x40000000000001#64))
      (.word 0#64) (.word 1#64)))
    (.ite (.eq ux (.word 0x3ff0000000000000#64)) (.word 1#64) (.word 0#64)))
    (.ite (.eq n (.word 0#64)) (.word 1#64) (.word 0#64)))
    (.ite (.eq n (.word 1#64)) (.word 1#64) (.word 0#64))) (.word 0#64)

/-! ## Positive-only interval decoder for `in` fast paths -/

/-- `magE64 m false` as a program (positive fast path, no sign branch). -/
def magPosIR64 {Γ : List Ty} (m : Exp Γ .u64) : Exp Γ (.tup [.f64, .f64]) :=
  .let_ m (.let_ (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.let_ (.ite (.ult (v# 0) (.word 0x7fefffffffffffff#64)) (v# 0) (.word 0x7fefffffffffffff#64))
  (.let_ (.isub (.iadd (v# 0) (.word 1#64)) (.shr (v# 2) 63))
    (.tcons (.ofBits64 (v# 1)) (.tcons (.ofBits64 (v# 0)) .tnil)))))

private theorem magPosIR64_eval (pool : Nat → Binary32) {Γ : List Ty} (m : Exp Γ .u64) (ρ : Env Γ) :
    (magPosIR64 m).evalP pool ρ = magE64 (m.evalP pool ρ) false := by
  simp only [magPosIR64, magE64, decHi64, decLo64, ofW64, Exp.evalP, Env.get,
    Bool.false_eq_true, ite_false]

/-! ## Fast-path wrapper programs -/

/-- Fast wrapper for `pow_p0` / `powr_p0`: straight-line on positive normal `x ≠ 1`,
`2^-70 ≤ |y| < 2^64`, `|th| < 1020`, calling `slowName` otherwise. -/
def powP0FastIR (nf : Bool) (L : L64Words) (E : E64Words)
    (slowName : String) (slowBody : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .ite (pq64FastIR (.bits64 (v# 1)) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    -- [a, y, x]; [x, a, y, x]
    (.let_ (.f64 w1024)
    (.let_ (v# 2)
    (.unpack (l64KerNIR nf L)
    -- hn: [l, h, x, a, y, x]
    (.let_ (.add64 (v# 1) (v# 0))
    -- ln: [hn, l, h, x, a, y, x]
    (.let_ (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- th: [ln, hn, l, h, x, a, y, x]
    (.let_ (.mul64 (v# 6) (v# 1))
    -- tl: [th, ln, hn, l, h, x, a, y, x]
    (.let_ (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1)))
    -- [tl, th, ln, hn, l, h, x, a, y, x]
    (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x408fe00000000000#64))
      (.let_ (v# 1)
      (.unpack (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, ...]
      (.let_ (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      (.ofBits64 (.and (.iadd (.bits64 (.add64 (v# 3) (v# 0))) (.shl (.shr (v# 1) 12) 52))
        (.word 0x7fffffffffffffff#64))))))
      (.call (ps := [.f64, .f64]) slowName .cold slowBody (.tcons (v# 9) (.tcons (v# 8) .tnil)))))))))))
    (.call (ps := [.f64, .f64]) slowName .cold slowBody (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- Fast wrapper for `pown_p0`: positive finite `x` and `n ≠ 0` call `mag` directly without shell
branches; everything else calls `slowName`. -/
def pownP0FastIR (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64)
    (slowName : String) : Exp [.u64, .f64] .f64 :=
  .ite (pq64FastNP0IR (.bits64 (v# 1)) (v# 0))
    (.ofBits64 (mag (.bits64 (v# 1)) (v# 0)))
    (.call (ps := [.f64, .u64]) slowName .cold (pownIR mag) (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- Fast wrapper for `pow_cr` / `powr_cr`: straight-line on positive normal `x ≠ 1`,
`2^-70 ≤ |y| < 2^64`, `|th| < 1021`, Ziv `lb == ub`, calling `slowName` otherwise. -/
def powCRFastIR (nf : Bool) (L : L64Words) (E : E64Words)
    (slowName : String) (slowBody : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .ite (pq64FastIR (.bits64 (v# 1)) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    (.let_ (.f64 w1024)
    (.let_ (v# 2)
    (.unpack (l64KerNIR nf L)
    -- hn: [l, h, x, a, y, x]
    (.let_ (.add64 (v# 1) (v# 0))
    -- ln: [hn, l, h, x, a, y, x]
    (.let_ (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- th: [ln, hn, l, h, x, a, y, x]
    (.let_ (.mul64 (v# 6) (v# 1))
    -- tl: [th, ln, hn, l, h, x, a, y, x]
    (.let_ (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1)))
    -- [tl, th, ln, hn, l, h, x, a, y, x]
    (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x408fe80000000000#64))
      (.let_ (v# 1)
      (.unpack (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, ...]
      (.let_ (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- e: [fl', sb, fl, th', th, ...]
      (.let_ (.mul64 (v# 3)
          (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 4)) (.word 0x7fffffffffffffff#64))) (.f64 wZ63) (.f64 wZ62)))
      -- lb: [e, fl', sb, fl, th', ...]
      (.let_ (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
      -- ub: [lb, e, fl', sb, fl, th', th, tl, th, ln, hn, l, h, x, a, y, x]
      (.let_ (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
      (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0)))
        (.ofBits64 (.and (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 4) 12) 52)) (.word 0x7fffffffffffffff#64)))
        (.call (ps := [.f64, .f64]) slowName .cold slowBody (.tcons (v# 17) (.tcons (v# 16) .tnil))))))))))
      (.call (ps := [.f64, .f64]) slowName .cold slowBody (.tcons (v# 9) (.tcons (v# 8) .tnil)))))))))))
    (.call (ps := [.f64, .f64]) slowName .cold slowBody (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- Fast wrapper for `pown_cr`: positive normal `x ≠ 1`, `0 < |n| ≤ 2^53`, `|th| < 1021`, Ziv pass. -/
def pownCRFastIR (nf : Bool) (L : L64Words) (E : E64Words)
    (slowName : String) (slowBody : Exp [.u64, .f64] .f64) : Exp [.u64, .f64] .f64 :=
  .ite (pq64FastNCRIR (.bits64 (v# 1)) (v# 0))
    -- y = cvt64(n): [y, n, x]
    (.let_ (.cvt64 (v# 0))
    -- a: [a, y, n, x]; x': [x, a, y, n, x]
    (.let_ (.f64 w1024)
    (.let_ (v# 3)
    (.unpack (l64KerNIR nf L)
    -- hn: [l, h, x, a, y, n, x]
    (.let_ (.add64 (v# 1) (v# 0))
    -- ln: [hn, l, h, x, a, y, n, x]
    (.let_ (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- th: [ln, hn, l, h, x, a, y, n, x]
    (.let_ (.mul64 (v# 6) (v# 1))
    -- tl: [th, ln, hn, l, h, x, a, y, n, x]
    (.let_ (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1)))
    -- [tl, th, ln, hn, l, h, x, a, y, n, x]
    (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x408fe80000000000#64))
      (.let_ (v# 1)
      (.unpack (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, ...]
      (.let_ (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- e: [fl', sb, fl, th', th, ...]
      (.let_ (.mul64 (v# 3)
          (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 4)) (.word 0x7fffffffffffffff#64))) (.f64 wZ63) (.f64 wZ62)))
      -- lb: [e, fl', sb, fl, th', ...]
      (.let_ (.add64 (v# 4) (.sub64 (v# 1) (v# 0)))
      -- ub: [lb, e, fl', sb, fl, th', th, tl, th, ln, hn, l, h, x, a, y, n, x]
      (.let_ (.add64 (v# 5) (.add64 (v# 2) (v# 1)))
      (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0)))
        (.ofBits64 (.and (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 4) 12) 52)) (.word 0x7fffffffffffffff#64)))
        (.call (ps := [.f64, .u64]) slowName .cold slowBody (.tcons (v# 18) (.tcons (v# 17) .tnil))))))))))
      (.call (ps := [.f64, .u64]) slowName .cold slowBody (.tcons (v# 10) (.tcons (v# 9) .tnil))))))))))))
    (.call (ps := [.f64, .u64]) slowName .cold slowBody (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- Fast wrapper for `pow_in` / `powr_in`: straight-line on positive normal `x ≠ 1`,
`2^-70 ≤ |y| < 2^64`, `y ≠ 1`, `|th| < 1021`, `e < |d|`, using `magPosIR64`. -/
def powInFastIR (nf : Bool) (L : L64Words) (E : E64Words)
    (slowName : String) (slowBody : Exp [.f64, .f64] (.tup [.f64, .f64])) :
    Exp [.f64, .f64] (.tup [.f64, .f64]) :=
  .ite (pq64FastInIR (.bits64 (v# 1)) (.bits64 (v# 0)) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)))
    (.let_ (.f64 w1024)
    (.let_ (v# 2)
    (.unpack (l64KerNIR nf L)
    -- hn: [l, h, x, a, y, x]
    (.let_ (.add64 (v# 1) (v# 0))
    -- ln: [hn, l, h, x, a, y, x]
    (.let_ (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- th: [ln, hn, l, h, x, a, y, x]
    (.let_ (.mul64 (v# 6) (v# 1))
    -- tl: [th, ln, hn, l, h, x, a, y, x]
    (.let_ (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1)))
    -- [tl, th, ln, hn, l, h, x, a, y, x]
    (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x408fe80000000000#64))
      (.let_ (v# 1)
      (.unpack (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, ...]
      (.let_ (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- y' = th' + fl': [fl', sb, fl, th', th, ...]
      (.let_ (.add64 (v# 3) (v# 0))
      -- d = (th' - y') + fl': [y', fl', sb, fl, th', th, ...]
      (.let_ (.add64 (.sub64 (v# 4) (v# 0)) (v# 1))
      -- e = th'·E: [d, y', fl', sb, fl, th', th, tl, th, ln, hn, l, h, x, a, y, x]
      (.let_ (.mul64 (v# 5)
          (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64))) (.f64 wZ63) (.f64 wZ62)))
      (.ite (.lt64 (v# 0) (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))))
        (magPosIR64 (.isub (.iadd (.bits64 (v# 2)) (.shl (.shr (v# 4) 12) 52)) (.shr (.bits64 (v# 1)) 63)))
        (.call (ps := [.f64, .f64]) slowName .cold slowBody (.tcons (v# 17) (.tcons (v# 16) .tnil))))))))))
      (.call (ps := [.f64, .f64]) slowName .cold slowBody (.tcons (v# 9) (.tcons (v# 8) .tnil)))))))))))
    (.call (ps := [.f64, .f64]) slowName .cold slowBody (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-- Fast wrapper for `pown_in`: positive normal `x ≠ 1`, `0 < |n| ≤ 2^53`, `n ≠ 1`, `|th| < 1021`, `e < |d|`. -/
def pownInFastIR (nf : Bool) (L : L64Words) (E : E64Words)
    (slowName : String) (slowBody : Exp [.u64, .f64] (.tup [.f64, .f64])) :
    Exp [.u64, .f64] (.tup [.f64, .f64]) :=
  .ite (pq64FastNInIR (.bits64 (v# 1)) (v# 0))
    -- y = cvt64(n): [y, n, x]
    (.let_ (.cvt64 (v# 0))
    (.let_ (.f64 w1024)
    (.let_ (v# 3)
    (.unpack (l64KerNIR nf L)
    -- hn: [l, h, x, a, y, n, x]
    (.let_ (.add64 (v# 1) (v# 0))
    -- ln: [hn, l, h, x, a, y, n, x]
    (.let_ (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    -- th: [ln, hn, l, h, x, a, y, n, x]
    (.let_ (.mul64 (v# 6) (v# 1))
    -- tl: [th, ln, hn, l, h, x, a, y, n, x]
    (.let_ (.add64 (pdTPIR nf (v# 7) (v# 2) (v# 0)) (.mul64 (v# 7) (v# 1)))
    -- [tl, th, ln, hn, l, h, x, a, y, n, x]
    (.ite (.ult (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x408fe80000000000#64))
      (.let_ (v# 1)
      (.unpack (pdEKIR nf E)
      -- fl': [sb, fl, th', th, tl, ...]
      (.let_ (pdMAIR nf (.add64 (v# 2) (v# 1)) (.mul64 (v# 4) (.f64 E.wC1)) (v# 1))
      -- y' = th' + fl': [fl', sb, fl, th', th, ...]
      (.let_ (.add64 (v# 3) (v# 0))
      -- d = (th' - y') + fl': [y', fl', sb, fl, th', th, ...]
      (.let_ (.add64 (.sub64 (v# 4) (v# 0)) (v# 1))
      -- e = th'·E: [d, y', fl', sb, fl, th', th, tl, th, ln, hn, l, h, x, a, y, n, x]
      (.let_ (.mul64 (v# 5)
          (pdMAIR nf (.ofBits64 (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64))) (.f64 wZ63) (.f64 wZ62)))
      (.ite (.lt64 (v# 0) (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))))
        (magPosIR64 (.isub (.iadd (.bits64 (v# 2)) (.shl (.shr (v# 4) 12) 52)) (.shr (.bits64 (v# 1)) 63)))
        (.call (ps := [.f64, .u64]) slowName .cold slowBody (.tcons (v# 18) (.tcons (v# 17) .tnil))))))))))
      (.call (ps := [.f64, .u64]) slowName .cold slowBody (.tcons (v# 10) (.tcons (v# 9) .tnil))))))))))))
    (.call (ps := [.f64, .u64]) slowName .cold slowBody (.tcons (v# 1) (.tcons (v# 0) .tnil)))

/-! ## Predicate and range helpers -/

private theorem bv64_or_eq_zero {a b : BitVec 64} (h : (a ||| b) = 0#64) : a = 0#64 ∧ b = 0#64 := by
  constructor <;> (ext i; have hi := congrArg (fun v => v[i]) h; simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at hi; simp [hi])

private theorem sub_lt_iff64 {u lo len : BitVec 64} (h : lo.toNat + len.toNat ≤ 2 ^ 64) :
    (u - lo).toNat < len.toNat ↔ lo.toNat ≤ u.toNat ∧ u.toNat < lo.toNat + len.toNat := by
  have hu := u.isLt
  rw [BitVec.toNat_sub]
  omega

theorem pq64FastW_spec {ux ay : BitVec 64} (h : pq64FastW ux ay = true) :
    0x0010000000000000 ≤ ux.toNat ∧ ux.toNat < 0x7ff0000000000000 ∧
      ux ≠ 0x3ff0000000000000#64 ∧
      0x3b90000000000000 ≤ ay.toNat ∧ ay.toNat < 0x43f0000000000000 := by
  unfold pq64FastW at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h12, h3⟩ := bv64_or_eq_zero h
  obtain ⟨h1, h2⟩ := bv64_or_eq_zero h12
  have hx : (ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat := by
    by_contra hc; simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h1; exact absurd h1 (by decide)
  have hy : (ay - 0x3b90000000000000#64).toNat < (0x0860000000000000#64).toNat := by
    by_contra hc; simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h2; exact absurd h2 (by decide)
  have hne : ux ≠ 0x3ff0000000000000#64 := by
    intro heq; simp [heq] at h3
  have hx' := (sub_lt_iff64 (by norm_num [BitVec.toNat_ofNat])).1 hx
  have hy' := (sub_lt_iff64 (by norm_num [BitVec.toNat_ofNat])).1 hy
  simp only [show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl,
    show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 from rfl,
    show (0x3b90000000000000#64).toNat = 0x3b90000000000000 from rfl,
    show (0x0860000000000000#64).toNat = 0x0860000000000000 from rfl] at hx' hy'
  exact ⟨hx'.1, by omega, hne, hy'.1, by omega⟩

private theorem pq64FastInW_spec {ux uy ay : BitVec 64} (h : pq64FastInW ux uy ay = true) :
    pq64FastW ux ay = true ∧ uy ≠ 0x3ff0000000000000#64 := by
  unfold pq64FastInW at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h1, h2⟩ := bv64_or_eq_zero h
  refine ⟨by unfold pq64FastW; rw [decide_eq_true_iff]; exact h1, ?_⟩
  intro heq; simp [heq] at h2

private theorem pq64FastNP0W_spec {ux n : BitVec 64} (h : pq64FastNP0W ux n = true) :
    1 ≤ ux.toNat ∧ ux.toNat < 0x7ff0000000000000 ∧ n ≠ 0#64 := by
  unfold pq64FastNP0W at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h1, h2⟩ := bv64_or_eq_zero h
  have hx : (ux - 1#64).toNat < (0x7fefffffffffffff#64).toNat := by
    by_contra hc; simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h1; exact absurd h1 (by decide)
  have hne : n ≠ 0#64 := by intro heq; simp [heq] at h2
  have hx' := (sub_lt_iff64 (by norm_num [BitVec.toNat_ofNat])).1 hx
  simp only [show (1#64).toNat = 1 from rfl,
    show (0x7fefffffffffffff#64).toNat = 0x7fefffffffffffff from rfl] at hx'
  exact ⟨hx'.1, by omega, hne⟩

private theorem pq64FastNCRW_spec {ux n : BitVec 64} (h : pq64FastNCRW ux n = true) :
    0x0010000000000000 ≤ ux.toNat ∧ ux.toNat < 0x7ff0000000000000 ∧
      ux ≠ 0x3ff0000000000000#64 ∧ pncSmall n = true ∧ n ≠ 0#64 := by
  unfold pq64FastNCRW at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h123, h4⟩ := bv64_or_eq_zero h
  obtain ⟨h12, h3⟩ := bv64_or_eq_zero h123
  obtain ⟨h1, h2⟩ := bv64_or_eq_zero h12
  have hx : (ux - 0x0010000000000000#64).toNat < (0x7fe0000000000000#64).toNat := by
    by_contra hc; simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h1; exact absurd h1 (by decide)
  have hn : pncSmall n = true := by
    unfold pncSmall; rw [decide_eq_true_iff]
    by_contra hc; simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte] at h2; exact absurd h2 (by decide)
  have hne1 : ux ≠ 0x3ff0000000000000#64 := by intro heq; simp [heq] at h3
  have hne0 : n ≠ 0#64 := by intro heq; simp [heq] at h4
  have hx' := (sub_lt_iff64 (by norm_num [BitVec.toNat_ofNat])).1 hx
  simp only [show (0x0010000000000000#64).toNat = 0x0010000000000000 from rfl,
    show (0x7fe0000000000000#64).toNat = 0x7fe0000000000000 from rfl] at hx'
  exact ⟨hx'.1, by omega, hne1, hn, hne0⟩

private theorem pq64FastNInW_spec {ux n : BitVec 64} (h : pq64FastNInW ux n = true) :
    pq64FastNCRW ux n = true ∧ n ≠ 1#64 := by
  unfold pq64FastNInW at h
  rw [decide_eq_true_iff] at h
  obtain ⟨h1, h2⟩ := bv64_or_eq_zero h
  refine ⟨by unfold pq64FastNCRW; rw [decide_eq_true_iff]; exact h1, ?_⟩
  intro heq; simp [heq] at h2

private theorem abs_th_bounds {th : Binary64} {c : ℕ} (hc_lo : 2 ^ 52 ≤ c)
    (hc_hi : c < 0x7ff0000000000000)
    (h : (word64 th &&& 0x7fffffffffffffff#64).toNat < c) :
    Fin64 th ∧ |val th| < wordAbs c := by
  rw [ax_toNatD] at h
  have hf : Fin64 th := fin_of_magword (lt_trans h hc_hi)
  exact ⟨hf, (word_cmp hf hc_lo).1 h⟩

private theorem th_lt_1020_spec {th : Binary64}
    (h : (word64 th &&& 0x7fffffffffffffff#64).toNat < (0x408fe00000000000#64).toNat) :
    decide (th < d64 w1024p) = true ∧ decide (d64 wM1075 < th) = true ∧
      decide (th < d64 wM1020) = false ∧ decide (th < d64 w1022) = true := by
  obtain ⟨fth, hth⟩ := abs_th_bounds (c := 0x408fe00000000000) (by norm_num) (by norm_num) h
  have hw : wordAbs 0x408fe00000000000 = 1020 := by unfold wordAbs; norm_num
  rw [hw] at hth
  have h1024p : Fin64 (d64 w1024p) ∧ val (d64 w1024p) = 1024 + 2 / 2 ^ 42 := by
    have := of_decodes (w := w1024p) (q := 1024 + 2 / 2 ^ 42) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hM1075 : Fin64 (d64 wM1075) ∧ val (d64 wM1075) = -1075 := by
    have := of_decodes (w := wM1075) (q := -1075) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hM1020 : Fin64 (d64 wM1020) ∧ val (d64 wM1020) = -1020 := by
    have := of_decodes (w := wM1020) (q := -1020) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have h1022 : Fin64 (d64 w1022) ∧ val (d64 w1022) = 1022 := by
    have := of_decodes (w := w1022) (q := 1022) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨hl, hu⟩ := abs_lt.1 hth
  refine ⟨decide_eq_true_iff.2 ((lt_iff fth h1024p.1).2 (by rw [h1024p.2]; linarith)),
    decide_eq_true_iff.2 ((lt_iff hM1075.1 fth).2 (by rw [hM1075.2]; linarith)),
    decide_eq_false_iff_not.2 (fun hc => by have := (lt_iff fth hM1020.1).1 hc; rw [hM1020.2] at this; linarith),
    decide_eq_true_iff.2 ((lt_iff fth h1022.1).2 (by rw [h1022.2]; linarith))⟩

private theorem th_lt_1021_spec {th : Binary64}
    (h : (word64 th &&& 0x7fffffffffffffff#64).toNat < (0x408fe80000000000#64).toNat) :
    decide (th < d64 w1025) = true ∧ decide (d64 wM1076 < th) = true ∧
      decide (d64 wM1021 < th) = true ∧ decide (th < d64 w1023) = true := by
  obtain ⟨fth, hth⟩ := abs_th_bounds (c := 0x408fe80000000000) (by norm_num) (by norm_num) h
  have hw : wordAbs 0x408fe80000000000 = 1021 := by unfold wordAbs; norm_num
  rw [hw] at hth
  have h1025 : Fin64 (d64 w1025) ∧ val (d64 w1025) = 1025 := by
    have := of_decodes (w := w1025) (q := 1025) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hM1076 : Fin64 (d64 wM1076) ∧ val (d64 wM1076) = -1076 := by
    have := of_decodes (w := wM1076) (q := -1076) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have hM1021 : Fin64 (d64 wM1021) ∧ val (d64 wM1021) = -1021 := by
    have := of_decodes (w := wM1021) (q := -1021) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have h1023 : Fin64 (d64 w1023) ∧ val (d64 w1023) = 1023 := by
    have := of_decodes (w := w1023) (q := 1023) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨hl, hu⟩ := abs_lt.1 hth
  refine ⟨decide_eq_true_iff.2 ((lt_iff fth h1025.1).2 (by rw [h1025.2]; linarith)),
    decide_eq_true_iff.2 ((lt_iff hM1076.1 fth).2 (by rw [hM1076.2]; linarith)),
    decide_eq_true_iff.2 ((lt_iff hM1021.1 fth).2 (by rw [hM1021.2]; linarith)),
    decide_eq_true_iff.2 ((lt_iff fth h1023.1).2 (by rw [h1023.2]; linarith))⟩

/-- `0 < |n| ≤ 2^53` implies `cvt64F n` has magnitude word in `[1.0, 2^64)` and `be ≥ 953`,
and `n ≠ 1` implies `word64 (cvt64F n) ≠ 1.0`. -/
private theorem cvt64_small_words {n : BitVec 64} (hs : pncSmall n = true) (hne0 : n ≠ 0#64) :
    (word64 (cvt64F n) &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat ∧
      pcTiny (cvt64F n) = false ∧
      (n ≠ 1#64 → word64 (cvt64F n) ≠ 0x3ff0000000000000#64) := by
  have hle : |n.toInt| ≤ 2 ^ 53 := (pncSmall_iff n).1 hs
  obtain ⟨fy, vy⟩ := cvt64_small hle
  have hnz : n.toInt ≠ 0 := by
    intro h0; apply hne0
    exact BitVec.eq_of_toInt_eq (by simpa using h0)
  have hge1 : (1 : ℝ) ≤ |val (cvt64F n)| := by
    rw [vy]; have : (1 : ℤ) ≤ |n.toInt| := Int.one_le_abs hnz
    exact_mod_cast this
  have hlt64 : |val (cvt64F n)| < 2 ^ 64 := by
    rw [vy]; have : (|n.toInt| : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hle
    linarith only [this]
  have hbig : ExecFloat.Binary.toNatBits (cvt64F n) % 2 ^ 63 < 0x43f0000000000000 := by
    by_contra hc
    have hge : 0x43f0000000000000 ≤ ExecFloat.Binary.toNatBits (cvt64F n) % 2 ^ 63 := by omega
    have hw : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
    rcases eq_or_lt_of_le hge with he | hlt
    · have := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).2.1 he.symm
      rw [hw] at this; linarith
    · have := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).2.2 hlt
      rw [hw] at this; linarith
  have hge1w : 0x3ff0000000000000 ≤ ExecFloat.Binary.toNatBits (cvt64F n) % 2 ^ 63 := by
    by_contra hc
    have hlt : ExecFloat.Binary.toNatBits (cvt64F n) % 2 ^ 63 < 0x3ff0000000000000 := by omega
    have := (word_cmp fy (c := 0x3ff0000000000000) (by norm_num)).1 hlt
    have hw : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
    rw [hw] at this; linarith
  refine ⟨by rw [ax_toNatD]; exact hbig, ?_, ?_⟩
  · unfold pcTiny
    rw [decide_eq_false_iff_not, BitVec.toNat_and, BitVec.toNat_ushiftRight, ux_toNatD]
    have hlt := toNatBits_lt64 (cvt64F n)
    have : (2047#64).toNat = 2 ^ 11 - 1 := rfl
    rw [this, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]
    have : (953#64).toNat = 953 := rfl
    rw [this]; omega
  · intro hne1 heq
    have hval1 : val (cvt64F n) = 1 := by
      have hb : ExecFloat.Binary.toNatBits (cvt64F n) = 0x3ff0000000000000 := by
        have := congrArg BitVec.toNat heq; rw [ux_toNatD] at this; exact this
      have h1 := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
      rw [← ExecFloat.Binary.ofNatBits_toNatBits (cvt64F n), hb]
      simpa using h1.2
    rw [vy] at hval1
    have h1 : n.toInt = 1 := by exact_mod_cast hval1
    apply hne1
    exact BitVec.eq_of_toInt_eq (by simpa using h1)

/-! ## Shell reductions on positive normal inputs -/

private theorem ax_eq_ux {x : Binary64} (hpos : (word64 x).toNat < 2 ^ 63) :
    (word64 x &&& 0x7fffffffffffffff#64) = word64 x := by
  apply BitVec.eq_of_toNat_eq
  rw [ax_toNatD, ux_toNatD] at *
  exact Nat.mod_eq_of_lt hpos

theorem powG_on_fast {magF : BitVec 64 → Binary64 → BitVec 64} {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    powG magF x y = ofW64 (magF (word64 x) y) := by
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hxneg : ¬ (0x7fffffffffffffff#64).toNat < (word64 x).toNat := by
    simp only [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]; omega
  have hax_lt : (word64 x).toNat < (0x7ff0000000000000#64).toNat := hx2
  have hay_lt : (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat := by
    simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega
  unfold powG
  simp only [hax, hxne1, hxneg, hay_lt,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e; simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true, BitVec.or_zero]

theorem powrG_on_fast {magF : BitVec 64 → Binary64 → BitVec 64} {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    powrG magF x y = ofW64 (magF (word64 x) y) := by
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  unfold powrG
  simp only [hax, hxne1,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x8000000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e; simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

private theorem pownG_on_fast {magF : BitVec 64 → BitVec 64 → BitVec 64} {x : Binary64} {n : BitVec 64}
    (hx1 : 1 ≤ (word64 x).toNat) (hx2 : (word64 x).toNat < 0x7ff0000000000000) (hne0 : n ≠ 0#64) :
    pownG magF x n = ofW64 (magF (word64 x) n) := by
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hsx : (word64 x &&& 0x8000000000000000#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [sx_toNatD, ite_eq_left (show ExecFloat.Binary.toNatBits x < 2 ^ 63 by rw [← ux_toNatD]; omega)]
    rfl
  unfold pownG
  simp only [hax, hsx, hne0,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e; simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    decide_false, Bool.false_eq_true, ite_false, ite_self, BitVec.or_zero]

private theorem powGIW_on_fast {magF : BitVec 64 → Binary64 → BitVec 64} {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    powGIW magF x y = magE64 (magF (word64 x) y) false := by
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hxneg : ¬ (0x7fffffffffffffff#64).toNat < (word64 x).toNat := by
    simp only [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]; omega
  have hay_lt : (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat := by
    simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega
  unfold powGIW
  simp only [hax, hxne1, hxneg, hay_lt,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e; simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

private theorem powrGIW_on_fast {magF : BitVec 64 → Binary64 → BitVec 64} {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    powrGIW magF x y = magE64 (magF (word64 x) y) false := by
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  unfold powrGIW
  simp only [hax, hxne1,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x8000000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e; simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

private theorem pownGIW_on_fast {magF : BitVec 64 → BitVec 64 → BitVec 64} {x : Binary64} {n : BitVec 64}
    (hx1 : 1 ≤ (word64 x).toNat) (hx2 : (word64 x).toNat < 0x7ff0000000000000) (hne0 : n ≠ 0#64) :
    pownGIW magF x n = magE64 (magF (word64 x) n) false := by
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hsx : (word64 x &&& 0x8000000000000000#64) = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [sx_toNatD, ite_eq_left (show ExecFloat.Binary.toNatBits x < 2 ^ 63 by rw [← ux_toNatD]; omega)]
    rfl
  unfold pownGIW
  simp only [hax, hsx, hne0,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e; simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    show (0#64 : BitVec 64) ≠ 0x8000000000000000#64 by decide,
    decide_false, Bool.false_eq_true, ite_false]
  cases decide ((n &&& 1#64) = 1#64) <;> rfl

private theorem ofW64_word64 (x : Binary64) : ofW64 (word64 x) = x := by
  unfold ofW64 word64
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x), ExecFloat.Binary.ofNatBits_toNatBits]

private theorem pcTiny_false_of_ay {y : Binary64}
    (h : 0x3b90000000000000 ≤ (word64 y &&& 0x7fffffffffffffff#64).toNat) :
    pcTiny y = false := by
  unfold pcTiny
  rw [decide_eq_false_iff_not, BitVec.toNat_and, BitVec.toNat_ushiftRight, ux_toNatD]
  rw [ax_toNatD] at h
  have hlt := toNatBits_lt64 y
  rw [show (2047#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
    Nat.shiftRight_eq_div_pow, show (953#64).toNat = 953 from rfl]
  omega

/-! ## Core equivalence theorems -/

private theorem pdMagW_on_fast (nf : Bool) (L : L64Words) (E : E64Words) {x y : Binary64}
    (hx_norm : 0x0010000000000000 ≤ (word64 x).toNat)
    (hy_big : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat)
    (hth : (word64 (y * ((l64KerN nf L x (d64 w1024)).1 + (l64KerN nf L x (d64 w1024)).2)) &&&
      0x7fffffffffffffff#64).toNat < (0x408fe00000000000#64).toNat) :
    let r := l64KerN nf L x (d64 w1024)
    let hn := r.1 + r.2
    let ln := (r.1 - hn) + r.2
    let th := y * hn
    let tl := pdTP nf y hn th + y * ln
    let k := pdEK nf E th
    let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
    pdMagW nf L E (word64 x) y =
      (word64 (k.1 + fl') + ((k.2.2 >>> 12) <<< 52)) &&& 0x7fffffffffffffff#64 := by
  obtain ⟨h1, h2, h3, h4⟩ := th_lt_1020_spec hth
  have hnsub : ¬ (word64 x).toNat < wMinN.toNat := by
    simp only [show wMinN.toNat = 0x0010000000000000 from rfl]; omega
  unfold pdMagW pdMagWord
  simp only [hy_big, hnsub, ofW64_word64, decide_true, decide_false, Bool.false_eq_true,
    ite_true, ite_false]
  rw [h1, h2, h3, h4]
  simp only [↓reduceIte, Bool.false_eq_true]

private theorem pcMagW_on_fast (nf : Bool) (L : L64Words) (E : E64Words)
    (acW : BitVec 64 → Binary64 → BitVec 64) {x y : Binary64}
    (hx_norm : 0x0010000000000000 ≤ (word64 x).toNat)
    (hy_big : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat)
    (hy_nt : pcTiny y = false)
    (hth : (word64 (y * ((l64KerN nf L x (d64 w1024)).1 + (l64KerN nf L x (d64 w1024)).2)) &&&
      0x7fffffffffffffff#64).toNat < (0x408fe80000000000#64).toNat) :
    let r := l64KerN nf L x (d64 w1024)
    let hn := r.1 + r.2
    let ln := (r.1 - hn) + r.2
    let th := y * hn
    let tl := pdTP nf y hn th + y * ln
    let k := pdEK nf E th
    let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
    let e := k.1 * pdMA nf (ExecFloat.Binary.abs th) (d64 wZ63) (d64 wZ62)
    let lb := k.1 + (fl' - e)
    let ub := k.1 + (fl' + e)
    word64 lb = word64 ub →
      pcMagW nf L E acW (word64 x) y =
        (word64 lb + ((k.2.2 >>> 12) <<< 52)) &&& 0x7fffffffffffffff#64 := by
  intro r hn ln th tl k fl' e lb ub hziv
  obtain ⟨h1, h2, h3, h4⟩ := th_lt_1021_spec hth
  have hnsub : ¬ (word64 x).toNat < wMinN.toNat := by
    simp only [show wMinN.toNat = 0x0010000000000000 from rfl]; omega
  have hlog : pdLog nf L (word64 x) = r := by
    rw [pdLog_eq]; unfold pcX pcA
    simp only [hnsub, ofW64_word64, decide_false, Bool.false_eq_true, ite_false]; rfl
  have hhn : pdHn nf L (word64 x) = hn := by unfold pdHn; rw [hlog]
  have hln : pdLn nf L (word64 x) = ln := by unfold pdLn; rw [hlog, hhn]
  have hth_eq : pdTh nf L (word64 x) y = th := by unfold pdTh; rw [hhn]
  have htl_eq : pdTl nf L (word64 x) y = tl := by unfold pdTl; rw [hhn, hln, hth_eq]
  unfold pcMagW pcCoreW pcBodyW
  simp only [hy_big, hy_nt, hth_eq, htl_eq, decide_true, Bool.false_eq_true, ite_true, ite_false]
  rw [h1, h2, h3, h4]
  simp only [ite_true]
  change ((if decide (word64 lb = word64 ub) then word64 lb + ((k.2.2 >>> 12) <<< 52)
    else acW (word64 x) y) &&& 0x7fffffffffffffff#64) = _
  simp only [hziv, decide_true, ↓reduceIte]

private theorem pcMagFails_on_fast (nf : Bool) (L : L64Words) (E : E64Words)
    (acF : BitVec 64 → Binary64 → Bool) {x y : Binary64}
    (hx_norm : 0x0010000000000000 ≤ (word64 x).toNat)
    (hy_big : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat)
    (hy_nt : pcTiny y = false)
    (hth : (word64 (y * ((l64KerN nf L x (d64 w1024)).1 + (l64KerN nf L x (d64 w1024)).2)) &&&
      0x7fffffffffffffff#64).toNat < (0x408fe80000000000#64).toNat) :
    let r := l64KerN nf L x (d64 w1024)
    let hn := r.1 + r.2
    let ln := (r.1 - hn) + r.2
    let th := y * hn
    let tl := pdTP nf y hn th + y * ln
    let k := pdEK nf E th
    let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
    let e := k.1 * pdMA nf (ExecFloat.Binary.abs th) (d64 wZ63) (d64 wZ62)
    let lb := k.1 + (fl' - e)
    let ub := k.1 + (fl' + e)
    word64 lb = word64 ub → pcMagFails nf L E acF (word64 x) y = false := by
  intro r hn ln th tl k fl' e lb ub hziv
  obtain ⟨h1, h2, h3, h4⟩ := th_lt_1021_spec hth
  have hnsub : ¬ (word64 x).toNat < wMinN.toNat := by
    simp only [show wMinN.toNat = 0x0010000000000000 from rfl]; omega
  have hlog : pdLog nf L (word64 x) = r := by
    rw [pdLog_eq]; unfold pcX pcA
    simp only [hnsub, ofW64_word64, decide_false, Bool.false_eq_true, ite_false]; rfl
  have hhn : pdHn nf L (word64 x) = hn := by unfold pdHn; rw [hlog]
  have hln : pdLn nf L (word64 x) = ln := by unfold pdLn; rw [hlog, hhn]
  have hth_eq : pdTh nf L (word64 x) y = th := by unfold pdTh; rw [hhn]
  have htl_eq : pdTl nf L (word64 x) y = tl := by unfold pdTl; rw [hhn, hln, hth_eq]
  unfold pcMagFails pcCoreFails pcBodyFails
  simp only [hy_big, hy_nt, hth_eq, htl_eq, decide_true, Bool.false_eq_true, ite_true, ite_false]
  rw [h1, h2, h3, h4]
  simp only [ite_true]
  change (if decide (word64 lb = word64 ub) then false else acF (word64 x) y) = false
  simp only [hziv, decide_true, ↓reduceIte]

private theorem pcMagInW_on_fast (nf : Bool) (L : L64Words) (E : E64Words)
    (acW : BitVec 64 → Binary64 → BitVec 64) {x y : Binary64}
    (hx_norm : 0x0010000000000000 ≤ (word64 x).toNat)
    (hy_ne1 : word64 y ≠ 0x3ff0000000000000#64)
    (hy_big : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat)
    (hy_nt : pcTiny y = false)
    (hth : (word64 (y * ((l64KerN nf L x (d64 w1024)).1 + (l64KerN nf L x (d64 w1024)).2)) &&&
      0x7fffffffffffffff#64).toNat < (0x408fe80000000000#64).toNat) :
    let r := l64KerN nf L x (d64 w1024)
    let hn := r.1 + r.2
    let ln := (r.1 - hn) + r.2
    let th := y * hn
    let tl := pdTP nf y hn th + y * ln
    let k := pdEK nf E th
    let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
    let y' := k.1 + fl'
    let d := (k.1 - y') + fl'
    let e := k.1 * pdMA nf (ExecFloat.Binary.abs th) (d64 wZ63) (d64 wZ62)
    e < ExecFloat.Binary.abs d →
      pcMagInW nf L E acW (word64 x) y =
        word64 y' + ((k.2.2 >>> 12) <<< 52) - (word64 d >>> 63) := by
  intro r hn ln th tl k fl' y' d e hlt
  obtain ⟨h1, h2, h3, h4⟩ := th_lt_1021_spec hth
  have hnsub : ¬ (word64 x).toNat < wMinN.toNat := by
    simp only [show wMinN.toNat = 0x0010000000000000 from rfl]; omega
  have hlog : pdLog nf L (word64 x) = r := by
    rw [pdLog_eq]; unfold pcX pcA
    simp only [hnsub, ofW64_word64, decide_false, Bool.false_eq_true, ite_false]; rfl
  have hhn : pdHn nf L (word64 x) = hn := by unfold pdHn; rw [hlog]
  have hln : pdLn nf L (word64 x) = ln := by unfold pdLn; rw [hlog, hhn]
  have hth_eq : pdTh nf L (word64 x) y = th := by unfold pdTh; rw [hhn]
  have htl_eq : pdTl nf L (word64 x) y = tl := by unfold pdTl; rw [hhn, hln, hth_eq]
  unfold pcMagInW pcCoreInW pcBodyInW pcFastInW
  simp only [hy_ne1, hy_big, hy_nt, hth_eq, htl_eq, decide_true, decide_false, Bool.false_eq_true,
    ite_true, ite_false]
  rw [h1, h2, h3, h4]
  simp only [ite_true]
  change (if decide (e < absF d) then word64 y' + ((k.2.2 >>> 12) <<< 52) - (word64 d >>> 63)
    else acW (word64 x) y) = _
  have habs : absF d = ExecFloat.Binary.abs d := by
    unfold absF; exact ofBits_abs d
  simp only [habs, decide_eq_true_iff.2 hlt, ↓reduceIte]

private theorem pcMagInFails_on_fast (nf : Bool) (L : L64Words) (E : E64Words)
    (acF : BitVec 64 → Binary64 → Bool) {x y : Binary64}
    (hx_norm : 0x0010000000000000 ≤ (word64 x).toNat)
    (hy_ne1 : word64 y ≠ 0x3ff0000000000000#64)
    (hy_big : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat)
    (hy_nt : pcTiny y = false)
    (hth : (word64 (y * ((l64KerN nf L x (d64 w1024)).1 + (l64KerN nf L x (d64 w1024)).2)) &&&
      0x7fffffffffffffff#64).toNat < (0x408fe80000000000#64).toNat) :
    let r := l64KerN nf L x (d64 w1024)
    let hn := r.1 + r.2
    let ln := (r.1 - hn) + r.2
    let th := y * hn
    let tl := pdTP nf y hn th + y * ln
    let k := pdEK nf E th
    let fl' := pdMA nf (k.1 + k.2.1) (tl * d64 E.wC1) k.2.1
    let y' := k.1 + fl'
    let d := (k.1 - y') + fl'
    let e := k.1 * pdMA nf (ExecFloat.Binary.abs th) (d64 wZ63) (d64 wZ62)
    e < ExecFloat.Binary.abs d →
      pcMagInFails nf L E acF (word64 x) y = false := by
  intro r hn ln th tl k fl' y' d e hlt
  obtain ⟨h1, h2, h3, h4⟩ := th_lt_1021_spec hth
  have hnsub : ¬ (word64 x).toNat < wMinN.toNat := by
    simp only [show wMinN.toNat = 0x0010000000000000 from rfl]; omega
  have hlog : pdLog nf L (word64 x) = r := by
    rw [pdLog_eq]; unfold pcX pcA
    simp only [hnsub, ofW64_word64, decide_false, Bool.false_eq_true, ite_false]; rfl
  have hhn : pdHn nf L (word64 x) = hn := by unfold pdHn; rw [hlog]
  have hln : pdLn nf L (word64 x) = ln := by unfold pdLn; rw [hlog, hhn]
  have hth_eq : pdTh nf L (word64 x) y = th := by unfold pdTh; rw [hhn]
  have htl_eq : pdTl nf L (word64 x) y = tl := by unfold pdTl; rw [hhn, hln, hth_eq]
  unfold pcMagInFails pcCoreInFails pcBodyInFails
  simp only [hy_ne1, hy_big, hy_nt, hth_eq, htl_eq, decide_true, decide_false, Bool.false_eq_true,
    ite_true, ite_false]
  rw [h1, h2, h3, h4]
  simp only [ite_true]
  change (if decide (e < absF d) then false else acF (word64 x) y) = _
  have habs : absF d = ExecFloat.Binary.abs d := by
    unfold absF; exact ofBits_abs d
  simp only [habs, decide_eq_true_iff.2 hlt, ↓reduceIte]



/-! ## Public equivalence theorems for all 9 wrappers -/

private theorem powP0FastIR_eq (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    {slowBody : Exp [.f64, .f64] .f64}
    (hslow : ∀ x y, pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true →
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
        ofW64 (pdMagW nf L E (word64 x) y))
    (x y : Binary64) :
    (powP0FastIR nf L E slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  have hc : ∀ (x' y' : Binary64),
      (Exp.call (ps := [.f64, .f64]) slowName .cold slowBody (.tcons (v# 1) (.tcons (v# 0) .tnil))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y' (.cons x' .nil)) =
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y' (.cons x' .nil)) := fun _ _ => rfl
  unfold powP0FastIR
  simp only [pq64FastIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdTPIR_eval, pdEKIR_eval, pdMAIR_eval]
  change (if pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) then _ else
    slowBody.evalP _ (.cons y (.cons x .nil))) = _
  by_cases hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth
    · obtain ⟨hx1, _, _, _, hy2⟩ := pq64FastW_spec hf
      rw [hslow x y hf, pdMagW_on_fast nf L E hx1 hy2 (of_decide_eq_true hth)]
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem powP0Fast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64)
    (hm : PdMagOK mag (pdMagW nf L E)) (x y : Binary64) :
    (powP0FastIR nf L E slowName (powIR mag)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) = powG (pdMagW nf L E) x y := by
  rw [powP0FastIR_eq nf L E slowName (fun x y hf => by rw [powIR_eval hm, powG_on_fast hf]),
    powIR_eval hm]

theorem powrP0Fast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .f64 → Exp Γ' .u64)
    (hm : PdMagOK mag (pdMagW nf L E)) (x y : Binary64) :
    (powP0FastIR nf L E slowName (powrIR mag)).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) = powrG (pdMagW nf L E) x y := by
  rw [powP0FastIR_eq nf L E slowName (fun x y hf => by rw [powrIR_eval hm, powrG_on_fast hf]),
    powrIR_eval hm]

theorem pownP0Fast_eval {mag : ∀ {Γ' : List Ty}, Exp Γ' .u64 → Exp Γ' .u64 → Exp Γ' .u64}
    {magF : BitVec 64 → BitVec 64 → BitVec 64} (hm : PnMagOK mag magF) (slowName : String)
    (x : Binary64) (n : BitVec 64) :
    (pownP0FastIR mag slowName).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      pownG magF x n := by
  have hslow := pownIR_eval hm x n
  unfold pownP0FastIR
  simp only [pq64FastNP0IR, Exp.evalP, Env.get, hm]
  change (if pq64FastNP0W (word64 x) n then ofW64 (magF (word64 x) n)
    else (pownIR mag).evalP _ (.cons n (.cons x .nil))) = _
  rw [hslow]
  by_cases hf : pq64FastNP0W (word64 x) n = true
  · obtain ⟨hx1, hx2, hne0⟩ := pq64FastNP0W_spec hf
    simp only [hf, ↓reduceIte, pownG_on_fast hx1 hx2 hne0]
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

private theorem powCRFastIR_eq (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    {slowBody : Exp [.f64, .f64] .f64} {acW : BitVec 64 → Binary64 → BitVec 64}
    (hslow : ∀ x y, pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true →
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
        ofW64 (pcMagW nf L E acW (word64 x) y))
    (x y : Binary64) :
    (powCRFastIR nf L E slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  unfold powCRFastIR
  simp only [pq64FastIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs]
  change (if pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) then _ else
    slowBody.evalP _ (.cons y (.cons x .nil))) = _
  by_cases hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hziv
    · obtain ⟨hx1, _, _, hy1, hy2⟩ := pq64FastW_spec hf
      rw [hslow x y hf, pcMagW_on_fast nf L E acW hx1 hy2 (pcTiny_false_of_ay hy1)
        (of_decide_eq_true hth) (of_decide_eq_true hziv)]
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

private theorem fw_pdMAIR_fails (nf : Bool) {Γ : List Ty} (a b c : Exp Γ .f64) (ρ : Env Γ) :
    (pdMAIR nf a b c).failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ =
      (a.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
       b.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ ||
       c.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ) := by
  cases nf <;> simp [pdMAIR, Exp.failsP]

private theorem powCRFastIR_fails_eq (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    {slowBody : Exp [.f64, .f64] .f64} {acF : BitVec 64 → Binary64 → Bool}
    (hslow : ∀ x y, pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true →
      slowBody.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
        pcMagFails nf L E acF (word64 x) y)
    (x y : Binary64) :
    (powCRFastIR nf L E slowName slowBody).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      slowBody.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  unfold powCRFastIR
  simp only [pq64FastIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    l64KerNIR_eval, pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs,
    l64KerNIR_nf, pdTPIR_fails, pdEKIR_nf, fw_pdMAIR_fails, ite_self, Bool.false_or, Bool.or_false]
  change (if pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) then _ else
    slowBody.failsP _ (.cons y (.cons x .nil))) = _
  by_cases hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hziv
    · obtain ⟨hx1, _, _, hy1, hy2⟩ := pq64FastW_spec hf
      rw [hslow x y hf, pcMagFails_on_fast nf L E acF hx1 hy2 (pcTiny_false_of_ay hy1)
        (of_decide_eq_true hth) (of_decide_eq_true hziv)]
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem powCRFast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (coreName : String) (x y : Binary64) :
    (powCRFastIR nf L E slowName (powIR (pcCallIR nf coreName acc ex L E))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powIR (pcCallIR nf coreName acc ex L E)).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) :=
  powCRFastIR_eq nf L E slowName (acW := pcAcW (fun w => ExecFloat.Binary.ofNatBits w) acc ex)
    (fun x y hf => by rw [powIR_eval (pcCallIR_ok coreName acc ex L E), powG_on_fast hf]) x y

theorem powCRFast_fails (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (ex : Exp [.f64, .u64] .u64) (coreName : String) (x y : Binary64) :
    (powCRFastIR nf L E slowName (powIR (pcCallIR nf coreName acc ex L E))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powIR (pcCallIR nf coreName acc ex L E)).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  refine powCRFastIR_fails_eq nf L E slowName
    (acF := pcAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc ex) (fun x y hf => ?_) x y
  rw [powIR_fails (pcCallIR_fok coreName hacc ex L E)]
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hxneg : ¬ (0x7fffffffffffffff#64).toNat < (word64 x).toNat := by
    simp only [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]; omega
  unfold powGF
  simp only [hax, hxne1, hxneg,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e; simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    show (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

theorem powrCRFast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (coreName : String) (x y : Binary64) :
    (powCRFastIR nf L E slowName (powrIR (pcCallIR nf coreName acc ex L E))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powrIR (pcCallIR nf coreName acc ex L E)).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) :=
  powCRFastIR_eq nf L E slowName (acW := pcAcW (fun w => ExecFloat.Binary.ofNatBits w) acc ex)
    (fun x y hf => by rw [powrIR_eval (pcCallIR_ok coreName acc ex L E), powrG_on_fast hf]) x y

theorem powrCRFast_fails (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (ex : Exp [.f64, .u64] .u64) (coreName : String) (x y : Binary64) :
    (powCRFastIR nf L E slowName (powrIR (pcCallIR nf coreName acc ex L E))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powrIR (pcCallIR nf coreName acc ex L E)).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  refine powCRFastIR_fails_eq nf L E slowName
    (acF := pcAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc ex) (fun x y hf => ?_) x y
  have h1 : (powrIR (pcCallIR nf coreName acc ex L E)).failsP (fun w => ExecFloat.Binary.ofNatBits w)
      (.cons y (.cons x .nil)) =
      powrGF (pcMagFails nf L E (pcAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc ex)) x y := by
    simp only [powrIR, Exp.failsP, Exp.evalP, Env.get, pcCallIR_fok coreName hacc ex L E,
      Bool.false_or, Bool.or_false, ite_self]
    simp only [powrGF, word64]
  rw [h1]
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  unfold powrGF
  simp only [hax, hxne1,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x8000000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e; simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

theorem pownCRFast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (accP : Exp [.u64, .u64, .u64] .u64) (ex : Exp [.f64, .u64] .u64) (acc : Exp [.u64, .u64, .u64] .u64)
    (coreNameN coreName : String) (x : Binary64) (n : BitVec 64) :
    (pownCRFastIR nf L E slowName (pownIR (pncCallIR nf coreNameN coreName accP ex acc L E))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      (pownIR (pncCallIR nf coreNameN coreName accP ex acc L E)).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := by
  unfold pownCRFastIR
  simp only [pq64FastNCRIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs]
  change (if pq64FastNCRW (word64 x) n then _ else
    (pownIR _).evalP _ (.cons n (.cons x .nil))) = _
  by_cases hf : pq64FastNCRW (word64 x) n = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hziv
    · obtain ⟨hx1, hx2, _, hsm, hne0⟩ := pq64FastNCRW_spec hf
      obtain ⟨hy_big, hy_nt, _⟩ := cvt64_small_words hsm hne0
      rw [pownIR_eval (pncCallIR_ok coreNameN coreName accP ex acc L E),
        pownG_on_fast (by omega) hx2 hne0]
      unfold pncMagW
      simp only [hsm, ↓reduceIte]
      rw [pcMagW_on_fast nf L E _ hx1 hy_big hy_nt (of_decide_eq_true hth) (of_decide_eq_true hziv)]
      rfl
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem pownCRFast_fails (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (accP : Exp [.u64, .u64, .u64] .u64) (haccP : ∀ ρ, accP.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (ex : Exp [.f64, .u64] .u64)
    (acc : Exp [.u64, .u64, .u64] .u64) (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (coreNameN coreName : String) (x : Binary64) (n : BitVec 64) :
    (pownCRFastIR nf L E slowName (pownIR (pncCallIR nf coreNameN coreName accP ex acc L E))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      (pownIR (pncCallIR nf coreNameN coreName accP ex acc L E)).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := by
  unfold pownCRFastIR
  simp only [pq64FastNCRIR, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    l64KerNIR_eval, pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs,
    l64KerNIR_nf, pdTPIR_fails, pdEKIR_nf, fw_pdMAIR_fails, ite_self, Bool.false_or, Bool.or_false]
  change (if pq64FastNCRW (word64 x) n then _ else
    (pownIR _).failsP _ (.cons n (.cons x .nil))) = _
  by_cases hf : pq64FastNCRW (word64 x) n = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hziv
    · obtain ⟨hx1, hx2, _, hsm, hne0⟩ := pq64FastNCRW_spec hf
      obtain ⟨hy_big, hy_nt, _⟩ := cvt64_small_words hsm hne0
      have hfok : PnMagFOK (fun ax n => pncCallIR nf coreNameN coreName accP ex acc L E ax n)
          (pncMagFails nf L E (pcMagFails nf L E (pcAcFails (fun w => ExecFloat.Binary.ofNatBits w) accP ex))
            (pncAcFails (fun w => ExecFloat.Binary.ofNatBits w) acc)) := fun ax n ρ => by
        unfold pncCallIR
        rw [pnCall_fails]
        simp only [pncMagWIR, Exp.failsP, Exp.evalP, Env.get, pcCallIR_fok coreName haccP ex L E,
          pncBigIR_fails _ hacc, Bool.false_or, Bool.or_false]
        rfl
      rw [pownIR_fails hfok]
      have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
      unfold pownGF pncMagFails
      simp only [hax, hne0, hsm,
        show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
          simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
        show ¬ (word64 x).toNat < (1#64).toNat by
          simp only [show (1#64).toNat = 1 from rfl]; omega,
        show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
          have := congrArg BitVec.toNat e; simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      rw [pcMagFails_on_fast nf L E _ hx1 hy_big hy_nt (of_decide_eq_true hth) (of_decide_eq_true hziv)]
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-! ## Interval (`in`) wrappers -/

private theorem powInFastIR_eq (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    {slowBody : Exp [.f64, .f64] (.tup [.f64, .f64])} {acW : BitVec 64 → Binary64 → BitVec 64}
    (hslow : ∀ x y, pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true →
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
        magE64 (pcMagInW nf L E acW (word64 x) y) false)
    (x y : Binary64) :
    (powInFastIR nf L E slowName slowBody).evalP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      slowBody.evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  unfold powInFastIR
  simp only [pq64FastInIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs, magPosIR64_eval]
  change (if pq64FastInW (word64 x) (word64 y) (word64 y &&& 0x7fffffffffffffff#64) then _ else
    slowBody.evalP _ (.cons y (.cons x .nil))) = _
  by_cases hf : pq64FastInW (word64 x) (word64 y) (word64 y &&& 0x7fffffffffffffff#64) = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hlt
    · obtain ⟨hf0, hy_ne1⟩ := pq64FastInW_spec hf
      obtain ⟨hx1, _, _, hy1, hy2⟩ := pq64FastW_spec hf0
      rw [hslow x y hf0, pcMagInW_on_fast nf L E acW hx1 hy_ne1 hy2 (pcTiny_false_of_ay hy1)
        (of_decide_eq_true hth) (of_decide_eq_true hlt)]
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

/-- On the fast path's inputs, `pow`'s run fails where the core does. -/
private theorem powGF_on_fast {magF : BitVec 64 → Binary64 → Bool} {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    powGF magF x y = magF (word64 x) y := by
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  have hxneg : ¬ (0x7fffffffffffffff#64).toNat < (word64 x).toNat := by
    simp only [show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl]; omega
  unfold powGF
  simp only [hax, hxne1, hxneg,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    show (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

/-- On the fast path's inputs, `powr`'s run fails where the core does. -/
private theorem powrGF_on_fast {magF : BitVec 64 → Binary64 → Bool} {x y : Binary64}
    (hf : pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true) :
    powrGF magF x y = magF (word64 x) y := by
  obtain ⟨hx1, hx2, hxne1, hy1, hy2⟩ := pq64FastW_spec hf
  have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
  unfold powrGF
  simp only [hax, hxne1,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x7ff0000000000000#64).toNat < (word64 y &&& 0x7fffffffffffffff#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    show ¬ (0x8000000000000000#64).toNat < (word64 x).toNat by
      simp only [show (0x8000000000000000#64).toNat = 0x8000000000000000 from rfl]; omega,
    show ¬ (word64 x).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
      have := congrArg BitVec.toNat e
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
    show ¬ (word64 y &&& 0x7fffffffffffffff#64).toNat < (1#64).toNat by
      simp only [show (1#64).toNat = 1 from rfl]; omega,
    show (word64 y &&& 0x7fffffffffffffff#64).toNat < (0x7ff0000000000000#64).toNat by
      simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
    decide_false, decide_true, Bool.false_eq_true, ite_false, ite_true]

private theorem powInFastIR_fails_eq (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    {slowBody : Exp [.f64, .f64] (.tup [.f64, .f64])} {acF : BitVec 64 → Binary64 → Bool}
    (hslow : ∀ x y, pq64FastW (word64 x) (word64 y &&& 0x7fffffffffffffff#64) = true →
      slowBody.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
        pcMagInFails nf L E acF (word64 x) y)
    (x y : Binary64) :
    (powInFastIR nf L E slowName slowBody).failsP (fun w => ExecFloat.Binary.ofNatBits w)
        (.cons y (.cons x .nil)) =
      slowBody.failsP (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  unfold powInFastIR
  simp only [pq64FastInIR, magPosIR64, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    l64KerNIR_eval, pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs,
    l64KerNIR_nf, pdTPIR_fails, pdEKIR_nf, fw_pdMAIR_fails, ite_self, Bool.false_or, Bool.or_false]
  change (if pq64FastInW (word64 x) (word64 y) (word64 y &&& 0x7fffffffffffffff#64) then _ else
    slowBody.failsP _ (.cons y (.cons x .nil))) = _
  by_cases hf : pq64FastInW (word64 x) (word64 y) (word64 y &&& 0x7fffffffffffffff#64) = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hlt
    · obtain ⟨hf0, hy_ne1⟩ := pq64FastInW_spec hf
      obtain ⟨hx1, _, _, hy1, hy2⟩ := pq64FastW_spec hf0
      rw [hslow x y hf0, pcMagInFails_on_fast nf L E acF hx1 hy_ne1 hy2 (pcTiny_false_of_ay hy1)
        (of_decide_eq_true hth) (of_decide_eq_true hlt)]
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem powInFast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (coreName : String) (x y : Binary64) :
    (powInFastIR nf L E slowName (powIRI (pcInCallIR nf coreName acc L E))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powIRI (pcInCallIR nf coreName acc L E)).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) :=
  powInFastIR_eq nf L E slowName (acW := pcAcInW (fun w => ExecFloat.Binary.ofNatBits w) acc)
    (fun x y hf => by rw [powIRI_eval (pcInCallIR_ok coreName acc L E), powGIW_on_fast hf]) x y

theorem powrInFast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64) (coreName : String) (x y : Binary64) :
    (powInFastIR nf L E slowName (powrIRI (pcInCallIR nf coreName acc L E))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powrIRI (pcInCallIR nf coreName acc L E)).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) :=
  powInFastIR_eq nf L E slowName (acW := pcAcInW (fun w => ExecFloat.Binary.ofNatBits w) acc)
    (fun x y hf => by rw [powrIRI_eval (pcInCallIR_ok coreName acc L E), powrGIW_on_fast hf]) x y

theorem powInFast_fails (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (coreName : String) (x y : Binary64) :
    (powInFastIR nf L E slowName (powIRI (pcInCallIR nf coreName acc L E))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powIRI (pcInCallIR nf coreName acc L E)).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  refine powInFastIR_fails_eq nf L E slowName
    (acF := pcAcInFails (fun w => ExecFloat.Binary.ofNatBits w) acc) (fun x y hf => ?_) x y
  rw [powIRI_fails (pcInCallIR_fok coreName hacc L E)]
  exact powGF_on_fast hf

theorem powrInFast_fails (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (acc : Exp [.u64, .u64, .u64] .u64)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (coreName : String) (x y : Binary64) :
    (powInFastIR nf L E slowName (powrIRI (pcInCallIR nf coreName acc L E))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) =
      (powrIRI (pcInCallIR nf coreName acc L E)).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons y (.cons x .nil)) := by
  refine powInFastIR_fails_eq nf L E slowName
    (acF := pcAcInFails (fun w => ExecFloat.Binary.ofNatBits w) acc) (fun x y hf => ?_) x y
  rw [powrIRI_fails (pcInCallIR_fok coreName hacc L E)]
  exact powrGF_on_fast hf

theorem pownInFast_eval (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (accP acc : Exp [.u64, .u64, .u64] .u64)
    (coreNameN coreName : String) (x : Binary64) (n : BitVec 64) :
    (pownInFastIR nf L E slowName (pownIRI (pncInCallIR nf coreNameN coreName accP acc L E))).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      (pownIRI (pncInCallIR nf coreNameN coreName accP acc L E)).evalP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := by
  unfold pownInFastIR
  simp only [pq64FastNInIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, l64KerNIR_eval,
    pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs, magPosIR64_eval]
  change (if pq64FastNInW (word64 x) n then _ else
    (pownIRI _).evalP _ (.cons n (.cons x .nil))) = _
  by_cases hf : pq64FastNInW (word64 x) n = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hlt
    · obtain ⟨hf0, hne1⟩ := pq64FastNInW_spec hf
      obtain ⟨hx1, hx2, _, hsm, hne0⟩ := pq64FastNCRW_spec hf0
      obtain ⟨hy_big, hy_nt, hy_ne1⟩ := cvt64_small_words hsm hne0
      rw [pownIRI_eval (pncInCallIR_ok coreNameN coreName accP acc L E),
        pownGIW_on_fast (by omega) hx2 hne0]
      unfold pncMagInW
      simp only [hsm, ↓reduceIte]
      rw [pcMagInW_on_fast nf L E _ hx1 (hy_ne1 hne1) hy_big hy_nt
        (of_decide_eq_true hth) (of_decide_eq_true hlt)]
      rfl
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

theorem pownInFast_fails (nf : Bool) (L : L64Words) (E : E64Words) (slowName : String)
    (accP acc : Exp [.u64, .u64, .u64] .u64)
    (haccP : ∀ ρ, accP.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (hacc : ∀ ρ, acc.failsP (fun w => ExecFloat.Binary.ofNatBits w) ρ = false)
    (coreNameN coreName : String) (x : Binary64) (n : BitVec 64) :
    (pownInFastIR nf L E slowName (pownIRI (pncInCallIR nf coreNameN coreName accP acc L E))).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) =
      (pownIRI (pncInCallIR nf coreNameN coreName accP acc L E)).failsP
        (fun w => ExecFloat.Binary.ofNatBits w) (.cons n (.cons x .nil)) := by
  unfold pownInFastIR
  simp only [pq64FastNInIR, magPosIR64, Exp.failsP, Exp.evalP, Env.get, Env.pushT, List.reverseAux,
    l64KerNIR_eval, pdTPIR_eval, pdEKIR_eval, pdMAIR_eval, ofBits_abs,
    l64KerNIR_nf, pdTPIR_fails, pdEKIR_nf, fw_pdMAIR_fails, ite_self, Bool.false_or, Bool.or_false]
  change (if pq64FastNInW (word64 x) n then _ else
    (pownIRI _).failsP _ (.cons n (.cons x .nil))) = _
  by_cases hf : pq64FastNInW (word64 x) n = true
  · simp only [hf, ↓reduceIte]
    split_ifs with hth hlt
    · obtain ⟨hf0, _⟩ := pq64FastNInW_spec hf
      obtain ⟨hx1, hx2, _, hsm, hne0⟩ := pq64FastNCRW_spec hf0
      rw [pownIRI_fails (pncInCallIR_fok coreNameN coreName haccP hacc L E)]
      have hax : (word64 x &&& 0x7fffffffffffffff#64) = word64 x := ax_eq_ux (by omega)
      unfold pownGF pncMagInFails
      simp only [hax, hne0, hsm,
        show ¬ (0x7ff0000000000000#64).toNat < (word64 x).toNat by
          simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl]; omega,
        show ¬ (word64 x).toNat < (1#64).toNat by
          simp only [show (1#64).toNat = 1 from rfl]; omega,
        show word64 x ≠ 0x7ff0000000000000#64 from fun e => by
          have := congrArg BitVec.toNat e; simp only [show (0x7ff0000000000000#64).toNat = 0x7ff0000000000000 from rfl] at this; omega,
        decide_false, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hy_big, hy_nt, hy_ne1⟩ := cvt64_small_words hsm hne0
      obtain ⟨-, hne1⟩ := pq64FastNInW_spec hf
      exact (pcMagInFails_on_fast nf L E _ hx1 (hy_ne1 hne1) hy_big hy_nt (of_decide_eq_true hth)
        (of_decide_eq_true hlt)).symm
    · rfl
    · rfl
  · simp only [hf, Bool.false_eq_true, ↓reduceIte]

end Mathri.Pow
