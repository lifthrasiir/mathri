/-
`mathri_rsqrt_cr` as MathriIR and as its Lean model in the rounding mode `m` (every operation
rounding in `m`; `rsF`, `fn_runM`). On a positive finite `x` (a subnormal one scaled by `2^54`
first, exactly), with `x = m·4^k`, `m = M·2^-52 ∈ [1, 4)`:

    r0 = (1/m)·√m                       three roundings: within about 2^-50.4 of f = 1/√m
    R0 = r0·2^54                         an integer (r0 ≥ 1/2)
    (hi, lo) = M·R0·R0 mod 2^128         = M·R0² - 2^160 as a signed 128-bit integer (`mrrIR`)
    Wk = -⌊(R0 >> 23)·⌊hi/2^16⌋ / 2^28⌋  ≈ (f·2^54 - R0)·2^30, Newton's correction
    n = ⌊Wk/2^30⌉, fr = Wk - n·2^30, b = R0 + n      b·2^-54: the 54-bit grid point nearest f
    side = sign(fr), or, when |fr| < 256, the sign of 1 - m·b² exactly (`rsSide`, `mrrIR` on b)
    result = (bh + t)·2^-k rounded once: bh = b rounded down to even, t = (b - bh) + side/2,
             both in units of 2^-54, so the sum is b + side/2, in the cell of f

and on the others: `±0` give `±∞` (division by zero), `+∞` gives `+0`, the rest NaN (invalid). The
program uses no FMA.
-/
module

public import Mathri.F64.Mode
public import Mathri.F64.Mul128
public import Mathri.IR.Mode64
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Rsqrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The Lean model -/

/-- The side of `f = 1/√m` from the grid point `b` (`B = b·2^54`), exactly: `M·B² - 2^160`
modulo `2^128` is zero (`f = b`: `0`), below `2^127` (`f < b`: `-1`) or not (`f > b`: `1`). -/
def rsSide (M B : BitVec 64) : BitVec 64 :=
  if (mulHi M (sqHi B) (sqLo B) ||| mulLo M (sqLo B)) = 0#64 then 0#64
  else if (mulHi M (sqHi B) (sqLo B)).toNat < (0x8000000000000000#64).toNat then 0xffffffffffffffff#64
  else 1#64

section
variable (m : Mode)

/-- `r0 = (1/m)·√m`. -/
noncomputable def rsR0 (md : Binary64) : Binary64 :=
  mul64M m (div64M m (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) md) (sqrt64M m md)

/-- Newton's correction `Wk ≈ (f·2^54 - R0)·2^30` from `M` and `R0`. -/
def rsWk (M R0 : BitVec 64) : BitVec 64 :=
  0#64 - asr ((R0 >>> 23) * asr (mulHi M (sqHi R0) (sqLo R0)) 16) 28

/-- `n = ⌊(Wk + 2^29)/2^30⌋`. -/
def rsN (Wk : BitVec 64) : BitVec 64 := asr (Wk + 0x20000000#64) 30

/-- The side of `f` from `b = R0 + n`: `1` above, `-1` below, `0` at `b`. -/
def rsSel (M R0 : BitVec 64) : BitVec 64 :=
  if (rsWk M R0 - (rsN (rsWk M R0) <<< 30) + 256#64).toNat < (512#64).toNat then
    rsSide M (R0 + rsN (rsWk M R0))
  else if (rsWk M R0 - (rsN (rsWk M R0) <<< 30)).toNat < (0x8000000000000000#64).toNat then 1#64
  else 0xffffffffffffffff#64

/-- The grid point of the kernel, on a positive finite `x` of word `w`: `k b side Eb` for the point
`b·2^(Eb - 1076)` (`b ∈ [2^53, 2^54]`) and the side of `1/√x` against it. -/
noncomputable def rsPt {α : Type} (w : BitVec 64) (x : Binary64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → α) : α :=
  let xs : Binary64 := if w.toNat < (0x10000000000000#64).toNat
    then mul64M m x (ExecFloat.Binary.ofNatBits 0x4350000000000000) else x
  let adj : BitVec 64 := if w.toNat < (0x10000000000000#64).toNat then 54#64 else 0#64
  let ws := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xs)
  let E := ws >>> 52
  let fr := ws &&& 0xfffffffffffff#64
  let odd := (E + 1#64) &&& 1#64
  let M := (fr + 0x10000000000000#64) <<< (odd.toNat % 64)
  let md : Binary64 := ExecFloat.Binary.ofNatBits (fr + ((0x3ff#64 + odd) <<< 52)).toNat
  let wr := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (rsR0 m md))
  let R0 := ((wr &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<< (((wr >>> 52) - 1021#64).toNat % 64)
  let b := R0 + rsN (rsWk M R0)
  let side := rsSel M R0
  let Eb := (3067#64 + adj + odd - E) >>> 1
  k b side Eb

/-- The output of the kernel: `(bh + t)·2^(Eb - 54)` rounded once. -/
noncomputable def rsOut (b side Eb : BitVec 64) : Binary64 :=
  add64M m (ExecFloat.Binary.ofNatBits (((Eb - 1#64) <<< 52) + (b >>> 1)).toNat)
    (mul64M m (cvt64M m (((b &&& 1#64) <<< 1) + side))
      (ExecFloat.Binary.ofNatBits ((Eb - 54#64) <<< 52).toNat))

/-- The kernel, on a positive finite `x` of word `w`. -/
noncomputable def rsKer (w : BitVec 64) (x : Binary64) : Binary64 :=
  rsPt m w x (rsOut m)

/-- The model of `rsqrt`. -/
noncomputable def rsF (x : Binary64) : Binary64 :=
  let w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  if (w - 1#64).toNat < (0x7fefffffffffffff#64).toNat then rsKer m w x
  else if w <<< 1 = 0#64 then
    ExecFloat.Binary.ofNatBits ((w &&& 0x8000000000000000#64) ||| 0x7ff0000000000000#64).toNat
  else if w = 0x7ff0000000000000#64 then ExecFloat.Binary.ofNatBits (0#64).toNat
  else ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat

end

/-! ## The MathriIR -/

/-- `rsSide` of the parameters `[M, B]` (context `[B, M]`). -/
def rsSideIR : Exp [.u64, .u64] .u64 :=
  .note (.rem "Sign of 1/sqrt(m) - b exactly: M*B^2 - 2^160 mod 2^128 (M = m*2^52, B = b*2^54).") <|
  .unpack (names := ["hi", "lo"])
    (.call (ps := [.u64, .u64]) (params := ["M", "R"]) "mul128_mrr" .hot mrrIR
      (.tcons (v# 1) (.tcons (v# 0) .tnil)))
    -- [lo, hi, B, M]
    (.note (.rem "0: b is exact; -1: the root is below b; 1: the root is above b.") <|
    .ite (.eq (.or (v# 1) (v# 0)) (.word 0#64)) (.word 0#64)
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.word 0xffffffffffffffff#64) (.word 1#64)))

/-- The kernel of `rsqrt` in context `[w, x]` up to `(b, side, Eb)`, then the tail `t`, in the
context `[Eb, side, b, f, n, Wk, lo, hi, R0, wr, md, M, odd, fr, E, ws, adj, xs, w, x]`. A macro:
the evaluation proof needs the whole program as one term. -/
macro "rsKerWith% " t:term : term =>
  `(  -- xs: [xs, w, x]
  .note (.rem "Positive finite x. Write x = m * 4^k with m in [1, 4); the result is 1/sqrt(m)") <|
  .note (.rem "times 2^-k. A subnormal x is first scaled by 2^54 (exact).") <|
  .let_ "xs" (.ite (.ult (v# 0) (.word 0x10000000000000#64)) (.mul64 (v# 1) (.f64 0x4350000000000000)) (v# 1))
  -- adj: [adj, xs, w, x]
  (.let_ "adj" (.ite (.ult (v# 1) (.word 0x10000000000000#64)) (.word 54#64) (.word 0#64))
  -- ws: [ws, adj, xs, w, x]
  (.note (.rem "\nSplit into exponent E and fraction fr; M = m * 2^52 and md = m as a double.") <|
  .let_ "ws" (.bits64 (v# 1))
  -- E: [E, ws, adj, ...]
  (.let_ "E" (.shr (v# 0) 52)
  -- fr: [fr, E, ws, adj, ...]
  (.let_ "fr" (.and (v# 1) (.word 0xfffffffffffff#64))
  -- odd: [odd, fr, E, ws, adj, ...]
  (.let_ "odd" (.and (.iadd (v# 1) (.word 1#64)) (.word 1#64))
  -- M: [M, odd, fr, E, ws, adj, ...]
  (.let_ "M" (.shlv (.iadd (v# 1) (.word 0x10000000000000#64)) (v# 0))
  -- md: [md, M, odd, fr, E, ws, adj, ...]
  (.let_ "md" (.ofBits64 (.iadd (v# 2) (.shl (.iadd (.word 0x3ff#64) (v# 1)) 52)))
  -- wr: [wr, md, M, odd, fr, E, ws, adj, ...]
  (.note (.rem "\nSeed r0 = (1/m) * sqrt(m), three roundings, within about 2^-50.4.") <|
  .note (.rem "R0 = r0 * 2^54 is an integer since r0 >= 1/2.") <|
  .let_ "wr" (.bits64 (.mul64 (.div64 (.f64 0x3ff0000000000000) (v# 0)) (.sqrt64 (v# 0))))
  -- R0: [R0, wr, md, M, odd, fr, E, ws, adj, ...]
  (.let_ "R0" (.shlv (.iadd (.and (v# 0) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
      (.isub (.shr (v# 0) 52) (.word 1021#64)))
  (.note (.rem "\nNewton correction. (hi, lo) = M * R0^2 - 2^160 as signed 128-bit (mod 2^128);") <|
  .note (.rem "Wk approximates (2^54 / sqrt(m) - R0) * 2^30.") <|
  .unpack (names := ["hi", "lo"]) (.call (ps := [.u64, .u64]) (params := ["M", "R"]) "mul128_mrr"
      .hot mrrIR (.tcons (v# 3) (.tcons (v# 0) .tnil)))
  -- [lo, hi, R0, wr, md, M, odd, fr, E, ws, adj, ...]
  -- Wk: [Wk, lo, hi, R0, wr, md, M, odd, fr, E, ws, adj, ...]
  (.let_ "Wk" (.isub (.word 0#64)
      (asrIR (.imul (.shr (v# 2) 23) (asrIR (v# 1) 16)) 28))
  -- n: [n, Wk, lo, hi, R0, wr, md, M, odd, fr, E, ws, adj, ...]
  (.note (.rem "\nb = R0 + n, n = Wk / 2^30 rounded to nearest: b * 2^-54 is the 54-bit grid") <|
  .note (.rem "point nearest 1/sqrt(m). f = Wk - n * 2^30 is the remainder.") <|
  .let_ "n" (asrIR (.iadd (v# 0) (.word 0x20000000#64)) 30)
  -- f: [f, n, Wk, lo, hi, R0, wr, md, M, odd, fr, E, ws, adj, ...]
  (.let_ "f" (.isub (v# 1) (.shl (v# 0) 30))
  -- b: [b, f, n, Wk, lo, hi, R0, wr, md, M, odd, fr, E, ws, adj, ...]
  (.let_ "b" (.iadd (v# 5) (v# 1))
  -- side: [side, b, f, n, Wk, lo, hi, R0, wr, md, M, odd, fr, E, ws, adj, ...]
  (.note (.rem "\nSide of the root from b (1 above, -1 below, 0 equal): the sign of f, or, when") <|
  .note (.rem "|f| < 256 is too close to tell, the exact test of 1 - m * b^2.") <|
  .let_ "side" (.ite (.ult (.iadd (v# 1) (.word 256#64)) (.word 512#64))
      (.call (ps := [.u64, .u64]) (params := ["M", "b"]) "rsqrt_side" .cold rsSideIR
          (.tcons (v# 9) (.tcons (v# 0) .tnil)))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.word 1#64) (.word 0xffffffffffffffff#64)))
  -- Eb: [Eb, side, b, f, n, Wk, lo, hi, R0, wr, md, M, odd, fr, E, ws, adj, ...]
  (.note (.rem "\nBiased result exponent: b * 2^(Eb - 1076) is the grid point of 1/sqrt(x).") <|
  .let_ "Eb" (.shr (.isub (.iadd (.iadd (.word 3067#64) (v# 15)) (v# 11)) (v# 13)) 1)
  $t)))))))))))))))))

/-- The kernel, in context `[w, x]`; the tail rounds `(bh + t)·2^-k` once. -/
def rsKerIR : Exp [.u64, .f64] .f64 := rsKerWith%
  (.note (.rem "\n(bh + t) * 2^-k rounded once: bh = b rounded down to even, t = b-bh+side/2") <|
  .note (.rem "in units of the last place of b: bh + t is in the rounding cell of 1/sqrt(m).") <|
  .add64 (.ofBits64 (.iadd (.shl (.isub (v# 0) (.word 1#64)) 52) (.shr (v# 2) 1)))
    (.mul64 (.cvt64 (.iadd (.shl (.and (v# 2) (.word 1#64)) 1) (v# 1)))
      (.ofBits64 (.shl (.isub (v# 0) (.word 54#64)) 52))))

/-- The program, on `x` in context `[w, x]` (`w` its word). -/
def rsIR : Exp [.f64] .f64 :=
  -- w: [w, x]
  .note (.rem "1/sqrt(x), correctly rounded in the current rounding mode.") <|
  .let_ "w" (.bits64 (v# 0))
  (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    rsKerIR
    (.note (.rem "+-0 gives +-inf (divide by zero), +inf +0, x < 0 and NaN give NaN (invalid).") <|
    .ite (.eq (.shl (v# 0) 1) (.word 0#64))
      (.flag .divByZero (v# 1)
        (.ofBits64 (.or (.and (v# 0) (.word 0x8000000000000000#64)) (.word 0x7ff0000000000000#64))))
      (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
        (.ofBits64 (.word 0#64))
        (.flag .invalid (v# 1) (.ofBits64 (.word 0x7ff8000000000000#64))))))

/-- The program. -/
def fn : Fn1D := ⟨"mathri_rsqrt_cr", rsIR⟩

/-! ## The program runs as its model -/

private theorem rsSideIR_evalM' (m : Mode) (M B : BitVec 64) :
    rsSideIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons B (.cons M .nil)) =
      rsSide M B := by
  simp only [rsSideIR, rsSide, Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq, mrrIR_evalM]
  rfl

theorem rsSideIR_evalM (m : Mode) (M B : BitVec 64) :
    @Exp.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ([Ty.u64, Ty.u64].reverseAux []) .u64
      rsSideIR (.cons B (.cons M .nil)) = rsSide M B :=
  rsSideIR_evalM' m M B

/-- **`rsqrt` in the mode `m` is its model.** -/
theorem fn_runM (m : Mode) (x : Binary64) : fn.runM m x = rsF m x := by
  unfold fn Fn1D.runM rsIR rsKerIR rsF rsKer rsPt rsOut rsR0 rsWk rsN rsSel asrIR asr
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, Env.pushT, mrrIR_evalM, rsSideIR_evalM]
  rfl

end Mathri.Rsqrt.F64
