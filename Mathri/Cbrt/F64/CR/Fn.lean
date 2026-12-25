/-
`mathri_cbrt_cr` as MathriIR and as its Lean model in the rounding mode `m` (every operation
rounding in `m`; `cbF`, `fn_runM`). On a finite nonzero `x` (`|x|` subnormal: scaled by `2^54` first,
exactly), with `|x| = m·2^(3k)`, `m = M·2^-52 ∈ [1, 8)` and `f = ∛m ∈ [1, 2)`:

    N = E + 2277 - adj, q = ⌊N/3⌋ = (N·0x5556) >> 16, i = N - 3q, k = q - 1100
    t = s·R[j] - 1, Q = Q(t), r0 = G[128i + j]·Q    as `mathri_cbrtf_cr` (`s` the significand of
                                                     `|x|`, `j` the top 7 bits of its fraction):
                                                     within about 2^-49 of f
    R0 = r0·2^53                                     an integer
    D = R0³ - M·2^107 mod 2^128                      (`mul128_mrr`, then the high word less `M·2^43`)
    qd = (1/3)/(r0·r0), Qs = its 30 top bits         ≈ 2^106/(3·R0²), scaled
    Wk = -⌊⌊D/2^82⌋·Qs / 2^(1046 - e(qd))⌋           ≈ (f·2^53 - R0)·2^30, Newton's correction
    n = ⌊Wk/2^30⌉, fr = Wk - n·2^30, b = R0 + n      b·2^-53: the 54-bit grid point nearest f
    side = sign(fr), or, when |fr| < 256, the sign of M·2^107 - b³ exactly (`cbSide`)
    result = ±(bh + t)·2^(k - 53) rounded once: bh = b rounded down to even, t = (b - bh) + side/2
and on the others (`±0`, `±∞`, NaN): `x + x`. The program uses no FMA.
-/
module

public import Mathri.Cbrt.Kernel
public import Mathri.F64.Mul128
public import Mathri.IR.Mode64

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.IR Mathri.F64 FloatLib.Floats

/-! ## The Lean model -/

/-- `M·2^107 mod 2^128`, subtracted from the high word of `R³ mod 2^128`. -/
def cubeHi (M R : BitVec 64) : BitVec 64 :=
  mulHi R (sqHi R) (sqLo R) - ((M &&& 0x1fffff#64) <<< 43)

/-- The side of `f = ∛m` from the grid point `b` (`B = b·2^53`), exactly: `B³ - M·2^107` modulo
`2^128` is zero (`f = b`: `0`), below `2^127` (`f < b`: `-1`) or not (`f > b`: `1`). -/
def cbSide (M B : BitVec 64) : BitVec 64 :=
  if (cubeHi M B ||| mulLo B (sqLo B)) = 0#64 then 0#64
  else if (cubeHi M B).toNat < (0x8000000000000000#64).toNat then 0xffffffffffffffff#64
  else 1#64

/-- An arithmetic shift right by a word (`asr` by `s mod 64`). -/
def asrv (a s : BitVec 64) : BitVec 64 :=
  ((a + 0x8000000000000000#64) >>> (s.toNat % 64)) - (0x8000000000000000#64 >>> (s.toNat % 64))

/-- `n = ⌊(Wk + 2^29)/2^30⌋`. -/
def cbN (Wk : BitVec 64) : BitVec 64 := asr (Wk + 0x20000000#64) 30

/-- The side of `f` from `b = R0 + n`: `1` above, `-1` below, `0` at `b`. -/
def cbSel (M R0 Wk : BitVec 64) : BitVec 64 :=
  if (Wk - (cbN Wk <<< 30) + 256#64).toNat < (512#64).toNat then cbSide M (R0 + cbN Wk)
  else if (Wk - (cbN Wk <<< 30)).toNat < (0x8000000000000000#64).toNat then 1#64
  else 0xffffffffffffffff#64

section
variable (m : Mode)

/-- `G[128i + j]` for the word `ws` and `i`. -/
def cbG (ws i : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    (Data.G.getD ((((i <<< 7) + ((ws >>> 45) &&& 127#64)).setWidth 32).toNat % Data.G.length) 0).toNat

/-- `r0 = G[128i + j]·Q(s·R[j] - 1)`. -/
noncomputable def cbR0 (ws i : BitVec 64) : Binary64 :=
  mul64M m (cbG ws i) (cbPolyM m (sub64M m (mul64M m (cbSig ws) (cbR ws)) (f64w wOne64)))

/-- `qd = (1/3)/(r0·r0)`. -/
noncomputable def cbQd (r0 : Binary64) : Binary64 :=
  div64M m (ExecFloat.Binary.ofNatBits 0x3fd5555555555555) (mul64M m r0 r0)

/-- Newton's correction `Wk ≈ (f·2^53 - R0)·2^30` from `M`, `R0` and the word `wq` of `qd`. -/
def cbWk (M R0 wq : BitVec 64) : BitVec 64 :=
  0#64 - asrv (asr (cubeHi M R0) 18 * (((wq &&& 0xfffffffffffff#64) + 0x10000000000000#64) >>> 23))
    (1046#64 - (wq >>> 52))

/-- The grid point of the kernel, on a finite nonzero `x` (`a` the word of `|x|`, `ax = |x|`):
`k b side Eb` for the point `b·2^(Eb - 1076)` (`b ∈ [2^53, 2^54]`) and the side of `∛|x|` against
it. -/
noncomputable def cbPt {α : Type} (a : BitVec 64) (ax : Binary64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → α) : α :=
  let xs : Binary64 := if a.toNat < (0x10000000000000#64).toNat
    then mul64M m ax (ExecFloat.Binary.ofNatBits 0x4350000000000000) else ax
  let adj : BitVec 64 := if a.toNat < (0x10000000000000#64).toNat then 54#64 else 0#64
  let ws := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits xs)
  let N := (ws >>> 52) + 2277#64 - adj
  let q := (N * 0x5556#64) >>> 16
  let i := N - q * 3#64
  let M := ((ws &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<< (i.toNat % 64)
  let r0 := cbR0 m ws i
  let wr := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits r0)
  let R0 := ((wr &&& 0xfffffffffffff#64) + 0x10000000000000#64) <<< (((wr >>> 52) - 1022#64).toNat % 64)
  let wq := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cbQd m r0))
  let Wk := cbWk M R0 wq
  let b := R0 + cbN Wk
  let side := cbSel M R0 Wk
  let Eb := q - 77#64
  k b side Eb

/-- The output of the kernel: `±(bh + t)·2^(Eb - 54)` rounded once, with the sign word `sg`. -/
noncomputable def cbOut (sg b side Eb : BitVec 64) : Binary64 :=
  add64M m (ExecFloat.Binary.ofNatBits ((((Eb - 1#64) <<< 52) + (b >>> 1)) + sg).toNat)
    (mul64M m (cvt64M m (((b &&& 1#64) <<< 1) + side))
      (ExecFloat.Binary.ofNatBits (((Eb - 54#64) <<< 52) + sg).toNat))

/-- The kernel, on a finite nonzero `x`: `a` the word of `|x|`, `ax = |x|`, `sg` the sign bit. -/
noncomputable def cbKer (a : BitVec 64) (ax : Binary64) (sg : BitVec 64) : Binary64 :=
  cbPt m a ax (cbOut m sg)

/-- The model of `cbrt`. -/
noncomputable def cbF (x : Binary64) : Binary64 :=
  let w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let a := w &&& 0x7fffffffffffffff#64
  if (a - 1#64).toNat < (0x7fefffffffffffff#64).toNat then
    cbKer m a (ExecFloat.Binary.ofNatBits a.toNat) (w &&& 0x8000000000000000#64)
  else add64M m x x

end

/-! ## The MathriIR -/

/-- `asrv a s`. -/
def asrvIR {Γ : List Ty} (a s : Exp Γ .u64) : Exp Γ .u64 :=
  .isub (.shrv (.iadd a (.word 0x8000000000000000#64)) s) (.shrv (.word 0x8000000000000000#64) s)

/-- `cbSide` of the parameters `[M, B]` (context `[B, M]`). -/
def cbSideIR : Exp [.u64, .u64] .u64 :=
  .unpack (names := ["hi", "lo"])
    (.call (ps := [.u64, .u64]) (params := ["M", "R"]) "mul128_mrr" .hot mrrIR
      (.tcons (v# 0) (.tcons (v# 0) .tnil)))
    -- [lo, hi, B, M]
    (.let_ "h"
        (.note (.rem "Sign of B^3 - M*2^107 mod 2^128: on which side of B/2^53 cbrt(M) lies.")
        (.isub (v# 1) (.shl (.and (v# 3) (.word 0x1fffff#64)) 43)))
    -- [h, lo, hi, B, M]
    (.ite (.eq (.or (v# 0) (v# 1)) (.word 0#64)) (.word 0#64)
      (.ite (.ult (v# 0) (.word 0x8000000000000000#64)) (.word 0xffffffffffffffff#64) (.word 1#64))))

/-- The kernel of `cbrt` in context `[sg, a, w, x]` up to `(b, side, Eb)`, then the tail `t`, in
the context `[Eb, side, b, f, n, Wk, lo, hi, wq, R0, wr, r0, M, i, q, N, ws, adj, xs, ax, sg, a, w,
x]` (so `sg` is `v# 20`). A macro: the evaluation proof needs the whole program as one term. -/
macro "cbKerWith% " t:term : term =>
  `(  -- ax: [ax, sg, a, w, x]
  .let_ "ax" (.note (.rem "cbrt(x), x finite nonzero: |x| = m * 2^(3k), m = M*2^-52 in [1, 8).")
      (.ofBits64 (v# 1)))
  -- xs: [xs, ax, sg, a, ...]
  (.let_ "xs" (.note (.rem "A subnormal |x| is scaled by 2^54 (exact); adj removes that again.") <|
      .ite (.ult (v# 2) (.word 0x10000000000000#64))
        (.mul64 (v# 0) (.f64 0x4350000000000000)) (v# 0))
  -- adj: [adj, xs, ax, sg, a, ...]
  (.let_ "adj" (.ite (.ult (v# 3) (.word 0x10000000000000#64)) (.word 54#64) (.word 0#64))
  -- ws: [ws, adj, xs, ax, sg, a, ...]
  (.let_ "ws" (.bits64 (v# 1))
  -- N: [N, ws, adj, xs, ax, sg, ...]
  (.let_ "N" (.note (.rem "N = exponent + 2277 - adj = 3*q + i, k = q - 1100.")
      (.isub (.iadd (.shr (v# 0) 52) (.word 2277#64)) (v# 1)))
  -- q: [q, N, ws, adj, xs, ax, sg, ...]
  (.let_ "q" (.shr (.imul (v# 0) (.word 0x5556#64)) 16)
  -- i: [i, q, N, ws, adj, xs, ax, sg, ...]
  (.let_ "i" (.isub (v# 1) (.imul (v# 0) (.word 3#64)))
  -- M: [M, i, q, N, ws, adj, xs, ax, sg, ...]
  (.let_ "M" (.shlv (.iadd (.and (v# 3) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64)) (v# 0))
  -- r0: [r0, M, i, q, N, ws, ...]
  (.let_ "r0"
      (.note (.rem "\nr0 = G[128i + j]*Q(t) ~= cbrt(m), within about 2^-49, t = s*R[j] - 1.") <|
      .mul64
      (.ofBits64 (.table "" Data.G (.trunc (.iadd (.shl (v# 1) 7) (.and (.shr (v# 4) 45) (.word 127#64))))))
      (.let_ "t" (.sub64
          (.mul64 (.ofBits64 (.or (.and (v# 4) (.word 0xfffffffffffff#64)) (.word 0x3ff0000000000000#64)))
            (.ofBits64 (.table "" Data.R (.trunc (.and (.shr (v# 4) 45) (.word 127#64))))))
          (.f64 wOne64))
        cbPolyIR))
  -- wr: [wr, r0, M, i, q, ...]
  (.let_ "wr" (.bits64 (v# 0))
  -- R0: [R0, wr, r0, M, i, q, ...]
  (.let_ "R0" (.note (.rem "R0 = r0 * 2^53, an integer.")
      (.shlv (.iadd (.and (v# 0) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64))
      (.isub (.shr (v# 0) 52) (.word 1022#64))))
  -- wq: [wq, R0, wr, r0, M, i, q, ...]
  (.let_ "wq" (.note (.rem "\nOne Newton step: D = R0^3 - M*2^107 mod 2^128, qd = (1/3)/r0^2.")
      (.bits64 (.div64 (.f64 0x3fd5555555555555) (.mul64 (v# 2) (v# 2)))))
  (.unpack (names := ["hi", "lo"])
    (.call (ps := [.u64, .u64]) (params := ["M", "R"]) "mul128_mrr" .hot mrrIR
      (.tcons (v# 1) (.tcons (v# 1) .tnil)))
  -- [lo, hi, wq, R0, wr, r0, M, i, q, ...]
  -- Wk: [Wk, lo, hi, wq, R0, wr, r0, M, i, q, ...]
  (.let_ "Wk" (.note (.rem "Wk ~= (cbrt(M)*2^53 - R0) * 2^30.") <| .isub (.word 0#64)
      (asrvIR
        (.imul (asrIR (.isub (v# 1) (.shl (.and (v# 6) (.word 0x1fffff#64)) 43)) 18)
          (.shr (.iadd (.and (v# 2) (.word 0xfffffffffffff#64)) (.word 0x10000000000000#64)) 23))
        (.isub (.word 1046#64) (.shr (v# 2) 52))))
  -- n: [n, Wk, lo, hi, wq, R0, wr, r0, M, i, q, ...]
  (.let_ "n" (.note (.rem "n = Wk rounded to units of 2^30: b = R0 + n is the grid point nearest.")
      (asrIR (.iadd (v# 0) (.word 0x20000000#64)) 30))
  -- fr: [fr, n, Wk, lo, hi, wq, R0, wr, r0, M, i, q, ...]
  (.let_ "fr" (.isub (v# 1) (.shl (v# 0) 30))
  -- b: [b, fr, n, Wk, lo, hi, wq, R0, wr, r0, M, i, q, ...]
  (.let_ "b" (.iadd (v# 6) (v# 1))
  -- side: [side, b, f, n, Wk, lo, hi, wq, R0, wr, r0, M, i, q, N, ws, adj, xs, ax, sg, ...]
  (.let_ "side"
    (.note (.rem "Side of cbrt(m) from b: sign of fr, or exactly by cubing when fr is near 0.") <|
      .ite (.ult (.iadd (v# 1) (.word 256#64)) (.word 512#64))
      (.call (ps := [.u64, .u64]) (params := ["M", "B"]) "cbrt_side" .cold cbSideIR
        (.tcons (v# 10) (.tcons (v# 0) .tnil)))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.word 1#64) (.word 0xffffffffffffffff#64)))
  -- Eb: [Eb, side, b, f, n, Wk, lo, hi, wq, R0, wr, r0, M, i, q, N, ws, adj, xs, ax, sg, ...]
  (.let_ "Eb" (.isub (v# 13) (.word 77#64))
  $t)))))))))))))))))))

/-- The kernel, in context `[sg, a, w, x]`; the tail rounds `±(bh + t)·2^(k - 53)` once. -/
def cbKerIR : Exp [.u64, .u64, .u64, .f64] .f64 := cbKerWith%
(.note (.rem "\nResult +-(bh + side/2) * 2^(k - 53), bh = b rounded down to even, rounded once.") <|
  .add64 (.ofBits64 (.iadd (.iadd (.shl (.isub (v# 0) (.word 1#64)) 52) (.shr (v# 2) 1)) (v# 20)))
    (.mul64 (.cvt64 (.iadd (.shl (.and (v# 2) (.word 1#64)) 1) (v# 1)))
      (.ofBits64 (.iadd (.shl (.isub (v# 0) (.word 54#64)) 52) (v# 20)))))

/-- The program, on `x` in context `[w, x]` (`w` its word). -/
def cbIR : Exp [.f64] .f64 :=
  -- w: [w, x]
  .let_ "w" (.note (.rem "cbrt(x), correctly rounded, without FMA.") (.bits64 (v# 0)))
  -- a: [a, w, x]
  (.let_ "a" (.and (v# 0) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (.isub (v# 0) (.word 1#64)) (.word 0x7fefffffffffffff#64))
    -- sg: [sg, a, w, x]
    (.let_ "sg" (.and (v# 1) (.word 0x8000000000000000#64)) cbKerIR)
    (.note (.rem "\nZero, infinities and NaN: x + x.") (.add64 (v# 2) (v# 2)))))

/-- The program. -/
def fn : Fn1D := ⟨"mathri_cbrt_cr", cbIR⟩

/-! ## The program runs as its model -/

private theorem cbSideIR_evalM' (m : Mode) (M B : BitVec 64) :
    cbSideIR.evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons B (.cons M .nil)) =
      cbSide M B := by
  simp only [cbSideIR, cbSide, cubeHi, Exp.evalM, Env.get, Env.pushT, decide_eq_true_eq, mrrIR_evalM]
  rfl

theorem cbSideIR_evalM (m : Mode) (M B : BitVec 64) :
    @Exp.evalM m (fun w => ExecFloat.Binary.ofNatBits w) ([Ty.u64, Ty.u64].reverseAux []) .u64
      cbSideIR (.cons B (.cons M .nil)) = cbSide M B :=
  cbSideIR_evalM' m M B

/-- **`cbrt` in the mode `m` is its model.** -/
theorem fn_runM (m : Mode) (x : Binary64) : fn.runM m x = cbF m x := by
  unfold fn Fn1D.runM cbIR cbKerIR cbF cbKer cbPt cbOut cbR0 cbQd cbWk cbN cbSel cubeHi cbG asrvIR asrv
    asrIR asr
    cbPolyIR cbPolyM cbSig cbR
  simp only [Exp.evalM, Env.get, decide_eq_true_eq, Env.pushT, mrrIR_evalM, cbSideIR_evalM]
  rfl

end Mathri.Cbrt.F64
