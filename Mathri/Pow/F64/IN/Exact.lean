/-
The exact check of `pow_in` (`pxvIR`, the cold C function `pow_exact_in`): where its accurate path
names a binary64 `z` near `x^y` (the top bit of its word `aw` set, `Mathri.Pow.paOutIn`), the check
decides by integer arithmetic whether `x^y = z`, and fails otherwise.

With `x = mx·2^(ex-1075)`, `|y| = my·2^(ey-1075)` and `z = mz·2^(ez-1075)` (`z`'s word is
`L = aw mod 2^63`), all stripped of trailing zeros (`pow_strip`), as in `pow_cr`'s exact path
(`Mathri.Pow.pxIR`):

* `mx = 1`: `x^y = 2^((ex-1075)·y)` is `z` when `mz = 1` and `ez - 1075 = (ex - 1075)·y`: either
  `x = 1` and `ez = 1075`, or `y = ±N/2^k` (`k ≤ 10`, `N < 2048`), `2^k` divides
  `D = |ex - 1075|` and `ez = 1075 ± D/2^k·N`, the sign that of `(ex - 1075)·y`;
* otherwise the checks of `pow_cr`'s general case up to its last ones (`pxOKBW`: `y = n/2^k > 0`,
  `r` the `2^k`-th root of `mx`, …), then `m = r^n = mz` and `eb = ez`.

`pxvOK` is the model of the test; where it passes, the check returns `aw`.
-/
module

public import Mathri.Pow.F64.CR.Exact

@[expose] public section

namespace Mathri.Pow

open Mathri.IR FloatLib.Floats

/-! ## The model -/

/-- `z`'s word: `aw` without its top bit. -/
def pxvL (aw : BitVec 64) : BitVec 64 := aw &&& 0x7fffffffffffffff#64

/-- `k` of `y = ±N/2^k`: `1075 - ey` for `ey < 1075`, else `0`. -/
def pxvK (ey : BitVec 64) : BitVec 64 := if decide (ey.toNat < 1075) then 1075#64 - ey else 0#64

/-- `N` of `y = ±N/2^k`: `my` for `ey < 1075`, else `my·2^(ey-1075)`. -/
def pxvN (ey my : BitVec 64) : BitVec 64 :=
  if decide (ey.toNat < 1075) then my else my <<< ((ey - 1075#64).toNat % 64)

/-- `D/2^k·N`, the magnitude of `(ex - 1075)·y`. -/
def pxvP (ey my ex : BitVec 64) : BitVec 64 :=
  (pxD ex >>> ((pxvK ey).toNat % 64)) * pxvN ey my

/-- The check of the case `mx = 1`. -/
def pxvOKA (sy ey my ex mz ez : BitVec 64) : Bool :=
  decide (mz = 1#64) &&
  ((decide (ex = 1075#64) && decide (ez = 1075#64)) ||
  ((if decide (ey.toNat < 1075) then decide ((1075#64 - ey).toNat < 11)
    else decide ((ey - 1075#64).toNat < 11)) &&
  (decide (my.toNat < 2048) &&
  (decide ((pxD ex >>> ((pxvK ey).toNat % 64)) <<< ((pxvK ey).toNat % 64) = pxD ex) &&
  (if decide (((if decide (ex.toNat < 1075) then 1#64 else 0#64) ^^^ sy) = 1#64) then
    decide (ez + pxvP ey my ex = 1075#64)
  else decide (ez = 1075#64 + pxvP ey my ex))))))

/-- The check of the general case. -/
def pxvOKB (sy ey my : BitVec 64) (Q : PxQ) (mx mz ez : BitVec 64) : Bool :=
  pxOKBW sy ey my Q mx (decide (Q.m = mz) && decide (Q.A - Q.B = ez))

/-- **The test** of the exact check, on `ax`, `y` and the accurate path's word `aw`. -/
def pxvOK (ax : BitVec 64) (y : Binary64) (aw : BitVec 64) : Bool :=
  let wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)
  let X := pxXS ax
  let Y := pxYS wy
  let Z := pxXS (pxvL aw)
  if decide (X.1 = 1#64) then pxvOKA (wy >>> 63) Y.2 Y.1 X.2 Z.1 Z.2
  else pxvOKB (wy >>> 63) Y.2 Y.1 (pxQ X.1 X.2 Y.1 Y.2) X.1 Z.1 Z.2

/-! ## The program -/

/-- What the check keeps under `pxPre`: `[ez, mz, L, y, ax, aw]`. -/
abbrev PxvTail : List Ty := [.u64, .u64, .u64, .f64, .u64, .u64]

/-- The test of the case `mx = 1`, context `[sy, ey, my, ex, mx, wy, y, ax, ez, mz, L,
y, ax, aw]`. -/
def pxvCondA : Exp (PxCtx8 PxvTail) .bool :=
  let d : Exp (PxCtx8 PxvTail) .u64 :=
    .ite (.ult (v# 3) (.word 1075#64)) (.isub (.word 1075#64) (v# 3)) (.isub (v# 3) (.word 1075#64))
  let k : Exp (PxCtx8 PxvTail) .u64 :=
    .ite (.ult (v# 1) (.word 1075#64)) (.isub (.word 1075#64) (v# 1)) (.word 0#64)
  let n : Exp (PxCtx8 PxvTail) .u64 :=
    .ite (.ult (v# 1) (.word 1075#64)) (v# 2) (.shlv (v# 2) (.isub (v# 1) (.word 1075#64)))
  let p : Exp (PxCtx8 PxvTail) .u64 := .imul (.shrv d k) n
  pxAnd (.eq (v# 9) (.word 1#64))
  (.ite (pxAnd (.eq (v# 3) (.word 1075#64)) (.eq (v# 8) (.word 1075#64))) pxT
  (pxAnd (.ite (.ult (v# 1) (.word 1075#64)) (.ult (.isub (.word 1075#64) (v# 1)) (.word 11#64))
      (.ult (.isub (v# 1) (.word 1075#64)) (.word 11#64)))
  (pxAnd (.ult (v# 2) (.word 2048#64))
  (pxAnd (.eq (.shlv (.shrv d k) k) d)
    (.ite (.eq (.xor (.ite (.ult (v# 3) (.word 1075#64)) (.word 1#64) (.word 0#64))
      (v# 0)) (.word 1#64))
      (.eq (.iadd (v# 8) p) (.word 1075#64))
      (.eq (v# 8) (.iadd (.word 1075#64) p)))))))

/-- The case `mx = 1`. -/
def pxvBodyA : Exp (PxCtx8 PxvTail) .u64 :=
  .note (.rem "|x| = 2^d (mx = 1): x^y = z means mz = 1 and ez - 1075 = d*y. Return aw,") <|
  .note (.rem "else fail") <|
  .ite pxvCondA (v# 13) (.fail (.tcons (.ofBits64 (v# 7)) (.tcons (v# 6) .tnil)))

/-- The general case's test, context `[B, A, m, t, r5, …, kk, n, sy, …,
ax, ez, mz, L, y, ax, aw]`. -/
def pxvCondB : Exp (PxCtxBT PxvTail) .bool :=
  pxCondBW (pxAnd (.eq (v# 2) (v# 20)) (.eq (.isub (v# 1) (v# 0)) (v# 19)))

/-- The general case's word and failure. -/
def pxvTailB : Exp (PxCtxBT PxvTail) .u64 :=
  .note (.rem "r^n = mz and the exponents agree: x^y = z, return aw; else fail") <|
  .ite pxvCondB (v# 24) (.fail (.tcons (.ofBits64 (v# 18)) (.tcons (v# 17) .tnil)))

/-- The general case. -/
def pxvBodyB : Exp (PxCtx8 PxvTail) .u64 := pxLetsB pxvTailB

/-- The case split. -/
def pxvSplitIR : Exp (PxCtx8 PxvTail) .u64 :=
  .note (.rem "A power of two |x| is checked apart from the general case") <|
  .ite (.eq (v# 4) (.word 1#64)) pxvBodyA pxvBodyB

/-- **The exact check**, context `[y, ax, aw]`. -/
def pxvIR : Exp [.f64, .u64, .u64] .u64 :=
  -- L: [y, ax, aw]
  .note (.rem "The accurate path named a binary64 z near x^y (top bit of aw set).") <|
  .note (.rem "Decide by integer") <|
  .note (.rem "arithmetic whether x^y = z exactly, and fail otherwise. L is the word of z") <|
  .let_ "L" (.and (v# 2) (.word 0x7fffffffffffffff#64))
  -- [ez, mz, L, y, ax, aw]
  (.note (.rem "x = mx 2^(ex - 1075), |y| = my 2^(ey - 1075),") <|
   .note (.rem "z = mz 2^(ez - 1075), trailing zeros stripped") <|
   .unpack (names := ["mz", "ez"]) (pxStripIR
      (.ite (.eq (.shr (v# 0) 52) (.word 0#64)) (v# 0)
        (.or (.and (v# 0) (.word pxM52)) (.word 0x0010000000000000#64)))
      (.ite (.eq (.shr (v# 0) 52) (.word 0#64)) (.word 1#64) (.shr (v# 0) 52)))
  -- [ax, ez, mz, L, y, ax, aw]
  (.let_ "ax" (v# 4)
  -- [y, ax, ez, mz, L, y, ax, aw]
  (.let_ "y" (v# 4)
  (pxPre (.let_ "sy" (.shr (v# 4) 63)
    -- [sy, ey, my, ex, mx, wy, y, ax, ez, mz, L, y, ax, aw]
    pxvSplitIR)))))

end Mathri.Pow
