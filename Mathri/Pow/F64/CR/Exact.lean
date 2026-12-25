/-
The exact path of the correctly rounded binary64 `pow` (`pxIR`, the cold C function `pow_exact`):
on the magnitude word `ax` of a finite `x > 0` and a finite `y`, it decides `x^y` when that is a
midpoint of binary64, by integer arithmetic on the significands, and fails otherwise.

With `x = mx·2^(ex-1075)` and `|y| = my·2^(ey-1075)`, both stripped of trailing zeros
(`pow_strip`):

* `mx = 1`: `x^y = 2^((ex-1075)·y)` is a midpoint only at `2^-1075` (which rounds to `+0`): when
  `y = ±my/2^k` (`k = 1075 - ey ≤ 10`), `2^k` divides `|ex - 1075|`, `my·|ex - 1075|/2^k = 1075`
  and `y·(ex - 1075) < 0` (as `x = 1/4`, `y = 1075/2`);
* otherwise `y > 0`, with `y = n` an integer up to `34` (`k = 0`), or `y = n/2^k` with `n ≤ 34`
  odd and `1 ≤ k ≤ 5`: `r` is the `2^k`-th root of `mx` (`k` integer square roots, `pow_isqrt`,
  each checked by squaring), `2^k` divides `ex - 1075`, `r ≤ pxRT[n]` (so `r^n < 2^54`), and
  `x^y = m·2^(eb-1075)` with `m = r^n` (`pow_mstep`) and `eb = (ex - 1075)·n/2^k + 1075`. It is a
  midpoint when `m` is odd and `eb = 0` or `2^53 < m`, `eb ≤ 2045`; its word is
  `eb·2^52 + P + (P mod 2)`, `P = ⌊m/2⌋` (the even neighbour).

`pxOK` and `pxWd` are the models of the test and of the word.
-/
module

public import Mathri.IR

@[expose] public section

namespace Mathri.Pow

open Mathri.IR FloatLib.Floats

/-! ## The models -/

/-- `2^s - 1`. -/
def pxMask (s : ℕ) : BitVec 64 := BitVec.ofNat 64 (2 ^ s - 1)

/-- Strip trailing zeros of `m` by `s` bits at a time for `s` in `ss`, counting them in `e`. -/
def pxStripW : List ℕ → BitVec 64 → BitVec 64 → BitVec 64 × BitVec 64
  | [], m, e => (m, e)
  | s :: ss, m, e =>
    pxStripW ss (if decide (m &&& pxMask s = 0#64) then m >>> s else m)
      (if decide (m &&& pxMask s = 0#64) then e + BitVec.ofNat 64 s else e)

/-- The shifts of `pow_strip`. -/
def pxShifts : List ℕ := [32, 16, 8, 4, 2, 1]

/-- One step of the integer square root: try the bit `c`. -/
def pxIsqStep (s r c : BitVec 64) : BitVec 64 :=
  if decide (r.toNat < ((s + c) * (s + c)).toNat) then s else s + c

/-- The bits of the integer square root, from `2^26` down. -/
def pxBits : List ℕ := (List.range 27).reverse

/-- The integer square root's steps on `s`, bits `bs`. -/
def pxIsqW (r : BitVec 64) : List ℕ → BitVec 64 → BitVec 64
  | [], s => s
  | b :: bs, s => pxIsqW r bs (pxIsqStep s r (BitVec.ofNat 64 (2 ^ b)))

/-- The integer square root (below `2^27`). -/
def pxIsq (r : BitVec 64) : BitVec 64 := pxIsqW r pxBits 0#64

/-- One step of `r^n`: multiply when `j < n`. -/
def pxMStep (m n r j : BitVec 64) : BitVec 64 := if decide (j.toNat < n.toNat) then m * r else m

/-- `r^n` for `1 ≤ n ≤ 34`: the steps `j = 1, …, 33` from `m = r`. -/
def pxMulW (n r : BitVec 64) : List ℕ → BitVec 64 → BitVec 64
  | [], m => m
  | j :: js, m => pxMulW n r js (pxMStep m n r (BitVec.ofNat 64 j))

/-- The steps of `r^n`. -/
def pxJs : List ℕ := List.range' 1 33

/-- `pxRT[n]`: the largest `r` with `r^n < 2^54`, for `1 ≤ n ≤ 34`; `0` elsewhere. -/
def pxRT : List (BitVec 64) :=
  [0, 18014398509481983, 134217727, 262143, 11585, 1782, 511, 210, 107, 63, 42, 30, 22, 17, 14, 12,
    10, 9, 7, 7, 6, 5, 5, 5, 4, 4, 4, 3, 3, 3, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `2^52 - 1`. -/
def pxM52 : BitVec 64 := 0x000fffffffffffff#64

/-- `x`'s significand and biased exponent, stripped. -/
def pxXS (ax : BitVec 64) : BitVec 64 × BitVec 64 :=
  pxStripW pxShifts (if decide (ax >>> 52 = 0#64) then ax else (ax &&& pxM52) ||| 0x0010000000000000#64)
    (if decide (ax >>> 52 = 0#64) then 1#64 else ax >>> 52)

/-- `|y|`'s significand and biased exponent, stripped. -/
def pxYS (wy : BitVec 64) : BitVec 64 × BitVec 64 :=
  pxStripW pxShifts
    (if decide ((wy >>> 52) &&& 0x7ff#64 = 0#64) then wy &&& pxM52
      else (wy &&& pxM52) ||| 0x0010000000000000#64)
    (if decide ((wy >>> 52) &&& 0x7ff#64 = 0#64) then 1#64 else (wy >>> 52) &&& 0x7ff#64)

/-- The quantities of the exact path, from the stripped `mx`, `ex`, `my`, `ey`. -/
structure PxQ where
  n : BitVec 64
  kk : BitVec 64
  r1 : BitVec 64
  r2 : BitVec 64
  r3 : BitVec 64
  r4 : BitVec 64
  r5 : BitVec 64
  t : BitVec 64
  m : BitVec 64
  A : BitVec 64
  B : BitVec 64

/-- The root step `i`: the integer square root when `i ≤ kk`. -/
def pxRoot (kk : BitVec 64) (i : ℕ) (r : BitVec 64) : BitVec 64 :=
  if decide ((BitVec.ofNat 64 i).toNat < kk.toNat) then pxIsq r else r

def pxQ (mx ex my ey : BitVec 64) : PxQ :=
  let fr := decide (ey.toNat < 1075)
  let n := if fr then my else my <<< ((ey - 1075#64).toNat % 64)
  let kk := if fr then 1075#64 - ey else 0#64
  let r1 := pxRoot kk 0 mx
  let r2 := pxRoot kk 1 r1
  let r3 := pxRoot kk 2 r2
  let r4 := pxRoot kk 3 r3
  let r5 := pxRoot kk 4 r4
  let t := ex + 13#64
  let q := t >>> (kk.toNat % 64)
  let m := pxMulW n r5 pxJs r5
  let c := 1088#64 >>> (kk.toNat % 64)
  ⟨n, kk, r1, r2, r3, r4, r5, t, m, q * n + 1075#64, c * n⟩

/-- The root check `i`: `r'·r' = r` when `i ≤ kk`. -/
def pxRootOK (kk : BitVec 64) (i : ℕ) (r r' : BitVec 64) : Bool :=
  if decide ((BitVec.ofNat 64 i).toNat < kk.toNat) then decide (r' * r' = r) else true

/-- The checks of the general case, up to the last ones, `fin`: `y > 0`, `y = n/2^k` with `k ≤ 5`
and `n ≤ 34`, `r5` the `2^k`-th root of `mx`, `2^k` dividing `ex - 1075`, `r5^n < 2^54` and
`A ≥ B`. -/
def pxOKBW (sy ey my : BitVec 64) (Q : PxQ) (mx : BitVec 64) (fin : Bool) : Bool :=
  decide (sy = 0#64) &&
  ((if decide (ey.toNat < 1075) then
      (decide ((1075#64 - ey).toNat < 6) && decide (my.toNat < 35))
    else (decide ((ey - 1075#64).toNat < 6) && (decide (my.toNat < 35) && decide (Q.n.toNat < 35)))) &&
  (pxRootOK Q.kk 0 mx Q.r1 && (pxRootOK Q.kk 1 Q.r1 Q.r2 && (pxRootOK Q.kk 2 Q.r2 Q.r3 &&
  (pxRootOK Q.kk 3 Q.r3 Q.r4 && (pxRootOK Q.kk 4 Q.r4 Q.r5 &&
  (decide (Q.t &&& ((1#64 <<< (Q.kk.toNat % 64)) - 1#64) = 0#64) &&
  (!decide ((pxRT.getD ((Q.n.setWidth 32).toNat % 64) 0).toNat < Q.r5.toNat) &&
  (!decide (Q.A.toNat < Q.B.toNat) && fin)))))))))

/-- The checks of the general case: `pxOKBW`'s, then `m = r5^n` odd and `m·2^(eb-1075)` a midpoint
(`eb = A - B`). -/
def pxOKB (sy ey my : BitVec 64) (Q : PxQ) (mx : BitVec 64) : Bool :=
  pxOKBW sy ey my Q mx
    (decide (Q.m &&& 1#64 = 1#64) &&
    (decide (Q.A - Q.B = 0#64) ||
      (decide ((0x0020000000000000#64).toNat < Q.m.toNat) && decide ((Q.A - Q.B).toNat < 2046))))

/-- `|ex - 1075|`, the exponent of `x = 2^(ex-1075)` in magnitude. -/
def pxD (ex : BitVec 64) : BitVec 64 :=
  if decide (ex.toNat < 1075) then 1075#64 - ex else ex - 1075#64

/-- The checks of the case `mx = 1`. -/
def pxOKA (sy ey my ex : BitVec 64) : Bool :=
  decide (ey.toNat < 1076) && (decide ((1075#64 - ey).toNat < 11) && (decide (my.toNat < 1076) &&
  (decide (((if decide (ex.toNat < 1075) then 1#64 else 0#64) ^^^ sy) = 1#64) &&
  (decide ((pxD ex >>> ((1075#64 - ey).toNat % 64)) <<< ((1075#64 - ey).toNat % 64) = pxD ex) &&
    decide (my * (pxD ex >>> ((1075#64 - ey).toNat % 64)) = 1075#64)))))

/-- **The test** of the exact path. -/
def pxOK (ax : BitVec 64) (y : Binary64) : Bool :=
  let wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)
  let X := pxXS ax
  let Y := pxYS wy
  if decide (X.1 = 1#64) then pxOKA (wy >>> 63) Y.2 Y.1 X.2
  else pxOKB (wy >>> 63) Y.2 Y.1 (pxQ X.1 X.2 Y.1 Y.2) X.1

/-- **The word** of the exact path. -/
def pxWd (ax : BitVec 64) (y : Binary64) : BitVec 64 :=
  let wy := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y)
  let X := pxXS ax
  let Y := pxYS wy
  if decide (X.1 = 1#64) then 0#64
  else
    let Q := pxQ X.1 X.2 Y.1 Y.2
    ((Q.A - Q.B) <<< 52) + ((Q.m >>> 1) + ((Q.m >>> 1) &&& 1#64))

/-! ## The program -/

/-- `false`. -/
abbrev pxF {Γ : List Ty} : Exp Γ .bool := .bconst false

/-- `true`. -/
abbrev pxT {Γ : List Ty} : Exp Γ .bool := .bconst true

/-- `a && b`. -/
abbrev pxAnd {Γ : List Ty} (a b : Exp Γ .bool) : Exp Γ .bool := .ite a b pxF

/-- Stripping, context `[e, m]` on top: the steps `ss`, then `(m, e)`. -/
def pxStripGo : List ℕ → {Γ : List Ty} → Exp (.u64 :: .u64 :: Γ) (.tup [.u64, .u64])
  | [], _ => .tcons (v# 1) (.tcons (v# 0) .tnil)
  | s :: ss, _ =>
    .note (.rem "Drop s low zero bits of m if they are all zero, and count them in e.") <|
    .let_ "m" (.ite (.eq (.and (v# 1) (.word (pxMask s))) (.word 0#64)) (.shr (v# 1) s) (v# 1))
      (.let_ "e" (.ite (.eq (.and (v# 2) (.word (pxMask s))) (.word 0#64))
          (.iadd (v# 1) (.word (BitVec.ofNat 64 s))) (v# 1))
        (pxStripGo ss))

/-- The C function `pow_strip(m, e)`. -/
def pxStripIR {Γ : List Ty} (m e : Exp Γ .u64) : Exp Γ (.tup [.u64, .u64]) :=
  .call (ps := [.u64, .u64]) (params := ["m", "e"]) "pow_strip" .dontCare
    (pxStripGo pxShifts (Γ := []))
    (.tcons m (.tcons e .tnil))

/-- The C function `pow_isqrt_step(s, r, c)`. -/
def pxIsqStepIR {Γ : List Ty} (s r c : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64, .u64]) (params := ["s", "r", "c"]) "pow_isqrt_step" .dontCare
    (.note (.rem "Keep the bit c of the integer square root s if (s + c)^2 <= r.") <|
    .let_ "t" (.iadd (v# 2) (v# 0)) (.ite (.ult (v# 2) (.imul (v# 0) (v# 0))) (v# 3) (v# 0)))
    (.tcons s (.tcons r (.tcons c .tnil)))

/-- The integer square root's steps. -/
def pxIsqGo {Γ : List Ty} (r : Exp Γ .u64) : List ℕ → Exp Γ .u64 → Exp Γ .u64
  | [], s => s
  | b :: bs, s => pxIsqGo r bs (pxIsqStepIR s r (.word (BitVec.ofNat 64 (2 ^ b))))

/-- The C function `pow_isqrt(r)`. -/
def pxIsqIR {Γ : List Ty} (r : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64]) (params := ["r"]) "pow_isqrt" .dontCare
    (pxIsqGo (v# 0) pxBits (.word 0#64)) (.tcons r .tnil)

/-- The C function `pow_mstep(m, n, r, j)`. -/
def pxMStepIR {Γ : List Ty} (m n r j : Exp Γ .u64) : Exp Γ .u64 :=
  .call (ps := [.u64, .u64, .u64, .u64]) (params := ["m", "n", "r", "j"]) "pow_mstep" .dontCare
    (.ite (.ult (v# 0) (v# 2)) (.imul (v# 3) (v# 1)) (v# 3))
    (.tcons m (.tcons n (.tcons r (.tcons j .tnil))))

/-- The steps of `r^n`. -/
def pxMulGo {Γ : List Ty} (n r : Exp Γ .u64) : List ℕ → Exp Γ .u64 → Exp Γ .u64
  | [], m => m
  | j :: js, m => pxMulGo n r js (pxMStepIR m n r (.word (BitVec.ofNat 64 j)))

/-- The root step `i`, on `r` with `kk`. -/
def pxRootIR {Γ : List Ty} (kk r : Exp Γ .u64) (i : ℕ) : Exp Γ .u64 :=
  .ite (.ult (.word (BitVec.ofNat 64 i)) kk) (pxIsqIR r) r

/-- The root check `i`: `r'·r' = r` when `i < kk`. -/
def pxRootOKIR {Γ : List Ty} (kk r r' : Exp Γ .u64) (i : ℕ) : Exp Γ .bool :=
  .ite (.ult (.word (BitVec.ofNat 64 i)) kk) (.eq (.imul r' r') r) pxT

/-- The context `[sy, ey, my, ex, mx, wy, y, ax]` above `Γ`. -/
abbrev PxCtx8 (Γ : List Ty) : List Ty :=
  .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: .u64 :: Γ

/-- The context of the general case's test above `Γ`: `[B, A, m, t, r5, r4, r3, r2, r1, kk, n, sy,
ey, my, ex, mx, wy, y, ax]`. -/
abbrev PxCtxBT (Γ : List Ty) : List Ty :=
  .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: PxCtx8 Γ

/-- The context of the general case's test. -/
abbrev PxCtxB : List Ty := PxCtxBT []

/-- The general case's test, up to the last checks `fin` (`pxOKBW`). -/
def pxCondBW {Γ : List Ty} (fin : Exp (PxCtxBT Γ) .bool) : Exp (PxCtxBT Γ) .bool :=
    (pxAnd (.eq (v# 11) (.word 0#64))
    (pxAnd (.ite (.ult (v# 12) (.word 1075#64))
        (pxAnd (.ult (.isub (.word 1075#64) (v# 12)) (.word 6#64)) (.ult (v# 13) (.word 35#64)))
        (pxAnd (.ult (.isub (v# 12) (.word 1075#64)) (.word 6#64))
          (pxAnd (.ult (v# 13) (.word 35#64)) (.ult (v# 10) (.word 35#64)))))
    (pxAnd (pxRootOKIR (v# 9) (v# 15) (v# 8) 0)
    (pxAnd (pxRootOKIR (v# 9) (v# 8) (v# 7) 1)
    (pxAnd (pxRootOKIR (v# 9) (v# 7) (v# 6) 2)
    (pxAnd (pxRootOKIR (v# 9) (v# 6) (v# 5) 3)
    (pxAnd (pxRootOKIR (v# 9) (v# 5) (v# 4) 4)
    (pxAnd (.eq (.and (v# 3) (.isub (.shlv (.word 1#64) (v# 9)) (.word 1#64))) (.word 0#64))
    (.ite (.ult (.table "" pxRT (.trunc (v# 10))) (v# 4)) pxF
    (.ite (.ult (v# 1) (v# 0)) pxF fin))))))))))

/-- The general case's test. -/
def pxCondB : Exp PxCtxB .bool :=
  pxCondBW
    (pxAnd (.eq (.and (v# 2) (.word 1#64)) (.word 1#64))
    (.ite (.eq (.isub (v# 1) (v# 0)) (.word 0#64)) pxT
      (pxAnd (.ult (.word 0x0020000000000000#64) (v# 2))
        (.ult (.isub (v# 1) (v# 0)) (.word 2046#64)))))

/-- The general case's word and failure. -/
def pxTailB : Exp PxCtxB .u64 :=
  .ite pxCondB
    (.note (.rem "x^y = m*2^(eb - 1075), m odd: midpoint rounds to even, eb*2^52 + P + (P&1)") <|
     .note (.rem "with P = m/2.") <|
    .iadd (.shl (.isub (v# 1) (v# 0)) 52)
      (.iadd (.shr (v# 2) 1) (.and (.shr (v# 2) 1) (.word 1#64))))
    (.fail (.tcons (.ofBits64 (v# 18)) (.tcons (v# 17) .tnil)))

/-- The quantities of the general case around `F`, context `[sy, ey, my, ex, mx, wy, y, ax]` above
`Γ`. -/
def pxLetsB {Γ : List Ty} (F : Exp (PxCtxBT Γ) .u64) : Exp (PxCtx8 Γ) .u64 :=
  -- n
  .let_ "n" (.note (.rem "General case: y = n/2^kk (kk = 0 if y is an integer).") <|
      .note (.rem "r5 = the 2^kk-th root of mx.") <|
      .ite (.ult (v# 1) (.word 1075#64)) (v# 2) (.shlv (v# 2) (.isub (v# 1) (.word 1075#64))))
  -- kk: [n, sy, ey, my, ex, mx, …]
  (.let_ "kk" (.ite (.ult (v# 2) (.word 1075#64)) (.isub (.word 1075#64) (v# 2)) (.word 0#64))
  -- r1: [kk, n, sy, ey, my, ex, mx, …]
  (.let_ "r1" (pxRootIR (v# 0) (v# 6) 0)
  -- r2: [r1, kk, n, sy, ey, my, ex, mx, …]
  (.let_ "r2" (pxRootIR (v# 1) (v# 0) 1)
  -- r3: [r2, r1, kk, …]
  (.let_ "r3" (pxRootIR (v# 2) (v# 0) 2)
  -- r4: [r3, r2, r1, kk, …]
  (.let_ "r4" (pxRootIR (v# 3) (v# 0) 3)
  -- r5: [r4, r3, r2, r1, kk, …]
  (.let_ "r5" (pxRootIR (v# 4) (v# 0) 4)
  -- t: [r5, r4, r3, r2, r1, kk, n, sy, ey, my, ex, mx, …]
  (.let_ "t" (.note (.rem "Then x^y = r5^n * 2^(A - B - 1075) if 2^kk divides t,") <|
      .note (.rem "where t = ex - 1075 + 1088.") <|
      .iadd (v# 10) (.word 13#64))
  -- m: [t, r5, r4, r3, r2, r1, kk, n, sy, ey, my, ex, mx, …]
  (.let_ "m" (pxMulGo (v# 7) (v# 1) pxJs (v# 1))
  -- A: [m, t, r5, r4, r3, r2, r1, kk, n, sy, ey, my, ex, mx, …]
  (.let_ "A" (.iadd (.imul (.shrv (v# 1) (v# 7)) (v# 8)) (.word 1075#64))
  -- B: [A, m, t, r5, r4, r3, r2, r1, kk, n, sy, ey, my, ex, mx, …]
  (.let_ "B" (.imul (.shrv (.word 1088#64) (v# 8)) (v# 9))
  -- [B, A, m, t, r5, r4, r3, r2, r1, kk, n, sy, ey, my, ex, mx, wy, y, ax]
  F))))))))))

/-- The general case, context `[sy, ey, my, ex, mx, wy, y, ax]`. -/
def pxBodyB : Exp [.u64, .u64, .u64, .u64, .u64, .u64, .f64, .u64] .u64 := pxLetsB pxTailB

/-- The test of the case `mx = 1`, context `[sy, ey, my, ex, mx, wy, y, ax]`. -/
def pxCondA : Exp [.u64, .u64, .u64, .u64, .u64, .u64, .f64, .u64] .bool :=
  let d : Exp [.u64, .u64, .u64, .u64, .u64, .u64, .f64, .u64] .u64 :=
    .ite (.ult (v# 3) (.word 1075#64)) (.isub (.word 1075#64) (v# 3)) (.isub (v# 3) (.word 1075#64))
  let k : Exp [.u64, .u64, .u64, .u64, .u64, .u64, .f64, .u64] .u64 := .isub (.word 1075#64) (v# 1)
  pxAnd (.ult (v# 1) (.word 1076#64))
  (pxAnd (.ult k (.word 11#64))
  (pxAnd (.ult (v# 2) (.word 1076#64))
  (pxAnd (.eq (.xor (.ite (.ult (v# 3) (.word 1075#64)) (.word 1#64) (.word 0#64)) (v# 0)) (.word 1#64))
  (pxAnd (.eq (.shlv (.shrv d k) k) d)
    (.eq (.imul (v# 2) (.shrv d k)) (.word 1075#64))))))

/-- The case `mx = 1`, context `[sy, ey, my, ex, mx, wy, y, ax]`. -/
def pxBodyA : Exp [.u64, .u64, .u64, .u64, .u64, .u64, .f64, .u64] .u64 :=
  .ite pxCondA
    (.note (.rem "mx = 1: x^y = 2^((ex - 1075)*y) is a midpoint only at 2^-1075: round to +0.") <|
    .word 0#64)
    (.fail (.tcons (.ofBits64 (v# 7)) (.tcons (v# 6) .tnil)))

/-- The case split, context `[sy, ey, my, ex, mx, wy, y, ax]`. -/
def pxSplitIR : Exp [.u64, .u64, .u64, .u64, .u64, .u64, .f64, .u64] .u64 :=
  .ite (.eq (v# 4) (.word 1#64)) pxBodyA pxBodyB

/-- The context `[ey, my, ex, mx, wy, y, ax]` above `Γ`. -/
abbrev PxCtx7 (Γ : List Ty) : List Ty :=
  .u64 :: .u64 :: .u64 :: .u64 :: .u64 :: .f64 :: .u64 :: Γ

/-- The word of `y`, stripped, around `F`, context `[ex, mx, wy, y, ax]` above `Γ`. -/
def pxPreY {Γ : List Ty} (F : Exp (PxCtx7 Γ) .u64) :
    Exp (.u64 :: .u64 :: .u64 :: .f64 :: .u64 :: Γ) .u64 :=
  .note (.rem "|y| = my*2^(ey - 1075) with my odd: strip the trailing zeros.") <|
  .unpack (names := ["my", "ey"]) (pxStripIR
      (.ite (.eq (.and (.shr (v# 2) 52) (.word 0x7ff#64)) (.word 0#64)) (.and (v# 2) (.word pxM52))
        (.or (.and (v# 2) (.word pxM52)) (.word 0x0010000000000000#64)))
      (.ite (.eq (.and (.shr (v# 2) 52) (.word 0x7ff#64)) (.word 0#64)) (.word 1#64)
        (.and (.shr (v# 2) 52) (.word 0x7ff#64))))
  -- [ey, my, ex, mx, wy, y, ax]
  F

/-- The words of `x` and `y`, stripped, around `F`, context `[y, ax]` above `Γ`. -/
def pxPre {Γ : List Ty} (F : Exp (PxCtx7 Γ) .u64) : Exp (.f64 :: .u64 :: Γ) .u64 :=
  .note (.rem "Exact path: decide whether x^y (x > 0) is exactly a binary64 midpoint and") <|
  .note (.rem "give its rounding; x = mx*2^(ex - 1075) with mx odd.") <|
  .let_ "wy" (.bits64 (v# 0))
  -- [wy, y, ax]
  (.unpack (names := ["mx", "ex"]) (pxStripIR
      (.ite (.eq (.shr (v# 2) 52) (.word 0#64)) (v# 2)
        (.or (.and (v# 2) (.word pxM52)) (.word 0x0010000000000000#64)))
      (.ite (.eq (.shr (v# 2) 52) (.word 0#64)) (.word 1#64) (.shr (v# 2) 52)))
  -- [ex, mx, wy, y, ax]
  (pxPreY F))

/-- **The exact path**, context `[y, ax]`. -/
def pxIR : Exp [.f64, .u64] .u64 :=
  pxPre (.let_ "sy" (.shr (v# 4) 63)
    -- [sy, ey, my, ex, mx, wy, y, ax]
    pxSplitIR)

end Mathri.Pow
