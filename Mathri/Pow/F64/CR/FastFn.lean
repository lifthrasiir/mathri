/-
The fast path of `pow_cr`, `powr_cr` and `pown_cr` with FMA, on positive normal `x ≠ 1` and
`2^-70 ≤ |y| < 2^64`:

    k, j, z, r, s0, Ll            the reduction and the table of the double-double stage (`Dd.ddIn`)
    sh + lo ≈ log2 x              sh = RN(s0 + C1·r), lo = r²·Q(r) + what sh lacks + Ll
    th + tl ≈ y·(sh + lo)         th = RN(y·sh), tl with the error of th
    v = y·(sh + c2·r²) + 3·2^43,  n = 256·(v - 3·2^43)
    rr = th - n/256, re = rr + tl
    T·(1 + Tt) ≈ 2^(n/256)        the table of exp2_p0 (`fsExp`)
    q ≈ (1 + Tt)·2^re - 1         rr·log 2 + (re²·Qe(re) + (Tt·(1 + rr·log 2) + tl·log 2))
    e = |tl|·2^-50 + 2^-61

That is with FMA; for `nf`, a product and a sum stand for each `fma`, Dekker's products for the two that give the
error of a product (`pdTP`), and `e` is `10.5·2^-53·|tl| + 2^-60`.

The value is `RN(T + T·q)`, and the flag is `0` when `|th| < 1012`, `|tl| < 2^-6`, and `T + T·(q - e)` and
`T + T·(q + e)` have the same rounding. The index `n` comes from an approximation of `y·log2 x`
that has the quadratic term, so `re` stays small although `tl` need not; and the errors of `lo` are
relative to `r²`, so to `tl`, which the first term of `e` covers. `2^-61` is `2·2^-62` for an error of at
most `1.45·2^-62`: `q - e` and `q + e` round, by up to `2^-63`.
-/
module

public import Mathri.Pow.F64.CR.DdFn
public import Mathri.Pow.F64.Ma
public import Mathri.Pow.F64.Ops
import Mathri.Pow.F64.CR.FnEval

@[expose] public section

namespace Mathri.Pow.F64.Fs

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (wAdd)
open Mathri.Exp2 (wSH44 wP1)
open Mathri.Pow.F64.Dd (tabAt ddIn wM1 wK)

/-- The table of `2^(i/256)` with `T` less `i·2^44`, so that one shift moves the exponent and undoes the
index. -/
def fsExp (E : List (BitVec 64)) : List (BitVec 64) := (List.range 512).map fun i =>
  if i % 2 = 0 then E.getD i 0 - (BitVec.ofNat 64 (i / 2) <<< 44) else E.getD i 0

/-! ## Constants -/

def wC1h : Nat := 0x3ff71547652b82fe
def wC1l : Nat := 0x3c7777d0ffda0d24
def wC2 : Nat := 0xbfe71547652b82fe
def wC3 : Nat := 0x3fdec709dc3a03fe
def wC4 : Nat := 0xbfd7154765297520
def wC5 : Nat := 0x3fd2776c50edc88e
def wC6 : Nat := 0xbfcec71d56381d83
def wC7 : Nat := 0x3fca61877a79616a
def wLN : Nat := 0x3fe62e42fefa39ef
def wE2 : Nat := 0x3fcebfbdff82c584
def wE3 : Nat := 0x3fac6b08d704a0bb
def wE4 : Nat := 0x3f83b2ab84bbaf15
def wE5 : Nat := 0x3f55d87ff82e30c3
def w1 : Nat := 0x3ff0000000000000
/-- `2^-50` and `2^-61`; without FMA `10.5·2^-53` and `2^-60`. -/
def wW1 (nf : Bool) : Nat := if nf then 0x3cd5000000000000 else 0x3cd0000000000000
def wW2 (nf : Bool) : Nat := if nf then 0x3c30000000000000 else 0x3c20000000000000

/-! ## The model -/

/-- What `sh` lacks of `C1·r + s0`, and `Ll`. -/
def fsW (nf : Bool) (r s0 ll : Binary64) : Binary64 :=
  (pdTP nf r (d64 wC1h) (r * d64 wC1h) + ma nf r (d64 wC1l) ll) +
    (r * d64 wC1h - ((s0 + r * d64 wC1h) - s0))

/-- The upper half of `Q`. -/
def fsQu (nf : Bool) (r r2 : Binary64) : Binary64 :=
  ma nf r2 (ma nf r (d64 wC7) (d64 wC6))
    (ma nf r (d64 wC5) (d64 wC4))

def fsQ (nf : Bool) (r r2 : Binary64) : Binary64 :=
  ma nf r2 (fsQu nf r r2) (ma nf r (d64 wC3) (d64 wC2))

def fsSh (r s0 : Binary64) : Binary64 := s0 + r * d64 wC1h
def fsLo (nf : Bool) (r s0 ll : Binary64) : Binary64 := ma nf (r * r) (fsQ nf r (r * r)) (fsW nf r s0 ll)
def fsM (nf : Bool) (r s0 : Binary64) : Binary64 := ma nf (r * r) (d64 wC2) (fsSh r s0)

def fsTl (nf : Bool) (y sh lo : Binary64) : Binary64 :=
  ma nf y lo (pdTP nf y sh (y * sh))
def fsV (nf : Bool) (y m : Binary64) : Binary64 := ma nf y m (d64 wSH44)

def fsQe (nf : Bool) (re e2 : Binary64) : Binary64 :=
  ma nf e2 (ma nf re (d64 wE5) (d64 wE4))
    (ma nf re (d64 wE3) (d64 wE2))

/-- The part of `q` with `tl` and `Tt`. -/
def fsX (nf : Bool) (rr tl Tt : Binary64) : Binary64 :=
  ma nf Tt (ma nf rr (d64 wLN) (d64 w1)) (tl * d64 wLN)

/-- `q`, from `rr`, `tl` and `Tt`. -/
def fsq (nf : Bool) (rr tl Tt : Binary64) : Binary64 :=
  ma nf rr (d64 wLN) (ma nf ((rr + tl) * (rr + tl))
    (fsQe nf (rr + tl) ((rr + tl) * (rr + tl)))
    (fsX nf rr tl Tt))

/-- `q` without the product of `Tt` and `rr·log 2`, for `p0`. -/
def fsq0 (nf : Bool) (rr tl Tt : Binary64) : Binary64 :=
  ma nf rr (d64 wLN) (ma nf ((rr + tl) * (rr + tl))
    (fsQe nf (rr + tl) ((rr + tl) * (rr + tl))) (ma nf tl (d64 wLN) Tt))

/-- The width. -/
def fse (nf : Bool) (tl : Binary64) : Binary64 := ma nf (ExecFloat.Binary.abs tl) (d64 (wW1 nf)) (d64 (wW2 nf))

/-- `T` from the word of `v`. -/
def fsT (E : List (BitVec 64)) (v : Binary64) : Binary64 :=
  let b := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)
  ExecFloat.Binary.ofNatBits
    ((b <<< 44) + E.getD ((((b &&& 255#64) <<< 1).setWidth 32).toNat % E.length) 0).toNat

def fsTt (E : List (BitVec 64)) (v : Binary64) : Binary64 :=
  tabAt E (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) &&& 255#64) <<< 1) + 1#64)

/-- The word of `v`, for `T·2^128`. -/
def dnB (v : Binary64) : BitVec 64 := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) + 32768#64

/-- `T·2^128`, and `Tt`. -/
def fsTd (E : List (BitVec 64)) (v : Binary64) : Binary64 :=
  ExecFloat.Binary.ofNatBits
    ((dnB v <<< 44) + E.getD ((((dnB v &&& 255#64) <<< 1).setWidth 32).toNat % E.length) 0).toNat

def fsTtd (E : List (BitVec 64)) (v : Binary64) : Binary64 := tabAt E (((dnB v &&& 255#64) <<< 1) + 1#64)

/-- The end of the program: the value and the flag. Where the flag is `0`, `T + T·q` and `T + T·(q + e)` round to the same;
without FMA the value is the latter, as `T·q` may be subnormal and raise underflow. -/
def fsEnd (nf : Bool) (T q e : Binary64) : Binary64 × BitVec 64 :=
  (ma nf T (if nf then q + e else q) T,
    if decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ma nf T (q - e) T)) =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ma nf T (q + e) T)))
      then 0#64 else 1#64)

/-- `|th| < 1012` and `|tl| < 2^-6`. Tested before the exponential: elsewhere the word of `T` may be that of
an infinity or a NaN, and its operations would raise flags. -/
def fsRange (th tl : Binary64) : Bool :=
  decide (((if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits th) &&& 0x7fffffffffffffff#64).toNat <
        wP1.toNat) then 0#64 else 1#64) |||
      (if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits tl) &&& 0x7fffffffffffffff#64).toNat <
        (0x3f90000000000000#64).toNat) then 0#64 else 1#64)) = 0#64)

/-- The exponential. -/
def fsE (E : List (BitVec 64)) (th tl v : Binary64) : Binary64 × BitVec 64 :=
  fsEnd false (fsT E v) (fsq false (th - (v - d64 wSH44)) tl (fsTt E v)) (fse false tl)

/-- The value and the flag. -/
def fsRun (T E : List (BitVec 64)) (x y : Binary64) : Binary64 × BitVec 64 :=
  let c := ddIn T x
  let sh := fsSh c.1 c.2.1
  let tl := fsTl false y sh (fsLo false c.1 c.2.1 c.2.2)
  if fsRange (y * sh) tl then fsE E (y * sh) tl (fsV false y (fsM false c.1 c.2.1)) else (d64 0, 1#64)

/-! ## The program -/

/-- `lo`, from `r2`, `r`, `sh`, `s0`, `ph` and `Ll`. -/
def fsLoIR (nf : Bool) {Γ : List Ty} (r2 r sh s0 ph ll : Exp Γ .f64) : Exp Γ .f64 :=
  maIR nf r2 (maIR nf r2 (maIR nf r2 (maIR nf r (.f64 wC7) (.f64 wC6)) (maIR nf r (.f64 wC5) (.f64 wC4)))
      (maIR nf r (.f64 wC3) (.f64 wC2)))
    (.add64 (.add64 (pdTPIR nf r (.f64 wC1h) ph) (maIR nf r (.f64 wC1l) ll))
      (.sub64 ph (.sub64 sh s0)))

/-- `(th, tl, v)` on `[x, y, …]`. -/
def fsPIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64, .f64]) :=
  -- ix: [x, y]; u: [ix, x, y]; i: [u, ix, x, y]; r: [i, u, ix, x, y]
  .note (.rem "(th, tl, v): y*log2 x = th + tl, v gives the table index. x = 2^k*z, j = cell.") <|
  .let_ "ix" (.bits64 (v# 0))
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  (.let_ "i" (.shl (.and (.shr (v# 0) 44) (.word 255#64)) 2)
  (.let_ "r" (.fma64 (.ofBits64 (.iadd (.isub (v# 2) (.shl (.shr (v# 1) 52) 52)) (.word 0x4000000000000000#64)))
      (.ofBits64 (.table "" T (.trunc (v# 0)))) (.f64 wM1))
  -- ph: [r, i, u, ix, x, y]; s0: [ph, r, i, u, …]; sh: [s0, ph, r, …]; r2: [sh, s0, ph, r, …]
  (.note (.rem "sh = RN(s0 + C1*r) with s0 = k + Lh[j]; C1 = 1/log 2, so sh is about log2 x.") <|
  .let_ "ph" (.mul64 (v# 0) (.f64 wC1h))
  (.let_ "s0" (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.shr (v# 3) 52))) (.f64 wK))
      (.ofBits64 (.table "" T (.trunc (.iadd (v# 2) (.word 1#64))))))
  (.let_ "sh" (.add64 (v# 0) (v# 1))
  (.let_ "r2" (.mul64 (v# 3) (v# 3))
  -- lo: [r2, sh, s0, ph, r, i, u, ix, x, y]
  (.note (.rem "lo = r^2*Q(r) plus what rounding sh lost and Ll[j]; th + tl = y*(sh + lo).") <|
  .let_ "lo" (fsLoIR false (v# 0) (v# 4) (v# 1) (v# 2) (v# 3)
      (.ofBits64 (.table "" T (.trunc (.iadd (v# 5) (.word 2#64))))))
  -- th: [lo, r2, sh, s0, ph, r, i, u, ix, x, y]; then [th, lo, r2, sh, …]
  (.let_ "th" (.mul64 (v# 10) (v# 2))
  (.tcons (v# 0) (.tcons (.fma64 (v# 11) (v# 1) (.fma64 (v# 11) (v# 3) (.neg64 (v# 0))))
    (.tcons (.fma64 (v# 11) (.fma64 (v# 2) (.f64 wC2) (v# 3)) (.f64 wSH44)) .tnil))))))))))))

/-- `q`, from `rr`, `re`, `re²`, `tl` and `Tt`. -/
def fsqIR (nf : Bool) {Γ : List Ty} (rr re e2 tl Tt : Exp Γ .f64) : Exp Γ .f64 :=
  maIR nf rr (.f64 wLN) (maIR nf e2
    (maIR nf e2 (maIR nf re (.f64 wE5) (.f64 wE4)) (maIR nf re (.f64 wE3) (.f64 wE2)))
    (maIR nf Tt (maIR nf rr (.f64 wLN) (.f64 w1)) (.mul64 tl (.f64 wLN))))

def fsRangeIR {Γ : List Ty} (th tl : Exp Γ .f64) : Exp Γ .bool :=
  .eq (.or
    (.ite (.ult (.and (.bits64 th) (.word 0x7fffffffffffffff#64)) (.word wP1)) (.word 0#64) (.word 1#64))
    (.ite (.ult (.and (.bits64 tl) (.word 0x7fffffffffffffff#64)) (.word 0x3f90000000000000#64))
      (.word 0#64) (.word 1#64))) (.word 0#64)

/-- The rest, on `[v, tl, th, …]`. -/
def fsEIR (E : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  .note (.rem "\nExponential. v = y*(sh + C2*r^2) + 3*2^43 holds the index n/256 = v - 3*2^43,") <|
  .note (.rem "and re = th - n/256 + tl is what remains (rr without tl).") <|
  -- rr: [v, tl, th]; re: [rr, v, tl, th]; e2: [re, rr, v, tl, th]; b: [e2, re, rr, v, tl, th]
  .let_ "rr" (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wSH44)))
  (.let_ "re" (.add64 (v# 0) (v# 2))
  (.let_ "e2" (.mul64 (v# 0) (v# 0))
  (.let_ "b" (.bits64 (v# 3))
  -- j: [b, e2, re, rr, v, tl, th]; T: [j, b, …]; q: [T, j, b, e2, re, rr, v, tl, th]
  (.note (.rem "T*(1 + Tt) = 2^(n/256) from the table; the shift of v puts n's exponent into T.") <|
  .let_ "j" (.shl (.and (v# 0) (.word 255#64)) 1)
  (.let_ "T" (.ofBits64 (.iadd (.shl (v# 1) 44) (.table "" E (.trunc (v# 0)))))
  (.note (.rem "q = (1 + Tt)*2^re - 1, so that the value is T + T*q.") <|
  .let_ "q" (fsqIR false (v# 5) (v# 4) (v# 3) (v# 7) (.ofBits64 (.table "" E (.trunc (.iadd (v# 1) (.word 1#64))))))
  -- e: [q, T, j, b, e2, re, rr, v, tl, th]; then [e, q, T, j, b, e2, re, rr, v, tl, th]
  (.note (.rem "Value RN(T + T*q); flag 0 if T + T*(q - e) and T + T*(q + e) round alike.") <|
  .let_ "e" (.fma64 (.ofBits64 (.and (.bits64 (v# 8)) (.word 0x7fffffffffffffff#64))) (.f64 (wW1 false)) (.f64 (wW2 false)))
  (.tcons (.fma64 (v# 2) (v# 1) (v# 2))
    (.tcons (.ite (.eq (.bits64 (.fma64 (v# 2) (.sub64 (v# 1) (v# 0)) (v# 2)))
      (.bits64 (.fma64 (v# 2) (.add64 (v# 1) (v# 0)) (v# 2)))) (.word 0#64) (.word 1#64)) .tnil)))))))))

/-- The fast path as a program on `[x, y, …]`. -/
def fsIR (T E : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  .note (.rem "Fast path of pow: returns (value, flag); flag 0 means correctly rounded.") <|
  .unpack (names := ["th", "tl", "v"]) (fsPIR T) (.ite (fsRangeIR (v# 2) (v# 1)) (fsEIR E)
    (.note (.rem "Out of range (|th| >= 1012 or |tl| >= 2^-6): flag 1.") <|
    .tcons (.f64 0) (.tcons (.word 1#64) .tnil)))

private theorem fsPIR_eval (T : List (BitVec 64)) {pool : Nat → Binary32} {Γ : List Ty} (x y : Binary64)
    (ρ : Env Γ) : (fsPIR T).evalP pool (.cons x (.cons y ρ)) =
      (y * fsSh (ddIn T x).1 (ddIn T x).2.1,
        fsTl false y (fsSh (ddIn T x).1 (ddIn T x).2.1) (fsLo false (ddIn T x).1 (ddIn T x).2.1 (ddIn T x).2.2),
        fsV false y (fsM false (ddIn T x).1 (ddIn T x).2.1), ()) := by
  simp only [fsPIR, fsLoIR, maIR_eval, pdTPIR_eval, Exp.evalP, Env.get]
  rfl

private theorem fsEIR_eval (E : List (BitVec 64)) {pool : Nat → Binary32} {Γ : List Ty}
    (v tl th : Binary64) (ρ : Env Γ) : (fsEIR E).evalP pool (.cons v (.cons tl (.cons th ρ))) =
      ((fsE E th tl v).1, (fsE E th tl v).2, ()) := by
  simp only [fsEIR, fsqIR, maIR_eval, Exp.evalP, Env.get, Mathri.Pow.ofBits_abs]
  rfl

theorem fsIR_eval (T E : List (BitVec 64)) {pool : Nat → Binary32} {Γ : List Ty} (x y : Binary64)
    (ρ : Env Γ) :
    (fsIR T E).evalP pool (.cons x (.cons y ρ)) = ((fsRun T E x y).1, (fsRun T E x y).2, ()) := by
  simp only [fsIR, fsRangeIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, fsPIR_eval, fsEIR_eval]
  unfold fsRun
  simp only []
  change (if fsRange _ _ then _ else _) = _
  split_ifs <;> rfl

end Mathri.Pow.F64.Fs
