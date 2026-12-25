/-
The double-double stage of `pow_cr` (between the fast path and the integer path): `2^(y·log2 x)` in
double-double, on positive normal `x ≠ 1` and `2^-70 ≤ |y| < 2^64`.

    k, j, z                       x = 2^k·z, the j-th of 256 cells of z (`Mathri.Log2.wAdd`)
    r = fma(z, R[j], -1)          exact, |r| ≤ 3/1024
    s0 = k + Lh[j], tl = Ll[j]
    (H, Lo) ≈ log2 x              s0 + C1·r + C2·r² + r³·(c3 + … + c9·r⁶) + tl, C1 and C2
                                  double-double, the sums and products with their errors
    (P, Pe) = y·(H + Lo)
    s = P + 3·2^43, a = P - (s - 3·2^43), n = 256·P rounded, i = n mod 256
    (h, t) = T[i]                 the table of exp2_p0: h·(1 + t) ≈ 2^(i/256)
    hi + l ≈ 2^(i/256)·2^a·(1 + Pe·log 2)
                                  2^a - 1 = E1·a + E2·a² + a³·(e3 + … + e7·a⁴), E1 and E2
                                  double-double
    e  = hi·(min(|y|·2^-75, |P|·2^-67) + 2^-70)
    lo = hi + (l - e),  up = hi + (l + e)

The value is `lo·2^⌊n/256⌋`, and the flag is `0` when `lo = up` and `|P| < 1012`. `ddOps` and `ddOpsE`
are the two straight-line parts (`Mathri.IR.SL`), on `y, r, s0, tl` and on `w, Pe, a, h, t`, `w` the
minimum above.
-/
module

public import Mathri.Pow.F64.CR.DdSL
public import Mathri.Log2.Red
public import Mathri.Exp2.F64.P1.Fn
import Mathri.Pow.F64.CR.FnEval

@[expose] public section

namespace Mathri.Pow.F64.Dd

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Log2 (wAdd)
open Mathri.Exp2 (wSH44 wP1)

/-! ## The straight-line parts -/

/-- `(H, Lo) ≈ log2 x` and `(P, Pe) ≈ y·(H + Lo)`. -/
def ddOps : List SL.Op := sl% [y, r, s0, tl] {
  (p1, p1d) := r * 0x3ff71547652b82fe;
  p1e := fma(r, 0x3c7777d0ffda0d24, p1d);
  (s2, s2e) := r * r;
  (p2, p2d) := s2 * 0xbfe71547652b82fe;
  a1 := s2e * 0xbfe71547652b82fe;
  a2 := fma(s2, 0xbc6777d0ffda0d24, a1);
  p2e := p2d + a2;
  q8 := fma(r, 0x3fc484b13d7c02a9, 0xbfc71547652b82fe);
  q7 := fma(r, q8, 0x3fca61762a7aded9);
  q6 := fma(r, q7, 0xbfcec709dc3a03fd);
  q5 := fma(r, q6, 0x3fd2776c50ef9bfe);
  q4 := fma(r, q5, 0xbfd71547652b82fe);
  q3 := fma(r, q4, 0x3fdec709dc3a03fd);
  s3 := s2 * r;
  p3 := s3 * q3;
  (s, e1) := s0 + p1;
  (t, e2) := s + p2;
  l1 := e1 + e2;
  l2 := tl + l1;
  l3 := p1e + l2;
  l4 := p2e + l3;
  l5 := p3 + l4;
  (H, Lo) := t + l5;
  (P, Pd) := y * H;
  Pe := fma(y, Lo, Pd);
}

/-- `lo` and `up`, the two ends of the rounding test, from `hi + l ≈ 2^(i/256)·2^a·(1 + b·log 2)`. -/
def ddOpsE : List SL.Op := sl% [w, b, a, h, t] {
  el := h * t;
  (g1, g1d) := a * 0x3fe62e42fefa39ef;
  g1e := fma(a, 0x3c7abc9e3b39803f, g1d);
  (a2, a2e) := a * a;
  (g2, g2d) := a2 * 0x3fcebfbdff82c58f;
  g2i := a2e * 0x3fcebfbdff82c58f;
  g2j := fma(a2, 0xbc65e43a53e44da3, g2i);
  g2e := g2d + g2j;
  c6 := fma(a, 0x3eeffcbfc588b0c7, 0x3f2430912f86c787);
  c5 := fma(a, c6, 0x3f55d87fe78a6731);
  c4 := fma(a, c5, 0x3f83b2ab6fba4e77);
  c3 := fma(a, c4, 0x3fac6b08d704a0c0);
  a3 := a2 * a;
  g3 := a3 * c3;
  (u, ue) := g1 + g2;
  v1 := g2e + g1e;
  v2 := g3 + v1;
  v3 := ue + v2;
  (m, me) := h * u;
  (hi, he) := h + m;
  l1 := fma(el, u, el);
  l2 := fma(h, v3, l1);
  l3 := me + l2;
  l4 := he + l3;
  bl := b * 0x3fe62e42fefa39ef;
  l := fma(hi, bl, l4);
  f := w + 0x3b90000000000000;
  e := hi * f;
  lm := l - e;
  lp := l + e;
  lo := hi + lm;
  up := hi + lp;
}

/-! ## The model -/

/-- `-1`, `3·2^51 + 1024`, `2^-75` and `2^-67`. -/
def wM1 : Nat := 0xbff0000000000000
def wK : Nat := 0x4338000000000400
def wW1 : Nat := 0x3b40000000000000
def wW2 : Nat := 0x3bc0000000000000

/-- The `i`-th word of a table, as a binary64. -/
def tabAt (T : List (BitVec 64)) (i : BitVec 64) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD ((i.setWidth 32).toNat % T.length) 0).toNat

/-- `(r, s0, tl)`: the reduction and the table of the logarithm. -/
def ddIn (T : List (BitVec 64)) (x : Binary64) : Binary64 × Binary64 × Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)
  let u := ix + wAdd
  let i := ((u >>> 44) &&& 255#64) <<< 2
  let z : Binary64 := ExecFloat.Binary.ofNatBits (ix - ((u >>> 52) <<< 52) + 0x4000000000000000#64).toNat
  (ExecFloat.Binary.fma z (tabAt T i) (d64 wM1), ((ExecFloat.Binary.ofNatBits
    (0x4338000000000000#64 + (u >>> 52)).toNat : Binary64) - d64 wK) + tabAt T (i + 1#64),
    tabAt T (i + 2#64))

/-- `(P, Pe)`. -/
def ddP (T : List (BitVec 64)) (x y : Binary64) : Binary64 × Binary64 :=
  let c := ddIn T x
  let o := SL.run ddOps [c.2.2, c.2.1, c.1, y]
  (o.getD 2 (SL.word 0), o.getD 0 (SL.word 0))

/-- `(lo, up)`, on the table `E` of `exp2_p0`. -/
def ddE (E : List (BitVec 64)) (y P Pe : Binary64) : Binary64 × Binary64 :=
  let s := P + d64 wSH44
  let a := P - (s - d64 wSH44)
  let i := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s) &&& 255#64) <<< 1
  let w1 := ExecFloat.Binary.abs y * d64 wW1
  let w2 := ExecFloat.Binary.abs P * d64 wW2
  let w := if decide (w1 < w2) then w1 else w2
  let o := SL.run ddOpsE [tabAt E (i + 1#64), tabAt E i, a, Pe, w]
  (o.getD 1 (SL.word 0), o.getD 0 (SL.word 0))

/-- The value and the flag. -/
def ddRun (T E : List (BitVec 64)) (x y : Binary64) : Binary64 × BitVec 64 :=
  let p := ddP T x y
  let o := ddE E y p.1 p.2
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (p.1 + d64 wSH44))
  (ExecFloat.Binary.ofNatBits (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits o.1) + ((sb >>> 8) <<< 52)).toNat,
    (if decide (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits o.1) =
        BitVec.ofNat 64 (ExecFloat.Binary.toNatBits o.2)) then 0#64 else 1#64) |||
      (if decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits p.1) &&& 0x7fffffffffffffff#64).toNat <
        wP1.toNat) then 0#64 else 1#64))

/-! ## The program -/

/-- `ddP` as a program on `[x, y, …]`. -/
def ddPIR (T : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- ix: [x, y]; u: [ix, x, y]; i: [u, ix, x, y]
  .note (.rem "(P, Pe) = y*log2 x in double-double. x = 2^k*z, j = the cell of z (256 cells),") <|
  .note (.rem "i = 4j indexes the table triple.") <|
  .let_ "ix" (.bits64 (v# 0))
  (.let_ "u" (.iadd (v# 0) (.word wAdd))
  (.let_ "i" (.shl (.and (.shr (v# 0) 44) (.word 255#64)) 2)
  -- y: [i, u, ix, x, y]
  (.let_ "y" (v# 4)
  -- r: [y, i, u, ix, x, y]
  (.note (.rem "r = z*R[j] - 1 (exact), s0 = k + Lh[j]: log2 x = s0 + Ll[j] + log2(1 + r).") <|
  .let_ "r" (.fma64 (.ofBits64 (.iadd (.isub (v# 3) (.shl (.shr (v# 2) 52) 52)) (.word 0x4000000000000000#64)))
      (.ofBits64 (.table "" T (.trunc (v# 1)))) (.f64 wM1))
  -- s0: [r, y, i, u, ix, x, y]
  (.let_ "s0" (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.shr (v# 3) 52))) (.f64 wK))
      (.ofBits64 (.table "" T (.trunc (.iadd (v# 2) (.word 1#64))))))
  -- tl: [s0, r, y, i, u, ix, x, y]
  (.let_ "tl" (.ofBits64 (.table "" T (.trunc (.iadd (v# 3) (.word 2#64)))))
    (.note (.rem "Series in r (two leading coefficients double-double), then times y.") <|
    SL.compile2 (Γ := .u64 :: .u64 :: .u64 :: .f64 :: .f64 :: Γ) ddOps 4 2 0)))))))

/-- The second part, on `[w2, w1, i, sb, a, s, Pe, …]`: the tuple `(lo, up)`. -/
def ddEIR (E : List (BitVec 64)) {Γ : List Ty} :
    Exp (.f64 :: .f64 :: .u64 :: .u64 :: .f64 :: .f64 :: .f64 :: Γ) (.tup [.f64, .f64]) :=
  -- w: [w2, w1, i, sb, a, s, Pe]; Pe: [w, w2, w1, i, sb, a, s, Pe]; a: [Pe, w, w2, w1, i, sb, a, …]
  .note (.rem "Error bound w = min(w1, w2), and the table of 2^(i/256) = h*(1 + t).") <|
  .let_ "w" (.ite (.lt64 (v# 1) (v# 0)) (v# 1) (v# 0))
  (.let_ "Pe" (v# 7)
  (.let_ "a" (v# 6)
  -- h: [a, Pe, w, w2, w1, i, …]; t: [h, a, Pe, w, w2, w1, i, …]
  (.let_ "h" (.ofBits64 (.table "" E (.trunc (v# 5))))
  (.let_ "t" (.ofBits64 (.table "" E (.trunc (.iadd (v# 6) (.word 1#64)))))
    (.note (.rem "hi + l = 2^(i/256)*2^a*(1 + Pe*log 2), then lo, up = hi + (l -/+ e).") <|
    SL.compile2 (Γ := .f64 :: .f64 :: .u64 :: .u64 :: .f64 :: .f64 :: .f64 :: Γ) ddOpsE 5 1 0)))))

/-- The stage as a program on `[x, y, …]`. -/
def ddIR (T E : List (BitVec 64)) {Γ : List Ty} : Exp (.f64 :: .f64 :: Γ) (.tup [.f64, .u64]) :=
  .note (.rem "Double-double stage of pow: 2^(y*log2 x) for x > 0 normal; flag 0 means correct.") <|
  .unpack (names := ["P", "Pe"]) (ddPIR T)
  -- s: [Pe, P, x, y]; a: [s, Pe, P, x, y]; sb: [a, s, Pe, P, x, y]; i: [sb, a, s, Pe, P, x, y]
  (.note (.rem "\nExponential: n = P*256 rounded (in the bits of s), a = P - n/256.") <|
  .let_ "s" (.add64 (v# 1) (.f64 wSH44))
  (.let_ "a" (.sub64 (v# 2) (.sub64 (v# 0) (.f64 wSH44)))
  (.let_ "sb" (.bits64 (v# 1))
  (.let_ "i" (.shl (.and (v# 0) (.word 255#64)) 1)
  -- w1: [i, sb, a, s, Pe, P, x, y]; w2: [w1, i, sb, a, s, Pe, P, x, y]
  (.let_ "w1" (.mul64 (.ofBits64 (.and (.bits64 (v# 7)) (.word 0x7fffffffffffffff#64))) (.f64 wW1))
  (.let_ "w2" (.mul64 (.ofBits64 (.and (.bits64 (v# 6)) (.word 0x7fffffffffffffff#64))) (.f64 wW2))
  (.unpack (names := ["lo", "up"]) (ddEIR E)
  -- [up, lo, w2, w1, i, sb, a, s, Pe, P, x, y]
  (.note (.rem "The value is lo*2^(n/256); flag 0 when lo == up and |P| < 1012.") <|
  .tcons (.ofBits64 (.iadd (.bits64 (v# 1)) (.shl (.shr (v# 5) 8) 52)))
    (.tcons (.or (.ite (.eq (.bits64 (v# 1)) (.bits64 (v# 0))) (.word 0#64) (.word 1#64))
      (.ite (.ult (.and (.bits64 (v# 9)) (.word 0x7fffffffffffffff#64)) (.word wP1))
        (.word 0#64) (.word 1#64))) .tnil)))))))))

-- the kernels stay folded: their values, written out, share nothing
attribute [local irreducible] SL.run

theorem ddPIR_eval (T : List (BitVec 64)) {pool : Nat → Binary32} {Γ : List Ty} (x y : Binary64)
    (ρ : Env Γ) :
    (ddPIR T).evalP pool (.cons x (.cons y ρ)) = ((ddP T x y).1, (ddP T x y).2, ()) := by
  simp only [ddPIR, Exp.evalP, Env.get]
  exact SL.compile2_eval pool ddOps 4 2 0 _

/-- `ddE` from the values before it. -/
private theorem ddEIR_eval (E : List (BitVec 64)) {pool : Nat → Binary32} {Γ : List Ty}
    (w2 w1 a s b : Binary64) (i sb : BitVec 64) (ρ : Env Γ) :
    (ddEIR E).evalP pool (.cons w2 (.cons w1 (.cons i (.cons sb (.cons a (.cons s (.cons b ρ))))))) =
      ((SL.run ddOpsE [tabAt E (i + 1#64), tabAt E i, a, b, if decide (w1 < w2) then w1 else w2]).getD 1
          (SL.word 0),
        (SL.run ddOpsE [tabAt E (i + 1#64), tabAt E i, a, b, if decide (w1 < w2) then w1 else w2]).getD 0
          (SL.word 0), ()) := by
  simp only [ddEIR, Exp.evalP, Env.get]
  exact SL.compile2_eval pool ddOpsE 5 1 0 _

theorem ddIR_eval (T E : List (BitVec 64)) {pool : Nat → Binary32} {Γ : List Ty} (x y : Binary64)
    (ρ : Env Γ) :
    (ddIR T E).evalP pool (.cons x (.cons y ρ)) = ((ddRun T E x y).1, (ddRun T E x y).2, ()) := by
  simp only [ddIR, Exp.evalP, Env.get, Env.pushT, List.reverseAux, ddPIR_eval, ddEIR_eval,
    Mathri.Pow.ofBits_abs]
  rfl

end Mathri.Pow.F64.Dd
