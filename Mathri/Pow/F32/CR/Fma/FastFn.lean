/-
The fast path of the binary32 `powf_cr`, `powrf_cr` and `pownf_cr` with FMA: a kernel of relative
error `2^-38.4` in binary64, one conversion of its result, and the rounding test on its word. On a
positive normal `x` and a binary64 `yd`:

    u = bits(x) + 0x00ccaaaa            2^30 less the word where the cells of z begin
    k = u >>> 23,  j = (u >>> 16) mod 128
    z = x·2^-(k - 128)                  from the word of (double)x (`Mathri.Log2.wAdd`)
    w = fma(z, R[j], -1)                exact, the table of the binary64 log2
    kt = (k - 128) + T[j]               T = RN(Lh + Ll) of that table, k from its word
    g = fma(w², fma(w², fma(w, c5, c4), fma(w, c3, c2)), fma(w, c1, kt))        ≈ log2 x
    t = yd·g,  v = t + 3·2^44,  r = t - (v - 3·2^44),  n = bits(v)
    Tn = ofBits((n <<< 45) + TE[n mod 128])                                     2^(n/128)
    E = fma(Tn, r·fma(r, fma(r, e3, e2), e1), Tn)                               ≈ 2^t

The flag is `0` when `-125 ≤ t < 127` (on the word `n`, before the rest) and `E` is farther than `2^15` units of its
last place from every midpoint of binary32 (on its low 29 bits). Then the result is `RN32(E)`.
`TE[i]` is the word of `2^(i/128)` less `i·2^45`, so that one shift moves the exponent and undoes `i`.
Both tables are computed from those of the binary64 `log2` and `exp2_p0` (`fkTab`, `fkExp`).
-/
module

public import Mathri.Log2.Red
public import Mathri.IR.SL
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.F32 (wordOf)
open Mathri.Log2 (wAdd)

/-! ## The tables -/

/-- A word of a table of words, as a binary64. -/
def wd (T : List (BitVec 64)) (i : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits (T.getD i 0).toNat

/-- `R` and `T = RN(Lh + Ll)`, interleaved. -/
def fkTab (R Lh Ll : List (BitVec 64)) : List (BitVec 64) := (List.range 256).map fun i =>
  if i % 2 = 0 then R.getD (i / 2) 0
  else BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (wd Lh (i / 2) + wd Ll (i / 2)))

/-- `TE` from the table of `2^(j/256)`, `Th[j]` at `2·j`. -/
def fkExp (E : List (BitVec 64)) : List (BitVec 64) := (List.range 128).map fun i =>
  E.getD (4 * i) 0 - (BitVec.ofNat 64 i <<< 45)

/-! ## Constants -/

def wC1 : Nat := 0x3ff71547652b82fe
def wC2 : Nat := 0xbfe7154765292b3b
def wC3 : Nat := 0x3fdec709dc35ffd3
def wC4 : Nat := 0xbfd7155a6207d672
def wC5 : Nat := 0x3fd2777c9763c37b
def wE1 : Nat := 0x3fe62e42fefa39ef
def wE2 : Nat := 0x3fcebfbeebe2d1a2
def wE3 : Nat := 0x3fac6b095a17a14d
/-- `-1`, `3·2^51 + 128` and `3·2^44`. -/
def wM1 : Nat := 0xbff0000000000000
def wK : Nat := 0x4338000000000080
def wS : Nat := 0x42c8000000000000

/-! ## The model -/

def tab32 (T : List (BitVec 64)) (i : BitVec 32) : Binary64 :=
  ExecFloat.Binary.ofNatBits (T.getD (i.toNat % T.length) 0).toNat

/-- `w²` and the inner polynomial. -/
def fkOps : List SL.Op := sl% [w] {
  w2 := w * w;
  a := fma(w, 0x3fd2777c9763c37b, 0xbfd7155a6207d672);
  b := fma(w, 0x3fdec709dc35ffd3, 0xbfe7154765292b3b);
  c := fma(w2, a, b);
}

/-- `(w, kt)`: the reduction and the table of the logarithm. -/
def fkIn (T : List (BitVec 64)) (x : Binary32) : Binary64 × Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x))
  let u := wordOf x + 0x00ccaaaa#32
  let j := ((u >>> 16) &&& 127#32) <<< 1
  let z : Binary64 := ExecFloat.Binary.ofNatBits
    (ix - ((ix + wAdd) &&& 0xfff0000000000000#64) + 0x4000000000000000#64).toNat
  let k : Binary64 := ExecFloat.Binary.ofNatBits (0x4338000000000000#64 + (u >>> 23).setWidth 64).toNat
  (ExecFloat.Binary.fma z (tab32 T j) (d64 wM1), (k - d64 wK) + tab32 T (j + 1#32))

/-- `w` without FMA: the product is exact (`fkInN_val`). -/
def fkInN (T : List (BitVec 64)) (x : Binary32) : Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF x))
  let u := wordOf x + 0x00ccaaaa#32
  let j := ((u >>> 16) &&& 127#32) <<< 1
  let z : Binary64 := ExecFloat.Binary.ofNatBits
    (ix - ((ix + wAdd) &&& 0xfff0000000000000#64) + 0x4000000000000000#64).toNat
  z * tab32 T j + d64 wM1

/-- `g ≈ log2 x`. -/
def fkLog (w kt : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (w * w) (ExecFloat.Binary.fma (w * w) (ExecFloat.Binary.fma w (d64 wC5) (d64 wC4))
    (ExecFloat.Binary.fma w (d64 wC3) (d64 wC2))) (ExecFloat.Binary.fma w (d64 wC1) kt)

/-- `E ≈ 2^t`. -/
def fkE (E : List (BitVec 64)) (t : Binary64) : Binary64 :=
  let v := t + d64 wS
  let r := t - (v - d64 wS)
  let n := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v)
  let Tn : Binary64 := ExecFloat.Binary.ofNatBits
    ((n <<< 45) + E.getD (((n &&& 127#64).setWidth 32).toNat % E.length) 0).toNat
  ExecFloat.Binary.fma Tn (r * ExecFloat.Binary.fma r (ExecFloat.Binary.fma r (d64 wE3) (d64 wE2)) (d64 wE1)) Tn

/-- `-125 ≤ t < 127`, on the word of `v`. Tested before the exponential: elsewhere the word of `Tn` may be
that of an infinity or a NaN, and its operations would raise flags. -/
def fkRange (t : Binary64) : Bool :=
  decide ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (t + d64 wS)) - 0x42c7ffffffffc180#64).toNat <
    (32256#64).toNat)

/-- The rounding test, `0` when it passes. -/
def fkFlag (e : Binary64) : BitVec 64 :=
  if decide ((65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) + 0x10008000#64) &&&
    0x1fffffff#64).toNat) then 0#64 else 1#64

/-- The value and the flag. -/
def fkRun (T E : List (BitVec 64)) (x : Binary32) (yd : Binary64) : Binary32 × BitVec 64 :=
  let i := fkIn T x
  let t := yd * fkLog i.1 i.2
  if fkRange t then (rndF (fkE E t), fkFlag (fkE E t)) else (ExecFloat.Binary.ofNatBits 0, 1#64)

/-! ## The program -/

/-- The kernel as a program on `[x, yd, …]`. -/
def fkIR (T E : List (BitVec 64)) {Γ : List Ty} : Exp (.f32 :: .f64 :: Γ) (.tup [.f32, .u64]) :=
  -- ix: [x, yd]; u: [ix, x, yd]; j: [u, ix, x, yd]
  .note (.rem "Fast kernel for x^yd, x positive normal: E = 2^(yd*log2 x) in binary64 with") <|
  .note (.rem "relative error 2^-38.4, then a rounding test. Returns (result, flag); flag 0") <|
  .note (.rem "means the result is correctly rounded.") <|
  .note (.rem "") <|
  .note (.rem "Reduction: z = x*2^-(k-128), w = z*R[j] - 1, log2 x = (k-128) + T[j] +") <|
  .note (.rem "log2(1+w), with R[j] about 1/z.") <|
  .let_ "ix" (.bits64 (.ext (v# 0)))
  (.let_ "u" (.iadd (.bits (v# 1)) (.word 0x00ccaaaa#32))
  (.let_ "j" (.shl (.and (.shr (v# 0) 16) (.word 127#32)) 1)
  -- w: [j, u, ix, x, yd]
  (.note (.rem "w = z*R[j] - 1, exact with the FMA.") <|
  .let_ "w" (.fma64 (.ofBits64 (.iadd (.isub (v# 2) (.and (.iadd (v# 2) (.word wAdd))
      (.word 0xfff0000000000000#64))) (.word 0x4000000000000000#64)))
      (.ofBits64 (.table "" T (v# 0))) (.f64 wM1))
  -- kt: [w, j, u, ix, x, yd]
  (.note (.rem "kt = (k - 128) + T[j], where T[j] is about -log2(R[j]).") <|
  .let_ "kt" (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.zext (.shr (v# 2) 23))))
      (.f64 wK)) (.ofBits64 (.table "" T (.iadd (v# 1) (.word 1#32)))))
  -- w2: [kt, w, j, u, ix, x, yd]
  (.note (.rem "\nLogarithm times exponent: t = yd*g, with g = kt + w*p(w) about log2 x.") <|
  .let_ "w2" (.mul64 (v# 1) (v# 1))
  -- t: [w2, kt, w, j, u, ix, x, yd]
  (.let_ "t" (.mul64 (v# 7) (.fma64 (v# 0) (.fma64 (v# 0) (.fma64 (v# 2) (.f64 wC5) (.f64 wC4))
      (.fma64 (v# 2) (.f64 wC3) (.f64 wC2))) (.fma64 (v# 2) (.f64 wC1) (v# 1))))
  -- v: [t, …]; n: [v, t, …]; r: [n, v, t, …]; Tn: [r, n, v, t, …]
  (.note (.rem "") <|
   .note (.rem "Exponential: adding 3*2^44 rounds t to a multiple of 1/128; the low bits of v") <|
   .note (.rem "hold n with t = n/128 + r.") <|
  .let_ "v" (.add64 (v# 0) (.f64 wS))
  (.let_ "n" (.bits64 (v# 0))
  (.note (.rem "Continue only for -125 <= t < 127 (normal results), tested on the word before") <|
   .note (.rem "the other operations so that they raise no spurious flags.") <|
  .ite (.ult (.isub (v# 0) (.word 0x42c7ffffffffc180#64)) (.word 32256#64))
    (.let_ "r" (.sub64 (v# 2) (.sub64 (v# 1) (.f64 wS)))
    (.note (.rem "Tn = 2^(n/128): the table holds the words of 2^(i/128) less i*2^45, so one") <|
     .note (.rem "shift of n adds the exponent and cancels i.") <|
    .let_ "Tn" (.ofBits64 (.iadd (.shl (v# 1) 45) (.table "" E (.trunc (.and (v# 1) (.word 127#64))))))
    -- E: [Tn, r, n, v, t, …]
    (.note (.rem "E = Tn + Tn*r*(e1 + e2*r + e3*r^2), about 2^t.") <|
    .let_ "E" (.fma64 (v# 0) (.mul64 (v# 1) (.fma64 (v# 1) (.fma64 (v# 1) (.f64 wE3) (.f64 wE2)) (.f64 wE1)))
        (v# 0))
    (.note (.rem "Rounding test on the low 29 bits of E (those below binary32 precision): flag") <|
     .note (.rem "is 0 when E is more than 2^15 units of its last place from a midpoint.") <|
    .tcons (.rnd (v# 0)) (.tcons
      (.ite (.ult (.word 65536#64) (.and (.iadd (.bits64 (v# 0)) (.word 0x10008000#64))
        (.word 0x1fffffff#64))) (.word 0#64) (.word 1#64)) .tnil)))))
    (.note (.rem "Out of range: fail the test.") <|
      .tcons (.f32 0) (.tcons (.word 1#64) .tnil)))))))))))

theorem fkIR_eval (T E : List (BitVec 64)) {Γ : List Ty} (x : Binary32)
    (yd : Binary64) (ρ : Env Γ) :
    (fkIR T E).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons x (.cons yd ρ)) = ((fkRun T E x yd).1, (fkRun T E x yd).2, ()) := by
  simp only [fkIR, Exp.evalP, Env.get]
  unfold fkRun
  simp only []
  change (if fkRange (yd * fkLog (fkIn T x).1 (fkIn T x).2) then _ else _) = _
  cases fkRange (yd * fkLog (fkIn T x).1 (fkIn T x).2) <;> rfl

end Mathri.Pow.F32.Fast
