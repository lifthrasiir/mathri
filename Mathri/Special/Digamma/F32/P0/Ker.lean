/-
The fast binary32 `digamma`, in binary64 in the caller's rounding mode and without FMA (docs/digamma.md). With `a = |x|`:

    x > 0:   ψ(b), b = a            x < 0:   ψ(b) + π·cot(πa), b = 1 + a

* `lnM`: `log z = k·log 2 + log t_j + log(1 + r)`, `z = 2^k·m`, `t_j = 1 + j/128 ≤ m`, `r = m/t_j - 1` by the table of the binary32 `asinh` and the
  Taylor polynomial of degree 5;
* `posM`: `ψ(b) = log(b + 8) - A(1/(b + 8)) - S(b)`, `A(v) = v/2 + v²/12 - v⁴/120 + v⁶/252 - v⁸/240` and `S(b) = 1/b + 1/(b + 1) + … + 1/(b + 7)`, one
  quotient in `t = b(b + 7)`; from `2^40` on `S(2^40)`, which is below the last bit anyway.
* `cotM`: with `v = a - n`, `n` the nearest integer (`Mathri.F64.near36K`), and `w = v²`,
  `π·cot(πa) = 1/v + 1/(v - 1) + 1/(v + 1) - v·Q(w) = (1 - 3w)/(v(1 - w)) - v·Q(w)`.

Below `2^-27` in magnitude `ψ(x)` is `-1/x`. The result is good to about `2^-36` absolutely, or `2^-40` relatively where it is large. Below `2^-9`, next to a zero of `ψ`, it is not used: the
program is given what to return there (`und`). It computes the same in every mode but for the last rounding (`last`; `lastT` for `-1/x`, which can overflow).
-/
module

public import Mathri.Asinh.F32.CR.CellPoly.Inst
public import Mathri.F64.ModeNear
public import Mathri.IR.SL.Mode
public import Mathri.IR

@[expose] public section

namespace Mathri.Special.Digamma.F32.Fast

open Mathri.IR Mathri.F64 Mathri.Asinh FloatLib.Floats

/-- The words of the logarithm, those of `mathri_asinhf_cr`. -/
abbrev lgW : CPWords := Mathri.Asinh.F32.CR.CellPoly.Inst.asinhfW

/-- The binary64 of a word. -/
abbrev d64 (w : ℕ) : Binary64 := ExecFloat.Binary.ofNatBits w

def w1 : ℕ := 0x3ff0000000000000
def w3 : ℕ := 0x4008000000000000
def w4 : ℕ := 0x4010000000000000
def w6 : ℕ := 0x4018000000000000
def w7 : ℕ := 0x401c000000000000
def w8 : ℕ := 0x4020000000000000
def w10 : ℕ := 0x4024000000000000
def w12 : ℕ := 0x4028000000000000
def w84 : ℕ := 0x4055000000000000
def w504 : ℕ := 0x407f800000000000
def w720 : ℕ := 0x4086800000000000
def wQu : ℕ := 0x3fd0000000000000
/-- `-1`, `1023`, `log 2`, and `-1/2`, `1/3`, `-1/4`, `1/5`. -/
def wM1 : ℕ := 0xbff0000000000000
def w1023 : ℕ := 0x408ff80000000000
def wLn2 : ℕ := 0x3fe62e42fefa39ef
/-- `log(1 + r)`. -/
def lOps : List SL.Op := sl% [r] {
  r2 := r * r;
  m3 := r * 0x3fd5555555555555;
  p2 := 0xbfe0000000000000 + m3;
  m5 := r * 0x3fc999999999999a;
  p4 := 0xbfd0000000000000 + m5;
  n4 := r2 * p4;
  p := p2 + n4;
  n := r2 * p;
  l := r + n; }
/-- `A(v)`. -/
def aOps : List SL.Op := sl% [v] {
  q := v * v;
  h := v * 0x3fe0000000000000;
  m8 := q * 0x3f71111111111111;
  a6 := 0x3f70410410410410 - m8;
  m6 := q * a6;
  a4 := 0x3f81111111111111 - m6;
  m4 := q * a4;
  a2 := 0x3fb5555555555555 - m4;
  m2 := q * a2;
  a := h + m2; }
/-- `2^40`. -/
def wCut : ℕ := 0x4270000000000000

/-- `Q(w)`: the coefficients are `2(ζ(2k) - 1)`, `k ≤ 9`, rounded. -/
def qOps : List SL.Op := sl% [w] {
  w2 := w * w;
  w4 := w2 * w2;
  m1 := w * 0x3fc51322ac7d8483;
  a0 := 0x3ff4a34cc4a60fa6 + m1;
  m3 := w * 0x3f80b36af86396e9;
  a1 := 0x3fa1c26130249124 + m3;
  m5 := w * 0x3f4020a5b2cd3042;
  a2 := 0x3f604b8ce96ee5f8 + m5;
  m7 := w * 0x3f00064cdeb22f0f;
  a3 := 0x3f200e4af2b4e156 + m7;
  n1 := w2 * a1;
  b0 := a0 + n1;
  n3 := w2 * a3;
  b1 := a2 + n3;
  n5 := w4 * 0x3ee002c9953744cc;
  b2 := b1 + n5;
  n7 := w4 * b2;
  q := b0 + n7; }

/-! ## The model -/

section
variable (m : Mode)

/-- `S(b)` from `c = min(b, 2^40)`. -/
noncomputable def sM (c : Binary64) : Binary64 :=
  let c7 := add64M m c (d64 w7)
  let t := mul64M m c c7
  div64M m
    (mul64M m (add64M m c c7)
      (add64M m (mul64M m (add64M m (mul64M m t (d64 w4)) (d64 w84)) (mul64M m t t))
        (add64M m (mul64M m t (d64 w504)) (d64 w720))))
    (mul64M m (mul64M m t (add64M m t (d64 w6))) (mul64M m (add64M m t (d64 w10)) (add64M m t (d64 w12))))

/-- The logarithm of `z`, `v` its word. -/
noncomputable def lnM (v : BitVec 64) : Binary64 :=
  let j := ((v >>> 45).setWidth 32 &&& 127#32)
  let r := sub64M m (mul64M m (ExecFloat.Binary.ofNatBits ((v &&& 0xfffffffffffff#64) ||| 0x3ff0000000000000#64).toNat)
    (ExecFloat.Binary.ofNatBits (lgW.IT.getD (j.toNat % lgW.IT.length) 0).toNat)) (d64 w1)
  add64M m (add64M m (mul64M m (sub64M m (cvt64M m (v >>> 52)) (d64 w1023)) (d64 wLn2))
      (ExecFloat.Binary.ofNatBits (lgW.LH.getD (j.toNat % lgW.LH.length) 0).toNat))
    ((SL.runM m lOps [r]).getD 0 (SL.word 0))

/-- `A(v)`. -/
def aM (v : Binary64) : Binary64 := (SL.runM m aOps [v]).getD 0 (SL.word 0)

/-- `ψ(b)`. -/
noncomputable def posM (b : Binary64) : Binary64 :=
  let z := add64M m b (d64 w8)
  sub64M m (sub64M m (lnM m (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits z))) (aM m (div64M m (d64 w1) z)))
    (sM m (if b < d64 wCut then b else d64 wCut))

/-- `a` less the nearest integer. -/
noncomputable def frM (a : Binary64) : Binary64 := sub64M m a (near36K m (add64M m a (d64 wSh36)))

/-- `Q(w)`. -/
def qM (w : Binary64) : Binary64 := (SL.runM m qOps [w]).getD 0 (SL.word 0)

/-- `π·cot(πv)`. -/
noncomputable def cotM (v : Binary64) : Binary64 :=
  let w := mul64M m v v
  sub64M m (div64M m (sub64M m (d64 w1) (mul64M m w (d64 w3))) (mul64M m v (sub64M m (d64 w1) w)))
    (mul64M m v (qM m w))

/-- The program: `und` next to a zero, `pol` at the poles, `spe` on the other arguments. -/
noncomputable def kerM (last lastT : Binary64 → Binary32) (und pol spe : Binary32) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  if (ux <<< 1 - 1#32).toNat < (0xfeffffff#32).toNat then
    if (ux &&& 0x7fffffff#32).toNat < (0x32000000#32).toNat then lastT (div64M m (d64 wM1) (extM m x)) else
    if (0xcb7fffff#32).toNat < ux.toNat then pol else
    let a := extM m (ExecFloat.Binary.abs x)
    let a1 := add64M m a (d64 w1)
    let pos := decide (ux.toNat < (0x80000000#32).toNat)
    let b := if pos then a else a1
    let f := if pos then d64 wQu else a
    let v := frM m f
    if BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) <<< 1 = 0#64 then pol
    else
      let y0 := posM m b
      let y1 := add64M m y0 (cotM m v)
      let y := if pos then y0 else y1
      if (0x3f5fffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat
        then last y else und
  else spe

end

/-! ## The last rounding -/

/-- The word of the binary32 nearest to a binary64 of at least `2^-126` in magnitude: `Mathri.F32.rndWB` there. -/
def nrmB (b : BitVec 64) : BitVec 32 :=
  ((((b + ((b >>> 29) &&& 1#64)) + 0xc80000000fffffff#64) >>> 29).setWidth 32) ||| ((b >>> 32).setWidth 32 &&& 0x80000000#32)

def nrmF (y : Binary64) : Binary32 := ExecFloat.Binary.ofNatBits (nrmB (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y))).toNat

/-- `nrmF` of a variable. -/
def nrmIR {Γ : List Ty} (y : Var Γ .f64) : Exp Γ .f32 :=
  .note (.rem "The float nearest to y, |y| >= 2^-126, on the bits, in every rounding mode.") <|
  .let_ "yb" (.bits64 (.var y))
    (.ofBits (.or (.trunc (.shr (.iadd (.iadd (v# 0) (.and (.shr (v# 0) 29) (.word 1#64))) (.word 0xc80000000fffffff#64)) 29))
      (.and (.trunc (.shr (v# 0) 32)) (.word 0x80000000#32))))

/-! ## The program -/

/-- `S`, on `[c, …]`. -/
def sIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "1/b + 1/(b+1) + ... + 1/(b+7) = (2b + 7) (4t^3 + 84t^2 + 504t + 720)/(t (t+6) (t+10) (t+12)), t = b (b + 7).") <|
  .let_ "c7" (.add64 (v# 0) (.f64 w7)) <|
  .let_ "t" (.mul64 (v# 1) (v# 0)) <|
  .div64
    (.mul64 (.add64 (v# 2) (v# 1))
      (.add64 (.mul64 (.add64 (.mul64 (v# 0) (.f64 w4)) (.f64 w84)) (.mul64 (v# 0) (v# 0)))
        (.add64 (.mul64 (v# 0) (.f64 w504)) (.f64 w720))))
    (.mul64 (.mul64 (v# 0) (.add64 (v# 0) (.f64 w6))) (.mul64 (.add64 (v# 0) (.f64 w10)) (.add64 (v# 0) (.f64 w12))))

/-- `lnM`, on `[z, …]`. -/
def lnIR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "log(z), z = 2^k*m, t_j = 1 + j/128 the start of m's interval: r = m/t_j - 1, k*log(2) + log(t_j) + log(1 + r).") <|
  .let_ "zb" (.bits64 (v# 0)) <|
  .let_ "j" (.and (.trunc (.shr (v# 0) 45)) (.word 127#32)) <|
  .let_ "r" (.sub64 (.mul64 (.ofBits64 (.or (.and (v# 1) (.word 0xfffffffffffff#64)) (.word 0x3ff0000000000000#64)))
    (.ofBits64 (.table "" lgW.IT (v# 0)))) (.f64 w1)) <|
  .let_ "l" (SL.compile (Γ := .u32 :: .u64 :: .f64 :: Γ) lOps 1 (SL.varIR (SL.after lOps 1) 0)) <|
  .add64 (.add64 (.mul64 (.sub64 (.cvt64 (.shr (v# 3) 52)) (.f64 w1023)) (.f64 wLn2))
    (.ofBits64 (.table "" lgW.LH (v# 2)))) (v# 0)

/-- `posM`, on `[b]`. -/
def posIR : Exp [.f64] .f64 :=
  .note (.rem "psi(b) = log(z) - A - (1/b + ... + 1/(b+7)), z = b + 8, A = v/2 + v^2/12 - v^4/120 + v^6/252 - v^8/240, v = 1/z.") <|
  .let_ "z" (.add64 (v# 0) (.f64 w8)) <|
  .let_ "lg" lnIR <|
  .let_ "v" (.div64 (.f64 w1) (v# 1)) <|
  .let_ "as" (SL.compile (Γ := [.f64, .f64, .f64]) aOps 1 (SL.varIR (SL.after aOps 1) 0)) <|
  .let_ "c" (.ite (.lt64 (v# 4) (.f64 wCut)) (v# 4) (.f64 wCut)) <|
  .let_ "s" sIR <|
  .sub64 (.sub64 (v# 4) (v# 2)) (v# 0)

/-- `frM`, on `[a]`. -/
def frIR : Exp [.f64] .f64 :=
  .note (.rem "a less the nearest integer n, rounded in integers from a + 1.5*2^36 (unit 2^-16): the same in every rounding mode.") <|
  .sub64 (v# 0) (.sub64 (.ofBits64 (.and (.iadd (.bits64 (.add64 (v# 0) (.f64 wSh36))) (.word 0x8000#64))
    (.word 0xffffffffffff0000#64))) (.f64 wSh36))

/-- `cotM`, on `[v]`. -/
def cotIR : Exp [.f64] .f64 :=
  .note (.rem "pi*cot(pi*v) = 1/v + 1/(v - 1) + 1/(v + 1) - v*Q(v^2).") <|
  .let_ "w" (.mul64 (v# 0) (v# 0)) <|
  .let_ "q" (SL.compile (Γ := [.f64]) qOps 1 (SL.varIR (SL.after qOps 1) 0)) <|
  .sub64 (.div64 (.sub64 (.f64 w1) (.mul64 (v# 1) (.f64 w3))) (.mul64 (v# 2) (.sub64 (.f64 w1) (v# 1))))
    (.mul64 (v# 2) (v# 0))

section
variable {Γ : List Ty}

def posCall (b : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["b"]) "digammaf_pos" .hot posIR (.tcons b .tnil)

def frCall (a : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["a"]) "digammaf_frac" .hot frIR (.tcons a .tnil)

def cotCall (v : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64]) (params := ["v"]) "digammaf_cot" .hot cotIR (.tcons v .tnil)

end

/-- What the two programs differ in: the last rounding of `y`, the result next to a zero and at the other arguments, and the
word of the NaN at the poles. -/
structure Ends where
  last : ∀ {Γ : List Ty}, Var Γ .f64 → Exp Γ .f32
  lastT : ∀ {Γ : List Ty}, Var Γ .f64 → Exp Γ .f32
  und : ∀ {Γ : List Ty}, Var Γ .f32 → Exp Γ .f32
  spe : ∀ {Γ : List Ty}, Var Γ .f32 → Exp Γ .f32
  pol : BitVec 32

/-- The program. -/
def kerIR (E : Ends) : Exp [.f32] .f32 :=
  .let_ "ux" (.bits (v# 0)) <|
  .ite (.expect (.ult (.isub (.shl (v# 0) 1) (.word 1#32)) (.word 0xfeffffff#32)) true)
    (.ite (.ult (.and (v# 0) (.word 0x7fffffff#32)) (.word 0x32000000#32))
       (.note (.rem "|x| < 2^-27: -1/x.") (.let_ "y" (.div64 (.f64 wM1) (.ext (v# 1))) (E.lastT .zero))) <|
     .ite (.ult (.word 0xcb7fffff#32) (v# 0))
       (.note (.rem "x <= -2^24, an integer.") (.flag .invalid (v# 1) (.ofBits (.word E.pol)))) <|
     .let_ "a" (.ext (.abs (v# 1))) <|
     .let_ "a1" (.add64 (v# 0) (.f64 w1)) <|
     .note (.rem "psi(x) = psi(b), b = x, for x > 0, and psi(b) + pi*cot(pi*a), b = 1 + a, for x = -a < 0.") <|
     .let_ "b" (.ite (.ult (v# 2) (.word 0x80000000#32)) (v# 1) (v# 0)) <|
     .let_ "f" (.ite (.ult (v# 3) (.word 0x80000000#32)) (.f64 wQu) (v# 2)) <|
     .let_ "v" (frCall (v# 0)) <|
     -- [v, f, b, a1, a, ux, x]
     .ite (.eq (.shl (.bits64 (v# 0)) 1) (.word 0#64))
       (.note (.rem "A negative integer.") (.flag .invalid (.var (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))) (.ofBits (.word E.pol)))) <|
     .let_ "y0" (posCall (v# 2)) <|
     .let_ "ct" (cotCall (v# 1)) <|
     .let_ "y1" (.add64 (v# 1) (v# 0)) <|
     -- [y1, ct, y0, v, f, b, a1, a, ux, x]
     .let_ "y" (.ite (.ult (.var (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))) (.word 0x80000000#32)) (v# 2) (v# 0)) <|
     .ite (.expect (.ult (.word 0x3f5fffffffffffff#64) (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))) true)
       (E.last .zero)
       (.note (.rem "Next to a zero of psi.") (E.und (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero)))))))))))))
    (.note (.rem "+-0, infinities, NaN.") (E.spe (.succ .zero)))

end Mathri.Special.Digamma.F32.Fast
