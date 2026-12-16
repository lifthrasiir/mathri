/-
The binary32 `asinhf_pN`, `acoshf_pN` and `atanhf_pN` (`N ≥ 6`) as Lean models (their MathriIR
programs are in `Mathri.Asinh.F32.Pn.IR`), all in binary32 with FMA and with no table:
`logf_pN`'s kernel (`Mathri.Log2.F32.PnFn`) with an exponent adjustment, and an odd
polynomial (or `√(2t)` times one) below a threshold.

    ker(v, adj) = log(v·2^adj):
      ix = bits(v),  kk = (ix + (2^30 - OFF)) >> 23
      z  = value of ix - kk·2^23 + 2^30,  f = z - 1               v = 2^(kk-128)·z, f exact
      kf = value of (kk + 0x4b000000 + adj) - (2^23 + 128)        = kk + adj - 128, exact
      fma(f, P(f), kf·C)                                           C = RN(log 2)
    odd(Q, a) = fma(a·t, Q(t), a),  t = a·a                        ≈ a + a³·Q(a²)

    asinhf, a = |x|, 2^-12 ≤ a < ∞:
      a < 1/4:      odd(Qs, a)
      a < 2^12:     ker(a + √fma(a, a, 1), 0)
      otherwise:    ker(a, 1)                                      log(2a)
    acoshf, 1 < x < ∞:
      x < 5/4:      fma(s·t, R(t), s),  t = x - 1,  s = √(t + t)   t exact
      x < 2^12:     ker(x + √fma(x, x, -1), 0)
      otherwise:    ker(x, 1)
    atanhf, a = |x|, 2^-12 ≤ a < 1:
      a < 1/4:      odd(Qt, a)
      otherwise:    ker((1 + a)/(1 - a), 0)·1/2

The aggressive tier (`agAsinhF` and the like) has `a` (`√(t + t)` for `acoshf`) for its small arms,
below `2^-6` (`1 + 2^-6`).

Every arm is computed and a select picks one; the arms an input does not take run on `0` or `1`
where the input could overflow (`asinhf`, `acoshf`), so that they raise no flag. The sign of `x`
goes back on the word (`Mathri.F32.sgnOr`). Every other input goes to a fallback, `p0`.
-/
module

public import Mathri.Asinh.F32.Pn.Fit
public import Mathri.F32.Word

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F32 Mathri.Log2 FloatLib.Floats

/-- `1/2`, `0`, `-1`, `2^23 + 128`. -/
def ahHalf : Nat := 0x3f000000
def ahZero : Nat := 0
def ahMOne : Nat := 0xbf800000
def ahMag : Nat := 0x4b000080

/-- `adj` as the word added to `kk`: `0x4b000000 + adj`, so that the word `kk + adjW` is the
binary32 `2^23 + kk + adj`. -/
def adjW (adj : Nat) : BitVec 32 := BitVec.ofNat 32 (0x4b000000 + adj)

/-! ## The Lean model -/

/-- The kernel: `log(v·2^adj)`, with `aw = adjW adj`. -/
def ahKer (P : LP32Words) (v : Binary32) (aw : BitVec 32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v)
  let kk := (ix + wAdd32) >>> 23
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 23)) + 0x40000000#32)).toNat : Binary32)
  let kf := (ExecFloat.Binary.ofNatBits (kk + aw).toNat : Binary32) - d32 ahMag
  let kc := kf * d32 P.wCH
  let f := z - d32 Log2.wOne32
  ExecFloat.Binary.fma f (lp32Horn f P.cs) kc

/-- The odd arm: `a + a³·Q(a²)`. -/
def ahOdd (Q : List Nat) (a : Binary32) : Binary32 :=
  let t := a * a
  ExecFloat.Binary.fma (a * t) (lp32Horn t Q) a

/-- The small arm of `acoshf`: `√(2t)·(1 + t·R(t))`, `t = x - 1`. -/
def ahAcS (R : List Nat) (x : Binary32) : Binary32 :=
  let t := x - d32 Log2.wOne32
  let s := ExecFloat.Binary.sqrt (t + t)
  ExecFloat.Binary.fma (s * t) (lp32Horn t R) s

/-- The argument of the log arm of `asinhf`: `a + √(a² + 1)`. -/
def ahAsV (a : Binary32) : Binary32 :=
  a + ExecFloat.Binary.sqrt (ExecFloat.Binary.fma a a (d32 Log2.wOne32))

/-- The argument of the log arm of `acoshf`: `x + √(x² - 1)`. -/
def ahAcV (x : Binary32) : Binary32 :=
  x + ExecFloat.Binary.sqrt (ExecFloat.Binary.fma x x (d32 ahMOne))

/-- The argument of the log arm of `atanhf`: `(1 + a)/(1 - a)`. -/
def ahAtV (a : Binary32) : Binary32 :=
  (d32 Log2.wOne32 + a) / (d32 Log2.wOne32 - a)

/-- `asinhf` on `2^-12 ≤ |x|`, finite. -/
def ahAsinhFast (W : AhWords) (x : Binary32) : Binary32 :=
  let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  let a := (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  let sm := decide (ax.toNat < (0x3e800000#32).toNat)
  let lg := decide (ax.toNat < (0x45800000#32).toNat)
  let as := if sm = true then a else d32 ahZero
  let ys := ahOdd W.qs as
  let al := if lg = true then a else d32 ahZero
  let v := if lg = true then ahAsV al else a
  let aw := if lg = true then adjW 0 else adjW 1
  let y := if sm = true then ys else ahKer W.L v aw
  sgnOr y (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- `acoshf` on `1 < x`, finite. -/
def ahAcoshFast (W : AhWords) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let sm := decide (ix.toNat < (0x3fa00000#32).toNat)
  let lg := decide (ix.toNat < (0x45800000#32).toNat)
  let xs := if sm = true then x else d32 Log2.wOne32
  let ys := ahAcS W.rc xs
  let xl := if lg = true then x else d32 Log2.wOne32
  let v := if lg = true then ahAcV xl else x
  let aw := if lg = true then adjW 0 else adjW 1
  if sm = true then ys else ahKer W.L v aw

/-- `atanhf` on `2^-12 ≤ |x| < 1`. -/
def ahAtanhFast (W : AhWords) (x : Binary32) : Binary32 :=
  let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  let a := (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  let sm := decide (ax.toNat < (0x3e800000#32).toNat)
  let ys := ahOdd W.qt a
  let yl := ahKer W.L (ahAtV a) (adjW 0) * d32 ahHalf
  sgnOr (if sm = true then ys else yl) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-! ### The aggressive tier: the arms `a` and `√(2t)` below `2^-6` -/

/-- `asinhf` on `2^-12 ≤ |x|`, finite: `a` below `2^-6`. -/
def agAsinhFast (W : AhWords) (x : Binary32) : Binary32 :=
  let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  let a := (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  let sm := decide (ax.toNat < (0x3c800000#32).toNat)
  let lg := decide (ax.toNat < (0x45800000#32).toNat)
  let al := if lg = true then a else d32 ahZero
  let v := if lg = true then ahAsV al else a
  let aw := if lg = true then adjW 0 else adjW 1
  let y := if sm = true then a else ahKer W.L v aw
  sgnOr y (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- `√(2t)`, `t = x - 1`. -/
def agAcS (x : Binary32) : Binary32 :=
  let t := x - d32 Log2.wOne32
  ExecFloat.Binary.sqrt (t + t)

/-- `acoshf` on `1 < x`, finite: `√(2(x - 1))` below `1 + 2^-6`. -/
def agAcoshFast (W : AhWords) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let sm := decide (ix.toNat < (0x3f820000#32).toNat)
  let lg := decide (ix.toNat < (0x45800000#32).toNat)
  let xs := if sm = true then x else d32 Log2.wOne32
  let ys := agAcS xs
  let xl := if lg = true then x else d32 Log2.wOne32
  let v := if lg = true then ahAcV xl else x
  let aw := if lg = true then adjW 0 else adjW 1
  if sm = true then ys else ahKer W.L v aw

/-- `atanhf` on `2^-12 ≤ |x| < 1`: `a` below `2^-6`. -/
def agAtanhFast (W : AhWords) (x : Binary32) : Binary32 :=
  let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  let a := (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  let sm := decide (ax.toNat < (0x3c800000#32).toNat)
  let yl := ahKer W.L (ahAtV a) (adjW 0) * d32 ahHalf
  sgnOr (if sm = true then a else yl) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- The tests of the fast paths, on the word of `x`: `2^-12 ≤ |x| < ∞`, `1 < x < ∞`,
`2^-12 ≤ |x| < 1`. -/
def ahAsinhCond (x : Binary32) : Prop :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 0x39800000#32).toNat <
    (0x46000000#32).toNat
def ahAcoshCond (x : Binary32) : Prop :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) - 0x3f800001#32).toNat < (0x3fffffff#32).toNat
def ahAtanhCond (x : Binary32) : Prop :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 0x39800000#32).toNat <
    (0x06000000#32).toNat

instance (x : Binary32) : Decidable (ahAsinhCond x) := by unfold ahAsinhCond; infer_instance
instance (x : Binary32) : Decidable (ahAcoshCond x) := by unfold ahAcoshCond; infer_instance
instance (x : Binary32) : Decidable (ahAtanhCond x) := by unfold ahAtanhCond; infer_instance

/-- The whole functions: the fast path, `slow` otherwise. -/
def ahAsinhF (W : AhWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ahAsinhCond x then ahAsinhFast W x else slow x
def ahAcoshF (W : AhWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ahAcoshCond x then ahAcoshFast W x else slow x
def ahAtanhF (W : AhWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ahAtanhCond x then ahAtanhFast W x else slow x

def agAsinhF (W : AhWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ahAsinhCond x then agAsinhFast W x else slow x
def agAcoshF (W : AhWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ahAcoshCond x then agAcoshFast W x else slow x
def agAtanhF (W : AhWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ahAtanhCond x then agAtanhFast W x else slow x

end Mathri.Asinh
