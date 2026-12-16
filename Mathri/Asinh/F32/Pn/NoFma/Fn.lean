/-
The FMA-free binary32 `asinhf_pN`, `acoshf_pN` and `atanhf_pN` as Lean models (their MathriIR
programs are in `Mathri.Asinh.F32.Pn.NoFma.IR`): the programs of `Mathri.Asinh.F32.Pn.Fn` with
each FMA split into a product and a sum.

    kerN(v, adj) = RN(RN(f·Pn(f)) + kf·C)       Pn: Horner's scheme, RN(RN(f·p) + c)
    oddN(Q, a)   = RN(RN(RN(a·t)·Qn(t)) + a),   t = RN(a·a)
    asinhf:  v = a + √(RN(a·a) + 1)
    acoshf:  v = x + √((x - 1)·(x + 1))         no cancellation in `x² - 1`
    atanhf:  v = (1 + a)/(1 - a)                as with FMA

The small arm of the aggressive `acoshf` (`√(2t)`) and the argument of `atanhf` use no FMA and are
those of `Mathri.Asinh.F32.Pn.Fn`.
-/
module

public import Mathri.Asinh.F32.Pn.Fn
public import Mathri.Log2.F32.NoFma.PnFn

@[expose] public section

namespace Mathri.Asinh

open Mathri.F32 Mathri.Log2 FloatLib.Floats

/-- The kernel: `log(v·2^adj)`, with `aw = adjW adj`. -/
def ahKerN (P : LP32Words) (v : Binary32) (aw : BitVec 32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits v)
  let kk := (ix + wAdd32) >>> 23
  let z := (ExecFloat.Binary.ofNatBits (((ix - (kk <<< 23)) + 0x40000000#32)).toNat : Binary32)
  let kf := (ExecFloat.Binary.ofNatBits (kk + aw).toNat : Binary32) - d32 ahMag
  let kc := kf * d32 P.wCH
  let f := z - d32 Log2.wOne32
  f * lpn32Horn f P.cs + kc

/-- The odd arm: `a + a³·Q(a²)`. -/
def ahOddN (Q : List Nat) (a : Binary32) : Binary32 :=
  let t := a * a
  a * t * lpn32Horn t Q + a

/-- The small arm of `acoshf`: `√(2t)·(1 + t·R(t))`, `t = x - 1`. -/
def ahAcSN (R : List Nat) (x : Binary32) : Binary32 :=
  let t := x - d32 Log2.wOne32
  let s := ExecFloat.Binary.sqrt (t + t)
  s * t * lpn32Horn t R + s

/-- The argument of the log arm of `asinhf`: `a + √(a² + 1)`. -/
def ahAsVN (a : Binary32) : Binary32 :=
  a + ExecFloat.Binary.sqrt (a * a + d32 Log2.wOne32)

/-- The argument of the log arm of `acoshf`: `x + √((x - 1)·(x + 1))`. -/
def ahAcVN (x : Binary32) : Binary32 :=
  x + ExecFloat.Binary.sqrt ((x - d32 Log2.wOne32) * (x + d32 Log2.wOne32))

/-! ### The moderate tier -/

/-- `asinhf` on `2^-12 ≤ |x|`, finite. -/
def ahAsinhFastN (W : AhWords) (x : Binary32) : Binary32 :=
  let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  let a := (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  let sm := decide (ax.toNat < (0x3e800000#32).toNat)
  let lg := decide (ax.toNat < (0x45800000#32).toNat)
  let as := if sm = true then a else d32 ahZero
  let ys := ahOddN W.qs as
  let al := if lg = true then a else d32 ahZero
  let v := if lg = true then ahAsVN al else a
  let aw := if lg = true then adjW 0 else adjW 1
  let y := if sm = true then ys else ahKerN W.L v aw
  sgnOr y (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- `acoshf` on `1 < x`, finite. -/
def ahAcoshFastN (W : AhWords) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let sm := decide (ix.toNat < (0x3fa00000#32).toNat)
  let lg := decide (ix.toNat < (0x45800000#32).toNat)
  let xs := if sm = true then x else d32 Log2.wOne32
  let ys := ahAcSN W.rc xs
  let xl := if lg = true then x else d32 Log2.wOne32
  let v := if lg = true then ahAcVN xl else x
  let aw := if lg = true then adjW 0 else adjW 1
  if sm = true then ys else ahKerN W.L v aw

/-- `atanhf` on `2^-12 ≤ |x| < 1`. -/
def ahAtanhFastN (W : AhWords) (x : Binary32) : Binary32 :=
  let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  let a := (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  let sm := decide (ax.toNat < (0x3e800000#32).toNat)
  let ys := ahOddN W.qt a
  let yl := ahKerN W.L (ahAtV a) (adjW 0) * d32 ahHalf
  sgnOr (if sm = true then ys else yl) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-! ### The aggressive tier: the arms `a` and `√(2t)` below `2^-6` -/

/-- `asinhf` on `2^-12 ≤ |x|`, finite: `a` below `2^-6`. -/
def agAsinhFastN (W : AhWords) (x : Binary32) : Binary32 :=
  let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  let a := (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  let sm := decide (ax.toNat < (0x3c800000#32).toNat)
  let lg := decide (ax.toNat < (0x45800000#32).toNat)
  let al := if lg = true then a else d32 ahZero
  let v := if lg = true then ahAsVN al else a
  let aw := if lg = true then adjW 0 else adjW 1
  let y := if sm = true then a else ahKerN W.L v aw
  sgnOr y (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- `acoshf` on `1 < x`, finite: `√(2(x - 1))` below `1 + 2^-6`. -/
def agAcoshFastN (W : AhWords) (x : Binary32) : Binary32 :=
  let ix := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  let sm := decide (ix.toNat < (0x3f820000#32).toNat)
  let lg := decide (ix.toNat < (0x45800000#32).toNat)
  let xs := if sm = true then x else d32 Log2.wOne32
  let ys := agAcS xs
  let xl := if lg = true then x else d32 Log2.wOne32
  let v := if lg = true then ahAcVN xl else x
  let aw := if lg = true then adjW 0 else adjW 1
  if sm = true then ys else ahKerN W.L v aw

/-- `atanhf` on `2^-12 ≤ |x| < 1`: `a` below `2^-6`. -/
def agAtanhFastN (W : AhWords) (x : Binary32) : Binary32 :=
  let ax := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32
  let a := (ExecFloat.Binary.ofNatBits ax.toNat : Binary32)
  let sm := decide (ax.toNat < (0x3c800000#32).toNat)
  let yl := ahKerN W.L (ahAtV a) (adjW 0) * d32 ahHalf
  sgnOr (if sm = true then a else yl) (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x))

/-- The whole functions: the fast path, `slow` otherwise. -/
def ahAsinhFN (W : AhWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ahAsinhCond x then ahAsinhFastN W x else slow x
def ahAcoshFN (W : AhWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ahAcoshCond x then ahAcoshFastN W x else slow x
def ahAtanhFN (W : AhWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ahAtanhCond x then ahAtanhFastN W x else slow x

def agAsinhFN (W : AhWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ahAsinhCond x then agAsinhFastN W x else slow x
def agAcoshFN (W : AhWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ahAcoshCond x then agAcoshFastN W x else slow x
def agAtanhFN (W : AhWords) (slow : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if ahAtanhCond x then agAtanhFastN W x else slow x

end Mathri.Asinh
