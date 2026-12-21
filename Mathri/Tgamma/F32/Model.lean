/-
The Lean model of the binary32 `tgamma` in the rounding mode `m` (its MathriIR program is in
`Mathri/Tgamma/F32/Fn.lean`). One
binary64 kernel on `z = (double)x`, every operation rounding in the caller's mode:

    |x| < 2^-18:  y = 1/z + (A·z - G)                     Γ(x) = 1/x - γ + a·x + O(x²)
    otherwise:    y0 = z - 5/2,  s = y0 + 1.5·2^52       s - 1.5·2^52 an integer next to y0
                  d = y0 - (s - 1.5·2^52)                exact, |d| < 1
                  d < 0:  t = d + 1/2, k = k0 - 1        exact; k0 the low word of s
                  else:   t = d - 1/2, k = k0
                  x = k + 3 + t,  |t| ≤ 1/2,  k = ⌊x - 5/2⌋
                  p = P(t) ≈ Γ(3 + t)                    degree 16, Horner's scheme, P(0) = 2
                  N = Π_{j=1..k} (z - j),  D = Π_{j=0..-k-1} (z + j)
                  y = (p·N)/D                            Γ(x) = Γ(3 + t)·N/D

The products are balanced trees (`treeP`). Where `-5 ≤ k ≤ 3`, of 3 and 5 masked factors (a factor
is `1` past `k`). Otherwise (`k ≤ 32` below `x = 35.04…`, `k ≥ -45` from `x = -42.5` on) one product
`prodBM` of the `|k|` factors, in blocks of 8 with one test each (the numerator or the
denominator, by the sign of `k`).

`mathri_tgammaf_cr` (`tgCRF`):

    ±0                       → ±∞ (divide-by-zero)
    x < 0 an integer         → NaN (invalid)
    x ≥ 0x1.18522p5          → rnd(2^200): overflow
    x < -42.5                → rnd(±2^-160), the sign of Γ(x) (from the parity of ⌊|x|⌋)
    0 < |x| < 2^-128         → rnd(±2^200): overflow
    x = ±2^-e, 41 ≤ e ≤ 128  → rnd(±2^e·(1 ∓ 2^-30)): Γ(x) = 1/x - γ + O(x) lies in the cell below
                               (above) 2^e; at e = 128 it rounds as rnd(±2^200) does, but
                               without the overflow flag where the mode rounds to ±maxR
    otherwise                → rnd(y), or the exception's binary64 (by a perfect hash on the word)
    +∞ → +∞,  -∞ → NaN (invalid),  NaN → NaN
-/
module

public import Mathri.Exp10m1.Horner
public import Mathri.Exp10m1.HornerFma
public import Mathri.F32.CellPoly
public import Mathri.F32.RndB
public import Mathri.Pow.F32.Fn

@[expose] public section

namespace Mathri.Tgamma

open Mathri.IR Mathri.F64 Mathri.CellPoly FloatLib.Floats
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM hornerFM)
open Mathri.Pow (yIntW yIntIR yShift)

/-! ## The words -/

/-- `5/2`, `1.5·2^52`, `1/2`, `1`, `0`. -/
def w25 : Nat := 0x4004000000000000
def wSH : Nat := 0x4338000000000000
def wHalf : Nat := 0x3fe0000000000000
def wOne : Nat := 0x3ff0000000000000
def wZero : Nat := 0

/-- The tiny path's `A ≈ (γ² + π²/6)/2` and `G ≈ γ`. -/
def wA : Nat := 0x3fefa658c23b1578
def wG : Nat := 0x3fe2788cfc6fb619

/-- `1 - 2^-30` and `1 + 2^-30`. -/
def wDn : Nat := 0x3fefffffff800000
def wUp : Nat := 0x3ff0000000400000

/-- `2^200`, `-2^200`, `2^-160`, `-2^-160`. -/
def wHuge : Nat := 0x4c70000000000000
def wNHuge : Nat := 0xcc70000000000000
def wTiny : Nat := 0x35f0000000000000
def wMTiny : Nat := 0xb5f0000000000000

/-- The integers `0 … 44` in binary64. -/
def wInts : List Nat := [0x0, 0x3ff0000000000000, 0x4000000000000000, 0x4008000000000000,
  0x4010000000000000, 0x4014000000000000, 0x4018000000000000, 0x401c000000000000,
  0x4020000000000000, 0x4022000000000000, 0x4024000000000000, 0x4026000000000000,
  0x4028000000000000, 0x402a000000000000, 0x402c000000000000, 0x402e000000000000,
  0x4030000000000000, 0x4031000000000000, 0x4032000000000000, 0x4033000000000000,
  0x4034000000000000, 0x4035000000000000, 0x4036000000000000, 0x4037000000000000,
  0x4038000000000000, 0x4039000000000000, 0x403a000000000000, 0x403b000000000000,
  0x403c000000000000, 0x403d000000000000, 0x403e000000000000, 0x403f000000000000,
  0x4040000000000000, 0x4040800000000000, 0x4041000000000000, 0x4041800000000000,
  0x4042000000000000, 0x4042800000000000, 0x4043000000000000, 0x4043800000000000,
  0x4044000000000000, 0x4044800000000000, 0x4045000000000000, 0x4045800000000000,
  0x4046000000000000]

/-- The word of the integer `j ≤ 44`. -/
def wInt (j : Nat) : Nat := wInts.getD j 0

/-- Magnitude words: `0x1.18522p5` (from where `Γ(x) ≥ 2^128 - 2^103`), `42.5`, `2^-18`, `2^-40`. -/
def wXHI : Nat := 0x420c2910
def wNeg : Nat := 0x422a0000
def wSmall : Nat := 0x36800000
def wPow2 : Nat := 0x2b800000

/-! ## Balanced products -/

/-- The product of `l` (at most `2^d` factors) as a balanced tree: the first `2^(d-1)` factors
times the rest; `one` for none. -/
def treeP {α : Type} (mul : α → α → α) (one : α) : ℕ → List α → α
  | 0, l => l.headD one
  | d + 1, l =>
    match l.drop (2 ^ d) with
    | [] => treeP mul one d (l.take (2 ^ d))
    | r => mul (treeP mul one d (l.take (2 ^ d))) (treeP mul one d r)

/-- The MathriIR of `treeP`. -/
def treeIR {Γ : List Ty} : ℕ → List (Exp Γ .f64) → Exp Γ .f64
  | 0, l => l.headD (.f64 wOne)
  | d + 1, l =>
    match l.drop (2 ^ d) with
    | [] => treeIR d (l.take (2 ^ d))
    | r => .mul64 (treeIR d (l.take (2 ^ d))) (treeIR d r)

theorem treeIR_evalM (m : Mode) (pool : Nat → Binary32) {Γ : List Ty} (ρ : Env Γ) :
    ∀ (d : ℕ) (l : List (Exp Γ .f64)),
      (treeIR d l).evalM m pool ρ = treeP (mul64M m) (f64w wOne) d (l.map fun e => e.evalM m pool ρ)
  | 0, [] => rfl
  | 0, _ :: _ => rfl
  | d + 1, l => by
    have ih := treeIR_evalM m pool ρ d
    simp only [treeIR, treeP, ← List.map_drop, ← List.map_take]
    cases h : l.drop (2 ^ d) with
    | nil => simp only [List.map_nil, ih]
    | cons a r => simp only [List.map_cons, Exp.evalM, ih, List.map_cons]

/-! ## The model -/

/-- The data of an instance: the coefficients of `P`. -/
structure TgWords where
  P : List Nat
  /-- Whether Horner's scheme uses one `fma` per step (`hornerFM`). -/
  fma : Bool := false

/-- The polynomial's Horner scheme of an instance. -/
def hornerW (m : Mode) (W : TgWords) (r : Binary64) : Binary64 :=
  if W.fma then hornerFM m r W.P else hornerM m r W.P

/-- The tiny path. -/
noncomputable def tinyM (m : Mode) (z : Binary64) : Binary64 :=
  add64M m (div64M m (f64w wOne) z) (sub64M m (mul64M m (f64w wA) z) (f64w wG))

/-- `y0 = z - 5/2`, `s = y0 + 1.5·2^52`, `d = y0 - (s - 1.5·2^52)`. -/
noncomputable def redY0 (m : Mode) (z : Binary64) : Binary64 := sub64M m z (f64w w25)
noncomputable def redS (m : Mode) (z : Binary64) : Binary64 := add64M m (redY0 m z) (f64w wSH)
noncomputable def redD (m : Mode) (z : Binary64) : Binary64 :=
  sub64M m (redY0 m z) (sub64M m (redS m z) (f64w wSH))

/-- The low word of `s`. -/
noncomputable def redKW (m : Mode) (z : Binary64) : BitVec 32 :=
  (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (redS m z))).setWidth 32

/-- `t ∈ [-1/2, 1/2)`. -/
noncomputable def redT (m : Mode) (z : Binary64) : Binary64 :=
  if redD m z < f64w wZero then add64M m (redD m z) (f64w wHalf)
  else sub64M m (redD m z) (f64w wHalf)

/-- `k + 64`. -/
noncomputable def redKO (m : Mode) (z : Binary64) : BitVec 32 :=
  if redD m z < f64w wZero then redKW m z + 63#32 else redKW m z + 64#32

/-- The factor `z - j` (`1 ≤ j`), `1` unless `k ≥ j`. -/
noncomputable def facM (m : Mode) (z : Binary64) (ko : BitVec 32) (j : Nat) : Binary64 :=
  if ko.toNat < (BitVec.ofNat 32 (64 + j)).toNat then f64w wOne else sub64M m z (f64w (wInt j))

/-- The factor `z + j`, `1` unless `k ≤ -j - 1`. -/
noncomputable def denM (m : Mode) (z : Binary64) (ko : BitVec 32) (j : Nat) : Binary64 :=
  if ko.toNat < (BitVec.ofNat 32 (64 - j)).toNat then
    (if j = 0 then z else add64M m z (f64w (wInt j)))
  else f64w wOne

/-- The two products: `N` of the factors `1 … nN`, `D` of `0 … nD - 1`, trees of depth `dN`, `dD`. -/
noncomputable def numM (m : Mode) (z : Binary64) (ko : BitVec 32) (nN dN : Nat) : Binary64 :=
  treeP (mul64M m) (f64w wOne) dN ((List.range nN).map fun j => facM m z ko (j + 1))

noncomputable def denPM (m : Mode) (z : Binary64) (ko : BitVec 32) (nD dD : Nat) : Binary64 :=
  treeP (mul64M m) (f64w wOne) dD ((List.range nD).map fun j => denM m z ko j)

/-! The long path's product, one for both signs of `k`, in blocks. With `c = |k| = 8q + r` and
`u = 3 + t = x - k` (exact), it is `P = ∏_{j<c} (b + j)` for `b = u` (`k ≥ 0`, the numerator
`∏_{j<k} (x - j - 1)` reversed) or `b = x` (`k < 0`, the denominator): `q` blocks of 8 factors
`b + 8s + l`, and the last `r` factors reversed, `ρ - (i + 1)` with `ρ = x` or `u`. Each block and
each remainder factor has one test: a few masks instead of one per factor, and one product instead
of two, which keeps the SPMD versions' stack frames small. -/

/-- `k ≥ 0`, from `ko = k + 64`. -/
abbrev kPos (ko : BitVec 32) : Prop := (63#32).toNat < ko.toNat

/-- `|k|`. -/
noncomputable def absK (ko : BitVec 32) : BitVec 32 := if kPos ko then ko - 64#32 else 64#32 - ko

/-- The remainder's factor `ρ - (i + 1)`, `1` unless `i < r`. -/
noncomputable def remM (m : Mode) (ρ : Binary64) (rr : BitVec 32) (i : Nat) : Binary64 :=
  if (BitVec.ofNat 32 i).toNat < rr.toNat then sub64M m ρ (f64w (wInt (i + 1))) else f64w wOne

/-- The block `s`, the factors `b + 8s + l`, `1` unless `8s + 8 ≤ c`. -/
noncomputable def blkM (m : Mode) (b : Binary64) (cc : BitVec 32) (s : Nat) : Binary64 :=
  if (BitVec.ofNat 32 (8 * s + 7)).toNat < cc.toNat then
    treeP (mul64M m) (f64w wOne) 3 ((List.range 8).map fun l => add64M m b (f64w (wInt (8 * s + l))))
  else f64w wOne

/-- The product `P` of the long path (`|k| ≤ 45`). -/
noncomputable def prodBM (m : Mode) (z u : Binary64) (ko : BitVec 32) : Binary64 :=
  treeP (mul64M m) (f64w wOne) 4
    ((List.range 7).map (remM m (if kPos ko then z else u) (absK ko &&& 7#32)) ++
      (List.range 5).map (blkM m (if kPos ko then u else z) (absK ko)))

/-- The general path. -/
noncomputable def genM (m : Mode) (W : TgWords) (z : Binary64) : Binary64 :=
  let ko := redKO m z
  let p := hornerW m W (redT m z)
  if (ko - 59#32).toNat < (9#32).toNat then
    div64M m (mul64M m p (numM m z ko 3 2)) (denPM m z ko 5 3)
  else
    let P := prodBM m z (add64M m (redT m z) (f64w (wInt 3))) ko
    div64M m (mul64M m p (if kPos ko then P else f64w wOne)) (if kPos ko then f64w wOne else P)

/-- The binary32 of a word. -/
abbrev ofW (w : BitVec 32) : Binary32 := ExecFloat.Binary.ofNatBits w.toNat

/-- The kernel on `ax = bits(x) & 0x7fffffff`, `z = (double)x`. -/
noncomputable def kerM (m : Mode) (W : TgWords) (ax : BitVec 32) (z : Binary64) : Binary64 :=
  if ax.toNat < (BitVec.ofNat 32 wSmall).toNat then tinyM m z else genM m W z

/-- The path of `x < -42.5`: `±2^-160`, negative where `⌊|x|⌋` is even (bit `150 - be` of `ax`,
`be` the biased exponent). -/
noncomputable def negTinyM (ax : BitVec 32) : Binary64 :=
  if ((ax >>> ((yShift ax).toNat % 32)) &&& 1#32) = 1#32 then f64w wTiny else f64w wMTiny

/-- The path of `x = ±2^-e`, `41 ≤ e ≤ 128`. -/
noncomputable def pow2M (m : Mode) (ux : BitVec 32) (z : Binary64) : Binary64 :=
  mul64M m (div64M m (f64w wOne) z)
    (if ux.toNat < (0x80000000#32).toNat then f64w wDn else f64w wUp)

/-- Whether the path is the kernel's: `x < 0x1.18522p5`, `x ≥ -42.5`, and below `2^-40` neither
`|x| ≤ 2^-128` nor a power of two (a zero significand field, or the subnormal `2^-127`). -/
def onKer (ux : BitVec 32) : Bool :=
  let ax := ux &&& 0x7fffffff#32
  if (if ux.toNat < (0x80000000#32).toNat then decide (ax.toNat < (BitVec.ofNat 32 wXHI).toNat)
      else decide (ax.toNat < (BitVec.ofNat 32 (wNeg + 1)).toNat)) then
    (if ax.toNat < (BitVec.ofNat 32 wPow2).toNat then
      (if ax.toNat < (0x00200001#32).toNat then false
       else if (ax &&& 0x7fffff#32) = 0#32 then false
       else if ax = 0x00400000#32 then false else true)
    else true)
  else false

/-- The other paths: `2^200` from `0x1.18522p5` on and for `0 < x < 2^-128`, `-2^200` for
`-2^-128 < x < 0`, `±2^-160` below `-42.5`, and `pow2M` for the powers of two (`±2^-128`
included). -/
noncomputable def otherM (m : Mode) (ux : BitVec 32) : Binary64 :=
  let ax := ux &&& 0x7fffffff#32
  let z := extM m (ofW ux)
  if ux.toNat < (0x80000000#32).toNat then
    (if ax.toNat < (BitVec.ofNat 32 wXHI).toNat then
      (if ax.toNat < (0x00200000#32).toNat then f64w wHuge else pow2M m ux z)
    else f64w wHuge)
  else if (BitVec.ofNat 32 wNeg).toNat < ax.toNat then negTinyM ax
  else if ax.toNat < (0x00200000#32).toNat then f64w wNHuge else pow2M m ux z

/-- The finite nonzero non-pole inputs, before the exceptions and the rounding: the binary64 to
round. -/
noncomputable def coreM (m : Mode) (W : TgWords) (ux : BitVec 32) : Binary64 :=
  if onKer ux then kerM m W (ux &&& 0x7fffffff#32) (extM m (ofW ux)) else otherM m ux

/-- Whether the word `ux` is a negative integer (or `-∞`, or a negative NaN). -/
noncomputable def negInt (ux : BitVec 32) : Bool :=
  if (0x7fffffff#32).toNat < ux.toNat then yIntW (ux &&& 0x7fffffff#32) else false

/-- The specials, around the result `r` of the finite nonzero non-poles. -/
noncomputable def endsF (ux : BitVec 32) (r : Binary32) : Binary32 :=
  if (ux &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    if (ux &&& 0x7fffffff#32) = 0#32 then
      (if ux = 0#32 then ofW 0x7f800000#32 else ofW 0xff800000#32)
    else if negInt ux = true then ofW 0x7fc00000#32 else r
  else if ux = 0x7f800000#32 then ofW 0x7f800000#32 else ofW 0x7fc00000#32

/-- The model of `mathri_tgammaf_cr` in the mode `m`. -/
noncomputable def tgCRF (m : Mode) (W : TgWords) (X : List (Nat × Nat)) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  cpExc m X ux (endsF ux (rndM m (coreM m W ux)))

/-- The model of `mathri_tgammaf_p0` in the mode `m`. -/
noncomputable def tgP0F (m : Mode) (W : TgWords) (x : Binary32) : Binary32 :=
  let ux := BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)
  endsF ux (if onKer ux then F32.rndBF m (kerM m W (ux &&& 0x7fffffff#32) (extM m (ofW ux)))
    else rndM m (otherM m ux))

end Mathri.Tgamma
