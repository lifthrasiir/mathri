/-
The binary64 `erfc` as MathriIR programs and their Lean models in the rounding mode `m`. No FMA:
the same programs serve both ladders. On `x`, `ax` the word of `|x|`:

    |x| < 2^-30:            p = c1h·x,  H = 1 - p,  L = (1 - H) - p                (`c64Tiny`)
    2^-30 ≤ |x| < 7/16,
    -95/16 < x ≤ -7/16:     erf x as `s + l` (`Mathri.Erf.e64KerM`),
                            H = 1 - s,  L = ((1 - H) - s) - l                       (`c64Small`)
    7/16 ≤ x < 27.25:       erfc x = 2^-K·E·P                                       (`c64BigM`)
        xh = x with 26 bits,  xl = x - xh,  Xh = xh·xh (exact),  Xl = (xh + xh)·xl + xl·xl
        sh = Xh·INV + SH,  kf = sh - SH,  n = word(sh) - word(SH)       n ≈ 256·Xh/log 2
        z = ((kf·L1 - Xh) + kf·L2) - Xl                                 z ≈ n·log 2/256 - x²
        w = z + z²·(1/2 + z·(C3 + z·(C4 + z·C5)))                       w ≈ e^z - 1
        j = n mod 256,  K = n / 256,  th + tl = 2^(-j/256),  u = th·w + tl·(1 + w)
        Ph + Pl = erfcx x, the cell `(ax >> 48) - 0x3fdc` (`Mathri.F64.hddM`)
        A = th·hi(Ph), B = th·(Ph - hi(Ph)) (exact),  S = A + B,
        L = ((A - S) + B) + (th·Pl + u·(Ph + Pl))
        r = S + L (round-to-nearest), fixDD(S, L) (directed)
        result r·2^(600-K)·2^-600: exact for a normal result, two roundings for a subnormal one
    27.25 ≤ x:              +0;     x ≤ -95/16:  2
    +∞ → +0, -∞ → 2, NaN → NaN

The pair `(H, L)` ends as `H + L` (round-to-nearest) or `Mathri.F64.fixDD m H L` (the directed
modes, `Mathri.Erf.e64Fin`).
-/
module

public import Mathri.F64.HornerDD
public import Mathri.F64.ModeDD
public import Mathri.Erfc.F64.Words
public import Mathri.Erf.F64.P0.Spec

@[expose] public section

namespace Mathri.Erfc

open Mathri.IR Mathri.F64 FloatLib.Floats
open Mathri.Erf (E64Words e64KerM e64KerIR e64FinIR e64Fin erfTab hornerTIR hornerTIR_evalM tailM)
open Mathri.Exp10m1 (hornerM hornerIR hornerIR_evalM)

/-! ## Constants -/

/-- `7/16`, `27.25` and `26` as word magnitudes. -/
def w716 : Nat := 0x3fdc000000000000
def wZero : Nat := 0x403b400000000000
def wAlt : Nat := 0x403a000000000000

/-- `1/(2 log 2)`, `1.5·2^43` (the shifter of `Mathri.Exp2.grid_red`), `2 log 2` as `L1 + L2`
(`L1` of 34 bits), and `1/6`, `1/24`, `1/120`, `1/2`. -/
def wInv : Nat := 0x3fe71547652b82fe
def wSH : Nat := 0x42a8000000000000
def wL1 : Nat := 0x3ff62e42fef80000
def wL2 : Nat := 0x3dc1cf79abc9e3b4
def wC3 : Nat := 0x3fc5555555555555
def wC4 : Nat := 0x3fa5555555555555
def wC5 : Nat := 0x3f81111111111111
def wHalf : Nat := 0x3fe0000000000000

/-- `1`, `2`, `2^-600`, `2/√π` rounded to nearest. -/
def wOne64 : Nat := 0x3ff0000000000000
def wTwo : Nat := 0x4000000000000000
def wM600 : Nat := 0x1a70000000000000
def wC1H : Nat := 0x3ff20dd750429b6d

/-- The coefficients of `e^z - 1 - z` over `z²`. -/
def expCs : List Nat := [wHalf, wC3, wC4, wC5]

/-! ## The models -/

/-- `x² = Xh + Xl`: `xh` the upper 26 bits of `x`, `Xh = xh·xh` exact. -/
noncomputable def c64Sq (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let xh := NoFma.hi x 27
  let xl := sub64M m x xh
  (mul64M m xh xh, add64M m (mul64M m (add64M m xh xh) xl) (mul64M m xl xl))

/-- The reduction: `n ≈ 256·Xh/log 2` (the low 51 bits of the word of `sh`), `kf = n/512`, and
`z ≈ kf·2 log 2 - (Xh + Xl) = n·log 2/256 - x²`. -/
noncomputable def c64Sh (m : Mode) (Xh : Binary64) : Binary64 :=
  add64M m (mul64M m Xh (f64w wInv)) (f64w wSH)

noncomputable def c64Z (m : Mode) (kf Xh Xl : Binary64) : Binary64 :=
  sub64M m (add64M m (sub64M m (mul64M m kf (f64w wL1)) Xh) (mul64M m kf (f64w wL2))) Xl

/-- `w ≈ e^z - 1`. -/
noncomputable def c64W (m : Mode) (z : Binary64) : Binary64 :=
  add64M m z (mul64M m (mul64M m z z) (hornerM m z expCs))

/-- `u ≈ (th + tl)·(1 + w) - th`. -/
noncomputable def c64U (m : Mode) (th tl w : Binary64) : Binary64 :=
  add64M m (mul64M m th w) (mul64M m tl (add64M m (f64w wOne64) w))

/-- The cell of `ax`: `(ax >> 48) - 0x3fdc`, 16 cells a binade from `7/16`. -/
def c64Idx (ax : BitVec 64) : BitVec 32 := ((ax >>> 48) - 0x3fdc#64).setWidth 32

/-- A coefficient of the cell `i`. -/
def c64Co (W : C64Words) (k : Nat) (i : BitVec 32) : Binary64 := f64w (erfTab (W.T.getD k []) i)

/-- `erfcx a` as `Ph + Pl`, on the cell of `ax`. -/
noncomputable def c64CellM (m : Mode) (W : C64Words) (ax : BitVec 64) : Binary64 × Binary64 :=
  let i := c64Idx ax
  let z := sub64M m (f64w ax.toNat) (f64w (erfTab W.C i))
  hddM m (c64Co W 0 i) (c64Co W 1 i) (c64Co W 2 i) z
    (add64M m (c64Co W 3 i) (mul64M m z (hornerM m z ((W.T.drop 4).map fun T => erfTab T i))))

/-- `(th + u)·(Ph + Pl)` as `S + L`. -/
noncomputable def c64Comb (m : Mode) (th u Ph Pl : Binary64) : Binary64 × Binary64 :=
  let P1 := NoFma.hi Ph 26
  let A := mul64M m th P1
  let B := mul64M m th (sub64M m Ph P1)
  let S := add64M m A B
  (S, add64M m (add64M m (sub64M m A S) B) (add64M m (mul64M m th Pl) (mul64M m u (add64M m Ph Pl))))

/-- The table index `j = n mod 256`. -/
def c64J (n : BitVec 64) : BitVec 32 := (n &&& 255#64).setWidth 32

/-- The big path's `(n, S, L)`: `erfc x ≈ 2^-(n/256)·(S + L)`. -/
noncomputable def c64BigM (m : Mode) (W : C64Words) (x : Binary64) (ax : BitVec 64) :
    BitVec 64 × Binary64 × Binary64 :=
  let XX := c64Sq m x
  let sh := c64Sh m XX.1
  let kf := sub64M m sh (f64w wSH)
  let n := bits64 sh &&& 0x7ffffffffffff#64
  let z := c64Z m kf XX.1 XX.2
  let w := c64W m z
  let th := f64w (erfTab W.H (c64J n))
  let tl := f64w (erfTab W.L (c64J n))
  let u := c64U m th tl w
  let P := c64CellM m W ax
  (n, c64Comb m th u P.1 P.2)

/-- `r·2^-K`, as `(r·2^(600-K))·2^-600`. -/
noncomputable def c64Scale (m : Mode) (K : BitVec 64) (r : Binary64) : Binary64 :=
  mul64M m (mul64M m r (f64w ((1623#64 - K) <<< 52).toNat)) (f64w wM600)

/-- The last step of the big path: `S + L` or `fixDD`, then the scaling. In round-to-nearest a
subnormal result takes two roundings, still within an ulp. -/
noncomputable def c64BigFin (dir : Bool) (m : Mode) (K : BitVec 64) (S L : Binary64) : Binary64 :=
  c64Scale m K (e64Fin dir m S L)

/-- The big path. -/
noncomputable def c64BigF (dir : Bool) (m : Mode) (W : C64Words) (x : Binary64) (ax : BitVec 64) :
    Binary64 :=
  let B := c64BigM m W x ax
  c64BigFin dir m (B.1 >>> 8) B.2.1 B.2.2

/-- `1 - erf x` for `|x| < 2^-30`, as a pair. -/
noncomputable def c64Tiny (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  let p := mul64M m (f64w wC1H) x
  let H := sub64M m (f64w wOne64) p
  (H, sub64M m (sub64M m (f64w wOne64) H) p)

/-- `1 - erf x` from erf's kernel, as a pair. -/
noncomputable def c64Small (m : Mode) (Wf : E64Words) (x : Binary64) : Binary64 × Binary64 :=
  let p := e64KerM m Wf x
  let H := sub64M m (f64w wOne64) p.1
  (H, sub64M m (sub64M m (sub64M m (f64w wOne64) H) p.1) p.2)

/-- `1 - erf x` below `|x| < 95/16`. -/
noncomputable def c64SmallF (dir : Bool) (m : Mode) (Wf : E64Words) (x : Binary64) (ax : BitVec 64) :
    Binary64 :=
  if ax.toNat < Erf.wTiny64 then e64Fin dir m (c64Tiny m x).1 (c64Tiny m x).2
  else e64Fin dir m (c64Small m Wf x).1 (c64Small m Wf x).2

/-- The program. -/
noncomputable def c64F (dir : Bool) (m : Mode) (Wf : E64Words) (W : C64Words) (x : Binary64) :
    Binary64 :=
  let ux := bits64 x
  let ax := ux &&& 0x7fffffffffffffff#64
  if ax.toNat < 0x7ff0000000000000 then
    if ux.toNat < 0x8000000000000000 then
      if ax.toNat < w716 then c64SmallF dir m Wf x ax
      else if ax.toNat < wZero then c64BigF dir m W x ax
      else f64w 0
    else if ax.toNat < Erf.wBig64 then c64SmallF dir m Wf x ax else f64w wTwo
  else if ax.toNat = 0x7ff0000000000000 then
    (if ux.toNat < 0x8000000000000000 then f64w 0 else f64w wTwo)
  else f64w Erf.eNaN64

/-! ## The programs -/

section
variable {Γ : List Ty}

/-- The cell, in the context `[ax, …]`. -/
def c64CellIR (W : C64Words) : Exp (.u64 :: Γ) (.tup [.f64, .f64]) :=
  -- i: [i, ax, …]
  .note (.rem "erfcx(a) = Ph + Pl on the cell of a = |x|: i = (ax >> 48) - 0x3fdc (16 cells a binade\nfrom 7/16), z = a - center, a double-double head and a polynomial tail r.") <|
  .let_ "i" (.trunc (.isub (.shr (v# 0) 48) (.word 0x3fdc#64))) <|
  -- z: [z, i, ax, …]
  .let_ "z" (.sub64 (.ofBits64 (v# 1)) (.ofBits64 (.table "" W.C (v# 0)))) <|
  -- c0h: [c0h, z, i, …]
  .let_ "c0h" (.ofBits64 (.table "" (W.T.getD 0 []) (v# 1))) <|
  -- c0l: [c0l, c0h, z, i, …]
  .let_ "c0l" (.ofBits64 (.table "" (W.T.getD 1 []) (v# 2))) <|
  -- c1h: [c1h, c0l, c0h, z, i, …]
  .let_ "c1h" (.ofBits64 (.table "" (W.T.getD 2 []) (v# 3))) <|
  -- z: [z, c1h, c0l, c0h, z, i, …]
  .let_ "z" (v# 3) <|
  -- r: [r, z, c1h, c0l, c0h, z, i, …]
  .let_ "r" (.add64 (.ofBits64 (.table "" (W.T.getD 3 []) (v# 5)))
    (.mul64 (v# 0) (hornerTIR (v# 0) (v# 5) (W.T.drop 4))))
  hddIR

/-- The last step of the big path, in the context `[f1, K, L, S, …]`. -/
def c64BigFinIR (dir : Bool) : Exp (.f64 :: .u64 :: .f64 :: .f64 :: Γ) .f64 :=
  .mul64 (.mul64 (.let_ "s" (v# 3) (.let_ "l" (v# 3) (e64FinIR dir))) (v# 0)) (.f64 wM600)

/-- The big path, in the context `[ax, ux, x, …]`. -/
def c64BigIR (dir : Bool) (W : C64Words) : Exp (.u64 :: .u64 :: .f64 :: Γ) .f64 :=
  -- xh: [xh, ax, ux, x, …]
  .note (.rem "erfc(x) = exp(-x^2)*erfcx(x) for 7/16 <= x < 27.25.\nx^2 = Xh + Xl, xh being x with 26 bits, so that Xh = xh*xh is exact.") <|
  .let_ "xh" (NoFma.hiIR (v# 2) 27) <|
  -- xl: [xl, xh, ax, ux, x, …]
  .let_ "xl" (.sub64 (v# 3) (v# 0)) <|
  -- Xh: [Xh, xl, xh, …]
  .let_ "Xh" (.mul64 (v# 1) (v# 1)) <|
  -- Xl: [Xl, Xh, xl, xh, …]
  .let_ "Xl" (.add64 (.mul64 (.add64 (v# 2) (v# 2)) (v# 1)) (.mul64 (v# 1) (v# 1))) <|
  -- sh: [sh, Xl, Xh, …]
  .note (.rem "\nReduction: n ~ 256*x^2/ln 2 is in the low bits of sh, kf = n/512,\nz ~ n*ln 2/256 - x^2 with ln 2 in two parts, w ~ exp(z) - 1.") <|
  .let_ "sh" (.add64 (.mul64 (v# 1) (.f64 wInv)) (.f64 wSH)) <|
  -- kf: [kf, sh, Xl, Xh, …]
  .let_ "kf" (.sub64 (v# 0) (.f64 wSH)) <|
  -- n: [n, kf, sh, Xl, Xh, …]
  .let_ "n" (.and (.bits64 (v# 1)) (.word 0x7ffffffffffff#64)) <|
  -- z: [z, n, kf, sh, Xl, Xh, …]
  .let_ "z" (.sub64 (.add64 (.sub64 (.mul64 (v# 1) (.f64 wL1)) (v# 4)) (.mul64 (v# 1) (.f64 wL2)))
    (v# 3)) <|
  -- w: [w, z, n, …]
  .let_ "w" (.add64 (v# 0) (.mul64 (.mul64 (v# 0) (v# 0)) (hornerIR (v# 0) expCs))) <|
  -- j: [j, w, z, n, …]
  .note (.rem "\nTable: th + tl = 2^(-j/256), j = n mod 256; u ~ (th + tl)*(1 + w) - th.") <|
  .let_ "j" (.trunc (.and (v# 2) (.word 255#64))) <|
  -- th: [th, j, w, z, n, …], tl: [tl, th, j, w, z, n, …]
  .let_ "th" (.ofBits64 (.table "" W.H (v# 0))) <|
  .let_ "tl" (.ofBits64 (.table "" W.L (v# 1))) <|
  -- u: [u, tl, th, j, w, z, n, kf, sh, Xl, Xh, xl, xh, ax, ux, x, …]
  .let_ "u" (.add64 (.mul64 (v# 1) (v# 3)) (.mul64 (v# 0) (.add64 (.f64 wOne64) (v# 3)))) <|
  -- [Pl, Ph, u, tl, th, j, w, z, n, …]
  .unpack (names := ["Ph", "Pl"]) (.let_ "ax" (v# 13) (c64CellIR W)) <|
  -- P1: [P1, Pl, Ph, u, tl, th, …]
  .note (.rem "\n(th + u)*(Ph + Pl) as S + L, with P1 the upper half of Ph.") <|
  .let_ "P1" (NoFma.hiIR (v# 1) 26) <|
  -- A: [A, P1, Pl, Ph, u, tl, th, …]
  .let_ "A" (.mul64 (v# 5) (v# 0)) <|
  -- B: [B, A, P1, Pl, Ph, u, tl, th, …]
  .let_ "B" (.mul64 (v# 6) (.sub64 (v# 3) (v# 1))) <|
  -- S: [S, B, A, P1, Pl, Ph, u, tl, th, j, w, z, n, …]
  .let_ "S" (.add64 (v# 1) (v# 0)) <|
  -- L: [L, S, B, A, P1, Pl, Ph, u, tl, th, j, w, z, n, …]
  .let_ "L" (.add64 (.add64 (.sub64 (v# 2) (v# 0)) (v# 1))
    (.add64 (.mul64 (v# 8) (v# 4)) (.mul64 (v# 6) (.add64 (v# 5) (v# 4))))) <|
  -- K: [K, L, S, …]
  .note (.rem "\nThe result is 2^-K*(S + L), K = n / 256: scaled by 2^(600-K), then 2^-600 (exact when\nnormal).") <|
  .let_ "K" (.shr (v# 13) 8) <|
  -- f1: [f1, K, L, S, …]
  .let_ "scale" (.ofBits64 (.shl (.isub (.word 1623#64) (v# 0)) 52)) <|
  c64BigFinIR dir

/-- `1 - erf x`, in the context `[ax, ux, x, …]`. -/
def c64SmallIR (dir : Bool) (Wf : E64Words) : Exp (.u64 :: .u64 :: .f64 :: Γ) .f64 :=
  .ite (.ult (v# 0) (.word (BitVec.ofNat 64 Erf.wTiny64)))
    -- p: [p, ax, ux, x, …], H: [H, p, …], L: [L, H, p, …]
    (.note (.rem "1 - erf(x) for |x| < 2^-30: erf(x) ~ p = c1h*x; H + L = 1 - p.") <|
    (.let_ "p" (.mul64 (.f64 wC1H) (v# 2)) <| .let_ "H" (.sub64 (.f64 wOne64) (v# 0)) <|
      .let_ "L" (.sub64 (.sub64 (.f64 wOne64) (v# 0)) (v# 1)) <| e64FinIR dir))
    -- [l, s, ax, ux, x, …], H: [H, l, s, …], L: [L, H, l, s, …]
    (.note (.rem "else erf(x) = s + l from the kernel of erf_p0, and H + L = 1 - s - l") <|
    (.unpack (names := ["s", "l"]) (e64KerIR Wf) <| .let_ "H" (.sub64 (.f64 wOne64) (v# 1)) <|
      .let_ "L" (.sub64 (.sub64 (.sub64 (.f64 wOne64) (v# 0)) (v# 2)) (v# 1)) <| e64FinIR dir))

end

/-- The program. -/
def c64IR (dir : Bool) (Wf : E64Words) (W : C64Words) : Exp [.f64] .f64 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "erfc(x). ux = bits of x, ax = bits of |x|.") <|
  .let_ "ux" (.bits64 (v# 0)) <|
  .let_ "ax" (.and (v# 0) (.word 0x7fffffffffffffff#64)) <|
  .ite (.ult (v# 0) (.word 0x7ff0000000000000#64))
    (.ite (.ult (v# 1) (.word 0x8000000000000000#64))
      (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 w716))) (c64SmallIR dir Wf)
        (.note (.rem "7/16 <= x < 27.25: the product form; x >= 27.25: +0")
          (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 wZero))) (c64BigIR dir W) (.f64 0))))
      (.note (.rem "x < 0: 1 - erf(x) down to -95/16, then 2")
        (.ite (.ult (v# 0) (.word (BitVec.ofNat 64 Erf.wBig64))) (c64SmallIR dir Wf) (.f64 wTwo))))
    (.note (.rem "+inf gives +0, -inf gives 2, NaN gives NaN")
    (.ite (.eq (v# 0) (.word 0x7ff0000000000000#64))
      (.ite (.ult (v# 1) (.word 0x8000000000000000#64)) (.f64 0) (.f64 wTwo))
      (.ofBits64 (.word 0x7ff8000000000000#64))))

/-! ## The programs compute the models -/

section
variable (m : Mode) (pool : Nat → Binary32) {Γ : List Ty}

theorem c64CellIR_evalM (W : C64Words) (ax : BitVec 64) (ρ : Env Γ) :
    (c64CellIR W).evalM m pool (.cons ax ρ) =
      ((c64CellM m W ax).1, (c64CellM m W ax).2, ()) := by
  simp only [c64CellIR, Exp.evalM, Env.get, hornerTIR_evalM, hddIR_evalM]
  rfl

end

end Mathri.Erfc
