/-
The middle path of the binary64 `lgamma` (`-17.5 < x < 8.5`), as a Lean model in round-to-nearest
(`lgMid nf L x`, `nf`: no FMA):

    n = RN(x + 1.5·2^52) - 1.5·2^52,  t = x - n   (exact)
    the zero cell of the index 2·(n + 17) + [x < n] when |x - ch| ≤ ρ (`zCellAt`), else:
    (gh, gl) = Fast2Sum of the cell L1(t) ≈ log Γ(1 + t) (`lgGc`; `(0, 0)` at `t = 0`)
    Π = (x - 1)·…·(x - (n - 1)) for n ≥ 1, t·x·(x + 1)·…·(x + (-n - 1)) for n ≤ 0, as a
        double-double (ph, pl) (`Mathri.Tgamma.ddChain`, 7 or 17 slots)
    (Lh, Ll) = log |ph| (`lnK`; `(0, 0)` at `|ph| = 1`),  w = Ll + pl/ph
    (S, e) = Fast2Sum(σ·Lh, gh),  result = S + (e + (gl + σ·w)),  σ = +1 for n ≥ 1, -1 else.

`log |Γ(x)| = log Γ(1 + t) + σ·log |Π|`. Each Fast2Sum puts the larger of its two terms first
(`f2sS`), so that no order of magnitudes is assumed.
-/
module

public import Mathri.Lgamma.F64.LnK
public import Mathri.Lgamma.F64.Tiny
public import Mathri.Lgamma.F64.L1
public import Mathri.Lgamma.F64.ZOk
public import Mathri.Tgamma.F64.MidFn

@[expose] public section

namespace Mathri.Lgamma

open Mathri.IR Mathri.F64 Mathri.Tgamma FloatLib.Floats
open Mathri.Log2 (L64Words)

/-- The words of the slots: `k + 1` and the threshold `k + 3/2` (`n > k + 3/2`) for `n ≥ 1`,
`k < 7`; `-k` and the threshold `-1/2 - k` (`n < -1/2 - k`) for `n ≤ 0`, `k < 17`. -/
def mfPC : List ℕ := [0x3ff0000000000000, 0x4000000000000000, 0x4008000000000000,
  0x4010000000000000, 0x4014000000000000, 0x4018000000000000, 0x401c000000000000]
def mfPA : List ℕ := [0x3ff8000000000000, 0x4004000000000000, 0x400c000000000000,
  0x4012000000000000, 0x4016000000000000, 0x401a000000000000, 0x401e000000000000]
def mfNC : List ℕ := [0x0000000000000000, 0xbff0000000000000, 0xc000000000000000,
  0xc008000000000000, 0xc010000000000000, 0xc014000000000000, 0xc018000000000000,
  0xc01c000000000000, 0xc020000000000000, 0xc022000000000000, 0xc024000000000000,
  0xc026000000000000, 0xc028000000000000, 0xc02a000000000000, 0xc02c000000000000,
  0xc02e000000000000, 0xc030000000000000]
def mfNA : List ℕ := [0xbfe0000000000000, 0xbff8000000000000, 0xc004000000000000,
  0xc00c000000000000, 0xc012000000000000, 0xc016000000000000, 0xc01a000000000000,
  0xc01e000000000000, 0xc021000000000000, 0xc023000000000000, 0xc025000000000000,
  0xc027000000000000, 0xc029000000000000, 0xc02b000000000000, 0xc02d000000000000,
  0xc02f000000000000, 0xc030800000000000]

/-- The slot `k` for `n ≥ 1`: `x - (k + 1)` when `k + 1 < n`, else `1`. -/
noncomputable def lgFacP (x r : Binary64) (k : ℕ) : Binary64 :=
  if decide (f64w (mfPA.getD k 0) < r) then x - f64w (mfPC.getD k 0) else f64w Tgamma.wOne64

/-- The slot `k` for `n ≤ 0`: `x + k` when `k < -n`, else `1`. -/
noncomputable def lgFacN (x r : Binary64) (k : ℕ) : Binary64 :=
  if decide (r < f64w (mfNA.getD k 0)) then x - f64w (mfNC.getD k 0) else f64w Tgamma.wOne64

/-- `n ≥ 1`. -/
noncomputable def lgPosB (x : Binary64) : Bool := decide (f64w Tgamma.wHalf64 < tgR x)

/-- `Π` as a double-double. -/
noncomputable def lgPi (nf : Bool) (x : Binary64) : Binary64 × Binary64 :=
  if lgPosB x then ddChain nf (f64w Tgamma.wOne64, f64w 0) ((List.range 7).map (lgFacP x (tgR x)))
  else ddChain nf (tgTt x, f64w 0) ((List.range 17).map (lgFacN x (tgR x)))

/-- Fast2Sum with the larger term first: `(RN(a + b), a + b - RN(a + b))`. -/
noncomputable def f2sS (a b : Binary64) : Binary64 × Binary64 :=
  let sw := decide (absX a < absX b)
  let big := if sw then b else a
  let sm := if sw then a else b
  let s := big + sm
  (s, (big - s) + sm)

/-- `log a` in double-double for a finite `a > 0`, `(0, 0)` at `a = 1`. -/
noncomputable def lnS (nf : Bool) (L : L64Words) (a : Binary64) : Binary64 × Binary64 :=
  if decide (a < f64w Tgamma.wOne64) then lnK nf L a
  else if decide (f64w Tgamma.wOne64 < a) then lnK nf L a else (f64w 0, f64w 0)

/-- `2^-60`. -/
def wT60 : Nat := 0x3c30000000000000

/-- The cell at `t`, `(0, 0)` at `t = 0` (`x` a positive integer). -/
noncomputable def lgGz (t : Binary64) : Binary64 × Binary64 :=
  if decide (absX t < f64w wT60) then (f64w 0, f64w 0) else lgGc t

/-- **The middle path outside the zero cells.** -/
noncomputable def lgMidG (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 :=
  let g := lgGz (tgTt x)
  let gn := f2sS g.1 g.2
  let p := lgPi nf x
  let lk := lnS nf L (absX p.1)
  let w := lk.2 + p.2 / p.1
  let A := if lgPosB x then lk.1 else -lk.1
  let sw := if lgPosB x then w else -w
  let S := f2sS A gn.1
  S.1 + (S.2 + (gn.2 + sw))

/-- The index of the zero cell of `x`. -/
noncomputable def lgMidI (x : Binary64) : BitVec 32 := lgZIdx (x + f64w wMagic) (decide (x < tgR x))

/-- **The middle path.** -/
noncomputable def lgMid (nf : Bool) (L : L64Words) (x : Binary64) : Binary64 :=
  if decide (zCo 2 (lgMidI x) < absX (x - zCo 0 (lgMidI x))) then lgMidG nf L x
  else zCellAt nf x (lgMidI x)

end Mathri.Lgamma
