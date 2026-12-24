/-
The double-double kernels of the fast paths of the correctly rounded binary64 `tgamma` and
`lgamma`, as Lean models in round-to-nearest (`nf`: no FMA, products by Dekker's algorithm,
`Mathri.Pow.pdTP`, `pdMA`). A double-double is a pair `(h, l)` standing for `h + l`; the
operations are in `Mathri.Lgamma.F64.CR.FastDD`.

* `cell4 ws z`: a cell of `Mathri.Lgamma.F64.CR.FastData` at `z` (`|z| ≤ 1/2`): Horner's scheme in
  binary64 on `c₁₂ … c₄`, then four double-double steps on `c₃ … c₀`;
* `lnDD a`: `log (a.1 + a.2)`: `a.1 = 2^e·m`, `R` from the top 8 bits of `m`, `1 + w = m·R` exactly
  as a double-double (`|w| < 2^-9`), `log(1 + w) = w - w²/2 + w³·Q(w)` (`Q` to `w⁸`), plus
  `-log R` (table, double-double) and `e·log 2` (`log 2` split at 42 bits);
* `expDD L`: `e^(L.1 + L.2) = 2^ie·T·e^r`: `N = round(L.1·4096/log 2)`, `r = L - N·log 2/4096`
  (`|r| < 2^-13`; `N·ecH` exact, `N·ecL` a TwoProduct), `T = T0[j/64]·T1[j mod 64]` the
  double-double tables of `exp2` (`Mathri.Exp2.F64.Data.W`), `e^r = 1 + r + r²·q(r)` (`q` to `r⁵`);
* `stirDD y ly`: Stirling's `log Γ(y)` for `8.5 ≤ y < 2^52` from `ly ≈ log y`:
  `(y - 1/2)·ly - y + log(2π)/2 + r·(s₁ + q·S(q))`, `r = 1/y` (double-double), `q = r²`,
  16 terms.

The bounds: `cell4_spec` (`FastHorn`), `lnDD_spec` (`FastLn`), `expDD_spec` (`FastExp`),
`stirDD_spec` (`FastStirK`).
-/
module

public import Mathri.Lgamma.F64.CR.FastData
public import Mathri.Lgamma.F64.CR.FastDD
public import Mathri.Tgamma.F64.Chain
public import Mathri.Tgamma.F64.Div
public import Mathri.Exp2.F64.Data
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats
open Mathri.Lgamma.F64.CR.FastData

/-- A cell `[c0h, c0l, …, c3h, c3l, c4, …]` at `z`. -/
def cell4 (nf : Bool) (ws : List Nat) (z : Binary64) : Binary64 × Binary64 :=
  let c (j : Nat) : Binary64 × Binary64 := (fw (ws.getD (2 * j) 0), fw (ws.getD (2 * j + 1) 0))
  let p := hornD nf z ((ws.drop 8).map fw)
  let s3 := ddAddD (c 3) (z * p)
  let s2 := ddAdd (c 2) (ddMulD nf s3 z)
  let s1 := ddAdd (c 1) (ddMulD nf s2 z)
  ddAdd (c 0) (ddMulD nf s1 z)

/-- The row `i` of a table of cells, `17` words (zeros past the table). -/
def row17 (T : List (List Nat)) (i : ℕ) : List Nat :=
  (List.range 17).map fun j => (T.getD i []).getD j 0

theorem row17_lgC {i : ℕ} (h : i < 33) : row17 lgC i = lgC.getD i [] := by
  have a : ∀ i < 33, row17 lgC i = lgC.getD i [] := by decide +kernel
  exact a i h

theorem row17_tgC {i : ℕ} (h : i < 33) : row17 tgC i = tgC.getD i [] := by
  have a : ∀ i < 33, row17 tgC i = tgC.getD i [] := by decide +kernel
  exact a i h

/-- The constant `j` of `fc`. -/
def fcw (j : Nat) : Binary64 := fw (fc.getD j 0)

/-- `log (a.1 + a.2)` for a positive normal `a.1`, `|a.2| ≤ 2^-50·a.1`. -/
def lnDD (nf : Bool) (a : Binary64 × Binary64) : Binary64 × Binary64 :=
  let w := ExecFloat.Binary.toNatBits a.1
  let i := w / 2 ^ 44 % 256
  let m := fw (w % 2 ^ 52 + 0x3ff0000000000000)
  let ml := a.2 * (m / a.1)
  let R := fw (lnR.getD i 0)
  let p := m * R
  let wd := f2s (p - fw 0x3ff0000000000000) (pdMA nf ml R (pdTP nf m R p))
  let W := wd.1
  -- Q(w) = 1/3 - w/4 + … + w^8/11
  let q := hornD nf W ((List.range 9).map fun k =>
    fw (fc.getD (26 + k) 0))
  let w2 := (W * W, pdTP nf W W (W * W))
  let half : Binary64 := fw 0x3fe0000000000000
  let s1 := ddAddD wd (-(half * w2.1))
  let s := ddAddD s1 (pdMA nf (w2.1 * W) q (-(half * w2.2)) - W * wd.2)
  let r := ddAdd (fw (lnTh.getD i 0), fw (lnTl.getD i 0)) s
  -- e = biased exponent - 1023, exactly: (2^52 + biased) - 2^52 - 1023
  let ef : Binary64 := (fw (0x4330000000000000 + w / 2 ^ 52 % 2048) - fw 0x4330000000000000) -
    fw 0x408ff80000000000
  ddAdd (f2s (ef * fcw 0) (ef * fcw 1)) r

/-- `e^(L.1 + L.2) = 2^ie·(h + l)`: `((h, l), ie)`, for `|L.1| < 745`. -/
def expDD (nf : Bool) (L : Binary64 × Binary64) : (Binary64 × Binary64) × Int :=
  let c52 : Binary64 := fw 0x4338000000000000
  let tN := L.1 * fcw 5 + c52
  let N := tN - c52
  -- tN = 1.5·2^52 + N: its low 52 bits are 2^51 + N
  let n : Int := (ExecFloat.Binary.toNatBits tN % 2 ^ 52 : Nat) - (2 ^ 51 : Int)
  let rh := pdMA nf (-N) (fcw 2) L.1
  let pc := (N * fcw 3, pdTP nf N (fcw 3) (N * fcw 3))
  let r0 := t2s rh (-pc.1)
  let r := f2s r0.1 (r0.2 + ((L.2 - pc.2) - N * fcw 4))
  let R := r.1
  -- q(r) = 1/2 + r/6 + … + r^5/5040
  let q := hornD nf R ((List.range 6).map fun k => fw (fc.getD (35 + k) 0))
  let r2 := (R * R, pdTP nf R R (R * R))
  let t := pdMA nf r2.1 q (r.2 + (R * r.2 + fw 0x3fe0000000000000 * r2.2))
  let er := ddAddD (f2s (fw 0x3ff0000000000000) R) t
  let j := (n % 4096).toNat
  let W := Mathri.Exp2.F64.Data.W
  let T := ddMul nf ((W.T0h.getD (j / 64) 0).toNat |> fw, (W.T0l.getD (j / 64) 0).toNat |> fw)
    ((W.T1h.getD (j % 64) 0).toNat |> fw, (W.T1l.getD (j % 64) 0).toNat |> fw)
  (ddMul nf T er, (n - n % 4096) / 4096)

/-- Stirling's `log Γ(y)`, `8.5 ≤ y < 2^52`, from `ly ≈ log y`. -/
def stirDD (nf : Bool) (y : Binary64) (ly : Binary64 × Binary64) : Binary64 × Binary64 :=
  let one : Binary64 := fw 0x3ff0000000000000
  let r := one / y
  -- `1 - r·y`, by one FMA; without it by `TwoProduct` (`-r·y + 1` rounded twice would lose it all)
  let rr := if nf then (one - r * y) - pdTP nf r y (r * y) else pdMA nf (-r) y one
  let rl := rr * r
  let q := r * r
  let T := q * hornD nf q ((List.range 15).map fun k => fcw (11 + k))
  let s := ddMul nf (ddAddD (fcw 10, fcw 6) T) (r, rl)
  let a := ddMulD nf ly (y - fw 0x3fe0000000000000)
  ddAdd (ddAdd (ddAddD a (-y)) (fcw 7, fcw 8)) s

end Mathri.Lgamma
