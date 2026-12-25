/-
The double-double kernels of the fast paths of the correctly rounded binary64 `tgamma` and
`lgamma`, as Lean models in round-to-nearest (`nf`: no FMA, products by Dekker's algorithm,
`Mathri.Pow.pdTP`, `pdMA`). A double-double is a pair `(h, l)` standing for `h + l`; the
operations are in `Mathri.Lgamma.F64.CR.FastDD`.

* `cell4 ws z`: a cell of `Mathri.Lgamma.F64.CR.FastData` at `z` (`|z| ≤ 1/2`): Estrin's scheme
  in binary64 on `c₁₂ … c₄`, then four double-double steps on `c₃ … c₀` without renormalisation,
  and one Fast2Sum;
* `lnDD a`: `log (a.1 + a.2)`: `a.1 = 2^e·m`, `R` from the top 8 bits of `m`, `1 + w = m·R` exactly
  as a double-double (`|w| < 2^-9`), `log(1 + w) = w - w²/2 + w³·Q(w)` (`Q` to `w⁸`), plus
  `-log R` (table, double-double) and `e·log 2` (`log 2` split at 42 bits), summed by 2Sums with
  one Fast2Sum at the end;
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

/-- The upper coefficients `c₄ … c₁₂` of a cell at `z`, by Estrin's scheme in binary64; other
numbers of coefficients by Horner's. -/
def tailD (nf : Bool) (z : Binary64) : List Binary64 → Binary64
  | [c0, c1, c2, c3, c4, c5, c6, c7, c8] =>
    let z2 := z * z
    let z4 := z2 * z2
    pdMA nf (pdMA nf c8 z4 (pdMA nf (pdMA nf c7 z c6) z2 (pdMA nf c5 z c4))) z4
      (pdMA nf (pdMA nf c3 z c2) z2 (pdMA nf c1 z c0))
  | cs => hornD nf z cs

/-- The last step but one of a Horner step in double-double, `c + h·z`: `(s, e)` = 2Sum of the
high part of `c` and `p = h·z`, and `e` plus the error of `p`. -/
def cellTp (nf : Bool) (c h z : Binary64) : Binary64 × Binary64 :=
  let p := h * z
  let s := t2s c p
  (s.1, s.2 + pdTP nf h z p)

/-- The first double-double step: `c + h·z` for a binary64 `h`, not renormalised. -/
def cellS0 (nf : Bool) (c : Binary64 × Binary64) (h z : Binary64) : Binary64 × Binary64 :=
  let t := cellTp nf c.1 h z
  (t.1, t.2 + c.2)

/-- One double-double step: `c + s·z`, not renormalised. -/
def cellS (nf : Bool) (c s : Binary64 × Binary64) (z : Binary64) : Binary64 × Binary64 :=
  let t := cellTp nf c.1 s.1 z
  (t.1, pdMA nf s.2 z (t.2 + c.2))

/-- A cell `[c0h, c0l, …, c3h, c3l, c4, …]` at `z`. -/
def cell4 (nf : Bool) (ws : List Nat) (z : Binary64) : Binary64 × Binary64 :=
  let c (j : Nat) : Binary64 × Binary64 := (fw (ws.getD (2 * j) 0), fw (ws.getD (2 * j + 1) 0))
  let p := tailD nf z ((ws.drop 8).map fw)
  let s3 := cellS0 nf (c 3) p z
  let s2 := cellS nf (c 2) s3 z
  let s1 := cellS nf (c 1) s2 z
  let s0 := cellS nf (c 0) s1 z
  f2s s0.1 s0.2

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
  -- `a.2·2^-e`: `2^(1-e)` from the exponent bits (`2^-e` itself is subnormal at the top), halved
  let sc := fw (0x7ff0000000000000 - w / 2 ^ 52 % 2048 * 2 ^ 52)
  let half : Binary64 := fw 0x3fe0000000000000
  let ml := a.2 * sc * half
  let R := fw (lnR.getD i 0)
  let p := m * R
  let wd := f2s (p - fw 0x3ff0000000000000) (pdMA nf ml R (pdTP nf m R p))
  let W := wd.1
  -- Q(w) = 1/3 - w/4 + … + w^8/11 = 1/3 + w·(Estrin's scheme on the rest)
  let c (k : Nat) : Binary64 := fw (fc.getD (26 + k) 0)
  let u2 := W * W
  let u4 := u2 * u2
  let q := pdMA nf (pdMA nf
    (pdMA nf (pdMA nf (c 8) W (c 7)) u2 (pdMA nf (c 6) W (c 5))) u4
    (pdMA nf (pdMA nf (c 4) W (c 3)) u2 (pdMA nf (c 2) W (c 1)))) W (c 0)
  -- e = biased exponent - 1023, exactly: (2^52 + biased) - 2^52 - 1023
  let ef : Binary64 := (fw (0x4330000000000000 + w / 2 ^ 52 % 2048) - fw 0x4330000000000000) -
    fw 0x408ff80000000000
  let s1 := t2s (ef * fcw 0) (fw (lnTh.getD i 0))
  let s2 := t2s s1.1 W
  let h := -(half * u2)
  let he := -(half * pdTP nf W W u2)
  let s3 := t2s s2.1 h
  let l := s1.2 + s2.2 + (s3.2 + he) + (ef * fcw 1 + fw (lnTl.getD i 0) + (wd.2 - W * wd.2)) +
    u2 * W * q
  f2s s3.1 l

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
