/-
The accuracy of one row of `Mathri.Atan.ArcRow.ker`, by computation (`rowOK`): the polynomial against
`κ·arcsin` (`Mathri.ArcCell`), the rounding errors of the polynomial (`Mathri.IR.SL.absRunM`), and the
last operation, whose result is in every rounding mode within `2^-M` relatively of `κ·arcsin x` or `κ·arccos x`.

Everything is in units of `2^-256`. The certificate of a cell of centre `c` holds
`θ = ⌊2^110·arcsin c⌋`, `s = ⌊2^110·√(1 - c)⌋` and `w ≈ 2^256/√(1 + c)` (`2^256/√(1 - c²)` for the
first form).
-/
module

public import Mathri.Atan.F32.CR.ArcRow.Fn
public import Mathri.IR.SL.Mode
public import Mathri.Atan.F32.CR.Row.Check
public import Mathri.Real.ArcCell

@[expose] public section

namespace Mathri.Atan.ArcRow

open Mathri.IR Mathri.Poly
open Mathri.Atan.Row (cellH cellC coefP coefOK forceWs forceAVs forceAVs_eq)

structure Cert where
  θ : ℕ
  s : ℕ
  w : ℕ

/-- What depends on the function alone: `κ ≈ k0·2^-256` within `ek·2^-256`, `κ·π/2 ≈ hp·2^-256`
within `eh·2^-256`, and the word of `H`. -/
structure Fam where
  M : ℕ
  k0 : ℕ
  ek : ℕ
  hp : ℕ
  eh : ℕ
  H : ℕ

/-! ## The series -/

/-- `1/√(1 + a)`: `2·(1 + a)·W' + W = 0`. -/
def wser (C H : ℤ) : ℕ → ℕ → ℤ → List ℤ
  | 0, _, _ => []
  | f + 1, n, w => w :: forceZ (-(H * (2 * n + 1) * w) / (2 * (2048 + C) * (n + 1))) (wser C H f (n + 1))

/-- `1/√(1 - a²)`: `(1 - a²)·V' = a·V`. -/
def vser (C H : ℤ) : ℕ → ℕ → ℤ → ℤ → List ℤ
  | 0, _, _, _ => []
  | f + 1, n, v, v1 => v :: forceZ
      ((H * C * (2 * n + 1) * v + H * H * n * v1) / ((2048 * 2048 - C * C) * (n + 1)))
      fun v2 => vser C H f (n + 1) v2 v

/-- The integral of `h·V`. -/
def yser (H : ℤ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | n, v :: V => (H * v / (2048 * (n + 1))) :: yser H (n + 1) V

/-- `Q/2 - (1 - a)·Q' = κ·W`. -/
def qser (C H k0 : ℤ) : ℕ → ℤ → List ℤ → List ℤ
  | _, q, [] => [q]
  | n, q, w :: W => q :: forceZ ((H * (2 * n + 1) * q - 2 * H * (k0 * w / (2 ^ 256 : ℕ))) /
      (2 * (2048 - C) * (n + 1))) fun q => qser C H k0 (n + 1) q W

/-- `2^(256 + 55)·Σ c_k·a^k` as a polynomial in `x`, from the words of the `c_k`. -/
def polyP (C H : ℤ) (ws : List ℕ) : List ℤ :=
  let c := fun k => coefP 1 0 (ws.getD k 0)
  let S : ℤ := 2048
  force (add [c 4 * S] (mulLin C H [c 5])) fun p =>
  force (add [c 3 * S ^ 2] (mulLin C H p)) fun p =>
  force (add [c 2 * S ^ 3] (mulLin C H p)) fun p =>
  force (add [c 1 * S ^ 4] (mulLin C H p)) fun p =>
  add [c 0 * S ^ 5] (mulLin C H p)

/-- The number of terms of the series. -/
def nser : ℕ := 20

/-- Form 1: `some E` when `2^256·|a·p + κ·arcsin a| ≤ E + slack1`. -/
def approx1 (φ : Fam) (C H : ℤ) (X : Cert) (ws : List ℕ) : Option ℕ :=
  force (vser C H nser 0 X.w 0) fun V =>
  force ((X.θ * 2 ^ 146 : ℕ) :: yser H 0 V) fun Y =>
  force (mul V V) fun VV =>
  if (0 ≤ H ∧ H ≤ C ∧ 2 * (C + H) ≤ 2048) ∧ posOK V ∧ l1 (add (smul (2048 * 2048) VV) (add (smul (-1) (mulLin C H (mulLin C H VV)))
        [-((2 ^ 512 * (2048 * 2048) : ℕ) : ℤ)])) ≤ 2 ^ 416 * (2048 * 2048) ∧
      l1 (add (smul 2048 (deriv Y)) (smul (-H) V)) ≤ 2 ^ 160 * 2048 ∧ l1 Y ≤ 2 ^ 256 ∧
      ArcCell.anchorOK (C / 2048) (X.θ / 2 ^ 110) ((X.θ + 1) / 2 ^ 110) 40 then
    some (supB (add (smul (2 ^ 256 : ℕ) (mulLin C H (polyP C H ws))) (smul (2 ^ 66 * φ.k0 : ℕ) Y)) /
      2 ^ 322 + 1)
  else none

def slack1 (φ : Fam) : ℕ := 2 ^ 162 + 2 * φ.ek

/-- Form 2: `some E` when `2^256·|√(1 - a)·p - (D* - κ·arcsin a)| ≤ √(1 - a)·E + slack2`, `ds` being
`2^256·D*`. -/
def approx2 (φ : Fam) (C H : ℤ) (X : Cert) (ws : List ℕ) (ds : ℤ) : Option ℕ :=
  force (wser C H nser 0 X.w) fun W =>
  force (qser C H φ.k0 0 ((ds * (2 ^ 110 : ℕ) - φ.k0 * X.θ) / X.s) W) fun Q =>
  if (0 ≤ H ∧ H ≤ C ∧ H ≤ 2048 ∧ C * 2 ^ 24 ≤ 2048 * (2 ^ 24 - 1)) ∧ posOK W ∧ 0 < X.s ∧ l1 (add (mulLin (2048 + C) H (mul W W)) [-((2 ^ 512 * 2048 : ℕ) : ℤ)]) ≤ 2 ^ 416 * 2048 ∧
      l1 (add (smul (2 ^ 256 : ℕ) (add (smul H Q) (mulLin (-2 * (2048 - C)) (2 * H) (deriv Q))))
        (smul (-(2 * H * φ.k0)) W)) ≤ 2 * 2048 * 2 ^ 160 * 2 ^ 256 ∧
      l1 W ≤ 2 ^ 257 ∧ l1 Q ≤ 2 ^ 257 ∧
      (X.s : ℤ) * X.s * 2048 ≤ (2048 - C) * (2 ^ 220 : ℕ) ∧
      (2048 - C) * (2 ^ 220 : ℕ) ≤ (X.s + 1) * (X.s + 1) * 2048 ∧ X.s < 2 ^ 110 ∧
      ArcCell.anchorOK (C / 2048) (X.θ / 2 ^ 110) ((X.θ + 1) / 2 ^ 110) 40 then
    some (supB (add (polyP C H ws) (smul (-(2 ^ 55 : ℕ)) Q)) / 2 ^ 55 + 1)
  else none

def slack2 (φ : Fam) : ℕ := 2 ^ 148 + 2 * φ.ek + 2 ^ 12 * (2 ^ 161 + 2 * φ.ek)

/-! ## The last operation -/

/-- `ρ` is `√(1 - a) ≥ 2^-12` where a bound is relative to it. -/
def cfg : SL.Cfg := { R := 2 ^ 256, L := 12 }

/-- `c + u·p`, rounded in any mode, against `F`: `ec` bounds what `c + ũ·p̃` lacks of `F`, `m` and `l` the size of
`F`, all times `ρ^U.p`. -/
def lastOK (M : ℕ) (U P : SL.AV) (ec m l : ℕ) : Bool :=
  P.p == 0 && match ({ m, l, e := (U.mulX P).e + ec, p := U.p, g := 1074 } : SL.AV).rndM cfg with
  | some r => decide (0 < r.l) && decide (r.e * 2 ^ M ≤ r.l)
  | none => false

/-- Bounds of `2^256·κ·arcsin a` on the cell. -/
def asinLo (φ : Fam) (H θ v : ℕ) : ℕ :=
  φ.k0 * θ / 2 ^ 110 - (H * v * φ.k0 / (2048 * 2 ^ 60) + 2 + 4 * φ.ek)

def asinHi (φ : Fam) (H θ v : ℕ) : ℕ :=
  φ.k0 * (θ + 1) / 2 ^ 110 + H * v * φ.k0 / (2048 * 2 ^ 60) + 2 + 4 * φ.ek

/-- `v·2^-60 ≥ 1/√(1 - a²)` for `a = A/2048`. -/
def slopeOK (A v : ℕ) : Bool :=
  decide (A < 2048) && decide (2 ^ 120 * (2048 * 2048) ≤ v * v * (2048 * 2048 - A * A))

/-- The size of `F` for the arccosine of both signs, and all the checks of a row: `W6` is the word
of `D`, `Lo`, `Hi` bounds of `2^256·κ·arcsin a`. -/
def last1 (φ : Fam) (H C : ℕ) (P : SL.AV) (E Lo Hi : ℕ) : Bool :=
  let U : SL.AV := { m := (C + H) * 2 ^ 245, l := 0, e := 0, p := 0, g := 1074 }
  let ec := E + slack1 φ
  let eH := (coefP 1 0 φ.H - φ.hp).natAbs + φ.eh
  lastOK φ.M U P ec Hi Lo &&
    lastOK φ.M U P (ec + eH) (φ.hp + φ.eh + Hi) (φ.hp - (φ.eh + Hi))

/-- The word of the binary64 `H - d`. -/
def subW (H d : ℕ) : ℕ := FloatLib.Floats.ExecFloat.Binary.toNatBits (SL.word H - SL.word d)

/-- `2^256·x` of a word that is `0` or passes `coefOK`. -/
def valW (w : ℕ) : ℤ := if w = 0 then 0 else coefP 1 0 w

def valOK (w : ℕ) : Bool := w == 0 || coefOK 0 w

/-- `H - d` is exact for both signs of `D`: it is `H` less or plus `D`, and no rounding changes it. -/
def exactOK (H D : ℕ) : Bool :=
  decide ((coefP 1 0 D).natAbs ≤ 2 ^ 258) && decide (valW (subW H D) = coefP 1 0 H - coefP 1 0 D) &&
    decide (valW (subW H (D + 2 ^ 63)) = coefP 1 0 H + coefP 1 0 D)

def last2 (φ : Fam) (H C : ℕ) (X : Cert) (P : SL.AV) (E Lo Hi D : ℕ) (ds : ℤ) : Bool :=
  let sm := (X.s + 1) * 2 ^ 146 + H * 2 ^ 354 / X.s + 1
  let cp := subW φ.H D
  let cn := subW φ.H (D + 2 ^ 63)
  decide ((2048 + H - C) * 2 ^ 512 ≤ sm * sm * 2048) && valOK cp && valOK cn && coefOK 0 D &&
  exactOK φ.H D &&
  match ({ m := sm, l := 0, e := 0, p := 0, g := 1074 } : SL.AV).rndM cfg,
      ({ m := 2 ^ 256, l := 2 ^ 256, e := 0, p := 1, g := 1074 } : SL.AV).rndM cfg with
  | some U0, some U1 =>
    let ec := SL.up (E * sm) 256 + slack2 φ
    -- arcsin
    lastOK φ.M U0 P (ec + (coefP 1 0 D - ds).natAbs) Hi Lo &&
    -- arccos x, x < 0
    lastOK φ.M U0 P (ec + (valW cn - (φ.hp + ds)).natAbs + φ.eh) (φ.hp + φ.eh + Hi) (φ.hp + Lo - φ.eh) &&
    -- arccos x, x > 0
    if cp = 0 ∧ ds = φ.hp then
      let e1 := E + 2 ^ 12 * (slack2 φ + φ.eh)
      lastOK φ.M U1 P e1 ((U1.mulX P).m + e1) ((U1.mulX P).l - e1)
    else lastOK φ.M U0 P (ec + (valW cp - (φ.hp - ds)).natAbs + φ.eh) (φ.hp + φ.eh) (φ.hp - (φ.eh + Hi))
  | _, _ => false

/-! ## A row -/

/-- The words of the row `i`. -/
def rowW (T : List (BitVec 64)) (i : ℕ) : List ℕ :=
  [0, 1, 2, 3, 4, 5, 6, 7].map fun k => (T.getD (8 * i + k) 0).toNat

/-- `SL.absRunM`, each step evaluated before the next. -/
def absRunMF (c : SL.Cfg) : List SL.Op → List SL.AV → Option (List SL.AV)
  | [], as => some as
  | o :: os, as => (o.avM c as).bind fun bs => forceAVs (bs ++ as) (absRunMF c os)

theorem absRunMF_eq (c : SL.Cfg) : ∀ (os : List SL.Op) (as : List SL.AV),
    absRunMF c os as = SL.absRunM c os as
  | [], _ => rfl
  | o :: os, as => by
    simp only [absRunMF, SL.absRunM, forceAVs_eq, absRunMF_eq c os, Option.bind_eq_bind]

/-- The bounds of `p`. -/
def polyAV (C H : ℕ) (ws : List ℕ) : Option SL.AV := do
  let ts ← [5, 4, 3, 2, 1, 0].mapM fun k => SL.cst (ws.getD k 0)
  let rs ← forceAVs ({ m := (C + H) * 2 ^ 245, l := 0, e := 0, p := 0, g := 29 } :: ts) (absRunMF cfg ops)
  rs.head?

def rowOKw (φ : Fam) (H C : ℕ) (X : Cert) (ws : List ℕ) : Bool :=
  ([0, 1, 2, 3, 4, 5].all fun k => coefOK 0 (ws.getD k 0)) &&
  match polyAV C H ws with
  | none => false
  | some P =>
    forceN (ws.getD 6 0) fun D =>
    let v := (if D = 0 then X.w else X.w * 2 ^ 110 / X.s) / 2 ^ 196 + 1
    let Lo := asinLo φ H X.θ v
    let Hi := if slopeOK (C + H) (2 * v) then asinHi φ H X.θ (2 * v) else φ.hp + φ.eh
    slopeOK C v &&
    if D = 0 then
      ws.getD 7 0 == 2 ^ 64 - 1 && match approx1 φ C H X ws with
        | some E => forceN E fun E => last1 φ H C P E Lo Hi
        | none => false
    else
      let ds : ℤ := if D = φ.H then φ.hp else coefP 1 0 D
      (ws.getD 7 0 == 2 ^ 63 && decide (D < 2 ^ 63)) && match approx2 φ C H X ws ds with
        | some E => forceN E fun E => last2 φ H C X P E Lo Hi D ds
        | none => false

/-- The check of the row `i`. -/
def rowOK (φ : Fam) (T : List (BitVec 64)) (X : List Cert) (i : ℕ) : Bool :=
  forceN i fun i => forceN (cellH i) fun H => forceN (cellC i) fun C =>
    match X.getD i ⟨0, 0, 0⟩ with
    | ⟨θ, s, w⟩ => forceN θ fun θ => forceN s fun s => forceN w fun w =>
      forceWs (rowW T i) (rowOKw φ H C ⟨θ, s, w⟩)

end Mathri.Atan.ArcRow
