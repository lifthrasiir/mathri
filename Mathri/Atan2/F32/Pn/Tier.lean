/-
A tier of the binary32 `atan2f` programs `_pN` (`Mathri.Atan2.F32.Pn.Fn`): the kernel of `atanf`'s
tiers (`Mathri.Atan.P1`, `Mathri.Atan.Pn`) on `q = RN(a/b)`, `a ≤ b` the magnitudes of `x`, `y`,

    r = fma(k, q, C) + fma(q·(k·(q·q)), P, D),   (k, C + D) by the quadrant (`Quad`)

so `r ≈ C + D + k·arctan q`: `arctan q` (`x > 0`, `|y| ≤ |x|`),
`π/2 - arctan q` (`x > 0`, `|y| > |x|`),
`π - arctan q` (`x < 0`, `|y| ≤ |x|`) and `π/2 + arctan q` (`x < 0`, `|y| > |x|`).

An `A2Tier` gives the node `d` on the inputs `[q, w, k, C, D]` of `Mathri.Atan.P1.env5` with its
value (`ev`: `q·(1 + q²·L(q²))` scaled by `k`, `L` the coefficients from degree 0), the error `eT`
of that polynomial against `arctan` and the bound `2^N`. `kindOK` checks a piece of the values of
`q` with the checker of `Mathri.Atan.F32.P1.Ana` (`finOKN`) against any real within `err` of the
ideal sum: the polynomial's error, the rounding of the constants, and `arctan Q` against `arctan q`
for `|Q - q| ≤ eQ` (`q = RN(Q)`), as for `atanf` above `1`.
-/
module

public import Mathri.Atan.F32.Pn.Fin
public import Mathri.Atan.F32.P1.Ker
public import Mathri.Real.Tanh

@[expose] public section

namespace Mathri.Atan2.Pn

open Mathri.Atan.P1 Mathri.Atan.Pn Mathri.Atan.F32.P1.Data FloatLib.Floats
open Mathri.Sinh (hb)

/-- A tier of `atan2f`: the node `d` of the polynomial on `[q, w, k, C, D]`, its value, its error
`eT` against `arctan` (relative, on `[0, 1]`) and the bound `2^N`. -/
structure A2Tier where
  d : AE
  L : List ℚ
  ev : ∀ u k C D : ℝ,
    cT.evR (env5 u 0 k C D) + d.evR (env5 u 0 k C D) = C + D + k * (u * hb L (u ^ 2))
  eT : ℚ
  N : ℕ

/-- The quadrants: `x > 0` or not, `|y| ≤ |x|` (`Lo`) or not (`Hi`). -/
inductive Quad where
  | posLo | posHi | negLo | negHi

/-- `k`, `C`, `D`. -/
def Quad.kcd : Quad → Cst × Cst × Cst
  | .posLo => (cOne, cZero, cZero)
  | .posHi => (cMOne, cPI2h, cPI2l)
  | .negLo => (cMOne, cPIh, cPIl)
  | .negHi => (cOne, cPI2h, cPI2l)

/-- The error of `C + D` against its constant. -/
def Quad.res : Quad → ℚ
  | .posLo => 0
  | .posHi | .negHi => rPI2
  | .negLo => rPI

/-- The bounds of the inputs on a piece. -/
def Quad.Γ (k : Quad) (p : Piece) : List Ab :=
  [⟨p.lo, p.hi, 0, some (gOf p.lo)⟩, ⟨0, 0, 0, none⟩, k.kcd.1.ab, k.kcd.2.1.ab, k.kcd.2.2.ab]

/-- The conditions on the piece itself. -/
def Quad.pOK (k : Quad) (p : Piece) : Bool :=
  decide (0 ≤ p.lo) && decide (p.lo ≤ p.hi) && decide (p.hi ≤ 1) && k.kcd.1.ok && k.kcd.2.1.ok &&
    k.kcd.2.2.ok

/-- The domain of `q` on a quadrant: from `2^-12` where `x > 0`, `|y| ≤ |x|` (below it the program
returns `q`), else from `0`. -/
def Quad.lo : Quad → ℚ
  | .posLo => 1 / 2 ^ 12
  | _ => 0

namespace A2Tier

variable (T : A2Tier)

/-- What separates the result from the function, besides the program's roundings. -/
def err (k : Quad) (p : Piece) : ℚ :=
  T.eT * p.hi + k.res + eQ p / (1 + max (p.lo - eQ p) 0 * max (p.lo - eQ p) 0)

/-- **The check of a piece.** -/
def kindOK (k : Quad) (p : Piece) : Bool :=
  k.pOK p && match cT.an (k.Γ p), T.d.an (k.Γ p) with
    | some C, some D => finOKN T.N C D (T.err k p)
    | _, _ => false

/-- Every piece checked, and the pieces cover the domain `[k.lo, 1]`. -/
def allOK (k : Quad) (ps : List Piece) : Bool :=
  decide (ps ≠ []) && chain 0 k.lo ps 1 && ps.all (T.kindOK k)

/-- The sum the program computes on `q`. -/
abbrev sum (k : Quad) (q : Binary32) : Binary32 :=
  cT.evF (env5 q (d32 wZero32) (d32 k.kcd.1.w) (d32 k.kcd.2.1.w) (d32 k.kcd.2.2.w)) +
    T.d.evF (env5 q (d32 wZero32) (d32 k.kcd.1.w) (d32 k.kcd.2.1.w) (d32 k.kcd.2.2.w))

variable {T}

theorem kindOK_sound {k : Quad} {p : Piece} (h : T.kindOK k p = true) {σ : ℕ → Binary32}
    {ρ : ℕ → ℝ} (hΓ : EnvOK (k.Γ p) σ ρ) {F : ℝ}
    (hF : |F - (cT.evR ρ + T.d.evR ρ)| ≤ (T.err k p : ℝ)) :
    F32.Fin32 (cT.evF σ + T.d.evF σ) ∧
      |F32.val (cT.evF σ + T.d.evF σ) - F| ≤ 2 ^ (T.N : ℤ) * F32.ulp F := by
  unfold kindOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i C D hC hD
    exact finOKN_sound h (AE.an_sound hΓ cT hC) (AE.an_sound hΓ T.d hD) hF
  · exact absurd h (by simp)

theorem pOK_of {k : Quad} {p : Piece} (h : T.kindOK k p = true) : k.pOK p = true := by
  unfold kindOK at h; simp only [Bool.and_eq_true] at h; exact h.1

/-- **The sum on a checked piece**: within `2^N` ulp of any `F` within `err` of the ideal sum. -/
theorem core {k : Quad} {ps : List Piece} (h : T.allOK k ps = true) {q : Binary32}
    (fq : F32.Fin32 q) (hL : (k.lo : ℝ) ≤ F32.val q) (hH : F32.val q ≤ 1) {F : ℝ}
    (hF : ∀ p : Piece, (p.lo : ℝ) ≤ F32.val q → F32.val q ≤ p.hi →
      |F - ((k.kcd.2.1.q : ℝ) + k.kcd.2.2.q + k.kcd.1.q * (F32.val q * hb T.L (F32.val q ^ 2)))| ≤
        (T.err k p : ℝ)) :
    F32.Fin32 (T.sum k q) ∧ |F32.val (T.sum k q) - F| ≤ 2 ^ (T.N : ℤ) * F32.ulp F := by
  simp only [allOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hne, hc⟩, hall⟩ := h
  obtain ⟨p, hp, hp1, hp2⟩ := chain_cover le_rfl ps _ _ hc (F32.val q) hL (by exact_mod_cast hH)
    (Or.inr hne) (Or.inl rfl)
  have hok := hall p hp
  have hpk := pOK_of hok
  simp only [Quad.pOK, Bool.and_eq_true, decide_eq_true_eq] at hpk
  obtain ⟨⟨⟨⟨⟨hlo0, -⟩, -⟩, c1⟩, c2⟩, c3⟩ := hpk
  refine kindOK_sound hok (ρ := env5 (F32.val q) 0 (k.kcd.1.q : ℝ) k.kcd.2.1.q k.kcd.2.2.q) ?_ ?_
  · intro i A hA
    simp only [Quad.Γ] at hA
    match i, hA with
    | 0, hA =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hA; subst hA
      refine ⟨fq, hp1, hp2, by simp [env5], fun g hg => ?_⟩
      simp only [Option.some.injEq] at hg; subst hg
      exact gOf_ok fq (hp1.trans (le_abs_self _))
    | 1, hA => simp at hA; subst hA; exact zero_ok
    | 2, hA => simp at hA; subst hA; exact Cst.ab_ok c1
    | 3, hA => simp at hA; subst hA; exact Cst.ab_ok c2
    | 4, hA => simp at hA; subst hA; exact Cst.ab_ok c3
    | n + 5, hA => simp at hA
  · rw [T.ev]; exact hF p hp1 hp2

end A2Tier

end Mathri.Atan2.Pn
