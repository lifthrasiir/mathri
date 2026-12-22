/-
A tier of the binary32 `asinf`, `acosf` and `atanf` programs `_pN`: the branches of
`Mathri.Atan.F32.P1` (`Mathri.Atan.P1.Kind`, the same reductions, constants and nodes
`c = fma(k, u, C)`, `d = fma(u·(k·w), P, D)`) with other polynomials and another bound `2^N`.

A `Tier` gives the polynomials as programs of the checker (`pA` for `asin` in `w`, `pT` for `atan`
in `s = q·q`) with their values (`pA_ev`, `pT_ev`: Horner's `hb` of the coefficients), the errors
of the polynomials against the functions (`eA`, `eT`), a bound `pM` of `|P|` on `[0, 1/4]` and
`N`. The nodes `c` and `d` of the branches are `cN` and `dN`: `cT` and `dT` with FMA, sums of
products in a program without FMA. `Tier.kindOK` checks a piece of a branch as `Mathri.Atan.P1.kindOK` does, against `2^N` ulp
(`finOKN`), and `Tier.allOK` adds the cover of the branch's domain.
-/
module

public import Mathri.Atan.F32.Pn.Fin
public import Mathri.Atan.F32.P1.Br
public import Mathri.Real.Tanh

@[expose] public section

namespace Mathri.Atan.Pn

open Mathri.Atan.P1 FloatLib.Floats
open Mathri.Sinh (hb)

structure Tier where
  /-- `P(w)` of `asin`. -/
  pA : AE → AE
  qA : List ℚ
  pA_ev : ∀ (ρ : ℕ → ℝ) (w : AE), (pA w).evR ρ = hb qA (w.evR ρ)
  /-- `P(s)` of `atan`. -/
  pT : AE → AE
  qT : List ℚ
  pT_ev : ∀ (ρ : ℕ → ℝ) (t : AE), (pT t).evR ρ = hb qT (t.evR ρ)
  /-- `|arcsin z - z·(1 + z²·P(z²))| ≤ eA·z` on `[0, 1/2]`. -/
  eA : ℚ
  /-- `|arctan q - q·(1 + q²·P(q²))| ≤ eT·q` on `[0, 1]`. -/
  eT : ℚ
  /-- `|P(w)| ≤ pM` on `[0, 1/4]` (`asin`). -/
  pM : ℚ
  N : ℕ
  /-- `c = k·u + C`. -/
  cN : AE := cT
  cN_ev : ∀ ρ : ℕ → ℝ, cN.evR ρ = cT.evR ρ := by intro _; rfl
  /-- `d = u·(k·w)·P + D`, from `w` and `P`. -/
  dN : AE → AE → AE := dT
  dN_ev : ∀ (ρ : ℕ → ℝ) (w P : AE), (dN w P).evR ρ = (dT w P).evR ρ := by intro _ _ _; rfl

namespace Tier

variable (T : Tier)

def dLo : AE := T.dN wLo (T.pA wLo)
def dHi : AE := T.dN (.var 1) (T.pA (.var 1))
def dAt : AE := T.dN wLo (T.pT wLo)

def d (k : Kind) : AE := if k.hi then T.dHi else if k.atan then T.dAt else T.dLo

/-- What separates the result from the function, besides the program's roundings (as
`Mathri.Atan.P1.Kind.A`). -/
def err (k : Kind) (p : Piece) : ℚ :=
  match k with
  | .asinLo => T.eA * p.hi
  | .acosLoPos | .acosLoNeg => T.eA * p.hi + rPI2
  | .asinHi => 2 * (T.eA * p.uhi + rb p.uhi * (1 + (1 - p.lo) / 2 * T.pM)) + rCK
  | .acosHiPos => 2 * (T.eA * p.uhi + rb p.uhi * (1 + (1 - p.lo) / 2 * T.pM))
  | .acosHiNeg => 2 * (T.eA * p.uhi + rb p.uhi * (1 + (1 - p.lo) / 2 * T.pM)) + rPI
  | .atanLo => T.eT * p.hi
  | .atanHi => T.eT * p.hi + rPI2 + eQ p / (1 + max (p.lo - eQ p) 0 * max (p.lo - eQ p) 0)

/-- **The check of a piece.** -/
def kindOK (k : Kind) (p : Piece) : Bool :=
  k.pOK p && match T.cN.an (k.Γ p), (T.d k).an (k.Γ p) with
    | some C, some D => finOKN T.N C D (T.err k p)
    | _, _ => false

theorem kindOK_sound {k : Kind} {p : Piece} (h : T.kindOK k p = true) {σ : ℕ → Binary32}
    {ρ : ℕ → ℝ} (hΓ : EnvOK (k.Γ p) σ ρ) {F : ℝ}
    (hF : |F - (cT.evR ρ + (T.d k).evR ρ)| ≤ (T.err k p : ℝ)) :
    F32.Fin32 (T.cN.evF σ + (T.d k).evF σ) ∧
      |F32.val (T.cN.evF σ + (T.d k).evF σ) - F| ≤ 2 ^ (T.N : ℤ) * F32.ulp F := by
  unfold kindOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i C D hC hD
    exact finOKN_sound h (AE.an_sound hΓ T.cN hC) (AE.an_sound hΓ (T.d k) hD) (by rw [T.cN_ev]; exact hF)
  · exact absurd h (by simp)

theorem pOK_of {k : Kind} {p : Piece} (h : T.kindOK k p = true) : k.pOK p = true := by
  unfold kindOK at h; simp only [Bool.and_eq_true] at h; exact h.1

/-- Every piece checked, and the pieces cover the domain. -/
def allOK (k : Kind) (ps : List Piece) : Bool :=
  decide (ps ≠ []) && chain.isMulQ (k.dom.1 - k.dom.2.2) k.dom.2.2 &&
    chain k.dom.2.2 (k.dom.1 - k.dom.2.2) ps k.dom.2.1 && ps.all (T.kindOK k)

/-- **A checked piece holds every input of the domain** (a multiple of `δ` when `δ > 0`), as
`Mathri.Atan.P1.Kind.piece`. -/
theorem piece {k : Kind} {ps : List Piece} (h : T.allOK k ps = true) {y : ℝ}
    (hL : (k.dom.1 : ℝ) ≤ y) (hH : y ≤ k.dom.2.1)
    (hm : k.dom.2.2 = 0 ∨ ∃ n : ℤ, y = n * k.dom.2.2) :
    ∃ p ∈ ps, T.kindOK k p = true ∧ (p.lo : ℝ) ≤ y ∧ y ≤ p.hi := by
  simp only [allOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hne, hx0⟩, hc⟩, hall⟩ := h
  have hδ := k.dom_nonneg
  obtain ⟨p, hp, hp'⟩ := chain_cover hδ ps _ _ hc y (by
      push_cast; linarith only [hL, (show (0 : ℝ) ≤ k.dom.2.2 by exact_mod_cast hδ)])
    hH (Or.inr hne) (by
      rcases hm with h0 | hn
      · exact Or.inl h0
      by_cases h0 : k.dom.2.2 = 0
      · exact Or.inl h0
      refine Or.inr ⟨hn, ?_, ?_⟩
      · simp only [chain.isMulQ, beq_iff_eq] at hx0
        refine ⟨((k.dom.1 - k.dom.2.2) / k.dom.2.2).num, ?_⟩
        have e := Rat.intCast_num_of_den_eq_one hx0
        have : ((((k.dom.1 - k.dom.2.2) / k.dom.2.2).num : ℤ) : ℚ) * k.dom.2.2 =
            k.dom.1 - k.dom.2.2 := by rw [e]; field_simp
        have := congrArg (fun q : ℚ => (q : ℝ)) this
        push_cast at this ⊢; linarith only [this]
      · have : (0 : ℝ) < k.dom.2.2 := by exact_mod_cast lt_of_le_of_ne hδ (Ne.symm h0)
        push_cast; linarith only [hL, this])
  exact ⟨p, hp, hall p hp, hp'⟩

end Tier

end Mathri.Atan.Pn
