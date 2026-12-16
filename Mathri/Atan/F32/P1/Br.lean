/-
The branches of the binary32 `asinf_p1`, `acosf_p1` and `atanf_p1` (`Mathri.Atan.F32.P1.Fn`) as
programs of the checker of `Mathri.Atan.F32.P1.Ana`, and the checks a piece of a branch's inputs
passes (`kindOK`).

Every branch computes `c = fma(k, u, C)`, `d = fma(u·(k·w), P(w), D)` and `c + d` (`cT`, `dT`) on
inputs `[u, w, k, C, D]`:
* `asin`, `acos` below `1/2` (`…Lo`): `u = a = |x|`, `w = a·a`, `P` of degree 5 (`polyA`);
* above (`…Hi`): `w = (1 - a)/2` exact, `u = RN(√w)`; the piece gives binary32 bounds
  `ulo ≤ u ≤ uhi` and the checker takes `u` as computed (its rounding is in `A`);
* `atan` (`atanLo`, `atanHi`): `u = q`, `a` or `RN(1/a)`, `w = q·q`, `P = Q(q·q - S0)` of degree 10
  (`polyT`).
`kindOK` checks a piece: its inputs' bounds `Γ`, the checker on both nodes, and `finOK` against a
real within `A` of their ideal sum, `A` the polynomial's error, the rounding of the reduction and of
the constants (`Kind.A`). `kindOK_sound` says what that gives; `Kind.allOK` adds the cover of the
branch's domain (`chain_cover`).
-/
module

public import Mathri.Atan.F32.P1.Ana
public import Mathri.Atan.F32.P1.Data

@[expose] public section

namespace Mathri.Atan.P1

open Mathri.Atan.F32.P1.Data FloatLib.Floats

/-- `P(w)` of `asin`, Estrin's scheme. -/
def polyA (w : AE) : AE :=
  .fma (.mul (.mul w w) (.mul w w)) (.fma w kA5 kA4)
    (.fma (.mul w w) (.fma w kA3 kA2) (.fma w kA1 kA0))

/-- `Q(t)` of `atan`: `b₀ + t·E(t)`, `E` by Estrin's scheme. -/
def polyT (t : AE) : AE :=
  .fma t (.fma (.mul (.mul (.mul t t) (.mul t t)) (.mul (.mul t t) (.mul t t))) (.fma t kB10 kB9)
    (.fma (.mul (.mul t t) (.mul t t)) (.fma (.mul t t) (.fma t kB8 kB7) (.fma t kB6 kB5))
      (.fma (.mul t t) (.fma t kB4 kB3) (.fma t kB2 kB1)))) kB0

/-- `c = fma(k, u, C)`. -/
def cT : AE := .fma (.var 2) (.var 0) (.var 3)
/-- `d = fma(u·(k·w), P, D)`. -/
def dT (w P : AE) : AE := .fma (.mul (.var 0) (.mul (.var 2) w)) P (.var 4)
/-- `w = u·u`. -/
def wLo : AE := .mul (.var 0) (.var 0)
def dLo : AE := dT wLo (polyA wLo)
def dHi : AE := dT (.var 1) (polyA (.var 1))
def dAt : AE := dT wLo (polyT (.fma (.var 0) (.var 0) kNS0))

/-- A piece: inputs in `[lo, hi]`; above `1/2`, `u` in `[ulo, uhi]`. -/
structure Piece where
  lo : ℚ
  hi : ℚ
  ulo : ℚ
  uhi : ℚ

inductive Kind where
  | asinLo | acosLoPos | acosLoNeg | asinHi | acosHiPos | acosHiNeg | atanLo | atanHi

/-- A constant input: word, value, power. -/
structure Cst where
  w : ℕ
  q : ℚ
  g : ℤ

def Cst.ab (c : Cst) : Ab := ⟨c.q, c.q, 0, some c.g⟩
def Cst.ok (c : Cst) : Bool := F32.decodes c.w c.q && isMul c.q c.g
def cOne : Cst := ⟨wOne32, qOne32, gOne32⟩
def cMOne : Cst := ⟨wMOne32, qMOne32, gMOne32⟩
def cTwo : Cst := ⟨wTwo32, qTwo32, gTwo32⟩
def cMTwo : Cst := ⟨wMTwo32, qMTwo32, gMTwo32⟩
def cZero : Cst := ⟨wZero32, qZero32, gZero32⟩
def cPI2h : Cst := ⟨wPI2h, qPI2h, gPI2h⟩
def cPI2l : Cst := ⟨wPI2l, qPI2l, gPI2l⟩
def cPIh : Cst := ⟨wPIh, qPIh, gPIh⟩
def cPIl : Cst := ⟨wPIl, qPIl, gPIl⟩
def cCK : Cst := ⟨wCK, qCK, gCK⟩
def cDK : Cst := ⟨wDK, qDK, gDK⟩

/-- `k`, `C`, `D`. -/
def Kind.kcd : Kind → Cst × Cst × Cst
  | .asinLo => (cOne, cZero, cZero)
  | .acosLoPos => (cMOne, cPI2h, cPI2l)
  | .acosLoNeg => (cOne, cPI2h, cPI2l)
  | .asinHi => (cMTwo, cCK, cDK)
  | .acosHiPos => (cTwo, cZero, cZero)
  | .acosHiNeg => (cMTwo, cPIh, cPIl)
  | .atanLo => (cOne, cZero, cZero)
  | .atanHi => (cMOne, cPI2h, cPI2l)

def Kind.hi : Kind → Bool
  | .asinHi | .acosHiPos | .acosHiNeg => true
  | _ => false

def Kind.atan : Kind → Bool
  | .atanLo | .atanHi => true
  | _ => false

def Kind.d (k : Kind) : AE := if k.hi then dHi else if k.atan then dAt else dLo

/-- The power of which a binary32 value at least `lo ≥ 0` is a multiple. -/
def gOf (lo : ℚ) : ℤ :=
  if p2 (lowE 4 (max (lg lo - 2) (-160)) lo) ≤ lo then
    max (lowE 4 (max (lg lo - 2) (-160)) lo - 23) (-149)
  else -149

/-- The bounds of the inputs. -/
def Kind.Γ (k : Kind) (p : Piece) : List Ab :=
  if k.hi then
    [⟨p.ulo, p.uhi, 0, some (gOf (max p.ulo (1 / 2 ^ 13)))⟩,
      ⟨(1 - p.hi) / 2, (1 - p.lo) / 2, 0, some (-25)⟩,
      k.kcd.1.ab, k.kcd.2.1.ab, k.kcd.2.2.ab]
  else
    [⟨p.lo, p.hi, 0, some (gOf p.lo)⟩, ⟨0, 0, 0, none⟩, k.kcd.1.ab, k.kcd.2.1.ab, k.kcd.2.2.ab]

/-- The errors of the polynomials and the bounds of `|P|`, of the constants' sums. -/
def eA : ℚ := 1 / 2 ^ 27
def eT : ℚ := 1 / 2 ^ 28
def pM : ℚ := 1 / 5
def rPI2 : ℚ := 1 / 2 ^ 48
def rPI : ℚ := 1 / 2 ^ 47
def rCK : ℚ := 1 / 2 ^ 29

/-- The error of `1/a` rounded, for `q = RN(1/a) ≤ hi`. -/
def eQ (p : Piece) : ℚ := rb (min 1 ((p.hi + 1 / 2 ^ 150) * (1 + 1 / 2 ^ 23)))

/-- What separates the result from the function, besides the program's roundings. -/
def Kind.A (k : Kind) (p : Piece) : ℚ :=
  match k with
  | .asinLo => eA * p.hi
  | .acosLoPos | .acosLoNeg => eA * p.hi + rPI2
  | .asinHi => 2 * (eA * p.uhi + rb p.uhi * (1 + (1 - p.lo) / 2 * pM)) + rCK
  | .acosHiPos => 2 * (eA * p.uhi + rb p.uhi * (1 + (1 - p.lo) / 2 * pM))
  | .acosHiNeg => 2 * (eA * p.uhi + rb p.uhi * (1 + (1 - p.lo) / 2 * pM)) + rPI
  | .atanLo => eT * p.hi
  | .atanHi => eT * p.hi + rPI2 + eQ p / (1 + max (p.lo - eQ p) 0 * max (p.lo - eQ p) 0)

/-- A binary32 value. -/
def onG (x : ℚ) : Bool :=
  x == 0 || (isMul x (gOf x) && decide (|x| < p2 (gOf x + 24)) && decide (-149 ≤ gOf x))

/-- The conditions on the piece itself. -/
def Kind.pOK (k : Kind) (p : Piece) : Bool :=
  decide (0 ≤ p.lo) && decide (p.lo ≤ p.hi) && k.kcd.1.ok && k.kcd.2.1.ok && k.kcd.2.2.ok &&
  (if k.hi then decide (1 / 2 ≤ p.lo) && decide (p.hi ≤ 1) && decide (0 ≤ p.ulo) &&
      decide (p.ulo * p.ulo ≤ (1 - p.hi) / 2) && decide ((1 - p.lo) / 2 ≤ p.uhi * p.uhi) &&
      onG p.ulo && onG p.uhi && decide (p.uhi ≤ 1) && decide (p.ulo ≤ p.uhi)
    else decide (p.hi ≤ 1))

/-- **The check of a piece.** -/
def kindOK (k : Kind) (p : Piece) : Bool :=
  k.pOK p && match cT.an (k.Γ p), k.d.an (k.Γ p) with
    | some C, some D => finOK C D (k.A p)
    | _, _ => false

theorem kindOK_sound {k : Kind} {p : Piece} (h : kindOK k p = true) {σ : ℕ → Binary32}
    {ρ : ℕ → ℝ} (hΓ : EnvOK (k.Γ p) σ ρ) {F : ℝ}
    (hF : |F - (cT.evR ρ + k.d.evR ρ)| ≤ (k.A p : ℝ)) :
    F32.Fin32 (cT.evF σ + k.d.evF σ) ∧
      |F32.val (cT.evF σ + k.d.evF σ) - F| ≤ 2 ^ (1 : ℤ) * F32.ulp F := by
  unfold kindOK at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨-, h⟩ := h
  split at h
  · rename_i C D hC hD
    exact finOK_sound h (AE.an_sound hΓ cT hC) (AE.an_sound hΓ k.d hD) hF
  · exact absurd h (by simp)

theorem Kind.pOK_of {k : Kind} {p : Piece} (h : kindOK k p = true) : k.pOK p = true := by
  unfold kindOK at h; simp only [Bool.and_eq_true] at h; exact h.1

/-! ## The cover -/

/-- The pieces from `x` (excluded) on cover up to `H`, with gaps below `δ`. -/
def chain (δ : ℚ) : ℚ → List Piece → ℚ → Bool
  | x, [], H => decide (H ≤ x)
  | x, p :: ps, H => decide (p.lo ≤ x + δ) && (δ == 0 || isMulQ p.hi δ) && chain δ p.hi ps H
where
  /-- `x` is an integer multiple of `δ`. -/
  isMulQ (x δ : ℚ) : Bool := (x / δ).den == 1

theorem chain_cover {δ : ℚ} (hδ : 0 ≤ δ) :
    ∀ (ps : List Piece) (x H : ℚ), chain δ x ps H = true → ∀ y : ℝ, (x : ℝ) ≤ y → y ≤ H →
      ((x : ℝ) < y ∨ ps ≠ []) →
      (δ = 0 ∨ ((∃ n : ℤ, y = n * δ) ∧ (∃ n : ℤ, (x : ℝ) = n * δ) ∧ (x : ℝ) < y)) →
      ∃ p ∈ ps, (p.lo : ℝ) ≤ y ∧ y ≤ p.hi
  | [], x, H, h, y, _, hH, hne, _ => by
    simp only [chain, decide_eq_true_eq] at h
    have h' : (H : ℝ) ≤ x := by exact_mod_cast h
    rcases hne with hlt | hne
    · linarith only [hlt, hH, h']
    · exact absurd rfl hne
  | p :: ps, x, H, h, y, hx, hH, _, hm => by
    simp only [chain, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have hlo : (p.lo : ℝ) ≤ y := by
      have h1' : (p.lo : ℝ) ≤ x + δ := by exact_mod_cast h1
      rcases hm with h0 | ⟨⟨n, hn⟩, ⟨m, hm⟩, hlt⟩
      · rw [h0] at h1'; push_cast at h1'; linarith only [h1', hx]
      · rcases eq_or_lt_of_le hδ with h0 | hδ'
        · rw [← h0] at h1'; push_cast at h1'; linarith only [h1', hx]
        · have hδr : (0 : ℝ) < δ := by exact_mod_cast hδ'
          rw [hn, hm] at hlt
          have hmn : m < n := by
            have := lt_of_mul_lt_mul_right hlt hδr.le; exact_mod_cast this
          have : (m : ℝ) + 1 ≤ n := by exact_mod_cast hmn
          rw [hn]; rw [hm] at h1'
          nlinarith only [this, hδr, h1']
    by_cases hy : y ≤ p.hi
    · exact ⟨p, List.mem_cons_self .., hlo, hy⟩
    · have hy' : (p.hi : ℝ) < y := lt_of_not_ge hy
      obtain ⟨q, hq, hq'⟩ := chain_cover hδ ps p.hi H h3 y hy'.le hH (Or.inl hy') (by
        by_cases hδ0 : δ = 0
        · exact Or.inl hδ0
        rcases hm with h0 | ⟨hn, -⟩
        · exact Or.inl h0
        · rcases h2 with h2 | h2
          · exact Or.inl h2
          · refine Or.inr ⟨hn, ?_, hy'⟩
            simp only [chain.isMulQ, beq_iff_eq] at h2
            refine ⟨(p.hi / δ).num, ?_⟩
            have e : (((p.hi / δ).num : ℤ) : ℚ) = p.hi / δ := Rat.intCast_num_of_den_eq_one h2
            have e' : (((p.hi / δ).num : ℤ) : ℝ) * δ = p.hi := by
              have : (((p.hi / δ).num : ℤ) : ℚ) * δ = p.hi := by rw [e]; field_simp
              exact_mod_cast this
            exact e'.symm)
      exact ⟨q, List.mem_cons_of_mem _ hq, hq'⟩

/-- The domain of a branch, `[L, H]`, and the gap `δ`. -/
def Kind.dom : Kind → ℚ × ℚ × ℚ
  | .asinLo => (1 / 2 ^ 12, 1 / 2, 0)
  | .acosLoPos | .acosLoNeg => (0, 1 / 2, 0)
  | .asinHi | .acosHiNeg => (1 / 2, 1, 1 / 2 ^ 24)
  | .acosHiPos => (1 / 2, 1 - 1 / 2 ^ 24, 1 / 2 ^ 24)
  | .atanLo => (1 / 2 ^ 12, 1, 0)
  | .atanHi => (0, 1, 0)

/-- Every piece checked, and the pieces cover the domain. -/
def Kind.allOK (k : Kind) (ps : List Piece) : Bool :=
  decide (ps ≠ []) && chain.isMulQ (k.dom.1 - k.dom.2.2) k.dom.2.2 &&
    chain k.dom.2.2 (k.dom.1 - k.dom.2.2) ps k.dom.2.1 && ps.all (kindOK k)

theorem Kind.dom_nonneg (k : Kind) : 0 ≤ k.dom.2.2 := by cases k <;> simp [Kind.dom]

/-- **A checked piece holds every input of the domain** (a multiple of `δ` when `δ > 0`). -/
theorem Kind.piece {k : Kind} {ps : List Piece} (h : k.allOK ps = true) {y : ℝ}
    (hL : (k.dom.1 : ℝ) ≤ y) (hH : y ≤ k.dom.2.1)
    (hm : k.dom.2.2 = 0 ∨ ∃ n : ℤ, y = n * k.dom.2.2) :
    ∃ p ∈ ps, kindOK k p = true ∧ (p.lo : ℝ) ≤ y ∧ y ≤ p.hi := by
  simp only [Kind.allOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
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

end Mathri.Atan.P1
