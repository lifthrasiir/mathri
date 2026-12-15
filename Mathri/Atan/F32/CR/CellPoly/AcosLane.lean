/-
The kernel checks of the regions of `Mathri.TMD.acosf_cell` (`Mathri.Atan.F32.CR.CellPoly.CertAcos`):
the lanes are `|cos μ_J|` at the points `μ_J = (2^24 + J)·2^(k-36)` of the 25-bit grid, checked
against the binary32 inputs (`Mathri.LaneGeo.checkR`), with the margin `b = 2^-49·F` of the axiom.

* `marginOK`: the margin `K·2^-60` of a region's lanes bounds `b·(sin μ + 2^-40)`, from the
  enclosures `aLo` of its first lane and `bHi` of `sin μ` there.
* `aloneOK`: one lane checked alone with the margin `K·2^-60`, from its own enclosure and `μ`.
* `AcosCellOK`: what `Mathri.Atan.F32.CR.CellPoly.TMDNearAcos` needs of a region.
-/
module

public import Mathri.F32.TrigEnc

@[expose] public section

namespace Mathri.Atan.F32.CR.CellPoly

open Mathri.F32 Mathri.LaneGeo

/-- `trigOK`, or `trigNOK` (of `-cos`) when `neg`. -/
def trigSt : Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | true, P, n, kp, kn, clo, chi, slo, shi => trigNOK P n kp kn clo chi slo shi
  | false, P, n, kp, kn, clo, chi, slo, shi => trigOK P n kp kn clo chi slo shi

/-- The point `μ_J = (2^24 + J)·2^(k-36)`, in units of `2^-48`. -/
def mun (k J : ℕ) : ℕ := (2 ^ 24 + J) * 2 ^ (k + 12)

/-- `16·(2^24 + J)·2^k·(2^48 + 1)·(bHi·2^(kp+40) + 2^(96+kn))`: the bound `b·(sin μ + 2^-40)` at
`μ_J`, `b = 2^-49·F`, `sin μ ≤ bHi·2^kp/2^(96+kn)`, times `2^(177+96+kn)`. -/
def marginN (k J kp kn bHi : ℕ) : ℕ :=
  16 * (2 ^ 24 + J) * 2 ^ k * (2 ^ 48 + 1) * (bHi * 2 ^ (kp + 40) + 2 ^ (96 + kn))

/-- The margin `K·2^-60` of lanes at least `aLo·2^kp/2^(96+kn)` bounds `b·(sin μ + 2^-40)` up to
`μ_J`. -/
def marginOK (k J kp kn K aLo bHi : ℕ) : Bool :=
  Nat.ble (marginN k J kp kn bHi * 2 ^ 60) (K * aLo * 2 ^ kp * 2 ^ 177)

/-- Lane `i` of `R`, at `μ_J`, checked alone with the margin `K·2^-60`, which bounds
`b·(sin μ + 2^-40)` from its own lower enclosure. -/
def aloneOK (R : RegionR) (k J kp kn K i : ℕ) : Bool :=
  laneR R.C K 60 R.cs R.st0 R.c i &&
    Nat.ble (marginN k J kp kn R.st0.bHi * 2 ^ 60 * 2 ^ 150 * 2 ^ 96)
      (K * lnLoR R.C.P R.cs (chainR R.C.P R.c (i / 2 ^ R.cs.length) R.st0) (i % 2 ^ R.cs.length) *
        2 ^ (chainR R.C.P R.c (i / 2 ^ R.cs.length) R.st0).E * 2 ^ 177 * 2 ^ (96 + kn))

/-- The point of lane `i` of a region from `Jst`: decreasing for `x > 0`, increasing for `x < 0`. -/
def laneJ (neg : Bool) (Jst i : ℕ) : ℕ := if neg then Jst + i else Jst - i

/-- The first `J` of the last region (`x < 0`, `k = 13`) whose points lie above every point near an
input above `-1`: `μ_J ≥ 3.14135`. -/
def topJ : ℕ := 9574338

/-- A region of the points `μ_J = (2^24 + J)·2^(k-36)` from `Jst`, lanes `|cos μ|`: its checks of
points; the constants `cos`, `sin` at `2^i·d`, `d = 2^(k-36)`, and `|cos μ|`, `sin μ` at `μ_Jst`
times `2^kn/2^kp`, with `E0 + kn = 150 + kp`; its margin, up to `μ_Jmax`; and each excepted lane near
one word checked directly (`listed`), checked alone, or (`x < 0`, `k = 13`) at `J ≥ topJ`. -/
structure AcosCellOK (R : RegionR) (listed : Bool → ℕ → Bool) (neg : Bool) (k Jst Jmax kp kn : ℕ) :
    Prop where
  ok : R.OK
  parts : R.parts ≠ []
  P : R.C.P = 96
  M : R.C.M = 60
  pt : R.C.pt = true
  Kx : R.Kx = R.C.K
  Mx : R.Mx = 60
  cs : trigListOK 96 (2 ^ (k + 12)) R.cs = true
  c : trigQ 96 (2 ^ (k + 12) * 2 ^ R.cs.length) 0 0 R.c = true
  st0 : trigSt neg 96 (mun k Jst) kp kn R.st0.aLo R.st0.aHi R.st0.bLo R.st0.bHi = true
  E0 : R.st0.E + kn = 150 + kp
  margin : marginOK k Jmax kp kn R.C.K R.st0.aLo R.st0.bHi = true
  near : ∀ i ∈ R.hard, (∃ dd N E : ℕ, R.nearOK i dd N E = true ∧ listed neg (nearWord E dd N) = true) ∨
    (∃ K, aloneOK R k (laneJ neg Jst i) kp kn K i = true) ∨ (neg = true ∧ k = 13 ∧ topJ ≤ Jst + i)

theorem acos_hard_of {R : RegionR} {listed : Bool → ℕ → Bool} {neg : Bool} {k Jst kp kn : ℕ}
    {near : List (ℕ × ℕ × ℕ × ℕ)} {alone : List (ℕ × ℕ)} {top : List ℕ}
    (hh : R.hard = near.map (·.1) ++ alone.map (·.1) ++ top)
    (ha : near.all (fun c => R.nearOK c.1 c.2.1 c.2.2.1 c.2.2.2) = true)
    (hl : near.all (fun c => listed neg (nearWord c.2.2.2 c.2.1 c.2.2.1)) = true)
    (hal : alone.all (fun c => aloneOK R k (laneJ neg Jst c.1) kp kn c.2 c.1) = true)
    (ht : top.all (fun i => neg && k == 13 && Nat.ble topJ (Jst + i)) = true) :
    ∀ i ∈ R.hard, (∃ dd N E : ℕ, R.nearOK i dd N E = true ∧ listed neg (nearWord E dd N) = true) ∨
      (∃ K, aloneOK R k (laneJ neg Jst i) kp kn K i = true) ∨
        (neg = true ∧ k = 13 ∧ topJ ≤ Jst + i) := by
  intro i hi
  rw [hh, List.mem_append, List.mem_append, List.mem_map, List.mem_map] at hi
  rcases hi with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | hi
  · exact Or.inl ⟨c.2.1, c.2.2.1, c.2.2.2, List.all_eq_true.1 ha c hc, List.all_eq_true.1 hl c hc⟩
  · exact Or.inr (Or.inl ⟨c.2, List.all_eq_true.1 hal c hc⟩)
  · have := List.all_eq_true.1 ht i hi
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
    exact Or.inr (Or.inr ⟨this.1.1, this.1.2, this.2⟩)

end Mathri.Atan.F32.CR.CellPoly
