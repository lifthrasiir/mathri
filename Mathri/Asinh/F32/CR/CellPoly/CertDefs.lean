/-
What the index `Mathri.Asinh.F32.CR.CellPoly.Cert` states of each region of the certificates of
`Mathri.TMD.asinhf_cell`, `acoshf_cell` and `atanhf_cell` (tools/gen/hyp/gen_asinhf_cell_cert.py): the
regions of the points `g = (2^24 + J)·2^(KB-24)` of the 25-bit grid, one per output binade `2^KB`,
checked against the binary32 numbers.
-/
module

public import Mathri.F32.LaneHyp
public import Mathri.F32.LaneTanh
public import Mathri.F32.ExpEnc

@[expose] public section

namespace Mathri.Asinh.F32.CR.CellPoly.Cert

open Mathri.LaneGeo Mathri.F32

/-- A region of `sinh` or `cosh` over the points `g = (2^24 + J)·2^(k-37)`: its checks against the
binary32 numbers, with the margin `Km·2^-60`, and the constants `ρ = e^(2^(k-37))`, `τ = 1/ρ`,
`A = e^(2^(k-13))·2^kn/2^kp` and `B = e^(-2^(k-13))·2^kn/2^kp`, with `E0 + kn = 149 + kp`; each
excepted lane near a binary32 number is near one word checked directly (`known`). -/
structure HypOK (R : RegionH) (sg : Bool) (known : ℕ → Bool) (Km k kp kn : ℕ) : Prop where
  ok : R.OK
  parts : R.parts ≠ []
  P : R.C.P = 96
  K : R.C.K = Km
  M : R.C.M = 60
  sg : R.C.sg = sg
  pt : R.C.pt = true
  Kx : R.Kx = Km
  Mx : R.Mx = 60
  len : R.cLo.length = 16
  cs : expListOK 96 (2 ^ (k + 11)) R.cLo R.cHi = true
  ds : expNListOK 96 (2 ^ (k + 11)) R.dLo R.dHi = true
  r : expOK 96 false (2 ^ (k + 27)) 0 0 R.rLo R.rHi = true
  s : expOK 96 true (2 ^ (k + 27)) 0 0 R.sLo R.sHi = true
  a : expOK 96 false (2 ^ (k + 35)) kp kn R.st0.aLo R.st0.aHi = true
  b : expOK 96 true (2 ^ (k + 35)) kp kn R.st0.bLo R.st0.bHi = true
  E0 : R.st0.E + kn = 149 + kp
  near : ∀ J ∈ R.hard, ∃ dd N E : ℕ, R.nearOK J dd N E = true ∧ known (nearWord E dd N) = true

theorem near_of {R : RegionH} {near : List (ℕ × ℕ × ℕ × ℕ)} {known : ℕ → Bool}
    (hh : R.hard = near.map (·.1))
    (ha : near.all (fun c => R.nearOK c.1 c.2.1 c.2.2.1 c.2.2.2 &&
      known (nearWord c.2.2.2 c.2.1 c.2.2.1)) = true) :
    ∀ J ∈ R.hard, ∃ dd N E : ℕ, R.nearOK J dd N E = true ∧ known (nearWord E dd N) = true := by
  intro J hJ
  rw [hh, List.mem_map] at hJ
  obtain ⟨c, hc, rfl⟩ := hJ
  have := List.all_eq_true.1 ha c hc
  simp only [Bool.and_eq_true] at this
  exact ⟨c.2.1, c.2.2.1, c.2.2.2, this.1, this.2⟩

/-- A region of `tanh` over the points `g = (2^24 + J)·2^(k-36)`: its checks against the binary32
numbers, with the margin `Km·2^-60`, and the constants `e^(2^(k-35)·2^i)`, `e^(2^(k-35)·2^L)` and
`e^(2^(k-11))`; each excepted lane near a binary32 number is near one word checked directly
(`known`). -/
structure TanhOK (R : RegionT) (known : ℕ → Bool) (Km k : ℕ) : Prop where
  ok : R.OK
  parts : R.parts ≠ []
  P : R.C.P = 96
  K : R.C.K = Km
  M : R.C.M = 60
  pt : R.C.pt = true
  Kx : R.Kx = Km
  Mx : R.Mx = 60
  cs : expListOK 96 (2 ^ (k + 13)) (R.cs.map Prod.fst) (R.cs.map Prod.snd) = true
  r : expOK 96 false (2 ^ (k + 13) * 2 ^ R.cs.length) 0 0 R.r.1 R.r.2 = true
  e0 : expOK 96 false (2 ^ (k + 37)) 0 0 R.e0.1 R.e0.2 = true
  near : ∀ J ∈ R.hard, ∃ dd N : ℕ, R.nearOK J dd N = true ∧ known (nearWord R.C.E dd N) = true

theorem near_ofT {R : RegionT} {near : List (ℕ × ℕ × ℕ)} {known : ℕ → Bool}
    (hh : R.hard = near.map (·.1))
    (ha : near.all (fun c => R.nearOK c.1 c.2.1 c.2.2 && known (nearWord R.C.E c.2.1 c.2.2)) = true) :
    ∀ J ∈ R.hard, ∃ dd N : ℕ, R.nearOK J dd N = true ∧ known (nearWord R.C.E dd N) = true := by
  intro J hJ
  rw [hh, List.mem_map] at hJ
  obtain ⟨c, hc, rfl⟩ := hJ
  have := List.all_eq_true.1 ha c hc
  simp only [Bool.and_eq_true] at this
  exact ⟨c.2.1, c.2.2, this.1, this.2⟩

end Mathri.Asinh.F32.CR.CellPoly.Cert
