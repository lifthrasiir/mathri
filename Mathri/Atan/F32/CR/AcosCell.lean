/-
The kernel checks of the binary32 `acos` table-maker's dilemma (`Mathri.Atan.F32.CR.AcosCert`).

* `ccellOK`: one input checked directly. `arccos x` lies strictly between the midpoints around its
  result `Ng·2^(kk-47)`, by enclosures of `cos` at them (of `-cos` past `π/2`), since `cos` is
  decreasing on `[0, π]`; `hardCCellOK` for a listed hard case.
* `marginOK`: the margin `K·2^-60` of a region's lanes bounds `b·(sin μ + 2^-40)`, from the
  enclosures `aLo` of its first lane and `bHi` of `sin μ` there.
* `aloneOK`: one lane checked alone with the margin `K·2^-60`, from its own enclosure and `μ`.
* `AcosOK`: what `Mathri.Atan.F32.CR.TMDAcosNear` needs of a region.
-/
module

public import Mathri.Log.F32.CR.Cell
public import Mathri.Atan.F32.CR.TMD
public import Mathri.F32.TrigEnc

@[expose] public section

namespace Mathri.Atan.F32.CR

open Mathri.F32 Mathri.LaneGeo
open Mathri.Log.F32.CR (wordQ cellLo cellHi cellWord cellQ wordOK)

/-! ## Cells -/

/-- An input word `w`, the cell of its result `Ng·2^(kk-47)`, and `2^96·cos` (or `-cos`, when
`nlo`, `nhi`) and `2^96·sin` enclosed at the cell's midpoints: `lo` below, `hi` above. -/
structure CCell where
  w : ℕ
  Ng : ℕ
  kk : ℕ
  nlo : Bool
  lo : RQ
  nhi : Bool
  hi : RQ

/-- The enclosures `q` of `cos` (or `-cos`, when `neg`) and `sin` at `n·2^-48`. -/
def trigS (neg : Bool) (n : ℕ) (q : RQ) : Bool :=
  if neg then trigNOK 96 n 0 0 q.cLo q.cHi q.sLo q.sHi else trigQ 96 n 0 0 q

/-- `cos μ_hi < x < cos μ_lo`, `x = ±xn/xd` (`-` when `sg`), with `μ_hi ≤ 3`. -/
def ccellOK (c : CCell) (sg : Bool) (xn xd : ℕ) : Bool :=
  Nat.ble (2 ^ 23) c.Ng && Nat.blt c.Ng (2 ^ 24) && Nat.ble 1 c.kk && Nat.ble c.kk 30 &&
    Nat.blt 0 xd && Nat.ble (cellHi c.Ng c.kk) (3 * 2 ^ 48) &&
    trigS c.nlo (cellLo c.Ng c.kk) c.lo && trigS c.nhi (cellHi c.Ng c.kk) c.hi &&
    (if sg then
      (Nat.blt 0 xn && (!c.nlo || Nat.blt (c.lo.cHi * xd) (2 ^ 96 * xn))) &&
        (c.nhi && Nat.blt (2 ^ 96 * xn) (c.hi.cLo * xd))
    else
      (!c.nlo && Nat.blt (2 ^ 96 * xn) (c.lo.cLo * xd)) &&
        (if c.nhi then Nat.blt 0 c.hi.cLo else Nat.blt (c.hi.cHi * xd) (2 ^ 96 * xn)))

/-- A hard case of `hard`: `arccos x` lies in the cell of its listed result. -/
def hardCCellOK (hard : List (ℕ × ℕ)) (c : CCell) : Bool :=
  Mathri.F32.decodes c.w ((if Nat.ble (2 ^ 31) c.w then -1 else 1) * (wordQ (c.w % 2 ^ 31)).1 /
      (wordQ (c.w % 2 ^ 31)).2) &&
    ccellOK c (Nat.ble (2 ^ 31) c.w) (wordQ (c.w % 2 ^ 31)).1 (wordQ (c.w % 2 ^ 31)).2 &&
    hard.lookup c.w == some (cellWord false c.Ng c.kk) &&
    Mathri.F32.decodes (cellWord false c.Ng c.kk) (cellQ false c.Ng c.kk)

/-! ## Regions -/

/-- `trigOK`, or `trigNOK` (of `-cos`) when `neg`. -/
def trigSt : Bool → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | true, P, n, kp, kn, clo, chi, slo, shi => trigNOK P n kp kn clo chi slo shi
  | false, P, n, kp, kn, clo, chi, slo, shi => trigOK P n kp kn clo chi slo shi

/-- The midpoint `μ_J = (2^24 + 2J + 1)·2^(k-36)`, in units of `2^-48`. -/
def mun (k J : ℕ) : ℕ := (2 ^ 24 + 2 * J + 1) * 2 ^ (k + 12)

/-- `12·(2^24 + 2J + 1)·2^k·(2^48 + 1)·(bHi·2^(kp+40) + 2^(96+kn))`: the bound `b·(sin μ + 2^-40)`
at `μ_J`, `sin μ ≤ bHi·2^kp/2^(96+kn)`, times `2^(177+96+kn)`. -/
def marginN (k J kp kn bHi : ℕ) : ℕ :=
  12 * (2 ^ 24 + 2 * J + 1) * 2 ^ k * (2 ^ 48 + 1) * (bHi * 2 ^ (kp + 40) + 2 ^ (96 + kn))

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

/-- The midpoint of lane `i` of a region from `Jst`: decreasing for `x > 0`, increasing for `x < 0`. -/
def laneJ (neg : Bool) (Jst i : ℕ) : ℕ := if neg then Jst + i else Jst - i

/-- A region of the midpoints `μ_J = (2^24 + 2J + 1)·2^(k-36)` from `Jst`, lanes `|cos μ|`: its
checks of points; the constants `cos`, `sin` at `2^i·d`, `d = 2^(k-35)`, and `|cos μ|`, `sin μ` at
`μ_Jst` times `2^kn/2^kp`, with `E0 + kn = 150 + kp`; its margin, up to `μ_Jmax`; and each excepted
lane near one listed word (`listed`), checked alone, or (`x < 0`, `k = 13`) at `J ≥ 4787169`. -/
structure AcosOK (R : RegionR) (listed : Bool → ℕ → Bool) (neg : Bool) (k Jst Jmax kp kn : ℕ) :
    Prop where
  ok : R.OK
  parts : R.parts ≠ []
  P : R.C.P = 96
  M : R.C.M = 60
  pt : R.C.pt = true
  Kx : R.Kx = R.C.K
  Mx : R.Mx = 60
  cs : trigListOK 96 (2 ^ (k + 13)) R.cs = true
  c : trigQ 96 (2 ^ (k + 13) * 2 ^ R.cs.length) 0 0 R.c = true
  st0 : trigSt neg 96 (mun k Jst) kp kn R.st0.aLo R.st0.aHi R.st0.bLo R.st0.bHi = true
  E0 : R.st0.E + kn = 150 + kp
  margin : marginOK k Jmax kp kn R.C.K R.st0.aLo R.st0.bHi = true
  near : ∀ i ∈ R.hard, (∃ dd N E : ℕ, R.nearOK i dd N E = true ∧ listed neg (nearWord E dd N) = true) ∨
    (∃ K, aloneOK R k (laneJ neg Jst i) kp kn K i = true) ∨ (neg = true ∧ k = 13 ∧ 4787169 ≤ Jst + i)

theorem acos_hard_of {R : RegionR} {listed : Bool → ℕ → Bool} {neg : Bool} {k Jst kp kn : ℕ}
    {near : List (ℕ × ℕ × ℕ × ℕ)} {alone : List (ℕ × ℕ)} {top : List ℕ}
    (hh : R.hard = near.map (·.1) ++ alone.map (·.1) ++ top)
    (ha : near.all (fun c => R.nearOK c.1 c.2.1 c.2.2.1 c.2.2.2) = true)
    (hl : near.all (fun c => listed neg (nearWord c.2.2.2 c.2.1 c.2.2.1)) = true)
    (hal : alone.all (fun c => aloneOK R k (laneJ neg Jst c.1) kp kn c.2 c.1) = true)
    (ht : top.all (fun i => neg && k == 13 && Nat.ble 4787169 (Jst + i)) = true) :
    ∀ i ∈ R.hard, (∃ dd N E : ℕ, R.nearOK i dd N E = true ∧ listed neg (nearWord E dd N) = true) ∨
      (∃ K, aloneOK R k (laneJ neg Jst i) kp kn K i = true) ∨
        (neg = true ∧ k = 13 ∧ 4787169 ≤ Jst + i) := by
  intro i hi
  rw [hh, List.mem_append, List.mem_append, List.mem_map, List.mem_map] at hi
  rcases hi with (⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩) | hi
  · exact Or.inl ⟨c.2.1, c.2.2.1, c.2.2.2, List.all_eq_true.1 ha c hc, List.all_eq_true.1 hl c hc⟩
  · exact Or.inr (Or.inl ⟨c.2, List.all_eq_true.1 hal c hc⟩)
  · have := List.all_eq_true.1 ht i hi
    simp only [Bool.and_eq_true, beq_iff_eq, Nat.ble_eq] at this
    exact Or.inr (Or.inr ⟨this.1.1, this.1.2, this.2⟩)

end Mathri.Atan.F32.CR
