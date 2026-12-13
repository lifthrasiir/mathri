/-
A passing `Mathri.LaneGeo.checkS` of points (`SCfg.pt`) and the strict axioms of the binary32
interval versions: a checked lane `V` has no binary32 value within its margin (`RegionS.farVal`),
and an excepted lane checked by `betweenS` lies strictly between two neighbours `N·2^U` and `(N+1)·2^U` of
one grid (`RegionS.between`).
-/
module

public import Mathri.F32.ScalePt

@[expose] public section

namespace Mathri.LaneGeo

open FloatLib.Numerics.Packed

/-- Lane `j` lies strictly between `N·2^s` and `(N+1)·2^s` in lane units, block exponent `E`: with
no margin, the proof of a hard case of an interval version (strictly, so that it is no binary32). -/
def betweenS (P L : Nat) (cLo cHi : List Nat) (aLo aHi E0 rLo rHi : Nat) (j s N E : Nat) : Bool :=
  let st := chainS P rLo rHi (j / 2 ^ L) (aLo, aHi, E0)
  Nat.beq st.2.2 E && Nat.blt (N * pow2 s) (laneLo P cLo st (j % 2 ^ L)) &&
    Nat.blt (laneHi P cHi st (j % 2 ^ L)) ((N + 1) * pow2 s)

/-- `betweenS` of a region. -/
def RegionS.betweenOK (R : RegionS) (j s N E : Nat) : Bool :=
  betweenS R.C.P R.cLo.length R.cLo R.cHi R.aLo R.aHi R.E0 R.rLo R.rHi j s N E

end Mathri.LaneGeo

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics.Packed
open Mathri.LaneGeo

/-- **A lane checked by `betweenS`** lies strictly between `N·2^U` and `(N+1)·2^U`,
`U = s + E - 150 - P`. -/
theorem RegionS.between {R : RegionS} (h : R.OK) (hp : R.parts ≠ []) {A ρ : ℝ}
    (hc : ConstEnc R.C.P R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi A ρ) {J s N E : ℕ}
    (hh : R.betweenOK J s N E = true) {V : ℝ} (hV : V = A * ρ ^ J * 2 ^ ((R.E0 : ℤ) - 150)) :
    (N : ℝ) * 2 ^ ((s : ℤ) + E - 150 - R.C.P) < V ∧
      V < ((N : ℝ) + 1) * 2 ^ ((s : ℤ) + E - 150 - R.C.P) := by
  obtain ⟨p, hpm⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨-, hlen⟩ := checkS_facts (h.parts p hpm)
  unfold RegionS.betweenOK betweenS at hh
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, pow2_eq] at hh
  obtain ⟨⟨hE, hlo⟩, hhi⟩ := hh
  set L := R.cLo.length
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := lane_enc hc hlen (J / 2 ^ L) hj (E0 := R.E0)
  rw [Nat.div_add_mod', ← hV, hE] at e1 e2
  have hD := two_zpow_pos' ((E : ℤ) - 150)
  have hP : (0 : ℝ) < 2 ^ R.C.P := by positivity
  have e : (2 : ℝ) ^ ((s : ℤ) + E - 150 - R.C.P) = 2 ^ s * 2 ^ ((E : ℤ) - 150) / 2 ^ R.C.P := by
    rw [show (s : ℤ) + E - 150 - R.C.P = (s : ℤ) + ((E : ℤ) - 150) - R.C.P by ring,
      zpow_sub₀ two_ne_zero, zpow_add₀ two_ne_zero, zpow_natCast, zpow_natCast]
  rw [e]
  have l1 : ((N * 2 ^ s : ℕ) : ℝ) < 2 ^ R.C.P * (V / 2 ^ ((E : ℤ) - 150)) :=
    lt_of_lt_of_le (by exact_mod_cast hlo) e1
  have l2 : 2 ^ R.C.P * (V / 2 ^ ((E : ℤ) - 150)) < (((N + 1) * 2 ^ s : ℕ) : ℝ) :=
    lt_of_le_of_lt e2 (by exact_mod_cast hhi)
  push_cast at l1 l2
  have eV : 2 ^ R.C.P * (V / 2 ^ ((E : ℤ) - 150)) * 2 ^ ((E : ℤ) - 150) / 2 ^ R.C.P = V := by
    field_simp
  constructor
  · calc (N : ℝ) * (2 ^ s * 2 ^ ((E : ℤ) - 150) / 2 ^ R.C.P)
          = (N * 2 ^ s) * 2 ^ ((E : ℤ) - 150) / 2 ^ R.C.P := by ring
      _ < 2 ^ R.C.P * (V / 2 ^ ((E : ℤ) - 150)) * 2 ^ ((E : ℤ) - 150) / 2 ^ R.C.P := by gcongr
      _ = V := eV
  · calc V = 2 ^ R.C.P * (V / 2 ^ ((E : ℤ) - 150)) * 2 ^ ((E : ℤ) - 150) / 2 ^ R.C.P := eV.symm
      _ < ((N : ℝ) + 1) * 2 ^ s * 2 ^ ((E : ℤ) - 150) / 2 ^ R.C.P := by gcongr
      _ = _ := by ring

/-- A positive binary32 value is `n·2^e`, `n < 2^24`, `e ≥ -149`. -/
private theorem nat_mul_of_pos {y : Binary32} (hy : Fin32 y) (h0 : 0 < val y) :
    ∃ n : ℕ, ∃ e : ℤ, val y = n * 2 ^ e ∧ n < 2 ^ 24 ∧ -149 ≤ e := by
  obtain ⟨m, e, hv, hm, he⟩ := onGrid_val hy
  have hm0 : 0 < m := by
    by_contra hc
    have : (m : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 hc
    have := mul_nonpos_of_nonpos_of_nonneg this (two_zpow_pos' e).le
    linarith only [this, hv, h0]
  refine ⟨m.toNat, e, ?_, by have := abs_lt.1 hm; omega, he⟩
  rw [hv]; congr 1; exact_mod_cast (Int.toNat_of_nonneg hm0.le).symm

/-- **A lane of a region of points has no binary32 value within its margin** `m < V`. -/
theorem RegionS.farVal {R : RegionS} (h : R.OK) (hpt : R.C.pt = true) {A ρ : ℝ}
    (hc : ConstEnc R.C.P R.cLo R.cHi R.aLo R.aHi R.rLo R.rHi A ρ) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.cLo.length)
    (hexc : (J / 2 ^ R.cLo.length, J % 2 ^ R.cLo.length) ∉ R.exc) {V m : ℝ}
    (hV : V = A * ρ ^ J * 2 ^ ((R.E0 : ℤ) - 150)) (hm : m ≤ R.C.K / 2 ^ R.C.M * V) (hmV : m < V)
    {y : Binary32} (hy : Fin32 y) (hx : |val y - V| ≤ m) : False := by
  have h0 : 0 < val y := by have := (abs_le.1 hx).1; linarith only [this, hmV]
  obtain ⟨n, e, hv, hn, he⟩ := nat_mul_of_pos hy h0
  rw [hv] at hx
  exact RegionS.far h hpt hc hJ hexc hV hm he hn hx

end Mathri.F32
