/-
What a passing `Mathri.LaneGeo.checkH` of points (`HCfg.pt`) says about real numbers: a checked lane
`V = (A·ρ^J ± B·τ^J)·2^(E0-150)` has no binary32 number `x = n·2^e` within its margin
(`RegionH.far`), and an excepted lane checked by `nearH` has exactly one, `N·2^ulpE(KB)`
(`RegionH.near`).
-/
module

public import Mathri.F32.HypReal
public import Mathri.F32.ScalePt

@[expose] public section

namespace Mathri.F32

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Numerics.Packed
open Mathri.LaneGeo

/-- **A lane of a region of points** outside its hard lanes has no binary32 number within
`m ≤ min(K/2^M, Kx/2^Mx)·V`. -/
theorem RegionH.far {R : RegionH} (h : R.OK) (hpt : R.C.pt = true) (hp : R.parts ≠ []) {A B ρ τ : ℝ}
    (hc : ConstEncH R.C.P R.cLo R.cHi R.dLo R.dHi R.st0 R.rLo R.rHi R.sLo R.sHi A B ρ τ) {J : ℕ}
    (hJ : J < R.nb * 2 ^ R.cLo.length) (hJh : J ∉ R.hard) {V m : ℝ}
    (hV : V = hval R.C.sg A B ρ τ J * 2 ^ ((R.st0.E : ℤ) - 150))
    (hm : m ≤ R.C.K / 2 ^ R.C.M * V) (hmx : m ≤ R.Kx / 2 ^ R.Mx * V)
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24) (hx : |(n : ℝ) * 2 ^ e - V| ≤ m) : False := by
  set L := R.cLo.length
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨hP, hl1, hl2, hl3⟩ := checkH_facts (h.parts p0 hp0)
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := laneH_enc (sg := R.C.sg) hc hl1 hl2 hl3 (J / 2 ^ L) hj
  rw [Nat.div_add_mod', ← hV] at e1 e2
  have go : ∀ {K M : ℕ}, LaneOK true R.C.P
      (chainH R.C.P R.C.sg R.rLo R.rHi R.sLo R.sHi (J / 2 ^ L) R.st0).E
      (lnLo R.C.P R.C.sg R.cLo R.dLo R.dHi
        (chainH R.C.P R.C.sg R.rLo R.rHi R.sLo R.sHi (J / 2 ^ L) R.st0) (J % 2 ^ L))
      (lnHi R.C.P R.C.sg R.cHi R.dLo R.dHi
        (chainH R.C.P R.C.sg R.rLo R.rHi R.sLo R.sHi (J / 2 ^ L) R.st0) (J % 2 ^ L))
      (cl M (lnHi R.C.P R.C.sg R.cHi R.dLo R.dHi
        (chainH R.C.P R.C.sg R.rLo R.rHi R.sLo R.sHi (J / 2 ^ L) R.st0) (J % 2 ^ L)) K) →
      m ≤ K / 2 ^ M * V → False := fun hok hm' =>
    far_of_lane hok hP (e1 (lt_of_lt_of_le (Nat.two_pow_pos _) hok.lo_ge)) e2 (margin_le hm' e2)
      he hn hx
  by_cases hexc : (J / 2 ^ L, J % 2 ^ L) ∈ R.exc
  · have hx := List.all_eq_true.1 h.exc _ hexc
    rw [show J / 2 ^ L * 2 ^ R.cLo.length + J % 2 ^ L = J from Nat.div_add_mod' J _] at hx
    simp only [Bool.or_eq_true, List.contains_iff_mem, hJh, false_or] at hx
    have hok := laneH_sound hx
    rw [hpt] at hok
    exact go hok hmx
  · have hblk : J / 2 ^ L < R.nb := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hcov := h.cover
    unfold RegionH.covers at hcov
    simp only [List.all_eq_true, List.mem_range, List.any_eq_true, Bool.and_eq_true, Nat.ble_eq,
      Nat.blt_eq] at hcov
    obtain ⟨p, hp, hp1, hp2⟩ := hcov _ hblk
    have hok := checkH_sound (h.parts p hp) (J / 2 ^ L - p.1) (by omega) (J % 2 ^ L) hj
      (by rw [Nat.add_sub_cancel' hp1, mem_excAt]; exact hexc)
    rw [Nat.add_sub_cancel' hp1, hpt] at hok
    exact go hok hm

/-- A lane enclosing `V`, whose margin meets only the point `N·2^s` of the grid of binade `dd`:
the only binary32 number within `m` of `V` is `N·2^ulpE(KB)`, `KB = E - 151 + dd`. -/
theorem near_of_enc {P E dd N lo hi mg : ℕ} (hP : 26 ≤ P) {V m : ℝ}
    (e1 : (lo : ℝ) ≤ 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)))
    (e2 : 2 ^ P * (V / 2 ^ ((E : ℤ) - 150)) ≤ hi)
    (hmg : 2 ^ P * (m / 2 ^ ((E : ℤ) - 150)) ≤ mg)
    (hlo : 2 ^ (P + dd - 1) + mg ≤ lo) (hhi : hi + mg < 2 ^ (P + dd))
    (hk1 : (N - 1) * 2 ^ gridS P E dd + mg < lo) (hk2 : hi + mg < (N + 1) * 2 ^ gridS P E dd)
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24) (hx : |(n : ℝ) * 2 ^ e - V| ≤ m) :
    (n : ℝ) * 2 ^ e = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) := by
  set KB : ℤ := (E : ℤ) - 151 + dd
  set D : ℝ := 2 ^ ((E : ℤ) - 150)
  have hD : 0 < D := two_zpow_pos' _
  have hx' := abs_le.1 hx
  -- the binade of `x`
  have hb1 : (2 : ℝ) ^ KB ≤ n * 2 ^ e := by
    have l : (2 : ℝ) ^ (P + dd - 1) ≤ 2 ^ P * ((n * 2 ^ e) / D) := by
      have : ((2 ^ (P + dd - 1) + mg : ℕ) : ℝ) ≤ lo := by exact_mod_cast hlo
      push_cast at this
      have : 2 ^ P * (V / D) ≤ 2 ^ P * ((n * 2 ^ e) / D) + 2 ^ P * (m / D) := by
        rw [← mul_add, ← add_div]; gcongr; linarith only [hx'.1]
      linarith
    have hp1 : (2 : ℝ) ^ P * ((n * 2 ^ e) / D) < 2 ^ (P + dd) := by
      have : ((hi + mg : ℕ) : ℝ) < 2 ^ (P + dd) := by exact_mod_cast hhi
      push_cast at this
      have : 2 ^ P * ((n * 2 ^ e) / D) ≤ 2 ^ P * (V / D) + 2 ^ P * (m / D) := by
        rw [← mul_add, ← add_div]; gcongr; linarith only [hx'.2]
      linarith
    exact (binade_of dd l hp1 (by omega)).1
  obtain ⟨k, hk⟩ := mult_of_ge he hn hb1
  rw [hk] at hx ⊢
  obtain ⟨l1, l2⟩ := lane_of_mult hP e1 e2 hmg hx
  have hk' : k = N := by
    have a : (N - 1) * 2 ^ gridS P E dd < k * 2 ^ gridS P E dd := by omega
    have b : k * 2 ^ gridS P E dd < (N + 1) * 2 ^ gridS P E dd := by omega
    have a' := Nat.lt_of_mul_lt_mul_right a
    have b' := Nat.lt_of_mul_lt_mul_right b
    omega
  rw [hk']

/-- **An excepted lane of a region of points**, checked by `nearH`: the only binary32 number within
its margin is `N·2^ulpE(KB)`, `KB = E - 151 + dd`, normal unless `E + dd < 25`. -/
theorem RegionH.near {R : RegionH} (h : R.OK) (hp : R.parts ≠ []) {A B ρ τ : ℝ}
    (hc : ConstEncH R.C.P R.cLo R.cHi R.dLo R.dHi R.st0 R.rLo R.rHi R.sLo R.sHi A B ρ τ)
    {J dd N E : ℕ} (hh : R.nearOK J dd N E = true) {V m : ℝ}
    (hV : V = hval R.C.sg A B ρ τ J * 2 ^ ((R.st0.E : ℤ) - 150)) (hm : m ≤ R.C.K / 2 ^ R.C.M * V)
    {n : ℕ} {e : ℤ} (he : -149 ≤ e) (hn : n < 2 ^ 24) (hx : |(n : ℝ) * 2 ^ e - V| ≤ m) :
    (n : ℝ) * 2 ^ e = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) ∧ N < 2 ^ 24 ∧
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) := by
  set L := R.cLo.length
  obtain ⟨p0, hp0⟩ := List.exists_mem_of_ne_nil _ hp
  obtain ⟨hP, hl1, hl2, hl3⟩ := checkH_facts (h.parts p0 hp0)
  unfold RegionH.nearOK nearH at hh
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq, Nat.beq_eq, pow2_eq] at hh
  obtain ⟨⟨⟨⟨⟨⟨⟨hE, -⟩, hlo⟩, hhi⟩, hN1⟩, hN2⟩, hk1⟩, hk2⟩ := hh
  simp only [Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at hN1
  have hj : J % 2 ^ L < 2 ^ L := Nat.mod_lt _ (Nat.two_pow_pos _)
  obtain ⟨e1, e2⟩ := laneH_enc (sg := R.C.sg) hc hl1 hl2 hl3 (J / 2 ^ L) hj
  rw [Nat.div_add_mod', ← hV, hE] at e1 e2
  set lo := lnLo R.C.P R.C.sg R.cLo R.dLo R.dHi
    (chainH R.C.P R.C.sg R.rLo R.rHi R.sLo R.sHi (J / 2 ^ L) R.st0) (J % 2 ^ L)
  set hi := lnHi R.C.P R.C.sg R.cHi R.dLo R.dHi
    (chainH R.C.P R.C.sg R.rLo R.rHi R.sLo R.sHi (J / 2 ^ L) R.st0) (J % 2 ^ L)
  have e1 := e1 (by have := Nat.two_pow_pos (R.C.P + dd - 1); omega)
  exact ⟨near_of_enc hP e1 e2 (margin_le hm e2) hlo hhi hk1 hk2 he hn hx, hN2, hN1⟩

end Mathri.F32
