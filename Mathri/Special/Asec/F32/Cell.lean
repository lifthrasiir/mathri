/-
The binary64 that `asecf_cr` and `asecf_in` round or take the ends of lies in the cell of `asec x` on the
25-bit grid (`asec_cell`), for every finite `|x| ≥ 1` but `1` and any binary64 `asec` within an ulp:
where `1 < |x| < 2^26` by the axiom (`Mathri.TMD.AsecCell`) or, for the listed inputs, a check
(`AsecOK`); at `-1` in the cell of `π`, and from `2^26` up in that of `π/2` (`cell_pi`, `cell_far`).
-/
module

public import Mathri.Special.Asec.F32.CR.TMD
public import Mathri.Special.Asec.F32.Fn
public import Mathri.Special.Sech.F32.Kernel
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.Special.F64.NearU
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Special.Asec

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64 Mathri.CellPoly
open Mathri.F32 (g25)
open Mathri.Cbrt.F32 (CellOf)
open Mathri.TMD (AsecCell)
open Mathri.Special.Sech (zOf range_word)

/-- The checks of a list of exceptions: each is a word of the searched range, listed in `near` with a
cell that holds its binary64; and every listed input is an exception. -/
structure AsecOK (X near : List (ℕ × ℕ)) : Prop where
  exc : (X.all fun p => decide (p.1 < 2 ^ 32) && decide (0x3f800000 < p.1 % 2 ^ 31) &&
    decide (p.1 % 2 ^ 31 < 0x4c800000) &&
    match near.lookup p.1 with
    | some n => cpInCellS false n (f64w p.2)
    | none => false) = true
  cover : (near.all fun p => (X.map Prod.fst).contains p.1) = true

/-- No exception off the searched range. -/
theorem zOf_off {X near : List (ℕ × ℕ)} (ok : AsecOK X near) (x : Binary32)
    (h : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f800000 ∨
      0x4c800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) (y : Binary64) :
    zOf X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) y = y := by
  unfold zOf
  cases hL : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
  | none => rfl
  | some z =>
    exfalso
    obtain ⟨p, hpE, hp1, -⟩ := F32.cpLook_some' hL
    have hp := List.all_eq_true.1 ok.exc p hpE
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hp
    obtain ⟨⟨⟨hp32, h1⟩, h2⟩, -⟩ := hp
    have := congrArg BitVec.toNat hp1
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
      Nat.mod_eq_of_lt (F32.bits32_lt x)] at this
    rw [this] at h1 h2
    omega

private theorem g25_nn (n : ℕ) : 0 ≤ g25 n := by unfold F32.g25; split_ifs <;> positivity

/-- A value within the margin of a cell. -/
private theorem near_cell {T : ℝ} {y : Binary64} (fy : Fin64 y) (hT : 0 < T) (hT4 : T ≤ 4)
    (hy : |val y - T| ≤ 1 / 2 ^ 50 * T) {n : ℕ} (h1 : g25 n < T - 1 / 2 ^ 50 * T)
    (h2 : T + 1 / 2 ^ 50 * T < g25 (n + 1)) : CellOf T y := by
  obtain ⟨a1, a2⟩ := abs_le.1 hy
  have hp : 0 < val y := by linarith only [a1, hT]
  refine ⟨fy, hp.ne', ⟨fun h => absurd h (not_lt.2 hp.le), fun h => absurd h (not_lt.2 hT.le)⟩, ?_, n,
    ?_, ?_, ?_, ?_⟩
  · rw [abs_of_pos hp, F32.maxR, F32.posMax_eq]
    have : (8 : ℝ) ≤ 16777215 * 2 ^ (104 : ℤ) := by norm_num
    linarith only [this, a2, hT4]
  · rw [abs_of_pos hp]; linarith only [a1, h1]
  · rw [abs_of_pos hp]; linarith only [a2, h2]
  · rw [abs_of_pos hT]; linarith only [h1, hT]
  · rw [abs_of_pos hT]; linarith only [h2, hT]

/-- `asec v` for a real `v` with `|v| ≥ 1 + 2^-23` or `v = -1`. -/
theorem asecR_low {v : ℝ} (h : v ≤ -1 ∨ 1 + 1 / 2 ^ 23 ≤ v) : 1 / 2 ^ 30 ≤ asecR v ∧ asecR v ≤ 4 := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_d2
  have n := Real.arccos_nonneg v⁻¹
  unfold asecR
  refine ⟨?_, by linarith only [p4, Real.arccos_le_pi v⁻¹]⟩
  rcases h with h | h
  · have : Real.pi / 2 ≤ Real.arccos v⁻¹ := by
      rw [← Real.arccos_zero]
      exact Real.arccos_le_arccos (inv_nonpos.2 (by linarith only [h]))
    have b2 : (1 : ℝ) / 2 ^ 30 ≤ 1 := by norm_num
    linarith only [this, p3, b2]
  · have h0 : 0 < v := by linarith only [h]
    have c := Real.one_sub_sq_div_two_le_cos (x := Real.arccos v⁻¹)
    have i1 : v⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith only [h])
    rw [Real.cos_arccos (by linarith only [inv_pos.2 h0]) i1] at c
    have i2 : v⁻¹ ≤ (1 + 1 / 2 ^ 23 : ℝ)⁻¹ := inv_anti₀ (by positivity) h
    have i3 : (1 + 1 / 2 ^ 23 : ℝ)⁻¹ ≤ 1 - 1 / 2 ^ 24 := by norm_num
    have q : Real.arccos v⁻¹ ^ 2 ≤ 4 * Real.arccos v⁻¹ := by
      rw [sq]; exact mul_le_mul_of_nonneg_right (by linarith only [p4, Real.arccos_le_pi v⁻¹]) n
    have b2 : (1 : ℝ) / 2 ^ 30 ≤ 1 / 2 ^ 24 / 2 := by norm_num
    linarith only [c, i2, i3, q, b2]

/-- From `2^26` up, `asec v` is within `1.5·10^-8` of `π/2`. -/
private theorem far {v : ℝ} (h : 2 ^ 26 ≤ |v|) :
    |asecR v - Real.pi / 2| ≤ 150 / 10 ^ 10 := by
  have hv : 0 < |v| := lt_of_lt_of_le (by positivity) h
  have ht : |v⁻¹| ≤ 1 / 2 ^ 26 := by rw [abs_inv, one_div]; exact inv_anti₀ (by positivity) h
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  unfold asecR
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, show Real.pi / 2 - Real.arcsin v⁻¹ - Real.pi / 2 =
    -Real.arcsin v⁻¹ by ring, abs_neg]
  -- `arcsin t ≤ 1.5·10^-8` since `sin(1.5·10^-8) ≥ 2^-26`
  have s := Real.sin_gt_sub_cube (x := 150 / 10 ^ 10) (by norm_num)
  have e : (1 : ℝ) / 2 ^ 26 ≤ 150 / 10 ^ 10 - (150 / 10 ^ 10) ^ 3 / 6 := by norm_num
  have p3 := Real.pi_gt_three
  have r : ∀ {t : ℝ}, t ≤ 1 / 2 ^ 26 → Real.arcsin t ≤ 150 / 10 ^ 10 := fun ht' => by
    have := Real.monotone_arcsin (ht'.trans (e.trans s.le))
    rwa [Real.arcsin_sin (by linarith only [p3]) (by
      have : (150 : ℝ) / 10 ^ 10 ≤ 1 := by norm_num
      linarith only [p3, this])] at this
  rw [abs_le]
  refine ⟨?_, r t2⟩
  have := r (t := -v⁻¹) (by linarith only [t1])
  rw [Real.arcsin_neg] at this; linarith only [this]

/-- **The listed binary64, or the kernel, is in the cell of `asec x`.** -/
theorem asec_cell {X near : List (ℕ × ℕ)} (ok : AsecOK X near) (hax : AsecCell near)
    {g : Binary64 → Binary64} (hg : AsecSpec64 g 0) {x : Binary32} (hx : F32.Fin32 x)
    (h1 : 1 ≤ |F32.val x|) (hne : F32.val x ≠ 1) :
    CellOf (asecR (F32.val x))
      (zOf X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) (g (extF x))) ∧
      1 / 2 ^ 30 ≤ asecR (F32.val x) := by
  obtain ⟨fe, ve⟩ := ext_spec hx
  obtain ⟨fy, hy⟩ := hg.1 _ fe (by rw [ve]; exact h1) (by rw [ve]; exact hne)
  rw [ve, zpow_zero, one_mul] at hy
  obtain ⟨-, l2⟩ := range_word hx (c := 0x3f800001) (q := 1 + 1 / 2 ^ 23) (by norm_num)
    (by unfold F32.wordAbs32; norm_num)
  obtain ⟨r1, r2⟩ := range_word hx (c := 0x4c800000) (q := 2 ^ 26) (by norm_num)
    (by unfold F32.wordAbs32; norm_num)
  obtain ⟨m1, -⟩ := range_word hx (c := 0x3f800000) (q := 1) (by norm_num)
    (by unfold F32.wordAbs32; norm_num)
  have hw := F32.bits32_lt x
  have w1 : 0x3f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    by_contra hc; exact absurd (m1 (not_le.1 hc)) (not_lt.2 h1)
  -- `x = -1` or `|x| > 1`
  have hcase : F32.val x = -1 ∨ 0x3f800001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
    rcases w1.eq_or_lt with h | h
    · left
      have hv : |F32.val x| = 1 := by
        have := F32.abs_val_word hx (by omega)
        rw [this, ← h]; unfold F32.wordAbs32; norm_num
      rcases (abs_eq one_pos.le).1 hv with h' | h'
      · exact absurd h' hne
      · exact h'
    · right; omega
  have hT := asecR_low (v := F32.val x) (by
    rcases hcase with h | h
    · left; exact h.le
    · have := l2 h
      rcases abs_cases (F32.val x) with ⟨e, -⟩ | ⟨e, -⟩
      · right; rw [← e]; exact this
      · left; have : (0 : ℝ) < 1 / 2 ^ 23 := by positivity
        linarith only [e, l2 h, this])
  refine ⟨?_, hT.1⟩
  have hp : 0 < asecR (F32.val x) := lt_of_lt_of_le (by positivity) hT.1
  have hyr : |val (g (extF x)) - asecR (F32.val x)| ≤ 1 / 2 ^ 50 * asecR (F32.val x) := by
    refine hy.trans ((F64.ulp_le_rel ?_).trans ?_)
    · rw [abs_of_pos hp]
      refine le_trans ?_ hT.1
      rw [show (1 : ℝ) / 2 ^ 30 = 2 ^ (-30 : ℤ) by norm_num]
      exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    · rw [abs_of_pos hp]; linarith only [hp]
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  rcases hcase with h | h
  · -- the cell of `π`
    have hT' : asecR (F32.val x) = Real.pi := by
      unfold asecR; rw [h, inv_neg, inv_one, Real.arccos_neg_one]
    have hw1 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≤ 0x3f800000 := by
      by_contra hc
      have := l2 (by omega)
      rw [h, abs_neg, abs_one] at this
      norm_num at this
    rw [zOf_off ok x (.inl hw1)]
    refine near_cell fy hp hT.2 hyr (n := 2 * 0x40490fda + 1) ?_ ?_
    · rw [hT']; unfold F32.g25; norm_num; linarith only [p1, p2]
    · rw [hT']; unfold F32.g25; norm_num; linarith only [p1, p2]
  by_cases hf : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4c800000
  · -- the searched range
    have hc := hax x hx (by have : (0 : ℝ) < 1 / 2 ^ 23 := by positivity
                            linarith only [l2 h, this]) (r1 hf)
    unfold zOf
    cases hL : cpLook X (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)) with
    | some z =>
      simp only
      obtain ⟨p, hpE, hp1, hp2⟩ := F32.cpLook_some' hL
      have hpp := List.all_eq_true.1 ok.exc p hpE
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hpp
      obtain ⟨⟨⟨hp32, -⟩, -⟩, hpc⟩ := hpp
      have hpx : ExecFloat.Binary.toNatBits x = p.1 := by
        have := congrArg BitVec.toNat hp1
        rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32,
          Nat.mod_eq_of_lt hw] at this
        exact this.symm
      rw [hpx] at hc
      cases hl' : near.lookup p.1 with
      | none => rw [hl'] at hpc; exact absurd hpc (by simp)
      | some n =>
        rw [hl'] at hpc hc
        obtain ⟨zf, zs, z1, z2, zmax⟩ := cpInCellS_spec hpc
        rw [← hp2]
        refine ⟨zf, ?_, ?_, zmax, n, z1, z2, by rw [abs_of_pos hp]; exact hc.1,
          by rw [abs_of_pos hp]; exact hc.2⟩
        · intro hz; rw [hz, abs_zero] at z1; exact absurd z1 (not_lt.2 (g25_nn n))
        · rw [zs]; exact ⟨fun h => by simp at h, fun h => absurd h (not_lt.2 hp.le)⟩
    | none =>
      simp only
      have hnone := F32.cpLook_none' hL
      have hcov : near.lookup (ExecFloat.Binary.toNatBits x) = none := by
        cases hl' : near.lookup (ExecFloat.Binary.toNatBits x) with
        | none => rfl
        | some v =>
          exfalso
          have := List.all_eq_true.1 ok.cover _ (mem_of_lookup hl')
          simp only [List.contains_iff_mem, List.mem_map] at this
          obtain ⟨p, hpm, hp1⟩ := this
          exact hnone p hpm (by rw [hp1])
      rw [hcov] at hc
      obtain ⟨n, c1, c2⟩ := hc
      exact near_cell fy hp hT.2 hyr c1 c2
  · -- the cell of `π/2`
    have hf' := not_lt.1 hf
    rw [zOf_off ok x (.inr hf')]
    obtain ⟨d1, d2⟩ := abs_le.1 (far (r2 hf'))
    generalize asecR (F32.val x) = T at hp hT hyr d1 d2 ⊢
    refine near_cell fy hp hT.2 hyr (n := 2 * 0x3fc90fda + 1) ?_ ?_
    · unfold F32.g25; norm_num; linarith only [p1, p2, d1, d2]
    · unfold F32.g25; norm_num; linarith only [p1, p2, d1, d2]

end Mathri.Special.Asec
