/-
The cells of the binary32 `asin`, from the output side: what the regions of
`Mathri.Atan.F32.CR.CellPoly.CertAsin` say about `F ± 2^-49·F`, `F = arcsin x`.

* `pt_of_not_cell`: if no cell of the 25-bit grid holds `F ± b`, a point `μ` of the grid lies within
  `b` of `F`.
* `margin_lane`: then `x = sin F` lies within the margin `3218·2^-60·sin μ` of the lane `sin μ`,
  since `|sin F - sin μ| ≤ |F - μ|` and `μ ≤ (π/2)·sin μ`.
* `cell_lanes`: so `F ± 2^-49·F` lies in one cell unless the word of `x` is checked directly, for
  `2^-12 ≤ F ≤ π/2 - 2^-12`.
-/
module

public import Mathri.Atan.F32.CR.CellPoly.CertAsin
public import Mathri.F32.RotReal
public import Mathri.F32.Grid
import Mathri.F32.CellReal
import Mathri.F32.TrigEncReal
import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

namespace Mathri.Atan.F32.CR.CellPoly

open _root_.Real Mathri.F32 Mathri.LaneGeo FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The regions -/

private theorem arg_eq (k j : ℕ) (hj : j ≤ 48) :
    ((2 ^ (k + j) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ (48 - j) := by
  push_cast
  rw [pow_add, show (2 : ℝ) ^ 48 = 2 ^ j * 2 ^ (48 - j) by rw [← pow_add]; congr 1; omega]
  field_simp

/-- The constants of a region enclose the steps `2^i·d`, `d = 2^(k-36)`, and `A·sin μ0`,
`A·cos μ0`, `A = 2^kn/2^kp`, `μ0 = 2^(k-12)`. -/
private theorem constEnc {R : RegionR} {k kp kn : ℕ} (h : CertAsin.AsinCellOK R k kp kn) :
    ConstEncR 96 R.cs R.st0 R.c (2 ^ kn / 2 ^ kp) (2 ^ k / 2 ^ 12) (2 ^ k / 2 ^ 36) := by
  have hl := trigListOK_sound h.cs
  obtain ⟨c1, c2, c3, c4⟩ := trigOK_sound h.c
  obtain ⟨s1, s2, s3, s4⟩ := trigOK_sound h.st0
  have e12 := arg_eq k 12 (by norm_num)
  have e28 := arg_eq k 28 (by norm_num)
  have e36 := arg_eq k 36 (by norm_num)
  have ec : (2 : ℝ) ^ k / 2 ^ (48 - 28) = 2 ^ R.cs.length * (2 ^ k / 2 ^ 36) := by
    rw [h.len]; field_simp
  simp only [pow_zero, mul_one, div_one] at c1 c2 c3 c4
  rw [e28, ec] at c1 c2 c3 c4
  rw [e36] at s1 s2 s3 s4
  refine ⟨by positivity, by positivity, by positivity, fun i hi => ?_, ⟨c1, c2, c3, c4⟩, ?_, ?_, ?_, ?_⟩
  · have := hl i hi
    simp only at this
    rw [e12] at this
    exact this
  · calc _ ≤ _ := s3
      _ = _ := by ring
  · calc _ = _ := by ring
      _ ≤ _ := s4
  · calc _ ≤ _ := s1
      _ = _ := by ring
  · calc _ = _ := by ring
      _ ≤ _ := s2

/-- The lane `J` of a region holds `sin μ`, `μ = (2^24 + J)·2^(k-36)`. -/
private theorem region_val {R : RegionR} {k kp kn : ℕ} (h : CertAsin.AsinCellOK R k kp kn) (J : ℕ) :
    (2 ^ k / 2 ^ 12 + J * (2 ^ k / 2 ^ 36) : ℝ) = ((2 ^ 24 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36 ∧
      sin (((2 ^ 24 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36) =
        2 ^ kn / 2 ^ kp * sin (2 ^ k / 2 ^ 12 + J * (2 ^ k / 2 ^ 36)) *
          2 ^ ((R.st0.E : ℤ) - 150) := by
  have hE : (2 : ℝ) ^ kn / 2 ^ kp * 2 ^ ((R.st0.E : ℤ) - 150) = 1 := by
    rw [← zpow_natCast, ← zpow_natCast, div_mul_eq_mul_div, ← zpow_add₀ (by norm_num),
      ← zpow_sub₀ (by norm_num)]
    have : (kn : ℤ) + ((R.st0.E : ℤ) - 150) - kp = 0 := by have := h.E0; omega
    rw [this]; norm_num
  have e : (2 ^ k / 2 ^ 12 + J * (2 ^ k / 2 ^ 36) : ℝ) = ((2 ^ 24 + J : ℕ) : ℝ) * 2 ^ k / 2 ^ 36 := by
    push_cast; ring
  refine ⟨e, ?_⟩
  rw [e, mul_comm _ (sin _), mul_assoc, mul_comm (sin _), mul_assoc, ← mul_assoc, hE, one_mul]

/-! ## The points near `F` -/

/-- **No cell holds `V ± b`**: a point `q·2^(k-48)`, `2^24 ≤ q ≤ 2^25`, of the 25-bit grid lies
within `b` of `V`, in the binade `[2^(k-24), 2^(k-23))`. -/
private theorem pt_of_not_cell {k : ℕ} {V b : ℝ} (h1 : 2 ^ 24 * (2 ^ k / 2 ^ 48) ≤ V)
    (h2 : V < 2 ^ 25 * (2 ^ k / 2 ^ 48))
    (hno : ¬ ∃ n : ℕ, g25 n < V - b ∧ V + b < g25 (n + 1)) :
    ∃ q : ℕ, 2 ^ 24 ≤ q ∧ q ≤ 2 ^ 25 ∧ |V - q * (2 ^ k / 2 ^ 48)| ≤ b := by
  set u : ℝ := 2 ^ k / 2 ^ 48 with hu
  have hu0 : 0 < u := by positivity
  have hV0 : 0 ≤ V / u := div_nonneg (le_trans (by positivity) h1) hu0.le
  set N := ⌊V / u⌋₊
  have hNu1 : N * u ≤ V := (le_div_iff₀ hu0).1 (Nat.floor_le hV0)
  have hNu2 : V < (N + 1) * u := (div_lt_iff₀ hu0).1 (Nat.lt_floor_add_one _)
  have hNlo : 2 ^ 24 ≤ N := by
    have : (2 : ℝ) ^ 24 < N + 1 := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc hu0.le
      linarith only [this, h1, hNu2]
    have : 2 ^ 24 < N + 1 := by exact_mod_cast this
    omega
  have hNhi : N < 2 ^ 25 := by
    have : (N : ℝ) < 2 ^ 25 := by
      by_contra hc; push Not at hc
      have := mul_le_mul_of_nonneg_right hc hu0.le
      linarith only [this, h2, hNu1]
    exact_mod_cast this
  have hz : (2 : ℝ) ^ ((k : ℤ) - 48) = u := by
    rw [hu, zpow_sub₀ (by norm_num), zpow_natCast, show (48 : ℤ) = ((48 : ℕ) : ℤ) from rfl, zpow_natCast]
  obtain ⟨g1, g2⟩ := g25_cellIdx (K := (k : ℤ) - 48) (N := N) (by omega) hNhi (Or.inr hNlo)
  rw [hz] at g1 g2
  by_cases hA : N * u < V - b
  · by_cases hB : V + b < (N + 1) * u
    · exact absurd ⟨cellIdx ((k : ℤ) - 48) N, by rw [g1]; exact hA, by rw [g2]; exact hB⟩ hno
    · refine ⟨N + 1, by omega, by omega, ?_⟩
      push Not at hB
      rw [abs_le]; push_cast; constructor <;> linarith only [hB, hNu2]
  · push Not at hA
    refine ⟨N, hNlo, by omega, ?_⟩
    rw [abs_le]; constructor <;> linarith only [hA, hNu1]

/-! ## The margin of a lane -/

/-- **The margin of a lane**: if `F` lies within `2^-49·F` of `μ ∈ [0, π/2]`, then
`|sin F - sin μ| ≤ 3218·2^-60·sin μ`. -/
private theorem margin_lane {μ F : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ π / 2)
    (hd : |F - μ| ≤ 1 / 2 ^ 49 * F) : |sin F - sin μ| ≤ (3218 : ℝ) / 2 ^ 60 * sin μ := by
  have hs := abs_sin_sub_sin_le F μ
  have hs0 : 0 ≤ sin μ := sin_nonneg_of_nonneg_of_le_pi hμ0 (by linarith [pi_pos])
  have hj := mul_le_sin hμ0 hμ
  have hpi := pi_pos
  have hp := pi_lt_d4
  have hμs : μ ≤ 15708 / 10000 * sin μ := by
    have e : π / 2 * (2 / π * μ) = μ := by field_simp
    have : μ ≤ π / 2 * sin μ := by
      calc μ = π / 2 * (2 / π * μ) := e.symm
        _ ≤ π / 2 * sin μ := mul_le_mul_of_nonneg_left hj (by positivity)
    nlinarith only [this, hs0, hp]
  have d2 := (abs_le.1 hd).2
  have hFμ : F ≤ μ * (1 + 1 / 2 ^ 48) := by nlinarith only [d2, hμ0]
  calc |sin F - sin μ| ≤ 1 / 2 ^ 49 * F := hs.trans hd
    _ ≤ 1 / 2 ^ 49 * (μ * (1 + 1 / 2 ^ 48)) := by gcongr
    _ ≤ 1 / 2 ^ 49 * (15708 / 10000 * sin μ * (1 + 1 / 2 ^ 48)) := by gcongr
    _ ≤ _ := by nlinarith only [hs0]

/-! ## The lanes -/

/-- A point `q·2^(k-36)`, `2^24 ≤ q ≤ 2^25`, `k ≤ 12`, below `1.6` is a lane `(2^24 + J)·2^(k'-36)`
of a region `k' ≤ 12`, `J < 2^24`. -/
private theorem point_lane {k q : ℕ} (hk : k ≤ 12) (hq1 : 2 ^ 24 ≤ q) (hq2 : q ≤ 2 ^ 25)
    (hμ : (q : ℝ) * (2 ^ k / 2 ^ 36) < 16 / 10) :
    ∃ k' J : ℕ, k' ≤ 12 ∧ J < 2 ^ 24 ∧
      (q : ℝ) * (2 ^ k / 2 ^ 36) = ((2 ^ 24 + J : ℕ) : ℝ) * 2 ^ k' / 2 ^ 36 := by
  rcases Nat.lt_or_ge q (2 ^ 25) with h | h
  · exact ⟨k, q - 2 ^ 24, hk, by omega, by rw [show 2 ^ 24 + (q - 2 ^ 24) = q by omega]; ring⟩
  · have hq : q = 2 ^ 25 := by omega
    subst hq
    have hk' : k < 12 := by
      by_contra hc
      have : k = 12 := by omega
      subst this
      norm_num at hμ
    refine ⟨k + 1, 0, by omega, by norm_num, ?_⟩
    push_cast; rw [pow_succ]; ring

set_option maxRecDepth 4000 in
/-- **Every input with `2^-12 ≤ arcsin y ≤ π/2 - 2^-12` whose word is not checked directly**:
`arcsin y ± 2^-49·arcsin y` lies in one cell. -/
theorem cell_lanes {y : ℝ} (hg : OnGrid y) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hF1 : 1 / 2 ^ 12 ≤ arcsin y) (hF2 : arcsin y ≤ π / 2 - 1 / 2 ^ 12)
    (hnl : ∀ N E dd : ℕ, y = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) → N < 2 ^ 24 →
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) → CertAsin.listed (nearWord E dd N) = false) :
    ∃ n : ℕ, g25 n < arcsin y - 1 / 2 ^ 49 * arcsin y ∧
      arcsin y + 1 / 2 ^ 49 * arcsin y < g25 (n + 1) := by
  set F := arcsin y with hFdef
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF1
  have hpi := pi_lt_d4
  have hpi' := pi_gt_d4
  set b := 1 / 2 ^ 49 * F with hb
  have hb0 : 0 ≤ b := by positivity
  by_contra hno
  set KB := Int.log 2 F
  have hK1 : (2 : ℝ) ^ KB ≤ F := Int.zpow_log_le_self (by norm_num) hF0
  have hK2 : F < (2 : ℝ) ^ (KB + 1) := Int.lt_zpow_succ_log_self (by norm_num) F
  have hKlo : -12 ≤ KB := by
    by_contra h
    have : (2 : ℝ) ^ (KB + 1) ≤ 2 ^ (-12 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hK2, hF1]
  have hKhi : KB ≤ 0 := by
    by_contra h
    have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ KB := zpow_le_zpow_right₀ (by norm_num) (by omega)
    norm_num at this; linarith only [this, hK1, hF2, hpi]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, KB = k - 12 := ⟨(KB + 12).toNat, by omega⟩
  have hk12 : k ≤ 12 := by omega
  have hz1 : (2 : ℝ) ^ KB = 2 ^ 24 * (2 ^ (k + 12) / 2 ^ 48) := by
    rw [hk, zpow_sub₀ (by norm_num), zpow_natCast, pow_add]; field_simp
  have hz2 : (2 : ℝ) ^ (KB + 1) = 2 ^ 25 * (2 ^ (k + 12) / 2 ^ 48) := by
    rw [zpow_add_one₀ (by norm_num), hz1]; ring
  rw [hz1] at hK1; rw [hz2] at hK2
  obtain ⟨q, hq1, hq2, hμq⟩ := pt_of_not_cell hK1 hK2 hno
  have hu : (2 : ℝ) ^ (k + 12) / 2 ^ 48 = 2 ^ k / 2 ^ 36 := by rw [pow_add]; field_simp
  rw [hu] at hμq
  have hbs : b ≤ 1 / 2 ^ 48 := by rw [hb]; linarith only [hF2, hpi]
  have hμF := (abs_le.1 hμq)
  obtain ⟨k, i, hk12, hi, hμe⟩ := point_lane hk12 hq1 hq2 (by linarith only [hμF.1, hF2, hbs, hpi])
  rw [hμe] at hμq
  set μ : ℝ := ((2 ^ 24 + i : ℕ) : ℝ) * 2 ^ k / 2 ^ 36 with hμdef
  have hμ0 : 0 ≤ μ := by positivity
  have hμF := (abs_le.1 hμq).1
  have hμpi : μ ≤ π / 2 := by linarith only [hμF, hF2, hbs]
  have hμtop : μ < 157056 / 100000 := by linarith only [hμF, hF2, hbs, hpi]
  obtain ⟨hok, hnb⟩ := CertAsin.asin_spec k hk12
  have hsF : sin F = y := sin_arcsin (by linarith only [hy0]) hy1
  have hmar := margin_lane hμ0 hμpi (by rw [← hb]; exact hμq)
  rw [hsF] at hmar
  have htop : k = 12 → i < 9572409 := by
    rintro rfl
    have : ((2 ^ 24 + i : ℕ) : ℝ) * 100000 < 157056 * 2 ^ 24 := by
      have e : μ = ((2 ^ 24 + i : ℕ) : ℝ) / 2 ^ 24 := by rw [hμdef]; field_simp
      rw [e, div_lt_div_iff₀ (by norm_num) (by norm_num)] at hμtop
      linarith only [hμtop]
    have : (2 ^ 24 + i) * 100000 < 157056 * 2 ^ 24 := by exact_mod_cast this
    omega
  -- the lane is in the region
  have hJ : i < (CertAsin.asin k).nb * 2 ^ (CertAsin.asin k).cs.length := by
    rw [hnb, hok.len]
    split_ifs with h12
    · omega
    · have := htop (by omega); omega
  -- `y = n·2^e`
  obtain ⟨m, e, hy, hm, he⟩ := hg
  have hyp : 0 < y := arcsin_pos.1 hF0
  have hm0 : 0 < m := by
    by_contra h
    have : (m : ℝ) * 2 ^ e ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast not_lt.1 h) (zpow_pos (by norm_num) _).le
    linarith only [this, hy, hyp]
  have hn : y = ((m.toNat : ℕ) : ℝ) * 2 ^ e := by
    rw [hy, ← Int.cast_natCast, Int.toNat_of_nonneg hm0.le]
  have hn24 : m.toNat < 2 ^ 24 := by have := (abs_lt.1 hm).2; omega
  have hc := constEnc hok
  rw [show (96 : ℕ) = (CertAsin.asin k).C.P by rw [hok.P]] at hc
  obtain ⟨eμ, hV⟩ := region_val hok i
  rw [← hμdef] at eμ hV
  have hμ' : 2 ^ k / 2 ^ 12 + i * (2 ^ k / 2 ^ 36) ≤ π / 2 := by
    rw [eμ]; exact hμpi
  have hmk : (3218 : ℝ) / 2 ^ 60 * sin μ ≤
      ((CertAsin.asin k).C.K : ℝ) / 2 ^ (CertAsin.asin k).C.M * sin μ := by rw [hok.K, hok.M]; norm_num
  have hmx : (3218 : ℝ) / 2 ^ 60 * sin μ ≤
      ((CertAsin.asin k).Kx : ℝ) / 2 ^ (CertAsin.asin k).Mx * sin μ := by rw [hok.Kx, hok.Mx]; norm_num
  rw [hn] at hmar
  by_cases hJh : i ∈ (CertAsin.asin k).hard
  · rcases hok.near i hJh with ⟨dd, N, E, hnear, hl⟩ | ⟨hk', hT⟩
    · obtain ⟨hv', hN2, hN1⟩ := RegionR.near hok.ok hok.parts hc hnear hμ' hV hmk he hn24 hmar
      rw [hnl N E dd (hn.trans hv') hN2 hN1] at hl
      exact absurd hl (by decide)
    · have := htop hk'; omega
  · exact RegionR.far hok.ok hok.pt hok.parts hc hJ hJh hμ' hV hmk hmx he hn24 hmar

end Mathri.Atan.F32.CR.CellPoly
