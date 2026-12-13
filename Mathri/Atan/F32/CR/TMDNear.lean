/-
The table-maker's dilemma of the binary32 `asin`, from the output side: what the regions of
`Mathri.Atan.F32.CR.Cert` say about `RN(F ± 12·2^-53·F)`, `F = arcsin x`.

* `margin_lane`: if `F` lies within `b` of a midpoint `μ ≤ π/2`, `x = sin F` lies within the margin
  `2414·2^-60·sin μ` of the lane `sin μ`, since `|sin F - sin μ| ≤ |F - μ|` and `μ ≤ (π/2)·sin μ`.
* `good_lanes`: so `x` is `Good` unless it is listed, for `2^-12 ≤ F ≤ π/2 - 2^-12`.
-/
module

public import Mathri.Atan.F32.CR.TMDCell
public import Mathri.Atan.F32.CR.Cert
import Mathri.Log.F32.CR.TMDMid
public import Mathri.F32.RotReal
import Mathri.F32.TrigEncReal

@[expose] public section

namespace Mathri.Atan.F32.CR

open _root_.Real Mathri.F32 Mathri.LaneGeo Mathri.TMD FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

/-! ## The regions -/

theorem arg_eq (k j : ℕ) (hj : j ≤ 48) :
    ((2 ^ (k + j) : ℕ) : ℝ) / 2 ^ 48 = 2 ^ k / 2 ^ (48 - j) := by
  push_cast
  rw [pow_add, show (2 : ℝ) ^ 48 = 2 ^ j * 2 ^ (48 - j) by rw [← pow_add]; congr 1; omega]
  field_simp

/-- The constants of a region enclose the steps `2^i·d`, `d = 2^(k-35)`, and
`A·sin μ0`, `A·cos μ0`, `A = 2^kn/2^kp`, `μ0 = (2^24 + 1)·2^(k-36)`. -/
private theorem constEnc {R : RegionR} {listed : ℕ → Bool} {k kp kn : ℕ}
    (h : Cert.AsinOK R listed k kp kn) :
    ConstEncR 96 R.cs R.st0 R.c (2 ^ kn / 2 ^ kp) ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 36) (2 ^ k / 2 ^ 35) := by
  have hl := trigListOK_sound h.cs
  obtain ⟨c1, c2, c3, c4⟩ := trigOK_sound h.c
  obtain ⟨s1, s2, s3, s4⟩ := trigOK_sound h.st0
  have e13 := arg_eq k 13 (by norm_num)
  have e29 := arg_eq k 29 (by norm_num)
  have e0 : (((2 ^ 24 + 1) * 2 ^ (k + 12) : ℕ) : ℝ) / 2 ^ 48 = (2 ^ 24 + 1) * 2 ^ k / 2 ^ 36 := by
    push_cast; rw [pow_add]; field_simp; norm_num
  have ec : (2 : ℝ) ^ k / 2 ^ 19 = 2 ^ R.cs.length * (2 ^ k / 2 ^ 35) := by
    rw [h.len]; field_simp
  simp only [pow_zero, mul_one, div_one] at c1 c2 c3 c4
  rw [e29, ec] at c1 c2 c3 c4
  rw [e0] at s1 s2 s3 s4
  refine ⟨by positivity, by positivity, by positivity, fun i hi => ?_, ⟨c1, c2, c3, c4⟩, ?_, ?_, ?_, ?_⟩
  · have := hl i hi
    simp only at this
    rw [e13] at this
    exact this
  · calc _ ≤ _ := s3
      _ = _ := by ring
  · calc _ = _ := by ring
      _ ≤ _ := s4
  · calc _ ≤ _ := s1
      _ = _ := by ring
  · calc _ = _ := by ring
      _ ≤ _ := s2

/-- The lane `J` of a region holds `sin μ`, `μ = (2^24 + 2J + 1)·2^(k-36)`. -/
private theorem region_val {R : RegionR} {listed : ℕ → Bool} {k kp kn : ℕ}
    (h : Cert.AsinOK R listed k kp kn) (J : ℕ) :
    ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 36 + J * (2 ^ k / 2 ^ 35) : ℝ) =
        ((2 ^ 24 + 2 * J + 1 : ℕ) : ℝ) * 2 ^ k / 2 ^ 36 ∧
      sin (((2 ^ 24 + 2 * J + 1 : ℕ) : ℝ) * 2 ^ k / 2 ^ 36) =
        2 ^ kn / 2 ^ kp * sin ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 36 + J * (2 ^ k / 2 ^ 35)) *
          2 ^ ((R.st0.E : ℤ) - 150) := by
  have hE : (2 : ℝ) ^ kn / 2 ^ kp * 2 ^ ((R.st0.E : ℤ) - 150) = 1 := by
    rw [← zpow_natCast, ← zpow_natCast, div_mul_eq_mul_div, ← zpow_add₀ (by norm_num),
      ← zpow_sub₀ (by norm_num)]
    have : (kn : ℤ) + ((R.st0.E : ℤ) - 150) - kp = 0 := by have := h.E0; omega
    rw [this]; norm_num
  have e : ((2 ^ 24 + 1) * 2 ^ k / 2 ^ 36 + J * (2 ^ k / 2 ^ 35) : ℝ) =
      ((2 ^ 24 + 2 * J + 1 : ℕ) : ℝ) * 2 ^ k / 2 ^ 36 := by push_cast; ring
  refine ⟨e, ?_⟩
  rw [e, mul_comm _ (sin _), mul_assoc, mul_comm (sin _), mul_assoc, ← mul_assoc, hE, one_mul]

/-! ## The margin of a lane -/

/-- **The margin of a lane**: if `F` lies within `12·2^-53·F` of `μ ∈ [0, π/2]`, then
`|sin F - sin μ| ≤ 2414·2^-60·sin μ`. -/
private theorem margin_lane {μ F : ℝ} (hμ0 : 0 ≤ μ) (hμ : μ ≤ π / 2)
    (hd : |F - μ| ≤ 12 / 2 ^ 53 * F) : |sin F - sin μ| ≤ (2414 : ℝ) / 2 ^ 60 * sin μ := by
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
  calc |sin F - sin μ| ≤ 12 / 2 ^ 53 * F := hs.trans hd
    _ ≤ 12 / 2 ^ 53 * (μ * (1 + 1 / 2 ^ 48)) := by gcongr
    _ ≤ 12 / 2 ^ 53 * (15708 / 10000 * sin μ * (1 + 1 / 2 ^ 48)) := by gcongr
    _ ≤ _ := by nlinarith only [hs0]

/-! ## The lanes -/

set_option maxRecDepth 4000 in
/-- **Every input with `2^-12 ≤ arcsin y ≤ π/2 - 2^-12` whose word is not listed**:
`arcsin y ± b` round alike. -/
theorem good_lanes {y : ℝ} (hg : OnGrid y) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hF1 : 1 / 2 ^ 12 ≤ arcsin y) (hF2 : arcsin y ≤ π / 2 - 1 / 2 ^ 12)
    (hnl : ∀ N E dd : ℕ, y = N * 2 ^ ulpE ((E : ℤ) - 151 + dd) → N < 2 ^ 24 →
      (E + dd < 25 ∨ 2 ^ 23 ≤ N) → Cells.asinListed (nearWord E dd N) = false) :
    Good y := by
  set F := arcsin y with hFdef
  have hF0 : 0 < F := lt_of_lt_of_le (by positivity) hF1
  have hpi := pi_lt_d4
  unfold Good atanfB; rw [abs_of_pos hF0]
  set b := 12 / 2 ^ 53 * F with hb
  have hb0 : 0 ≤ b := by positivity
  by_contra hne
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
  have hb30 : b ≤ F / 2 ^ 30 := by rw [hb]; linarith only [hF0]
  obtain ⟨i, hi, hμ⟩ := Mathri.Log.F32.CR.mid_of_ne (by omega) hK1 hK2 hb0 hb30 hne
  obtain ⟨k, hk⟩ : ∃ k : ℕ, KB = k - 12 := ⟨(KB + 12).toNat, by omega⟩
  have hk12 : k ≤ 12 := by omega
  have hz : (2 : ℝ) ^ (KB - 24) = 2 ^ k / 2 ^ 36 := by
    rw [hk, show (k : ℤ) - 12 - 24 = k - 36 by ring, zpow_sub₀ (by norm_num), zpow_natCast]; norm_num
  set μ : ℝ := ((2 ^ 24 + 2 * i + 1 : ℕ) : ℝ) * 2 ^ k / 2 ^ 36 with hμdef
  have hμe : (2 ^ 24 + 2 * (i : ℝ) + 1) * 2 ^ (KB - 24) = μ := by
    rw [hz, hμdef]; push_cast; ring
  rw [hμe] at hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hbs : b ≤ 1 / 2 ^ 40 := by rw [hb]; linarith only [hF2, hpi]
  have hμF := (abs_le.1 hμ).1
  have hμpi : μ ≤ π / 2 := by linarith only [hμF, hF2, hbs]
  have hμtop : μ < 157056 / 100000 := by linarith only [hμF, hF2, hbs, hpi]
  obtain ⟨hok, hnb⟩ := Cert.asin_spec k hk12
  have hsF : sin F = y := sin_arcsin (by linarith only [hy0]) hy1
  have hmar := margin_lane hμ0 hμpi (by rw [← hb]; exact hμ)
  rw [hsF] at hmar
  have htop : k = 12 → i < 4786204 := by
    rintro rfl
    have : ((2 ^ 24 + 2 * i + 1 : ℕ) : ℝ) * 100000 < 157056 * 2 ^ 24 := by
      have e : μ = ((2 ^ 24 + 2 * i + 1 : ℕ) : ℝ) / 2 ^ 24 := by rw [hμdef]; field_simp
      rw [e, div_lt_div_iff₀ (by norm_num) (by norm_num)] at hμtop
      linarith only [hμtop]
    have : (2 ^ 24 + 2 * i + 1) * 100000 < 157056 * 2 ^ 24 := by exact_mod_cast this
    omega
  -- the lane is in the region
  have hJ : i < (Cert.asin k).nb * 2 ^ (Cert.asin k).cs.length := by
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
  rw [show (96 : ℕ) = (Cert.asin k).C.P by rw [hok.P]] at hc
  obtain ⟨eμ, hV⟩ := region_val hok i
  rw [← hμdef] at eμ hV
  have hμ' : (2 ^ 24 + 1) * 2 ^ k / 2 ^ 36 + i * (2 ^ k / 2 ^ 35) ≤ π / 2 := by
    rw [eμ]; exact hμpi
  have hmk : (2414 : ℝ) / 2 ^ 60 * sin μ ≤
      ((Cert.asin k).C.K : ℝ) / 2 ^ (Cert.asin k).C.M * sin μ := by rw [hok.K, hok.M]; norm_num
  have hmx : (2414 : ℝ) / 2 ^ 60 * sin μ ≤
      ((Cert.asin k).Kx : ℝ) / 2 ^ (Cert.asin k).Mx * sin μ := by rw [hok.Kx, hok.Mx]; norm_num
  rw [hn] at hmar
  by_cases hJh : i ∈ (Cert.asin k).hard
  · rcases hok.near i hJh with ⟨dd, N, E, hnear, hl⟩ | ⟨hk', hT⟩
    · obtain ⟨hv', hN2, hN1⟩ := RegionR.near hok.ok hok.parts hc hnear hμ' hV hmk he hn24 hmar
      rw [hnl N E dd (hn.trans hv') hN2 hN1] at hl
      exact absurd hl (by decide)
    · have := htop hk'; omega
  · exact RegionR.far hok.ok hok.pt hok.parts hc hJ hJh hμ' hV hmk hmx he hn24 hmar

end Mathri.Atan.F32.CR
