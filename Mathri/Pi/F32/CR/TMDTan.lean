/-
The statement of the axiom `Mathri.TMD.tanpif_tmd`, proved in the kernel (`tanpif_tmd_proved`).

Every input `a` is a hard case, rounded by its cell (`Mathri.Pi.F32.CR.TanCert.hard_round`), or
reduces to `±tan(πr)`, `r ∈ (0, 1/2)`, with `|cos(πa)| = |cos(πr)|` (`goodTan`):

* `r = a` below `1/2`;
* `r = 1 - a` below `1`, a multiple of `2^-24`;
* `a ≥ 1`, a multiple of `2^-23`: `r` or `1/2 - r` is `a` modulo `1`.

An input outside the hard cases has a reduced argument outside the hard inputs: their words are
listed (`dirOK`), and no multiple of `2^-24` is one (`noHit24`).

The default build keeps the axiom: the certificates take minutes of kernel time. The optional
target `MathriTMD` builds this module and checks it against the axiom.
-/
module

public import Mathri.Pi.F32.CR.TMDTanSmall
public import Mathri.Pi.F32.CR.TMDPi

@[expose] public section

namespace Mathri.Pi.F32.CR

open _root_.Real Mathri.F32 Mathri.TMD FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **`tan(πr)`, `0 < r < 1/2`.** -/
private theorem goodTan {r : ℝ} (hg : OnGrid r) (h0 : 0 < r) (h2 : r < 1 / 2)
    (hnh : ∀ p ∈ TanCert.hardR, r ≠ p.1 / 2 ^ p.2) : GoodP .tan r := by
  rcases lt_or_ge r (1 / 2 ^ 26) with h1 | h1
  · exact goodTan_small hg h0 h1
  rcases lt_or_ge r (1 / 4) with h3 | h3
  · exact goodTan_T hg h1 h3 hnh
  rcases eq_or_lt_of_le h3 with h4 | h4
  · rw [← h4]; exact goodTan_quarter
  · exact goodTan_P hg h4 h2 hnh

/-- `GoodP` depends on `tan` up to its sign and on `|cos|`. -/
private theorem goodP_tan_of {a r : ℝ} (h : GoodP .tan r)
    (hT : tan (π * a) = tan (π * r) ∨ tan (π * a) = -tan (π * r))
    (hc : |cos (π * a)| = |cos (π * r)|) : GoodP .tan a := by
  have eR : ∀ A, pifR .tan A = tan (π * A) := fun _ => rfl
  simp only [GoodP, eR, pifB_tan] at h ⊢
  rw [hc]
  rcases hT with e | e
  · rw [e]; exact h
  · rw [e, abs_neg]
    set b := 1 / 2 ^ 48 * |tan (π * r)| + 2 * (1 / 2 ^ 190 * (1 + |tan (π * r)|) / |cos (π * r)|)
    rw [show -tan (π * r) - b = -(tan (π * r) + b) by ring,
      show -tan (π * r) + b = -(tan (π * r) - b) by ring,
      Model.roundAt_neg_nearest, Model.roundAt_neg_nearest, h]

/-- No multiple of `2^-24` is one of `L`. -/
def noHit24 (L : List (ℕ × ℕ)) : Bool := L.all fun p => p.1 * 2 ^ 24 % 2 ^ p.2 != 0

private theorem ne_of_noHit24 {L : List (ℕ × ℕ)} (h : noHit24 L = true) {p : ℕ × ℕ} (hp : p ∈ L) (m : ℕ) :
    (m : ℝ) / 2 ^ 24 ≠ p.1 / 2 ^ p.2 := by
  intro he
  have := List.all_eq_true.1 h p hp
  simp only [bne_iff_ne, ne_eq] at this
  rw [div_eq_div_iff (by positivity) (by positivity)] at he
  have he' : m * 2 ^ p.2 = p.1 * 2 ^ 24 := by exact_mod_cast he
  exact this (by rw [← he']; exact Nat.mul_mod_left _ _)

private theorem tan_dir : dirOK tanpifHard TanCert.hardR = true := by decide +kernel
private theorem tan_hit24 : noHit24 TanCert.hardR = true := by decide +kernel

/-- `tan(π·m·2^-24)`, `0 < m < 2^23`. -/
private theorem goodTan24 {m : ℕ} (h0 : 0 < m) (h1 : m < 2 ^ 23) : GoodP .tan ((m : ℝ) / 2 ^ 24) := by
  have hm : (m : ℝ) < 2 ^ 23 := by exact_mod_cast h1
  exact goodTan (onGrid_frac (by omega) (by norm_num)) (by positivity)
    (by rw [div_lt_iff₀ (by positivity)]; linarith only [hm])
    (fun p hp => ne_of_noHit24 tan_hit24 hp m)

set_option maxRecDepth 4000 in
/-- **`tanpi`**, every input outside the hard cases. -/
private theorem tanpi_good (x : Binary32) (hx : Fin32 x) (h0 : 0 < val x)
    (hs : ¬ pifSpecial .tan (val x))
    (hl : tanpifHard.lookup (ExecFloat.Binary.toNatBits x) = none) : GoodP .tan (val x) := by
  have hg := onGrid_val hx
  have hnS : ¬ (tanpifHard.lookup (ExecFloat.Binary.toNatBits x)).isSome = true := by
    rw [hl]; simp
  rcases lt_or_ge (val x) (1 / 2) with h1 | h1
  · exact goodTan hg h0 h1 (fun p hp he => hnS (dir_hit tan_dir x hx hp he))
  rcases lt_or_ge (val x) 1 with h2 | h2
  · -- `r = 1 - a`
    obtain ⟨M, hM, hM1, hM2⟩ := mant_div hg 24 (by norm_num; linarith only [h1])
      (by norm_num; linarith only [h2])
    have hM1' : 2 ^ 23 < M := by
      by_contra hc
      have : M = 2 ^ 23 := by omega
      exact hs ⟨1, by rw [hM, this]; norm_num⟩
    have c : ((2 ^ 24 - M : ℕ) : ℝ) = 2 ^ 24 - M := by rw [Nat.cast_sub hM2.le]; norm_num
    have hr : ((2 ^ 24 - M : ℕ) : ℝ) / 2 ^ 24 = 1 - val x := by rw [c, hM]; field_simp
    have e : π * val x = π - π * (((2 ^ 24 - M : ℕ) : ℝ) / 2 ^ 24) := by rw [hr]; ring
    refine goodP_tan_of (goodTan24 (m := 2 ^ 24 - M) (by omega) (by omega)) (Or.inr ?_) ?_
    · rw [e, tan_pi_sub]
    · rw [e, cos_pi_sub, abs_neg]
  · -- `a = q + t·2^-23`
    obtain ⟨m, hm⟩ := int_mult hg h2
    set t := m % 2 ^ 23
    set q := m / 2 ^ 23
    have hmq : (m : ℝ) = t + 2 ^ 23 * q := by exact_mod_cast (Nat.mod_add_div m (2 ^ 23)).symm
    have ht : t < 2 ^ 23 := Nat.mod_lt _ (by norm_num)
    have e : π * val x = π * ((t : ℝ) / 2 ^ 23) + q * π := by rw [hm, hmq]; field_simp
    have hT : tan (π * val x) = tan (π * ((t : ℝ) / 2 ^ 23)) := by
      rw [e]; exact tan_periodic.nat_mul q _
    have hC : |cos (π * val x)| = |cos (π * ((t : ℝ) / 2 ^ 23))| := by
      rw [e, cos_antiperiodic.add_nat_mul_eq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    have ht0 : t ≠ 0 := fun h => hs ⟨2 * q, by
      rw [hm, hmq, show (t : ℝ) = 0 by exact_mod_cast h]; push_cast; field_simp; ring⟩
    have ht22 : t ≠ 2 ^ 22 := fun h => hs ⟨2 * q + 1, by
      rw [hm, hmq, show (t : ℝ) = 2 ^ 22 by exact_mod_cast h]; push_cast; field_simp; ring⟩
    rcases lt_or_gt_of_ne ht22 with h3 | h3
    · have e2 : (t : ℝ) / 2 ^ 23 = ((2 * t : ℕ) : ℝ) / 2 ^ 24 := by push_cast; field_simp
      refine goodP_tan_of (r := ((2 * t : ℕ) : ℝ) / 2 ^ 24) (goodTan24 (by omega) (by omega))
        (Or.inl ?_) ?_
      · rw [hT, e2]
      · rw [hC, e2]
    · have c : ((2 ^ 24 - 2 * t : ℕ) : ℝ) = 2 ^ 24 - 2 * t := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have e2 : π * ((t : ℝ) / 2 ^ 23) = π - π * (((2 ^ 24 - 2 * t : ℕ) : ℝ) / 2 ^ 24) := by
        rw [c]; field_simp; ring
      refine goodP_tan_of (goodTan24 (m := 2 ^ 24 - 2 * t) (by omega) (by omega)) (Or.inr ?_) ?_
      · rw [hT, e2, tan_pi_sub]
      · rw [hC, e2, cos_pi_sub, abs_neg]

end Mathri.Pi.F32.CR

namespace Mathri.TMD

open Mathri.Pi.F32.CR FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- **The statement of the axiom `tanpif_tmd`, proved**, with no axiom beyond Lean's. -/
theorem tanpif_tmd_proved : PifTMD .tan tanpifHard := by
  intro x hx h0 _ hs
  split
  · rename_i y hy
    have := TanCert.hard_round _ (F32.lookup_mem hy)
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at this
    exact this
  · rename_i hy
    exact tanpi_good x hx h0 hs hy

end Mathri.TMD
