/-
The last addition of the binary32 `asinf`, `acosf` and `atanf` tiers `_pN` against `2^N` ulp:
`finOKN N` checks `RN(c + d)` against a real `F` within `A` of the ideal `C + D`, as
`Mathri.Atan.P1.finOK` does for `N = 1`, and `finOKN_sound` gives `2^N` ulp: the error `E` and
the last rounding are at most `2^(e-23+N)` (`N ≤ 24`) below a lower bound `2^e` of `F`, or, when the sum may
round up to `2^(e+1)` above `F ≤ 2^(e+1)`, `E` is at most `2^(e-24+N)`.

Nothing here is about `atan`; the module is a candidate for `Mathri.F32`, with
`Mathri.Atan.F32.P1.Ana`.
-/
module

public import Mathri.Atan.F32.P1.Ana

@[expose] public section

namespace Mathri.Atan.Pn

open Mathri.F32 Mathri.Atan.P1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The check of `RN(c + d)` against a real within `A` of the ideal `C + D`, for `2^N` ulp. -/
def finOKN (N : ℕ) (C D : Ab) (A : ℚ) : Bool :=
  let Flo := C.lo + D.lo - A
  let Fhi := C.hi + D.hi + A
  let E := C.e + D.e + A
  let e := lowE 4 (max (lg Flo - 2) (-100)) Flo
  let zM := max |C.lo + D.lo - (C.e + D.e)| |C.hi + D.hi + (C.e + D.e)|
  decide (N ≤ 24) && decide (p2 e ≤ Flo) && decide (zM ≤ 4) &&
    (decide (E + rb zM ≤ p2 (e - 23 + N)) || decide (Fhi ≤ p2 (e + 1) ∧ E ≤ p2 (e - 24 + N)))

private theorem lowE_ge : ∀ (n : ℕ) (k : ℤ) (x : ℚ), k ≤ lowE n k x
  | 0, k, x => le_refl k
  | n + 1, k, x => by
    unfold lowE; split_ifs
    · exact (by omega : k ≤ k + 1).trans (lowE_ge n (k + 1) x)
    · exact le_refl k

/-- **Within `2^N` ulp.** -/
theorem finOKN_sound {N : ℕ} {C D : Ab} {A : ℚ} (h : finOKN N C D A = true) {c d : Binary32}
    {X Y F : ℝ} (hc : C.ok c X) (hd : D.ok d Y) (hF : |F - (X + Y)| ≤ A) :
    Fin32 (c + d) ∧ |val (c + d) - F| ≤ 2 ^ (N : ℤ) * ulp F := by
  unfold finOKN at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hN, hlo⟩, hz4⟩, hcase⟩ := h
  set e := lowE 4 (max (lg (C.lo + D.lo - A) - 2) (-100)) (C.lo + D.lo - A)
  have he : -100 ≤ e := le_trans (le_max_right _ _) (lowE_ge 4 _ _)
  have hlo' : (2 : ℝ) ^ e ≤ F := by
    rw [← p2_eq]
    have h1 : ((p2 e : ℚ) : ℝ) ≤ ((C.lo + D.lo - A : ℚ) : ℝ) := by exact_mod_cast hlo
    push_cast at h1
    have := (abs_le.1 hF).1
    linarith only [h1, this, hc.2.1, hd.2.1]
  have hulp : (2 : ℝ) ^ (e - 23) ≤ ulp F :=
    ulp_ge_pow (hlo'.trans (le_abs_self F))
  have hz : |val c + val d - F| ≤ ((C.e + D.e + A : ℚ) : ℝ) := by
    push_cast
    have e1 : val c + val d - F = (val c - X) + (val d - Y) - (F - (X + Y)) := by ring
    rw [e1]
    have := abs_sub (val c - X + (val d - Y)) (F - (X + Y))
    have := abs_add_le (val c - X) (val d - Y)
    linarith only [this, ‹|val c - X + (val d - Y) - (F - (X + Y))| ≤ _›, hc.2.2.2.1, hd.2.2.2.1,
      hF]
  set zM : ℚ := max |C.lo + D.lo - (C.e + D.e)| |C.hi + D.hi + (C.e + D.e)| with hzMd
  have hzM : |val c + val d| ≤ (zM : ℝ) := by
    rw [hzMd]; push_cast
    have a1 := abs_le.1 hc.2.2.2.1
    have a2 := abs_le.1 hd.2.2.2.1
    apply abs_le_max_abs_abs
    · linarith only [a1.1, a2.1, hc.2.1, hd.2.1]
    · linarith only [a1.2, a2.2, hc.2.2.1, hd.2.2.1]
  have hz4' : |val c + val d| ≤ 4 := hzM.trans (by exact_mod_cast hz4)
  have fr := add_fin hc.1 hd.1 (hz4'.trans (by norm_num))
  refine ⟨fr, ?_⟩
  rw [add_val fr]
  have htarget : (2 : ℝ) ^ (e - 23 + N) ≤ 2 ^ (N : ℤ) * ulp F := by
    rw [zpow_add₀ (by norm_num), mul_comm]
    exact mul_le_mul_of_nonneg_left hulp (by positivity)
  refine le_trans ?_ htarget
  set z := val c + val d
  rcases hcase with h1 | ⟨h2, h3⟩
  · have hr := rb_sound hzM
    have h1' : ((C.e + D.e + A : ℚ) : ℝ) + (rb zM : ℝ) ≤ 2 ^ (e - 23 + N) := by
      rw [← p2_eq]; exact_mod_cast h1
    calc |Model.roundAt fmt z - F| ≤ |Model.roundAt fmt z - z| + |z - F| := abs_sub_le _ _ _
      _ ≤ _ := by linarith only [hr, hz, h1']
  · have hFhi : F ≤ 2 ^ (e + 1) := by
      rw [← p2_eq]
      have : ((C.hi + D.hi + A : ℚ) : ℝ) ≤ ((p2 (e + 1) : ℚ) : ℝ) := by exact_mod_cast h2
      push_cast at this
      have := (abs_le.1 hF).2
      linarith only [this, ‹((C.hi : ℝ) + D.hi + A) ≤ _›, hc.2.2.1, hd.2.2.1]
    have hE : ((C.e + D.e + A : ℚ) : ℝ) ≤ 2 ^ (e - 24 + N) := by
      rw [← p2_eq]; exact_mod_cast h3
    have hp : (2 : ℝ) ^ (e - 23 + N) = 2 * 2 ^ (e - 24 + N) := by
      rw [show e - 23 + (N : ℤ) = 1 + (e - 24 + N) by ring, zpow_add₀ (by norm_num)]; norm_num
    have hNe : (2 : ℝ) ^ (e - 24) ≤ 2 ^ (e - 24 + N) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    rcases le_or_gt z (2 ^ (e + 1)) with hz1 | hz1
    · -- below the power: half an ulp of `2^(e+1)`
      have hzpos : 0 ≤ z := by
        have := (abs_le.1 hz).1
        have : (2 : ℝ) ^ (e - 24 + N) ≤ 2 ^ e :=
          zpow_le_zpow_right₀ (by norm_num) (by omega)
        linarith only [this, ‹-((C.e + D.e + A : ℚ) : ℝ) ≤ z - F›, hlo', hE]
      have hr := rn_pow (v := z) (k := e + 1) (by omega) (by rw [abs_of_nonneg hzpos]; exact hz1)
      have hq : (2 : ℝ) ^ (e + 1 - 25) = 2 ^ (e - 24) := by congr 1; ring
      rw [hq] at hr
      calc |Model.roundAt fmt z - F| ≤ |Model.roundAt fmt z - z| + |z - F| := abs_sub_le _ _ _
        _ ≤ _ := by rw [hp]; linarith only [hr, hz, hE, hNe]
    · -- above it: `2^(e+1)` is a grid point between `F` and `z`
      have hg : FloatLib.Floats.Formats.Flocq.GenericRepresentable FloatLib.Numerics.binaryRadix
          (Model.fexpOf fmt) ((2 : ℝ) ^ (e + 1)) :=
        (onGrid_iff _).2 ⟨1, e + 1, by simp, by norm_num, by omega⟩
      have hr := Model.abs_roundAt_sub_le_abs_sub fmt hg z
      have ea : |(2 : ℝ) ^ (e + 1) - z| = z - 2 ^ (e + 1) := by
        rw [abs_sub_comm, abs_of_pos (by linarith only [hz1])]
      rw [ea] at hr
      have hzF : z - F ≤ ((C.e + D.e + A : ℚ) : ℝ) := (abs_le.1 hz).2
      calc |Model.roundAt fmt z - F| ≤ |Model.roundAt fmt z - z| + |z - F| := abs_sub_le _ _ _
        _ ≤ _ := by
          rw [hp, abs_of_nonneg (by linarith only [hz1, hFhi] : (0 : ℝ) ≤ z - F)]
          linarith only [hr, hzF, hFhi, hE]

end Mathri.Atan.Pn
