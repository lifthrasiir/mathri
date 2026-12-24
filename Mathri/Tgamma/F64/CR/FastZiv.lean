/-
**Ziv's test** of the fast binary64 `tgamma` (`tgZiv_spec`): a double-double `h + l` within
`2^-66·|v|` of `v` that passes `tgZiv` rounds as `v` does in round-to-nearest.
-/
module

public import Mathri.Tgamma.F64.CR.Fast
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- **Ziv's test**: a value within `2^-66` of `v`, relatively, that passes the test rounds as `v`
does in round-to-nearest. -/
theorem tgZiv_spec {h l : Binary64} {v : ℝ} (fh : Fin64 h) (fl : Fin64 l)
    (hv : |val h + val l - v| ≤ |v| / 2 ^ 66) (hl : |val l| ≤ |val h| / 2 ^ 45)
    (hlo : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h|) (hhi : |val h| ≤ 2 ^ (1000 : ℤ))
    (hz : tgZiv h l = true) :
    Fin64 (h + l) ∧ val (h + l) = Formats.BinaryInterchange.Model.roundAt fmt v := by
  set H := val h with hH
  set L := val l with hL
  have H0 : 0 ≤ |H| := abs_nonneg _
  have hlo' : (1 : ℝ) / 2 ^ 1000 ≤ |H| := by
    rw [show (1 : ℝ) / 2 ^ 1000 = 2 ^ (-1000 : ℤ) by
      rw [zpow_neg, one_div]; norm_cast]
    exact hlo
  have hhi' : |H| ≤ 2 ^ 1000 := by
    rw [show (2 : ℝ) ^ 1000 = 2 ^ (1000 : ℤ) by norm_cast]; exact hhi
  have big : (2 : ℝ) ^ 1002 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have c1002 : (2 : ℝ) ^ 1002 = 4 * 2 ^ 1000 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
  have Lb : |L| ≤ 2 ^ 1000 := hl.trans ((div_le_self H0 (one_le_pow₀ (by norm_num))).trans hhi')
  -- `e = |h|·2^-65`
  obtain ⟨fE, vE⟩ : Fin64 tgE ∧ val tgE = 1 / 2 ^ 65 := by
    have d : decodes 0x3be0000000000000 (1 / 2 ^ 65) = true := by decide +kernel
    obtain ⟨f, w⟩ := of_decodes d
    refine ⟨f, ?_⟩
    change val (ExecFloat.Binary.ofNatBits _ : Binary64) = _
    rw [w]; push_cast; rfl
  have fa := abs_fin fh
  have va := val_abs fh
  rw [← hH] at va
  set a := ExecFloat.Binary.abs h with had
  have eprod : val a * val tgE = |H| / 2 ^ 65 := by rw [va, vE]; ring
  have small : |H| / 2 ^ 65 ≤ |H| := div_le_self H0 (one_le_pow₀ (by norm_num))
  have fe : Fin64 (a * tgE) := mul_fin fa fE (by
    rw [eprod, abs_of_nonneg (by positivity)]
    linarith only [small, hhi', c1002, big, H0])
  have ee : |val (a * tgE) - |H| / 2 ^ 65| ≤ u * (|H| / 2 ^ 65) + η := by
    have := roundAt_err (val a * val tgE)
    rw [← mul_val fe, eprod, abs_of_nonneg (show 0 ≤ |H| / 2 ^ 65 by positivity)] at this
    exact this
  have e0 : 0 ≤ val (a * tgE) := by
    rw [mul_val fe, eprod]
    have m := Model.roundAt_mono fmt (show (0 : ℝ) ≤ |H| / 2 ^ 65 by positivity)
    rwa [show Model.roundAt fmt (0 : ℝ) = 0 from roundAt_of_onGrid onGrid_zero] at m
  set e := a * tgE with hed
  set E := val e with hEd
  -- the two sums
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : η ≤ |H| / 2 ^ 75 := by
    have h1 : η = 1 / 2 ^ 1075 := by
      unfold η; rw [zpow_neg, one_div]; norm_cast
    have h2 : (1 : ℝ) / 2 ^ 1075 = 1 / 2 ^ 1000 / 2 ^ 75 := by
      rw [div_div, ← pow_add]
    have h3 := div_le_div_of_nonneg_right hlo' (show (0 : ℝ) ≤ 2 ^ 75 by positivity)
    rw [h1, h2]; exact h3
  have η0 : (0 : ℝ) ≤ η := by positivity
  have Eb : |E - |H| / 2 ^ 65| ≤ |H| / 2 ^ 74 := by
    refine ee.trans ?_
    rw [hu]
    have m : 1 / 2 ^ 53 * (|H| / 2 ^ 65) + |H| / 2 ^ 75 ≤ |H| / 2 ^ 74 := by
      have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 65) + 1 / 2 ^ 75 ≤ 1 / 2 ^ 74 := by norm_num
      have := mul_le_mul_of_nonneg_left n H0
      have e1 : |H| * (1 / 2 ^ 53 * (1 / 2 ^ 65) + 1 / 2 ^ 75) =
          1 / 2 ^ 53 * (|H| / 2 ^ 65) + |H| / 2 ^ 75 := by ring
      have e2 : |H| * (1 / 2 ^ 74) = |H| / 2 ^ 74 := by ring
      linarith only [this, e1, e2]
    linarith only [m, hη]
  have Eb' := abs_le.1 Eb
  have Eu : E ≤ |H| := by
    have n : |H| / 2 ^ 65 + |H| / 2 ^ 74 ≤ |H| := by
      have n' : (1 : ℝ) / 2 ^ 65 + 1 / 2 ^ 74 ≤ 1 := by norm_num
      have := mul_le_mul_of_nonneg_left n' H0
      have e1 : |H| * (1 / 2 ^ 65 + 1 / 2 ^ 74) = |H| / 2 ^ 65 + |H| / 2 ^ 74 := by ring
      linarith only [this, e1]
    linarith only [n, Eb'.2]
  have LEb : |L - E| ≤ 2 ^ 1001 ∧ |L + E| ≤ 2 ^ 1001 := by
    have h1 := abs_sub L E
    have h2 := abs_add_le L E
    rw [abs_of_nonneg e0] at h1 h2
    have c : (2 : ℝ) ^ 1001 = 2 ^ 1000 + 2 ^ 1000 := by
      rw [show (1001 : ℕ) = 1000 + 1 by rfl, pow_succ]; ring
    constructor <;> linarith only [h1, h2, Eu, hhi', Lb, c]
  have c1001 : (2 : ℝ) ^ 1001 = 2 * 2 ^ 1000 := by
    rw [show (1001 : ℕ) = 1000 + 1 by rfl, pow_succ]; ring
  have p0 : (0 : ℝ) ≤ 2 ^ 1000 := by positivity
  have f1 : Fin64 (l - e) := sub_fin fl fe (by
    rw [← hL, ← hEd]; linarith only [LEb.1, c1001, c1002, big, p0])
  have f2 : Fin64 (l + e) := add_fin fl fe (by
    rw [← hL, ← hEd]; linarith only [LEb.2, c1001, c1002, big, p0])
  have v1 := sub_val f1
  have v2 := add_val f2
  rw [← hL, ← hEd] at v1 v2
  have e1 := roundAt_err (L - E)
  have e2 := roundAt_err (L + E)
  rw [← v1] at e1
  rw [← v2] at e2
  set W1 := val (l - e) with hW1
  set W2 := val (l + e) with hW2
  have gL : OnGrid L := onGrid_val fl
  have W1L : W1 ≤ L := by
    have m := Model.roundAt_mono fmt (show L - E ≤ L by linarith only [e0])
    rwa [← v1, roundAt_of_onGrid gL] at m
  have LW2 : L ≤ W2 := by
    have m := Model.roundAt_mono fmt (show L ≤ L + E by linarith only [e0])
    rwa [← v2, roundAt_of_onGrid gL] at m
  have Wb : ∀ W : ℝ, L - |H| ≤ W → W ≤ L + |H| → |H + W| ≤ 2 ^ 1002 := by
    intro W a1 a2
    have h1 := abs_le.1 Lb
    have h2 := abs_le.1 (le_refl |H|)
    rw [abs_le]
    constructor <;> linarith only [a1, a2, h1.1, h1.2, h2.1, h2.2, hhi', c1002, p0]
  -- the margins
  have vb : |v| ≤ |H| * (1 + 1 / 2 ^ 40) := by
    have h1 := abs_sub_abs_le_abs_sub v (H + L)
    rw [abs_sub_comm] at h1
    have h2 := abs_add_le H L
    have h3 : (1 - 1 / 2 ^ 66) * |v| ≤ (1 + 1 / 2 ^ 45) * |H| := by
      have e1 : (1 - 1 / 2 ^ 66) * |v| = |v| - |v| / 2 ^ 66 := by ring
      have e2 : (1 + 1 / 2 ^ 45) * |H| = |H| + |H| / 2 ^ 45 := by ring
      linarith only [h1, h2, hv, hl, e1, e2]
    have n : (1 : ℝ) + 1 / 2 ^ 45 ≤ (1 - 1 / 2 ^ 66) * (1 + 1 / 2 ^ 40) := by norm_num
    have h4 := mul_le_mul_of_nonneg_right n H0
    have h5 : (1 - 1 / 2 ^ 66) * |v| ≤ (1 - 1 / 2 ^ 66) * (|H| * (1 + 1 / 2 ^ 40)) := by
      have e : (1 - 1 / 2 ^ 66) * (|H| * (1 + 1 / 2 ^ 40)) =
          (1 - 1 / 2 ^ 66) * (1 + 1 / 2 ^ 40) * |H| := by ring
      linarith only [h3, h4, e]
    exact le_of_mul_le_mul_left h5 (by norm_num)
  have dv : |H + L - v| ≤ |H| / 2 ^ 66 + |H| / 2 ^ 105 := by
    refine hv.trans ?_
    refine (div_le_div_of_nonneg_right vb (by positivity)).trans ?_
    have n : (1 + 1 / 2 ^ 40 : ℝ) / 2 ^ 66 ≤ 1 / 2 ^ 66 + 1 / 2 ^ 105 := by norm_num
    have := mul_le_mul_of_nonneg_left n H0
    have e1 : |H| * ((1 + 1 / 2 ^ 40) / 2 ^ 66) = |H| * (1 + 1 / 2 ^ 40) / 2 ^ 66 := by ring
    have e2 : |H| * (1 / 2 ^ 66 + 1 / 2 ^ 105) = |H| / 2 ^ 66 + |H| / 2 ^ 105 := by ring
    linarith only [this, e1, e2]
  have dv' := abs_le.1 dv
  have rnd : ∀ X : ℝ, |X| ≤ |L| + E → u * |X| + η ≤ |H| / 2 ^ 75 + |H| / 2 ^ 90 := by
    intro X hX
    rw [hu]
    have h1 : |X| ≤ 2 * |H| := by
      have h2 : |L| ≤ |H| := hl.trans (div_le_self H0 (one_le_pow₀ (by norm_num)))
      linarith only [hX, h2, Eu]
    have m := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have n : (1 : ℝ) / 2 ^ 53 * 2 ≤ 1 / 2 ^ 90 + 1 / 2 ^ 52 := by norm_num
    have h3 : |X| ≤ |L| + |H| := by linarith only [hX, Eu]
    have h4 : |X| ≤ |H| / 2 ^ 45 + (|H| / 2 ^ 65 + |H| / 2 ^ 74) := by
      linarith only [hX, hl, Eb'.2]
    have m' := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have n' : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 45 + (1 / 2 ^ 65 + 1 / 2 ^ 74)) ≤ 1 / 2 ^ 90 := by
      norm_num
    have m'' := mul_le_mul_of_nonneg_left n' H0
    have e1 : |H| * (1 / 2 ^ 53 * (1 / 2 ^ 45 + (1 / 2 ^ 65 + 1 / 2 ^ 74))) =
        1 / 2 ^ 53 * (|H| / 2 ^ 45 + (|H| / 2 ^ 65 + |H| / 2 ^ 74)) := by ring
    have e2 : |H| * (1 / 2 ^ 90) = |H| / 2 ^ 90 := by ring
    linarith only [m', m'', e1, e2, hη]
  have marg : |H| / 2 ^ 75 + |H| / 2 ^ 90 + (|H| / 2 ^ 66 + |H| / 2 ^ 105) + |H| / 2 ^ 74 ≤
      |H| / 2 ^ 65 := by
    have n : (1 : ℝ) / 2 ^ 75 + 1 / 2 ^ 90 + (1 / 2 ^ 66 + 1 / 2 ^ 105) + 1 / 2 ^ 74 ≤
        1 / 2 ^ 65 := by norm_num
    have := mul_le_mul_of_nonneg_left n H0
    have e1 : |H| * (1 / 2 ^ 75 + 1 / 2 ^ 90 + (1 / 2 ^ 66 + 1 / 2 ^ 105) + 1 / 2 ^ 74) =
        |H| / 2 ^ 75 + |H| / 2 ^ 90 + (|H| / 2 ^ 66 + |H| / 2 ^ 105) + |H| / 2 ^ 74 := by ring
    have e2 : |H| * (1 / 2 ^ 65) = |H| / 2 ^ 65 := by ring
    linarith only [this, e1, e2]
  have r1 := rnd (L - E) (by
    have := abs_sub L E; rwa [abs_of_nonneg e0] at this)
  have r2 := rnd (L + E) (by
    have := abs_add_le L E; rwa [abs_of_nonneg e0] at this)
  have c1 : H + W1 ≤ v := by
    linarith only [(abs_le.1 (e1.trans r1)).2, dv'.2, marg, Eb'.1]
  have c2 : v ≤ H + W2 := by
    linarith only [(abs_le.1 (e2.trans r2)).1, dv'.1, marg, Eb'.1]
  -- finiteness of the sums
  have W1l : L - |H| ≤ W1 := by
    have h1 := (abs_le.1 (e1.trans r1)).1
    have h2 : |H| / 2 ^ 75 + |H| / 2 ^ 90 + E ≤ |H| := by
      have n : (1 : ℝ) / 2 ^ 75 + 1 / 2 ^ 90 + (1 / 2 ^ 65 + 1 / 2 ^ 74) ≤ 1 := by norm_num
      have := mul_le_mul_of_nonneg_left n H0
      have e3 : |H| * (1 / 2 ^ 75 + 1 / 2 ^ 90 + (1 / 2 ^ 65 + 1 / 2 ^ 74)) =
          |H| / 2 ^ 75 + |H| / 2 ^ 90 + (|H| / 2 ^ 65 + |H| / 2 ^ 74) := by ring
      linarith only [this, e3, Eb'.2]
    linarith only [h1, h2]
  have W2u : W2 ≤ L + |H| := by
    have h1 := (abs_le.1 (e2.trans r2)).2
    have h2 : |H| / 2 ^ 75 + |H| / 2 ^ 90 + E ≤ |H| := by
      have n : (1 : ℝ) / 2 ^ 75 + 1 / 2 ^ 90 + (1 / 2 ^ 65 + 1 / 2 ^ 74) ≤ 1 := by norm_num
      have := mul_le_mul_of_nonneg_left n H0
      have e3 : |H| * (1 / 2 ^ 75 + 1 / 2 ^ 90 + (1 / 2 ^ 65 + 1 / 2 ^ 74)) =
          |H| / 2 ^ 75 + |H| / 2 ^ 90 + (|H| / 2 ^ 65 + |H| / 2 ^ 74) := by ring
      linarith only [this, e3, Eb'.2]
    linarith only [h1, h2]
  have g1 : Fin64 (h + (l - e)) := add_fin fh f1 (by
    rw [← hH, ← hW1]
    exact (Wb W1 W1l (W1L.trans (le_add_of_nonneg_right H0))).trans big)
  have g2 : Fin64 (h + (l + e)) := add_fin fh f2 (by
    rw [← hH, ← hW2]
    exact (Wb W2 ((sub_le_self L H0).trans LW2) W2u).trans big)
  have g : Fin64 (h + l) := add_fin fh fl (by
    rw [← hH, ← hL]
    exact (Wb L (sub_le_self L H0) (le_add_of_nonneg_right H0)).trans big)
  refine ⟨g, ?_⟩
  have bits : ExecFloat.Binary.toNatBits (h + (l - e)) =
      ExecFloat.Binary.toNatBits (h + (l + e)) := by
    have := hz
    unfold tgZiv at this
    exact beq_iff_eq.1 this
  have heq : val (h + (l - e)) = val (h + (l + e)) := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (h + (l - e)), bits,
      ExecFloat.Binary.ofNatBits_toNatBits]
  have s1 := add_val g1
  have s2 := add_val g2
  have s := add_val g
  rw [← hH, ← hW1] at s1
  rw [← hH, ← hW2] at s2
  rw [← hH, ← hL] at s
  have m1 := Model.roundAt_mono fmt c1
  have m2 := Model.roundAt_mono fmt c2
  have m3 := Model.roundAt_mono fmt (show H + W1 ≤ H + L by linarith only [W1L])
  have m4 := Model.roundAt_mono fmt (show H + L ≤ H + W2 by linarith only [LW2])
  rw [← s1] at m1 m3
  rw [← s2, ← heq] at m2 m4
  rw [← s] at m3 m4
  exact (le_antisymm m4 m3).trans (le_antisymm m1 m2)

end Mathri.Tgamma
