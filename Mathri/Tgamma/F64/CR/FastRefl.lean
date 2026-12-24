/-
**The reflection** of the fast binary64 `tgamma`, `-177 < x ≤ -8.5` (`tgFastRefl_spec`):
`|Γ(x)| = Q/Γ(y)`, `Q = Γ(1 + t)·Γ(1 - t)/(|t|·y)`, `y = -x`, within `2^-66`. For `x ≤ -177`
the result is below `2^-1022` (`tgamma_tiny_refl`), so the fast path need not cover it.
-/
module

public import Mathri.Tgamma.F64.CR.FastCellT
public import Mathri.Tgamma.F64.CR.FastDiv
public import Mathri.Tgamma.F64.CR.FastLarge
public import Mathri.F64.Abs
import Mathri.Tgamma.F64.NegLog
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats
open Mathri.Lgamma

set_option exponentiation.threshold 2000

/-- A non-integer on the grid of `2^(E - 52)` is at least that far from an integer. -/
private theorem refl_tlo {x : Binary64} (fx : Fin64 x) (E : ℕ) (hE : E ≤ 52)
    (hx : (2 : ℝ) ^ E ≤ |val x|) (M : ℤ) (hne : val x ≠ M) :
    (2 : ℝ) ^ ((E : ℤ) - 52) ≤ |val x - M| := by
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val fx) E (by rwa [zpow_natCast])
  have e : val x - M = ((N - M * 2 ^ (52 - E) : ℤ) : ℝ) * 2 ^ ((E : ℤ) - 52) := by
    have h : (2 : ℝ) ^ (52 - E) * 2 ^ ((E : ℤ) - 52) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num),
        show ((52 - E : ℕ) : ℤ) + ((E : ℤ) - 52) = 0 by omega, zpow_zero]
    rw [hN]; push_cast
    linear_combination (M : ℝ) * h
  have h0 : N - M * 2 ^ (52 - E) ≠ 0 := by
    intro h; apply hne; rw [← sub_eq_zero, e, h]; simp
  have h1 : (1 : ℝ) ≤ |((N - M * 2 ^ (52 - E) : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0
  rw [e, abs_mul, abs_of_pos (two_zpow_pos _)]
  have := mul_le_mul_of_nonneg_right h1 (two_zpow_pos ((E : ℤ) - 52)).le
  rwa [one_mul] at this

/-- `|Γ(x)| = Γ(1 + t)·Γ(1 - t)/(|t|·y)/Γ(y)`. -/
private theorem refl_gamma {X t y : ℝ} {M : ℤ} (hy : y = -X) (ht : t = X - M) (ht0 : t ≠ 0)
    (htb : |t| ≤ 1 / 2) (y0 : 0 < y) :
    |Real.Gamma X| = Real.Gamma (1 + t) * Real.Gamma (1 - t) / (|t| * y) / Real.Gamma y := by
  have h := gamma_refl (y := y) (t := t) (n := M) (by rw [hy, ht]; ring) ht0
    (htb.trans_lt (by norm_num)) y0
  rw [show -y = X by rw [hy, neg_neg]] at h
  have h1 := (abs_le.1 htb).1
  have h2 := (abs_le.1 htb).2
  have G1 : 0 < Real.Gamma (1 + t) := Real.Gamma_pos_of_pos (by linarith only [h1])
  have G2 : 0 < Real.Gamma (1 - t) := Real.Gamma_pos_of_pos (by linarith only [h2])
  have Gy : 0 < Real.Gamma y := Real.Gamma_pos_of_pos y0
  rw [h, abs_div, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    abs_of_pos (mul_pos G1 G2), abs_mul, abs_of_pos (mul_pos y0 Gy), div_div, mul_assoc]

/-- **Below `-177` the value is below the normal range.** -/
theorem tgamma_tiny_refl {x : Binary64} (fx : Fin64 x) (hx : val x ≤ -177)
    (hint : ∀ k : ℤ, val x ≠ k) : |Real.Gamma (val x)| < 2 ^ (-1022 : ℤ) := by
  set X := val x with hX
  have hax : |X| = -X := abs_of_neg (by linarith only [hx])
  set M := round X with hMd
  have hM : |X - M| ≤ 1 / 2 := abs_sub_round X
  have htlo := refl_tlo fx 7 (by norm_num) (by rw [← hX, hax]; norm_num; linarith only [hx]) M
    (hint M)
  rw [← hX, show (2 : ℝ) ^ (((7 : ℕ) : ℤ) - 52) = 1 / 2 ^ 45 by norm_num] at htlo
  set t := X - M with ht
  have ht0 : t ≠ 0 := sub_ne_zero.2 (hint M)
  have y0 : (0 : ℝ) < -X := by linarith only [hx]
  rw [refl_gamma rfl ht ht0 hM y0]
  have h1 := (abs_le.1 hM).1
  have h2 := (abs_le.1 hM).2
  have gle : ∀ u : ℝ, |u| ≤ 1 / 2 → Real.Gamma (1 + u) ≤ 2 := by
    intro u hu
    have h3 := (abs_le.1 hu).1
    have h4 := (abs_le.1 hu).2
    have c := Real.convexOn_Gamma.le_max_of_mem_Icc (x := 1 / 2) (y := 2) (z := 1 + u)
      (by norm_num) (by norm_num) ⟨by linarith only [h3], by linarith only [h4]⟩
    refine c.trans (max_le ?_ (by rw [Real.Gamma_two]; norm_num))
    rw [Real.Gamma_one_half_eq, Real.sqrt_le_left (by norm_num)]
    have := Real.pi_lt_four; linarith only [this]
  have G1 := gle t hM
  have G2 := gle (-t) (by rwa [abs_neg])
  rw [← sub_eq_add_neg] at G2
  have G2p : 0 < Real.Gamma (1 - t) := Real.Gamma_pos_of_pos (by linarith only [h2])
  have Gy : (2 : ℝ) ^ 1063 ≤ Real.Gamma (-X) := by
    have h3 : Real.Gamma 177 ≤ Real.Gamma (-X) :=
      Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (by norm_num))
        (Set.mem_Ici.2 (by linarith only [hx])) (by linarith only [hx])
    have e : Real.Gamma 177 = (Nat.factorial 176 : ℝ) := by
      have := Real.Gamma_nat_eq_factorial 176
      norm_num only [Nat.cast_ofNat] at this ⊢
      exact this
    have f : (2 : ℝ) ^ 1063 ≤ (Nat.factorial 176 : ℝ) := by
      have : 2 ^ 1063 ≤ Nat.factorial 176 := by norm_num [Nat.factorial_succ]
      exact_mod_cast this
    exact f.trans (e ▸ h3)
  have den : (1 : ℝ) / 2 ^ 45 * 177 ≤ |t| * -X :=
    mul_le_mul htlo (by linarith only [hx]) (by norm_num) (abs_nonneg _)
  have den0 : (0 : ℝ) < |t| * -X := lt_of_lt_of_le (by positivity) den
  have Q : Real.Gamma (1 + t) * Real.Gamma (1 - t) / (|t| * -X) ≤ 2 ^ 40 := by
    rw [div_le_iff₀ den0]
    have n : (2 : ℝ) * 2 ≤ 2 ^ 40 * (1 / 2 ^ 45 * 177) := by norm_num
    exact (mul_le_mul G1 G2 G2p.le (by norm_num)).trans
      (n.trans (mul_le_mul_of_nonneg_left den (by positivity)))
  rw [div_lt_iff₀ (lt_of_lt_of_le (by positivity) Gy)]
  refine lt_of_le_of_lt Q (lt_of_lt_of_le ?_
    (mul_le_mul_of_nonneg_left Gy (two_zpow_pos _).le))
  rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast,
    show (2 : ℝ) ^ 1063 = 2 ^ 1022 * 2 ^ 41 by rw [← pow_add], inv_mul_cancel_left₀]
  · norm_num
  · positivity

/-- The high part of a cell. -/
private theorem refl_cell {h l G : ℝ} (he : |h + l - G| ≤ 11 / 2 ^ 72 * G) (hl : |l| ≤ 1 / 2 ^ 48)
    (G1 : 87 / 100 ≤ G) (G2 : G ≤ 2) : 86 / 100 ≤ h ∧ h ≤ 201 / 100 := by
  have G0 : 0 ≤ G := by linarith only [G1]
  have h1 := abs_le.1 he
  have h2 := abs_le.1 hl
  have h3 := mul_le_mul_of_nonneg_left G2 (show (0 : ℝ) ≤ 11 / 2 ^ 72 by positivity)
  have n : (11 : ℝ) / 2 ^ 72 * 2 + 1 / 2 ^ 48 ≤ 1 / 100 := by norm_num
  constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, h3, n, G1, G2]

/-- **The quotient** `Q = Γ(1 + t)·Γ(1 - t)/(|t|·y)` as a double-double. -/
private theorem refl_q (nf : Bool) {t y : Binary64} (ft : Fin64 t) (fy : Fin64 y)
    (htlo : 1 / 2 ^ 49 ≤ |val t|) (htb : |val t| ≤ 1 / 2) (hy : 17 / 2 ≤ val y)
    (hy2 : val y ≤ 177) :
    let Q0 := ddMul nf (tgFCell nf t) (tgFCell nf (-t))
    let at_ := ExecFloat.Binary.abs t
    let Q := ddDiv nf Q0.1 Q0.2 (at_ * y) (pdTP nf at_ y (at_ * y))
    let Qt := Real.Gamma (1 + val t) * Real.Gamma (1 - val t) / (|val t| * val y)
    Fin64 Q.1 ∧ Fin64 Q.2 ∧ |val Q.1 + val Q.2 - Qt| ≤ 223 / 10 / 2 ^ 72 * Qt ∧
      |val Q.2| ≤ val Q.1 / 2 ^ 50 ∧ 1 / 2 ^ 8 ≤ Qt ∧ Qt ≤ 2 ^ 48 := by
  intro Q0 at_ Q Qt
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := tgFCell_spec nf ft htb
  have fnt := neg_fin ft
  have vnt := val_neg ft
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := tgFCell_spec nf fnt (by rwa [vnt, abs_neg])
  rw [vnt, ← sub_eq_add_neg] at b3 b5 b6
  set c1 := tgFCell nf t with hc1
  set c2 := tgFCell nf (-t) with hc2
  set G1 := Real.Gamma (1 + val t) with hG1
  set G2 := Real.Gamma (1 - val t) with hG2
  have h1 := refl_cell a3 a4 a5 a6
  have h2 := refl_cell b3 b4 b5 b6
  have p1 : 0 ≤ val c1.1 := by linarith only [h1.1]
  have p2 : 0 ≤ val c2.1 := by linarith only [h2.1]
  have A1 : |val c1.1| ≤ 201 / 100 := by rw [abs_of_nonneg p1]; exact h1.2
  have A2 : |val c2.1| ≤ 201 / 100 := by rw [abs_of_nonneg p2]; exact h2.2
  have c64 : (201 : ℝ) / 100 ≤ 2 ^ 64 := by norm_num
  have c64' : (1 : ℝ) / 2 ^ 48 ≤ 2 ^ 64 := by norm_num
  -- the product
  obtain ⟨m1, m2, merr, mlo, mhi⟩ := ddMul_spec nf (a := c1) (b := c2) (A := val c1.1)
    (α := 1 / 2 ^ 48) (B := val c2.1) (β := 1 / 2 ^ 48) a1 a2 b1 b2 (abs_of_nonneg p1).le a4
    (abs_of_nonneg p2).le b4 (h1.2.trans c64) c64' (h2.2.trans c64) c64'
  change Fin64 Q0.1 at m1
  change Fin64 Q0.2 at m2
  change |val Q0.1 + val Q0.2 - _| ≤ _ at merr
  change |val Q0.2| ≤ _ at mlo
  change |val Q0.1 - _| ≤ _ at mhi
  set A := val c1.1 with hA
  set B := val c2.1 with hB
  have AB1 : 7 / 10 ≤ A * B := by
    have := mul_le_mul h1.1 h2.1 (by norm_num) p1
    exact le_trans (by norm_num) this
  have AB2 : A * B ≤ 41 / 10 := by
    have := mul_le_mul h1.2 h2.2 p2 (by norm_num)
    exact this.trans (by norm_num)
  have hs : A * (1 / 2 ^ 48) + 1 / 2 ^ 48 * B ≤ 1 / 2 ^ 45 := by
    have n : (201 : ℝ) / 100 * (1 / 2 ^ 48) + 1 / 2 ^ 48 * (201 / 100) ≤ 1 / 2 ^ 45 := by
      norm_num
    linarith only [n, h1.2, h2.2]
  have hi : |val Q0.1 - A * B| ≤ 1 / 2 ^ 43 := by
    have n : (1 : ℝ) / 2 ^ 50 * (41 / 10) + 2 * (1 / 2 ^ 45) + 1 / 2 ^ 280 ≤ 1 / 2 ^ 43 := by
      norm_num
    linarith only [mhi, AB2, hs, n]
  have hi' := abs_le.1 hi
  have Qh0 : 69 / 100 ≤ val Q0.1 := by
    have n : (69 : ℝ) / 100 + 1 / 2 ^ 43 ≤ 7 / 10 := by norm_num
    linarith only [hi'.1, AB1, n]
  have Qh1 : val Q0.1 ≤ 42 / 10 := by
    have n : (41 : ℝ) / 10 + 1 / 2 ^ 43 ≤ 42 / 10 := by norm_num
    linarith only [hi'.2, AB2, n]
  have Qlo : |val Q0.2| ≤ (1 / 2 ^ 51 + 1 / 2 ^ 80) * |val Q0.1| := by
    rw [abs_of_nonneg (show 0 ≤ val Q0.1 by linarith only [Qh0])]
    have h3 : A * B ≤ val Q0.1 + 1 / 2 ^ 43 := by linarith only [hi'.1]
    have n : (1 : ℝ) / 2 ^ 51 * (1 / 2 ^ 43) + 1 / 2 ^ 49 * (1 / 2 ^ 45) + 1 / 2 ^ 280 ≤
        1 / 2 ^ 80 * (69 / 100) := by norm_num
    have m3 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have m4 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 1 / 2 ^ 49 by positivity)
    have m5 := mul_le_mul_of_nonneg_left Qh0 (show (0 : ℝ) ≤ 1 / 2 ^ 80 by positivity)
    have e1 : 1 / 2 ^ 51 * (val Q0.1 + 1 / 2 ^ 43) =
        1 / 2 ^ 51 * val Q0.1 + 1 / 2 ^ 51 * (1 / 2 ^ 43) := by ring
    have e2 : (1 / 2 ^ 51 + 1 / 2 ^ 80) * val Q0.1 =
        1 / 2 ^ 51 * val Q0.1 + 1 / 2 ^ 80 * val Q0.1 := by ring
    linarith only [mlo, m3, m4, m5, e1, e2, n]
  -- the product against `G1·G2`
  have G10 : 0 < G1 := by linarith only [a5]
  have G20 : 0 < G2 := by linarith only [b5]
  have P1 : 3 / 4 ≤ G1 * G2 := by
    have := mul_le_mul a5 b5 (by norm_num) G10.le
    exact le_trans (by norm_num) this
  have P2 : G1 * G2 ≤ 4 := by
    have := mul_le_mul a6 b6 G20.le (by norm_num)
    exact this.trans (by norm_num)
  have Perr : |val Q0.1 + val Q0.2 - G1 * G2| ≤ (22 / 2 ^ 72 + 1 / 2 ^ 90) * (G1 * G2) := by
    have h3 : |(A + val c1.2) * (B + val c2.2) - G1 * G2| ≤
        (22 / 2 ^ 72 + 121 / 2 ^ 144) * (G1 * G2) := by
      have e : (A + val c1.2) * (B + val c2.2) - G1 * G2 =
          (A + val c1.2 - G1) * G2 + G1 * (B + val c2.2 - G2) +
            (A + val c1.2 - G1) * (B + val c2.2 - G2) := by ring
      rw [e]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos G10, abs_of_pos G20]
      have t1 := mul_le_mul_of_nonneg_right a3 G20.le
      have t2 := mul_le_mul_of_nonneg_left b3 G10.le
      have t3 := mul_le_mul a3 b3 (abs_nonneg _) (by positivity)
      have e' : (22 / 2 ^ 72 + 121 / 2 ^ 144) * (G1 * G2) =
          11 / 2 ^ 72 * G1 * G2 + G1 * (11 / 2 ^ 72 * G2) +
            11 / 2 ^ 72 * G1 * (11 / 2 ^ 72 * G2) := by ring
      linarith only [t1, t2, t3, e']
    have h4 : |val Q0.1 + val Q0.2 - (A + val c1.2) * (B + val c2.2)| ≤ 1 / 2 ^ 93 := by
      have q1 : A * B ≤ 41 / 10 := AB2
      have q2 : (1 : ℝ) / 2 ^ 101 * (41 / 10) + 1 / 2 ^ 50 * (1 / 2 ^ 45) +
          1 / 2 ^ 48 * (1 / 2 ^ 48) + 1 / 2 ^ 280 ≤ 1 / 2 ^ 93 := by norm_num
      have m3 := mul_le_mul_of_nonneg_left q1 (show (0 : ℝ) ≤ 1 / 2 ^ 101 by positivity)
      have m4 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 1 / 2 ^ 50 by positivity)
      linarith only [merr, m3, m4, q2]
    have h5 := abs_sub_le (val Q0.1 + val Q0.2) ((A + val c1.2) * (B + val c2.2)) (G1 * G2)
    have m5 := mul_le_mul_of_nonneg_left P1
      (show (0 : ℝ) ≤ 1 / 2 ^ 90 - 121 / 2 ^ 144 by norm_num)
    have n : (1 : ℝ) / 2 ^ 93 ≤ (1 / 2 ^ 90 - 121 / 2 ^ 144) * (3 / 4) := by norm_num
    have e : (22 / 2 ^ 72 + 1 / 2 ^ 90) * (G1 * G2) =
        (22 / 2 ^ 72 + 121 / 2 ^ 144) * (G1 * G2) +
          (1 / 2 ^ 90 - 121 / 2 ^ 144) * (G1 * G2) := by ring
    linarith only [h3, h4, h5, m5, n, e]
  -- the divisor `|t|·y`
  have fat := abs_fin ft
  have vat := val_abs ft
  change Fin64 at_ at fat
  change val at_ = |val t| at vat
  set d := |val t| * val y with hd
  have y0 : 0 < val y := by linarith only [hy]
  have d1 : 1 / 2 ^ 46 ≤ d := by
    have := mul_le_mul htlo hy (by norm_num) (abs_nonneg _)
    exact le_trans (by norm_num) this
  have d2 : d ≤ 177 / 2 := by
    have := mul_le_mul htb hy2 y0.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    exact this.trans (by norm_num)
  have d0 : 0 < d := lt_of_lt_of_le (by positivity) d1
  have hat1 : 1 / 2 ^ 400 ≤ |val at_| := by
    rw [vat, abs_abs]; exact le_trans (by norm_num) htlo
  have hat2 : |val at_| ≤ 2 ^ 64 := by
    rw [vat, abs_abs]; exact htb.trans (by norm_num)
  have hy1 : 1 / 2 ^ 400 ≤ |val y| := by
    rw [abs_of_pos y0]
    have n : (1 : ℝ) / 2 ^ 400 ≤ 1 := by norm_num
    linarith only [n, hy]
  have hy3 : |val y| ≤ 2 ^ 64 := by
    rw [abs_of_pos y0]; exact hy2.trans (by norm_num)
  obtain ⟨fdh, fdl, vdl⟩ := tg_tp nf fat fy hat1 hat2 hy1 hy3
  set dh := at_ * y with hdh
  set dl := pdTP nf at_ y dh with hdl
  have vsum : val dh + val dl = d := by rw [vdl, vat, hd]; ring
  have edh : |val dh - d| ≤ 1 / 2 ^ 53 * d + 1 / 2 ^ 1000 := by
    have := rerr (val at_ * val y)
    rw [← mul_val fdh, vat, ← hd, abs_of_pos d0] at this
    exact this
  have edh' := abs_le.1 edh
  have dh1 : (1 - 1 / 2 ^ 52) * d ≤ val dh := by
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 46) := by norm_num
    have m := mul_le_mul_of_nonneg_left d1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have e : (1 - 1 / 2 ^ 52) * d = d - 1 / 2 ^ 53 * d - 1 / 2 ^ 53 * d := by ring
    linarith only [edh'.1, n, m, e]
  have dh0 : 0 < val dh := lt_of_lt_of_le (mul_pos (by norm_num) d0) dh1
  have dhlo : 1 / 2 ^ 110 ≤ |val dh| := by
    rw [abs_of_pos dh0]
    refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left d1 (by norm_num)) dh1)
    norm_num
  have dhhi : |val dh| ≤ 2 ^ 40 := by
    rw [abs_of_pos dh0]
    have n : (1 : ℝ) / 2 ^ 53 * (177 / 2) + 1 / 2 ^ 1000 + 177 / 2 ≤ 2 ^ 40 := by norm_num
    have m := mul_le_mul_of_nonneg_left d2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    linarith only [edh'.2, m, n, d2]
  have dlb : |val dl| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 80) * |val dh| := by
    have e : val dl = d - val dh := by rw [vdl, vat, hd]
    rw [e, abs_sub_comm, abs_of_pos dh0]
    refine edh.trans ?_
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 85 * (1 / 2 ^ 46) := by norm_num
    have m := mul_le_mul_of_nonneg_left d1 (show (0 : ℝ) ≤ 1 / 2 ^ 85 by positivity)
    have m2 := mul_le_mul_of_nonneg_left dh1
      (show (0 : ℝ) ≤ 1 / 2 ^ 53 + 1 / 2 ^ 80 by positivity)
    have m3 := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 53 + 1 / 2 ^ 85 ≤ (1 / 2 ^ 53 + 1 / 2 ^ 80) * (1 - 1 / 2 ^ 52) by
        norm_num) d0.le
    have e1 : (1 / 2 ^ 53 + 1 / 2 ^ 85) * d = 1 / 2 ^ 53 * d + 1 / 2 ^ 85 * d := by ring
    have e2 : (1 / 2 ^ 53 + 1 / 2 ^ 80) * (1 - 1 / 2 ^ 52) * d =
        (1 / 2 ^ 53 + 1 / 2 ^ 80) * ((1 - 1 / 2 ^ 52) * d) := by ring
    linarith only [n, m, m2, m3, e1, e2]
  -- the quotient
  have nh0 : 1 / 2 ^ 60 ≤ |val Q0.1| := by
    rw [abs_of_nonneg (by linarith only [Qh0])]
    exact le_trans (by norm_num) Qh0
  have nh1 : |val Q0.1| ≤ 2 ^ 20 := by
    rw [abs_of_nonneg (by linarith only [Qh0])]; exact Qh1.trans (by norm_num)
  obtain ⟨q1, q2, qe, ql⟩ := fd_div nf m1 m2 fdh fdl nh0 nh1 dhlo dhhi
    (α := 1 / 2 ^ 51 + 1 / 2 ^ 80) (β := 1 / 2 ^ 53 + 1 / 2 ^ 80) (by norm_num) (by norm_num)
    Qlo dlb
  change Fin64 Q.1 at q1
  change Fin64 Q.2 at q2
  change |val Q.1 + val Q.2 - _| ≤ _ at qe
  change |val Q.2| ≤ _ * |val Q.1| at ql
  rw [vsum] at qe
  have eQt : Qt = G1 * G2 / d := rfl
  have Qt0 : 0 < Qt := by rw [eQt]; positivity
  set R := (val Q0.1 + val Q0.2) / d with hR
  have hRQ : |R - Qt| ≤ (22 / 2 ^ 72 + 1 / 2 ^ 90) * Qt := by
    rw [hR, eQt, ← sub_div, abs_div, abs_of_pos d0, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right Perr d0.le
  have Rb : |R| ≤ 101 / 100 * Qt := by
    have h3 := abs_sub_abs_le_abs_sub R Qt
    rw [abs_of_pos Qt0] at h3
    have m := mul_le_mul_of_nonneg_right
      (show (22 : ℝ) / 2 ^ 72 + 1 / 2 ^ 90 ≤ 1 / 100 by norm_num) Qt0.le
    linarith only [h3, hRQ, m]
  have qerr : |val Q.1 + val Q.2 - Qt| ≤ 223 / 10 / 2 ^ 72 * Qt := by
    have h3 := abs_sub_le (val Q.1 + val Q.2) R Qt
    have m1' := mul_le_mul_of_nonneg_left Rb (show (0 : ℝ) ≤ 1 / 2 ^ 85 by positivity)
    have m2' := mul_le_mul_of_nonneg_right
      (show (1 : ℝ) / 2 ^ 85 * (101 / 100) + (22 / 2 ^ 72 + 1 / 2 ^ 90) ≤ 223 / 10 / 2 ^ 72 by
        norm_num) Qt0.le
    have e : (1 / 2 ^ 85 * (101 / 100) + (22 / 2 ^ 72 + 1 / 2 ^ 90)) * Qt =
        1 / 2 ^ 85 * (101 / 100 * Qt) + (22 / 2 ^ 72 + 1 / 2 ^ 90) * Qt := by ring
    linarith only [h3, qe, hRQ, m1', m2', e]
  have Q2b : |val Q.2| ≤ 1 / 2 ^ 50 * |val Q.1| :=
    ql.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have q1p : 0 ≤ val Q.1 := by
    by_contra h
    rw [not_le] at h
    have h3 := le_abs_self (val Q.2)
    rw [abs_of_neg h] at Q2b
    have h4 := abs_le.1 qerr
    have m := mul_le_mul_of_nonneg_right
      (show (223 : ℝ) / 10 / 2 ^ 72 ≤ 1 / 2 by norm_num) Qt0.le
    have n : (1 : ℝ) / 2 ^ 50 ≤ 1 := by norm_num
    have m' := mul_le_mul_of_nonneg_right n (show 0 ≤ -val Q.1 by linarith only [h])
    linarith only [h4.1, m, h3, Q2b, m', h, Qt0]
  refine ⟨q1, q2, qerr, ?_, ?_, ?_⟩
  · rw [abs_of_nonneg q1p] at Q2b
    exact Q2b.trans (le_of_eq (by ring))
  · rw [eQt, le_div_iff₀ d0]
    refine le_trans ?_ P1
    exact (mul_le_mul_of_nonneg_left d2 (by positivity)).trans (by norm_num)
  · rw [eQt, div_le_iff₀ d0]
    refine P2.trans (le_trans ?_ (mul_le_mul_of_nonneg_left d1 (by positivity)))
    norm_num

/-- **The reflection**: within `2^-66·|Γ(x)|` (measured `2^-69.1`). -/
theorem tgFastRefl_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx : val x ≤ -17 / 2)
    (hx1 : -177 < val x) (hint : ∀ k : ℤ, val x ≠ k) :
    let r := tgFastRefl nf x
    Fin64 r.1.1 ∧ Fin64 r.1.2 ∧
      |(val r.1.1 + val r.1.2) * 2 ^ r.2 - abs (Real.Gamma (val x))| ≤
        abs (Real.Gamma (val x)) / 2 ^ 66 ∧
      99 / 100 ≤ val r.1.1 ∧ val r.1.1 ≤ 201 / 100 ∧ |val r.1.2| ≤ 1 / 2 ^ 48 := by
  intro r
  have hax : |val x| = -val x := abs_of_neg (by linarith only [hx])
  have hx49 : |val x| ≤ 2 ^ 49 := by
    rw [hax]
    have n : (177 : ℝ) ≤ 2 ^ 49 := by norm_num
    linarith only [n, hx1]
  obtain ⟨M, hM, fr, vr, -⟩ := rnd52_spec fx hx49
  obtain ⟨ft, vt⟩ := sub_rint_exact fx fr vr hM
  set t := x - (rnd52 x).1 with ht
  have htb : |val t| ≤ 1 / 2 := by rw [vt]; exact hM
  have htlo : 1 / 2 ^ 49 ≤ |val t| := by
    have h := refl_tlo fx 3 (by norm_num) (by rw [hax]; norm_num; linarith only [hx]) M (hint M)
    rw [vt]
    rwa [show (2 : ℝ) ^ (((3 : ℕ) : ℤ) - 52) = 1 / 2 ^ 49 by norm_num] at h
  have ht0 : val t ≠ 0 := abs_pos.1 (lt_of_lt_of_le (by positivity) htlo)
  have fy : Fin64 (-x) := neg_fin fx
  have vy : val (-x) = -val x := val_neg fx
  set y := -x with hyd
  have hy : 17 / 2 ≤ val y := by rw [vy]; linarith only [hx]
  have hy2 : val y ≤ 177 := by rw [vy]; linarith only [hx1]
  have y0 : 0 < val y := by linarith only [hy]
  obtain ⟨q1, q2, qerr, ql, Qt1, Qt2⟩ := refl_q nf ft fy htlo htb hy hy2
  set Q0 := ddMul nf (tgFCell nf t) (tgFCell nf (-t)) with hQ0
  set at_ := ExecFloat.Binary.abs t with hat
  set Q := ddDiv nf Q0.1 Q0.2 (at_ * y) (pdTP nf at_ y (at_ * y)) with hQ
  set Qt := Real.Gamma (1 + val t) * Real.Gamma (1 - val t) / (|val t| * val y) with hQt
  obtain ⟨s1, s2, serr, shi, slo⟩ := stir_ln_spec nf fy hy hy2
  set S := stirDD nf y (lnDD nf (y, fw 0)) with hS
  have eq : r = expDD nf (ddAdd (lnDD nf Q) (ddNeg S)) := rfl
  have Qt0 : 0 < Qt := lt_of_lt_of_le (by positivity) Qt1
  -- the logarithm of the quotient
  have qe' := abs_le.1 qerr
  have eQ : (0 : ℝ) ≤ 223 / 10 / 2 ^ 72 := by positivity
  have small : (223 : ℝ) / 10 / 2 ^ 72 ≤ 1 / 2 ^ 60 := by norm_num
  have mq := mul_le_mul_of_nonneg_right small Qt0.le
  set qv := val Q.1 + val Q.2 with hqv
  have qv0 : 0 < qv := by
    have n : (1 : ℝ) / 2 ^ 60 * Qt < Qt := mul_lt_of_lt_one_left Qt0 (by norm_num)
    linarith only [qe'.1, mq, n]
  have q1p : 0 ≤ val Q.1 := by
    have := (abs_nonneg _).trans ql
    by_contra h
    rw [not_le] at h
    have h2 := div_neg_of_neg_of_pos h (show (0 : ℝ) < 2 ^ 50 by positivity)
    linarith only [this, h2]
  have q1lo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val Q.1 := by
    have h1 := le_abs_self (val Q.2)
    have h2 : val Q.1 / 2 ^ 50 ≤ val Q.1 := div_le_self q1p (one_le_pow₀ (by norm_num))
    have h3 : (1 : ℝ) / 2 ^ 8 / 4 ≤ val Q.1 := by
      have n : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 := by norm_num
      have m := mul_le_mul_of_nonneg_right n Qt0.le
      linarith only [qe'.1, mq, m, Qt1, hqv, h1, h2, ql]
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-10 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    exact n.trans (le_trans (by norm_num) h3)
  obtain ⟨l1, l2, le, llo⟩ := lnDD_spec nf (a := Q) q1 q2 q1lo ql
  rw [← hqv] at le llo
  set l := lnDD nf Q with hl
  -- `|log qv - log Qt|`
  have dlog : |Real.log qv - Real.log Qt| ≤ 224 / 10 / 2 ^ 72 := by
    have h1 := Real.log_le_sub_one_of_pos (div_pos qv0 Qt0)
    have h2 := Real.one_sub_inv_le_log_of_pos (div_pos qv0 Qt0)
    rw [Real.log_div qv0.ne' Qt0.ne'] at h1 h2
    rw [inv_div] at h2
    have u : qv / Qt - 1 ≤ 223 / 10 / 2 ^ 72 := by
      rw [sub_le_iff_le_add, div_le_iff₀ Qt0]
      have e : (223 / 10 / 2 ^ 72 + 1) * Qt = 223 / 10 / 2 ^ 72 * Qt + Qt := by ring
      linarith only [qe'.2, e]
    have v : -(224 / 10 / 2 ^ 72) ≤ 1 - Qt / qv := by
      have h3 : Qt / qv ≤ 1 + 224 / 10 / 2 ^ 72 := by
        rw [div_le_iff₀ qv0]
        have h4 : (1 - 223 / 10 / 2 ^ 72) * Qt ≤ qv := by
          have e : (1 - 223 / 10 / 2 ^ 72) * Qt = Qt - 223 / 10 / 2 ^ 72 * Qt := by ring
          linarith only [qe'.1, e]
        have h5 := mul_le_mul_of_nonneg_left h4
          (show (0 : ℝ) ≤ 1 + 224 / 10 / 2 ^ 72 by positivity)
        have h6 := mul_le_mul_of_nonneg_right
          (show (1 : ℝ) ≤ (1 + 224 / 10 / 2 ^ 72) * (1 - 223 / 10 / 2 ^ 72) by norm_num) Qt0.le
        rw [one_mul, mul_assoc] at h6
        exact h6.trans h5
      linarith only [h3]
    have n : (223 : ℝ) / 10 / 2 ^ 72 ≤ 224 / 10 / 2 ^ 72 := by norm_num
    rw [abs_le]
    exact ⟨v.trans h2, h1.trans (u.trans n)⟩
  have lQ : -(56 / 10) ≤ Real.log Qt ∧ Real.log Qt ≤ 34 := by
    have l2' := Real.log_two_lt_d9
    have h1 := Real.log_le_log (by positivity) Qt1
    have h2 := Real.log_le_log Qt0 Qt2
    rw [one_div, Real.log_inv, Real.log_pow] at h1
    rw [Real.log_pow] at h2
    push_cast at h1 h2
    constructor <;> linarith only [h1, h2, l2']
  have dl1 := abs_le.1 dlog
  have n72 : (224 : ℝ) / 10 / 2 ^ 72 ≤ 1 / 10 := by norm_num
  have lqv : |Real.log qv| ≤ 35 := by
    rw [abs_le]; constructor <;> linarith only [dl1.1, dl1.2, n72, lQ.1, lQ.2]
  have l2b : |val l.2| ≤ 1 / 2 ^ 44 := by
    refine llo.trans ?_
    have n : (1 + 35 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 44 := by norm_num
    exact le_trans (by gcongr) n
  have l1b : |val l.1| ≤ 40 := by
    have h1 := abs_sub_abs_le_abs_sub (val l.1 + val l.2) (Real.log qv)
    have h2 : |val l.1| ≤ |val l.1 + val l.2| + |val l.2| := by
      have := abs_sub (val l.1 + val l.2) (val l.2)
      rwa [add_sub_cancel_right] at this
    have n : (1 : ℝ) / 2 ^ 78 + 1 / 2 ^ 44 ≤ 1 := by norm_num
    linarith only [h1, h2, le, l2b, n, lqv]
  -- the sum
  have fn1 := neg_fin s1
  have fn2 := neg_fin s2
  have n1 : |val (-S.1)| ≤ 740 := by rw [val_neg s1, abs_neg]; exact shi
  have n2 : |val (-S.2)| ≤ 1 / 2 ^ 41 := by rw [val_neg s2, abs_neg]; exact slo
  have h400 : ∀ z : ℝ, z ≤ 2 ^ 20 → z ≤ 2 ^ 400 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨c1, c2, cerr, clo, -⟩ := ddAdd_spec (a := l) (b := ddNeg S) (A := 40)
    (α := 1 / 2 ^ 44) (B := 740) (β := 1 / 2 ^ 41) l1 l2 fn1 fn2 l1b l2b n1 n2
    (h400 _ (by norm_num)) (h400 _ (by norm_num)) (h400 _ (by norm_num))
    (h400 _ (by norm_num))
  set c := ddAdd l (ddNeg S) with hc
  change |val c.1 + val c.2 - (_ + (val (-S.1) + val (-S.2)))| ≤ _ at cerr
  rw [val_neg s1, val_neg s2] at cerr
  have c2b : |val c.2| ≤ 1 / 2 ^ 40 := by
    refine clo.trans ?_
    norm_num
  have lg := lgamma_le_739 (y := val y) (by linarith only [hy]) hy2
  have Γy : 0 < Real.Gamma (val y) := Real.Gamma_pos_of_pos y0
  have eΓ := refl_gamma (X := val x) (t := val t) (y := val y) (M := M) vy vt ht0 htb y0
  rw [← hQt] at eΓ
  have G0 : 0 < |Real.Gamma (val x)| := by rw [eΓ]; positivity
  have logG : Real.log (abs (Real.Gamma (val x))) =
      Real.log Qt - Real.log (Real.Gamma (val y)) := by
    rw [eΓ, Real.log_div Qt0.ne' Γy.ne']
  have δ : |val c.1 + val c.2 - Real.log (abs (Real.Gamma (val x)))| ≤
      1 / 2 ^ 90 + 1 / 2 ^ 78 + 224 / 10 / 2 ^ 72 +
        (1 / 2 ^ 67 + 177 * (1 / 2 ^ 90 + 1 / 2 ^ 78)) := by
    have ce : |val c.1 + val c.2 - (val l.1 + val l.2 + (-val S.1 + -val S.2))| ≤
        1 / 2 ^ 90 := by
      refine cerr.trans ?_
      norm_num
    have e : val c.1 + val c.2 - Real.log (abs (Real.Gamma (val x))) =
        (val c.1 + val c.2 - (val l.1 + val l.2 + (-val S.1 + -val S.2))) +
          (val l.1 + val l.2 - Real.log qv) + (Real.log qv - Real.log Qt) +
          -(val S.1 + val S.2 - Real.log (Real.Gamma (val y))) := by rw [logG]; ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_three _ _ _).trans ?_) ?_)
    · exact add_le_add (add_le_add ce le) dlog
    · rw [abs_neg]; exact serr
  have c1b : |val c.1| ≤ 745 := by
    have h1 := abs_sub_abs_le_abs_sub (val c.1 + val c.2) (Real.log (abs (Real.Gamma (val x))))
    have h2 : |val c.1| ≤ |val c.1 + val c.2| + |val c.2| := by
      have := abs_sub (val c.1 + val c.2) (val c.2)
      rwa [add_sub_cancel_right] at this
    have h3 : |Real.log (abs (Real.Gamma (val x)))| ≤ 7446 / 10 := by
      rw [logG, abs_le]
      constructor <;> linarith only [lQ.1, lQ.2, lg.1, lg.2]
    have n : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 78 + 224 / 10 / 2 ^ 72 +
        (1 / 2 ^ 67 + 177 * (1 / 2 ^ 90 + 1 / 2 ^ 78)) + 1 / 2 ^ 40 ≤ 1 / 10 := by norm_num
    linarith only [h1, h2, h3, δ, c2b, n]
  rw [eq]
  exact exp_path nf c1 c2 c1b c2b G0 δ (by norm_num)

end Mathri.Tgamma
