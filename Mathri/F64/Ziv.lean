/-
Rounding tests of a fast path's pair `(h, l)` near `v`, with a width `e`, up to the largest
binary64:

* `f64_ziv`: Ziv's test in round-to-nearest, `h + (l - e) = h + (l + e)`;
* `f64_near`: the test of an interval version, `Mathri.Erf.erf_near` with `|h|` unbounded.
-/
module

public import Mathri.F64.EndsZ
import Mathri.F64.Abs
import Mathri.F64.Err
import Mathri.F64.FastSum
import Mathri.F64.MagExact

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-- The largest finite binary64, `2^1024 - 2^971`. -/
noncomputable def fmax : ℝ := 9007199254740991 * 2 ^ (971 : ℤ)

theorem abs_val_le_fmax {a : Binary64} (ha : Fin64 a) : |val a| ≤ fmax := by
  rw [fmax, ← posMax_eq]
  exact Model.abs_toReal_le_posMaxFinite_of_isFinite _ ha

/-- A sum within the largest binary64 is finite. -/
theorem add_fin_max {a b : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hr : |val a + val b| ≤ fmax) :
    Fin64 (a + b) := by
  unfold Fin64 ExecFloat.Binary.isFinite
  rw [ExecFloat.Binary.toModel_hAdd]
  exact Model.isFinite_add_of_abs_toReal_add_le_posMaxFinite _ _ fmt_ieee ha hb
    (hr.trans_eq posMax_eq.symm)

theorem big_le_fmax : (2 : ℝ) ^ (1023 : ℕ) ≤ fmax := by
  have h := big_le_posMax
  rw [posMax_eq, show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast] at h
  exact h

/-- **Ziv's test** with the width `e`: `h + l` within `3e/4` of `v`, `|l| ≤ 2^50·e`, and
`h + (l - e) = h + (l + e)`: that sum is `v` rounded to nearest. -/
theorem f64_ziv {h l e : Binary64} {v : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hv : |val h + val l - v| ≤ 3 / 4 * val e) (hl : |val l| ≤ 2 ^ 50 * val e)
    (elo : 1 / 2 ^ 1000 ≤ val e) (ehi : val e ≤ 2 ^ 960) (vtop : |v| ≤ fmax)
    (heq : ExecFloat.Binary.toNatBits (h + (l - e)) =
      ExecFloat.Binary.toNatBits (h + (l + e))) :
    Fin64 (h + (l - e)) ∧ val (h + (l - e)) = Model.roundAt fmt v := by
  set H := val h with hH
  set L := val l with hL
  set E := val e with hE
  have E0 : 0 ≤ E := le_trans (by positivity) elo
  have Lb : |L| ≤ 2 ^ 1010 := by
    refine hl.trans ?_
    have := mul_le_mul_of_nonneg_left ehi (show (0 : ℝ) ≤ 2 ^ 50 by positivity)
    exact this.trans (by rw [← pow_add])
  have c1011 : (2 : ℝ) ^ 1010 + 2 ^ 960 ≤ 2 ^ (1023 : ℕ) := by norm_num
  have big : (2 : ℝ) ^ (1023 : ℕ) = 2 ^ (1023 : ℤ) := (zpow_natCast 2 1023).symm
  have s1 : |L - E| ≤ 2 ^ (1023 : ℕ) := by
    have h1 := abs_sub L E
    rw [abs_of_nonneg E0] at h1
    linarith only [h1, Lb, ehi, c1011]
  have s2 : |L + E| ≤ 2 ^ (1023 : ℕ) := by
    have h1 := abs_add_le L E
    rw [abs_of_nonneg E0] at h1
    linarith only [h1, Lb, ehi, c1011]
  have f1 : Fin64 (l - e) := sub_fin fl fe (by rw [← hL, ← hE, ← big]; exact s1)
  have f2 : Fin64 (l + e) := add_fin fl fe (by rw [← hL, ← hE, ← big]; exact s2)
  have v1 := sub_val f1
  have v2 := add_val f2
  rw [← hL, ← hE] at v1 v2
  have e1 := roundAt_err (L - E)
  have e2 := roundAt_err (L + E)
  rw [← v1] at e1
  rw [← v2] at e2
  set W1 := val (l - e) with hW1
  set W2 := val (l + e) with hW2
  have small : ∀ X : ℝ, |X| ≤ |L| + E → u * |X| + η ≤ E / 4 := by
    intro X hX
    have hu : u = 1 / 2 ^ 53 := by norm_num [u]
    have hη : η ≤ E / 16 := by
      have h1 : η = 1 / 2 ^ 1075 := by unfold η; rw [zpow_neg, one_div]; norm_cast
      have h2 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1000 / 16 := by norm_num
      have h3 := div_le_div_of_nonneg_right elo (show (0 : ℝ) ≤ 16 by norm_num)
      rw [h1]; exact h2.trans h3
    have h1 : |X| ≤ 2 ^ 50 * E + E := hX.trans (add_le_add hl le_rfl)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have n : (1 : ℝ) / 2 ^ 53 * (2 ^ 50 + 1) ≤ 3 / 16 := by norm_num
    have h3 := mul_le_mul_of_nonneg_right n E0
    have e3 : 1 / 2 ^ 53 * (2 ^ 50 * E + E) = 1 / 2 ^ 53 * (2 ^ 50 + 1) * E := by ring
    rw [hu]
    linarith only [h2, h3, e3, hη]
  have q1 := e1.trans (small (L - E) (by
    have := abs_sub L E; rwa [abs_of_nonneg E0] at this))
  have q2 := e2.trans (small (L + E) (by
    have := abs_add_le L E; rwa [abs_of_nonneg E0] at this))
  have dv := abs_le.1 hv
  have c1 : H + W1 ≤ v := by linarith only [(abs_le.1 q1).2, dv.2]
  have c2 : v ≤ H + W2 := by linarith only [(abs_le.1 q2).1, dv.1]
  have vb := abs_le.1 vtop
  have c961 : (2 : ℝ) * 2 ^ 960 ≤ fmax := by
    refine le_trans ?_ big_le_fmax
    norm_num
  have eq : h + (l - e) = h + (l + e) := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (h + (l - e)), heq,
      ExecFloat.Binary.ofNatBits_toNatBits]
  have g : Fin64 (h + (l - e)) ∧ Fin64 (h + (l + e)) := by
    rcases le_total 0 v with s | s
    · have g1 : Fin64 (h + (l - e)) := add_fin_max fh f1 (by
        rw [← hH, ← hW1, abs_le]
        exact ⟨by linarith only [(abs_le.1 q1).1, dv.1, s, c961, ehi], c1.trans vb.2⟩)
      exact ⟨g1, by rw [← eq]; exact g1⟩
    · have g2 : Fin64 (h + (l + e)) := add_fin_max fh f2 (by
        rw [← hH, ← hW2, abs_le]
        exact ⟨vb.1.trans c2, by linarith only [(abs_le.1 q2).2, dv.2, s, c961, ehi]⟩)
      exact ⟨by rw [eq]; exact g2, g2⟩
  refine ⟨g.1, ?_⟩
  have a1 := add_val g.1
  have a2 := add_val g.2
  rw [← hH, ← hW1] at a1
  rw [← hH, ← hW2, ← eq] at a2
  have m1 := Model.roundAt_mono fmt c1
  have m2 := Model.roundAt_mono fmt c2
  rw [← a1] at m1
  rw [← a2] at m2
  exact le_antisymm m1 m2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
/-- **The fast path's test**: with `h + l` within `T` of `v`, `|l| ≤ |h|/4`,
`2^-1000 ≤ |h|`, `|h + l| ≤ fmax`, `T + 2^-1074 ≤ e·(1 - 2^-52)` and the magnitude word of
`d = RN(RN(h - RN(h + l)) + l)` above that of `e`: `y = RN(h + l)` is a nonzero nearest binary64
to `h + l`, `v` is nearer to `h + l` than `y` is, and `d` has the sign of `h + l - y`. -/
theorem f64_near {h l e : Binary64} {v T : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hv : |val h + val l - v| ≤ T) (hl : |val l| ≤ |val h| / 4)
    (hlo : (1 : ℝ) / 2 ^ 1000 ≤ |val h|) (hsum : |val h + val l| ≤ fmax)
    (he0 : 0 ≤ val e) (he : T + 1 / 2 ^ 1074 ≤ val e * (1 - 1 / 2 ^ 52))
    (ht : ExecFloat.Binary.toNatBits e % 2 ^ 63 <
      ExecFloat.Binary.toNatBits (h - (h + l) + l) % 2 ^ 63) :
    Fin64 (h + l) ∧ val (h + l) ≠ 0 ∧ Nearest (h + l) (val h + val l) ∧
      |v - (val h + val l)| < |val h + val l - val (h + l)| ∧
      SignW (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (h - (h + l) + l)))
        (val h + val l - val (h + l)) := by
  have hu := u_val
  have hη : η = 1 / 2 ^ 1075 := by norm_num
  have hlo' := hlo
  set H := val h with hHd
  set L := val l with hLd
  set A := |H| with hA
  have hA0 : 0 ≤ A := abs_nonneg H
  have hηA : η ≤ A / 2 ^ 70 := by
    have h1 : (1 : ℝ) / 2 ^ 1075 ≤ 1 / 2 ^ 1000 / 2 ^ 70 := by norm_num
    have h2 : 1 / 2 ^ 1000 / 2 ^ 70 ≤ A / 2 ^ 70 := div_le_div_of_nonneg_right hlo' (by norm_num)
    rw [hη]; linarith only [h1, h2]
  -- `y = RN(H + L)`
  have hab := abs_add_le H L
  have hsa := abs_sub_abs_le_abs_sub H (-L)
  rw [sub_neg_eq_add, abs_neg] at hsa
  have hHL1 : |H + L| ≤ 5 / 4 * A := by linarith only [hab, hl]
  have hHL2 : 3 / 4 * A ≤ |H + L| := by linarith only [hsa, hl]
  have fy : Fin64 (h + l) := add_fin_max fh fl hsum
  have fmax2 : fmax ≤ 2 ^ (1024 : ℕ) := by
    have e : (2 : ℝ) ^ (1024 : ℕ) = 9007199254740992 * 2 ^ (971 : ℕ) := by
      rw [show (9007199254740992 : ℝ) = 2 ^ (53 : ℕ) by norm_num, ← pow_add]
    rw [fmax, e, show (971 : ℤ) = ((971 : ℕ) : ℤ) by norm_num, zpow_natCast]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  have Ab : 3 / 4 * A ≤ 2 ^ (1024 : ℕ) := hHL2.trans (hsum.trans fmax2)
  have c24 : (2 : ℝ) ^ (1024 : ℕ) = 2 * 2 ^ (1023 : ℕ) := by
    rw [show (1024 : ℕ) = 1023 + 1 by rfl, pow_succ]; ring
  have big : (2 : ℝ) ^ (1023 : ℕ) = 2 ^ (1023 : ℤ) := (zpow_natCast 2 1023).symm
  have vy : val (h + l) = Model.roundAt fmt (H + L) := add_val fy
  set Y := val (h + l) with hYd
  have ey := roundAt_err (H + L)
  rw [← vy, hu] at ey
  have ey' : |Y - (H + L)| ≤ 1 / 2 ^ 53 * (5 / 4 * A) + η := by
    have := mul_le_mul_of_nonneg_left hHL1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [ey, this]
  have hY1 := abs_sub_abs_le_abs_sub Y (H + L)
  have hY2 := abs_sub_abs_le_abs_sub (H + L) Y
  rw [abs_sub_comm] at hY2
  have hYu : |Y| ≤ 2 * A := by linarith only [hY1, ey', hHL1, hηA, hA0]
  have hYl : A / 2 ≤ |Y| := by linarith only [hY2, ey', hHL2, hηA, hA0]
  -- `H` and `Y` share a sign
  have hHY : 0 < H * Y := by
    refine pos_mul_of_near ?_
    have h1 : H - Y = (H + L - Y) - L := by ring
    have h2 := abs_sub (H + L - Y) L
    rw [← h1] at h2
    rw [abs_sub_comm] at ey'
    linarith only [h2, ey', hl, hYl, hηA, hA0]
  -- `h - y` is exact
  have HY : |H - Y| ≤ 7 / 20 * A := by
    have h1 : H - Y = (H + L - Y) - L := by ring
    have h2 := abs_sub (H + L - Y) L
    rw [← h1] at h2
    rw [abs_sub_comm] at ey'
    linarith only [h2, ey', hl, hηA, hA0]
  have fd1 : Fin64 (h - (h + l)) := sub_fin fh fy (by
    show |H - Y| ≤ _
    rw [← big]
    have p0 : (0 : ℝ) ≤ 2 ^ (1023 : ℕ) := by positivity
    linarith only [HY, Ab, c24, p0])
  have vd1 : val (h - (h + l)) = H - Y := by
    rw [sub_val fd1]
    exact sterbenz_of_mul_pos (onGrid_val fh) (onGrid_val fy) hHY (by linarith only [hYl])
      (by linarith only [hYu])
  -- `d = RN(D)`, `D = H + L - Y`
  set D := H + L - Y with hDd
  have hDb : |D| ≤ 1 / 2 ^ 53 * (5 / 4 * A) + η := by rw [hDd, abs_sub_comm]; exact ey'
  have fd : Fin64 (h - (h + l) + l) := add_fin fd1 fl (by
    rw [vd1]
    show |H - Y + L| ≤ _
    rw [show H - Y + L = D by rw [hDd]; ring, ← big]
    have p0 : (0 : ℝ) ≤ 2 ^ (1023 : ℕ) := by positivity
    linarith only [hDb, Ab, c24, p0, hηA, hA0])
  have vd : val (h - (h + l) + l) = Model.roundAt fmt D := by
    rw [add_val fd, vd1]; congr 1; rw [hDd]; ring
  set dd := h - (h + l) + l with hdd
  -- the test: `e < |RN D|`
  have hlt := abs_lt_of_mag fe fd ht
  rw [vd, abs_of_nonneg he0] at hlt
  have ed := roundAt_err D
  rw [hu] at ed
  have hRD : |Model.roundAt fmt D| ≤ (1 + 1 / 2 ^ 53) * |D| + η := by
    have := abs_sub_abs_le_abs_sub (Model.roundAt fmt D) D
    linarith only [this, ed]
  -- `|D| > T`
  have hT0 : 0 ≤ T := (abs_nonneg _).trans hv
  have hD : T < |D| := by
    by_contra hc
    rw [not_lt] at hc
    have h6 : (1 + 1 / 2 ^ 53) * |D| ≤ (1 + 1 / 2 ^ 53) * T :=
      mul_le_mul_of_nonneg_left hc (by norm_num)
    have heT : T ≤ val e := by
      have : 0 ≤ 1 / 2 ^ 52 * val e := by positivity
      linarith only [he, this, hη]
    have h7 : 0 ≤ 1 / 2 ^ 53 * (val e - T) := mul_nonneg (by norm_num) (by linarith only [heT])
    linarith only [hlt, hRD, h6, he, h7, hη, hT0]
  have hd0 : val dd ≠ 0 := by
    intro h0
    rw [vd] at h0
    rw [h0, abs_zero] at hlt
    linarith only [hlt, he0]
  have sgn_p : 0 < val dd → 0 < D := by
    intro hp
    by_contra hc
    rw [not_lt] at hc
    have := Model.roundAt_mono fmt hc
    rw [roundAt_of_onGrid onGrid_zero, ← vd] at this
    linarith only [this, hp]
  have sgn_n : val dd < 0 → D < 0 := by
    intro hn
    by_contra hc
    rw [not_lt] at hc
    have := Model.roundAt_mono fmt hc
    rw [roundAt_of_onGrid onGrid_zero, ← vd] at this
    linarith only [this, hn]
  have hY0 : Y ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at hYl
    have : 0 < A := lt_of_lt_of_le (by positivity) hlo'
    linarith only [hYl, this]
  refine ⟨fy, hY0, nearest_of_rn vy, ?_, signW_bits fd (fun h => absurd h hd0) sgn_p sgn_n⟩
  rw [abs_sub_comm]
  exact lt_of_le_of_lt hv hD

end Mathri.F64
