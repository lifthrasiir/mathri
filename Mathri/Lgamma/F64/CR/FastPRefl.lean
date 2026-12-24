/-
The reflection path of the lgamma fast model (`lgFastRefl`, `x ≤ -17.5`):
`log Γ(1+t) + log Γ(1-t) - log |t| - log y - log Γ(y)`, `y = -x`, `lgFastRefl_spec`.
-/
module

public import Mathri.Lgamma.F64.CR.FastPDef
public import Mathri.Lgamma.Spec
import Mathri.Lgamma.F64.CR.FastPCell
import Mathri.Lgamma.F64.CR.FastPReflReal
import Mathri.Lgamma.F64.CR.FastLn
import Mathri.Lgamma.F64.CR.FastStirK
import Mathri.F64.Abs
import Mathri.Tgamma.F64.Red
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem fw0r : Fin64 (fw 0) ∧ val (fw 0) = 0 := by
  have := val_sub_word (n := 0) (by norm_num)
  exact ⟨this.1, by rw [fw, this.2]; simp⟩

private theorem two52r : Fin64 (fw 0x4330000000000000) ∧ val (fw 0x4330000000000000) = 2 ^ 52 := by
  have := of_decodes (w := 0x4330000000000000) (q := 2 ^ 52) (by decide +kernel)
  exact ⟨this.1, by rw [fw, this.2]; norm_num⟩

/-- A non-integer is below `2^52`. -/
private theorem refl_small {x : Binary64} (fx : Fin64 x) (hx : val x ≤ -35 / 2)
    (hint : ∀ n : ℕ, val x ≠ -n) : -val x < 2 ^ 52 := by
  by_contra h
  have h' : 2 ^ 52 ≤ -val x := not_lt.1 h
  have neg : val x < 0 := by linarith only [hx]
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fx) 52 (by
    rw [abs_of_neg neg]; exact le_of_eq_of_le (by norm_num) h')
  have e : val x = n := by rw [hn]; norm_num
  have n0 : n ≤ 0 := by
    have : (n : ℝ) ≤ 0 := by rw [← e]; exact neg.le
    exact_mod_cast this
  refine hint (-n).toNat ?_
  have : (((-n).toNat : ℕ) : ℤ) = -n := Int.toNat_of_nonneg (by omega)
  have c : (((-n).toNat : ℕ) : ℝ) = -n := by exact_mod_cast this
  rw [e, c, neg_neg]

/-- **The reduction**: `-y = n + t` with `t` exact, `|t| ≤ 1/2`, away from `0`. -/
private theorem refl_red {x : Binary64} (fx : Fin64 x) (hx : val x ≤ -35 / 2)
    (hint : ∀ n : ℕ, val x ≠ -n) :
    let c := fw 0x4330000000000000
    let t := ((-x + c) - c) - -x
    Fin64 (-x) ∧ val (-x) = -val x ∧ Fin64 t ∧ (∃ n : ℤ, val x = n + val t) ∧
      |val t| ≤ 1 / 2 ∧ -val x / 2 ^ 53 ≤ |val t| ∧ 1 / 2 ^ 48 ≤ |val t| ∧
      (|val t| < 1 / 2 ^ 20 → 18 - 1 / 2 ^ 20 ≤ -val x) := by
  intro c t
  have fy : Fin64 (-x) := neg_fin fx
  have vy : val (-x) = -val x := val_neg fx
  have gy : OnGrid (-val x) := vy ▸ onGrid_val fy
  have ysmall := refl_small fx hx hint
  set y : ℝ := -val x with hy
  have ylo : 35 / 2 ≤ y := by linarith only [hx, hy]
  obtain ⟨fc, vc⟩ := two52r
  have big : ∀ q : ℝ, |q| ≤ 2 ^ 54 → |q| ≤ 2 ^ (1023 : ℤ) := fun q h => by
    have n : (2 : ℝ) ^ 54 ≤ 2 ^ (1023 : ℤ) := by
      rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 by norm_num]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact h.trans n
  have e52 : (2 : ℝ) ^ 54 = 4 * 2 ^ 52 := by norm_num
  have e53 : (2 : ℝ) ^ 53 = 2 * 2 ^ 52 := by norm_num
  have p52 : (18 : ℝ) ≤ 2 ^ 52 := by norm_num
  -- the sum, an integer
  set w : ℝ := y + 2 ^ 52 with hw
  have fs : Fin64 (-x + c) := add_fin fy fc (big _ (by
    rw [vy, vc, ← hw, abs_of_nonneg (by linarith only [hw, ylo, p52])]
    linarith only [hw, ysmall, e52, p52]))
  have vs : val (-x + c) = Model.roundAt fmt w := by rw [add_val fs, vy, vc]
  have hn0 : |((round w : ℤ) : ℝ) - w| ≤ 1 / 2 := by rw [abs_sub_comm]; exact abs_sub_round w
  have hrw : |(round w : ℤ)| ≤ 2 ^ 53 := by
    have h := abs_le.1 hn0
    have h1 : ((round w : ℤ) : ℝ) < 2 ^ 53 + 1 := by linarith only [h.2, hw, ysmall, e53]
    have h2 : (0 : ℝ) < ((round w : ℤ) : ℝ) := by linarith only [h.1, hw, ylo, p52]
    have h1' : (round w : ℤ) < 2 ^ 53 + 1 := by exact_mod_cast h1
    have h2' : (0 : ℤ) < round w := by exact_mod_cast h2
    rw [abs_le]; constructor <;> omega
  have hg : OnGrid ((round w : ℤ) : ℝ) := by
    have := onGrid_of_int_le (round w) 0 hrw (by norm_num)
    simpa using this
  have near : |val (-x + c) - w| ≤ 1 / 2 := by rw [vs]; exact (round_nearest hg w).trans hn0
  have lo : (2 : ℝ) ^ 52 ≤ val (-x + c) := by
    have h52 := round_nearest (onGrid_int 4503599627370496 (by norm_num)) w
    rw [← vs] at h52
    have e : ((4503599627370496 : ℤ) : ℝ) = 2 ^ 52 := by norm_num
    rw [e, abs_of_nonpos (by linarith only [hw, ylo] : (2 : ℝ) ^ 52 - w ≤ 0)] at h52
    have h := (abs_le.1 h52).1
    linarith only [h, hw]
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val (-x + c) = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fs) 52 (by
      rw [abs_of_pos (lt_of_lt_of_le (by positivity) lo)]
      exact le_of_eq_of_le (by norm_num) lo)
    exact ⟨n, by rw [hn]; norm_num⟩
  -- `m = N - 2^52`
  set m : ℤ := N - 4503599627370496 with hm
  have mr : (m : ℝ) = val (-x + c) - 2 ^ 52 := by rw [hm, hN]; push_cast; norm_num
  have my : |y - m| ≤ 1 / 2 := by
    have e : y - (m : ℝ) = -(val (-x + c) - w) := by rw [mr, hw]; ring
    rw [e, abs_neg]; exact near
  have mb : |(m : ℝ)| ≤ 2 ^ 53 := by
    have h := abs_le.1 my
    rw [abs_le]
    constructor <;> linarith only [h.1, h.2, ylo, ysmall, e53, p52]
  have gm : OnGrid (m : ℝ) := onGrid_int m (by
    have h := abs_le.1 my
    have a : |(m : ℝ)| < 2 ^ 53 := by
      rw [abs_lt]
      constructor <;> linarith only [h.1, h.2, ylo, ysmall, e53, p52]
    rw [← Int.cast_abs] at a
    exact_mod_cast a)
  have fd : Fin64 (-x + c - c) := sub_fin fs fc (big _ (by
    rw [vc, ← mr]; exact mb.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  have vd : val (-x + c - c) = m := by
    rw [sub_val fd, vc, ← mr]
    exact roundAt_of_onGrid gm
  obtain ⟨f', v'⟩ := Mathri.Tgamma.sub_rint_exact fy fd vd (by rw [vy]; exact my)
  rw [vy] at v'
  have g' : OnGrid (y - m) := v' ▸ onGrid_val f'
  have gn : OnGrid ((m : ℝ) - y) := by
    have := onGrid_neg g'
    rwa [neg_sub] at this
  have ft : Fin64 t := sub_fin fd fy (big _ (by
    rw [vd, vy, abs_sub_comm]
    exact my.trans (le_trans (by norm_num) (one_le_pow₀ (by norm_num)))))
  have vt : val t = m - y := by
    change val (-x + c - c - -x) = _
    rw [sub_val ft, vd, vy, roundAt_of_onGrid gn]
  have tb : |val t| ≤ 1 / 2 := by rw [vt, abs_sub_comm]; exact my
  have ex : val x = ((-m : ℤ) : ℝ) + val t := by rw [vt, hy]; push_cast; ring
  have t0 : val t ≠ 0 := by
    intro h
    rw [h, add_zero] at ex
    have m0 : 0 ≤ m := by
      have h' := (abs_le.1 my).2
      have : (0 : ℝ) < m := by linarith only [h', ylo]
      exact_mod_cast this.le
    refine hint m.toNat ?_
    have c' : (((m.toNat : ℕ)) : ℝ) = m := by exact_mod_cast Int.toNat_of_nonneg m0
    rw [ex, c']; push_cast; ring
  -- `t` is a multiple of the spacing of `y`
  set E := Nat.log 2 ⌊y⌋₊ with hE
  have y0 : 0 ≤ y := by linarith only [ylo]
  have fl16 : 16 ≤ ⌊y⌋₊ := Nat.le_floor (by push_cast; linarith only [ylo])
  have Elo : (2 : ℝ) ^ E ≤ y := by
    have a : 2 ^ E ≤ ⌊y⌋₊ := Nat.pow_log_le_self 2 (by omega)
    have b : ((2 ^ E : ℕ) : ℝ) ≤ (⌊y⌋₊ : ℝ) := by exact_mod_cast a
    push_cast at b
    exact b.trans (Nat.floor_le y0)
  have Ehi : y < 2 ^ (E + 1) := by
    have a : ⌊y⌋₊ < 2 ^ (E + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
    have b : ((⌊y⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (E + 1) : ℕ) : ℝ) := by exact_mod_cast a
    push_cast at b
    exact lt_of_lt_of_le (Nat.lt_floor_add_one _) b
  have E4 : 4 ≤ E := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have E51 : E ≤ 51 := by
    have h : (2 : ℝ) ^ E < 2 ^ 52 := lt_of_le_of_lt Elo ysmall
    have := (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h
    omega
  obtain ⟨K, hK⟩ := exists_int_of_le gy (E : ℤ) (by
    rw [abs_of_nonneg y0, zpow_natCast]; exact Elo)
  have p0 : (0 : ℝ) < 2 ^ ((E : ℤ) - 52) := two_zpow_pos _
  have tK : val t = ((m * 2 ^ (52 - E) - K : ℤ) : ℝ) * 2 ^ ((E : ℤ) - 52) := by
    have one : (2 : ℝ) ^ (52 - E) * 2 ^ ((E : ℤ) - 52) = 1 := by
      rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]
      rw [show ((52 - E : ℕ) : ℤ) + ((E : ℤ) - 52) = 0 by omega, zpow_zero]
    rw [vt]
    conv_lhs => rw [hK]
    push_cast
    linear_combination (-(m : ℝ)) * one
  have tspace : (2 : ℝ) ^ ((E : ℤ) - 52) ≤ |val t| := by
    have k0 : m * 2 ^ (52 - E) - K ≠ 0 := by
      intro h; exact t0 (by rw [tK, h]; simp)
    have h1 : (1 : ℝ) ≤ |((m * 2 ^ (52 - E) - K : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs k0
    rw [tK, abs_mul, abs_of_pos p0]
    exact le_mul_of_one_le_left p0.le h1
  have t53 : y / 2 ^ 53 ≤ |val t| := by
    refine le_trans ?_ tspace
    have e : (2 : ℝ) ^ (E + 1) / 2 ^ 53 = 2 ^ ((E : ℤ) - 52) := by
      rw [← zpow_natCast, ← zpow_natCast (2 : ℝ) 53, ← zpow_sub₀ two_ne_zero]
      congr 1; push_cast; ring
    rw [← e]
    exact div_le_div_of_nonneg_right Ehi.le (by positivity)
  have t48 : 1 / 2 ^ 48 ≤ |val t| := by
    refine le_trans ?_ tspace
    have e : (1 : ℝ) / 2 ^ 48 = 2 ^ (-48 : ℤ) := by rw [zpow_neg, one_div]; norm_num
    rw [e]
    exact zpow_le_zpow_right₀ (by norm_num) (by omega)
  refine ⟨fy, vy, ft, ⟨-m, ex⟩, tb, t53, t48, fun small => ?_⟩
  -- near an integer, `y ≥ 18 - 2^-20`
  rw [vt] at small
  have s := abs_lt.1 small
  have k : (1 : ℝ) / 2 ^ 20 ≤ 1 / 4 := by norm_num
  have : (17 : ℝ) < m := by linarith only [s.1, ylo, k]
  have m18 : (18 : ℝ) ≤ m := by
    have : (17 : ℤ) < m := by exact_mod_cast this
    exact_mod_cast (show (18 : ℤ) ≤ m by omega)
  linarith only [s.2, m18]

/-- **The reflection path**: within `2^-66·|L|`. -/
theorem lgFastRefl_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx : val x ≤ -35 / 2)
    (hint : ∀ n : ℕ, val x ≠ -n) :
    Fin64 (lgFastRefl nf x).1 ∧ Fin64 (lgFastRefl nf x).2 ∧
      |val (lgFastRefl nf x).1 + val (lgFastRefl nf x).2 - lgam (val x)| ≤
        |lgam (val x)| / 2 ^ 66 := by
  obtain ⟨fy, vy, ft, ⟨n, hn⟩, tb, t53, t48, hsm⟩ := refl_red fx hx hint
  have ysmall := refl_small fx hx hint
  set t := ((-x + fw 0x4330000000000000) - fw 0x4330000000000000) - -x with ht
  have er : lgFastRefl nf x =
      ddAdd (ddAdd (ddAdd (ddAdd (lgFCell nf t) (lgFCell nf (-t)))
        (ddNeg (lnDD nf (ExecFloat.Binary.abs t, fw 0))))
        (ddNeg (lnDD nf (-x, fw 0)))) (ddNeg (stirDD nf (-x) (lnDD nf (-x, fw 0)))) := rfl
  rw [er]
  set Y : ℝ := -val x with hY
  have eY : val x = -Y := by rw [hY, neg_neg]
  have ylo : 35 / 2 ≤ Y := by linarith only [hx, hY]
  have Y0 : 0 < Y := by linarith only [ylo]
  have t0 : val t ≠ 0 := by
    intro h
    rw [h, abs_zero] at t48
    exact absurd t48 (not_le.2 (by positivity))
  have E := lgam_reflY (y := Y) (n := n) (by rw [← eY]; exact hn) t0 tb Y0
  have far := lgam_refl_far (y := Y) (n := n) (by rw [← eY]; exact hn) tb ylo t53 hsm
  rw [← eY] at E far
  set L := lgam (val x) with hL
  -- the cells
  obtain ⟨i, -, -, a1, a2, ae, ah, al⟩ := lgFCell_spec nf ft tb
  have fnt : Fin64 (-t) := neg_fin ft
  have vnt : val (-t) = -val t := val_neg ft
  obtain ⟨j, -, -, b1, b2, be, bh, bl⟩ := lgFCell_spec nf fnt (by rw [vnt, abs_neg]; exact tb)
  rw [vnt, ← sub_eq_add_neg] at be
  have bud : ∀ k : ℕ, (lgBud k : ℝ) ≤ 5 / 4 := fun k => by
    unfold lgBud; split_ifs <;> norm_num
  have cellb : ∀ k : ℕ, (lgBud k : ℝ) / 2 ^ 72 - 1 / 2 ^ 77 ≤ 5 / 4 / 2 ^ 72 := fun k => by
    have h := div_le_div_of_nonneg_right (bud k) (show (0 : ℝ) ≤ 2 ^ 72 by positivity)
    have : (0 : ℝ) ≤ 1 / 2 ^ 77 := by positivity
    linarith only [h, this]
  replace ae := ae.trans (cellb i)
  replace be := be.trans (cellb j)
  have p400 : ∀ q : ℝ, q ≤ 2 ^ 60 → q ≤ 2 ^ 400 := fun q h =>
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have s60 : ∀ q : ℝ, q ≤ 100 → q ≤ 2 ^ 400 := fun q h => p400 q (h.trans (by norm_num))
  obtain ⟨g1, g2, ge, gl, gh⟩ := ddAdd_spec (a := lgFCell nf t) (b := lgFCell nf (-t)) (A := 1)
    (α := 1 / 2 ^ 49) (B := 1) (β := 1 / 2 ^ 49) a1 a2 b1 b2 ah al bh bl (s60 _ (by norm_num))
    (s60 _ (by norm_num)) (s60 _ (by norm_num)) (s60 _ (by norm_num))
  set G := ddAdd (lgFCell nf t) (lgFCell nf (-t)) with hG
  have Gl : |val G.2| ≤ 1 / 2 ^ 48 := gl.trans (by norm_num)
  have Gh : |val G.1| ≤ 3 := by
    have h := abs_le_of_sub gh
    have s := (abs_add_le _ _).trans (add_le_add ah bh)
    have c : (1 : ℝ) / 2 ^ 50 * (1 + 1) + 2 * (1 / 2 ^ 49 + 1 / 2 ^ 49) + 1 / 2 ^ 280 ≤ 1 := by
      norm_num
    linarith only [h, s, c]
  -- `log |t|`
  have fat : Fin64 (ExecFloat.Binary.abs t) := abs_fin ft
  have vat : val (ExecFloat.Binary.abs t) = |val t| := val_abs ft
  obtain ⟨fz, vz⟩ := fw0r
  have low : ∀ q : ℝ, 1 / 2 ^ 48 ≤ q → (2 : ℝ) ^ (-1022 : ℤ) ≤ q := fun q h => by
    have e : (2 : ℝ) ^ (-48 : ℤ) = 1 / 2 ^ 48 := by rw [zpow_neg, one_div]; norm_num
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num)).trans (e ▸ h)
  obtain ⟨c1, c2, c3, c4⟩ := lnDD_spec nf (a := (ExecFloat.Binary.abs t, fw 0)) fat fz
    (low _ (by rw [vat]; exact t48)) (by
      rw [vz, abs_zero]; exact div_nonneg (by rw [vat]; exact abs_nonneg _) (by positivity))
  simp only [vz, add_zero, vat] at c3 c4
  set lt := lnDD nf (ExecFloat.Binary.abs t, fw 0) with hlt
  have lnt : |Real.log (|val t|)| ≤ 34 := by
    have a := Real.log_le_log (by positivity) t48
    rw [one_div, Real.log_inv, Real.log_pow] at a
    have b := Real.log_nonpos (abs_nonneg (val t)) (tb.trans (by norm_num))
    have l2 := Real.log_two_lt_d9
    push_cast at a
    rw [abs_of_nonpos b]; linarith only [a, l2]
  have ltl : |val lt.2| ≤ 35 / 2 ^ 50 :=
    c4.trans (div_le_div_of_nonneg_right (by linarith only [lnt]) (by positivity))
  have lth : |val lt.1| ≤ 35 := by
    have a : |val lt.1| ≤ |val lt.1 + val lt.2| + |val lt.2| := by
      have := abs_sub (val lt.1 + val lt.2) (val lt.2)
      rwa [add_sub_cancel_right] at this
    have b := abs_le_of_sub c3
    have k : (1 : ℝ) / 2 ^ 78 + 35 / 2 ^ 50 ≤ 1 := by norm_num
    linarith only [a, b, lnt, ltl, k]
  -- `log y`
  obtain ⟨d1, d2, d3, d4⟩ := lnDD_spec nf (a := (-x, fw 0)) fy fz
    (low _ (by
      rw [vy]
      have : (1 : ℝ) / 2 ^ 48 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
      linarith only [this, ylo])) (by
      rw [vz, abs_zero, vy]; exact div_nonneg Y0.le (by positivity))
  simp only [vz, add_zero, vy] at d3 d4
  set ly := lnDD nf (-x, fw 0) with hly
  have lny : |Real.log Y| ≤ 37 := by
    have a := Real.log_nonneg (show 1 ≤ Y by linarith only [ylo])
    have b := Real.log_le_log Y0 ysmall.le
    rw [Real.log_pow] at b
    have l2 := Real.log_two_lt_d9
    push_cast at b
    rw [abs_of_nonneg a]; linarith only [b, l2]
  have lyl : |val ly.2| ≤ 38 / 2 ^ 50 :=
    d4.trans (div_le_div_of_nonneg_right (by linarith only [lny]) (by positivity))
  have lyh : |val ly.1| ≤ 38 := by
    have a : |val ly.1| ≤ |val ly.1 + val ly.2| + |val ly.2| := by
      have := abs_sub (val ly.1 + val ly.2) (val ly.2)
      rwa [add_sub_cancel_right] at this
    have b := abs_le_of_sub d3
    have k : (1 : ℝ) / 2 ^ 78 + 38 / 2 ^ 50 ≤ 1 := by norm_num
    linarith only [a, b, lny, lyl, k]
  -- `log Γ(y)`
  have l44 : |val ly.2| ≤ 1 / 2 ^ 44 := lyl.trans (by norm_num)
  obtain ⟨e1, e2, e3, e4⟩ := stirDD_spec nf (y := -x) (ly := ly) fy d1 d2
    (by rw [vy]; linarith only [ylo]) (by rw [vy]; exact ysmall) l44 (ε := 1 / 2 ^ 78)
    (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by rw [vy]; exact d3)
  rw [vy] at e3 e4
  set st := stirDD nf (-x) ly with hst
  obtain ⟨lg0, lg1⟩ := lg_range (show 17 ≤ Y by linarith only [ylo]) ysmall.le
  have stl : |val st.2| ≤ Y / 2 ^ 44 := e4
  have small44 : Y / 2 ^ 44 ≤ Y := div_le_self Y0.le (one_le_pow₀ (by norm_num))
  have sth : |val st.1| ≤ 40 * Y := by
    have a : |val st.1| ≤ |val st.1 + val st.2| + |val st.2| := by
      have := abs_sub (val st.1 + val st.2) (val st.2)
      rwa [add_sub_cancel_right] at this
    have b := abs_le_of_sub e3
    rw [abs_of_nonneg lg0] at b
    have k1 : (1 : ℝ) / 2 ^ 67 ≤ 1 := (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))
    have k2 : Y / 2 ^ 90 ≤ Y / 2 := div_le_div_of_nonneg_left Y0.le (by norm_num)
      (le_of_eq_of_le (pow_one (2 : ℝ)).symm (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have k3 : Y * (1 / 2 ^ 78) ≤ Y / 2 := by
      have := mul_le_mul_of_nonneg_left
        (show (1 : ℝ) / 2 ^ 78 ≤ 1 / 2 by norm_num) Y0.le
      linarith only [this]
    linarith only [a, b, stl, small44, lg1, k1, k2, k3, ylo]
  -- the three sums
  have n1 : Fin64 (ddNeg lt).1 := neg_fin c1
  have n2 : Fin64 (ddNeg lt).2 := neg_fin c2
  have m1 : Fin64 (ddNeg ly).1 := neg_fin d1
  have m2 : Fin64 (ddNeg ly).2 := neg_fin d2
  have k1 : Fin64 (ddNeg st).1 := neg_fin e1
  have k2 : Fin64 (ddNeg st).2 := neg_fin e2
  have nv1 : val (ddNeg lt).1 = -val lt.1 := val_neg c1
  have nv2 : val (ddNeg lt).2 = -val lt.2 := val_neg c2
  have mv1 : val (ddNeg ly).1 = -val ly.1 := val_neg d1
  have mv2 : val (ddNeg ly).2 = -val ly.2 := val_neg d2
  have kv1 : val (ddNeg st).1 = -val st.1 := val_neg e1
  have kv2 : val (ddNeg st).2 = -val st.2 := val_neg e2
  obtain ⟨r1, r2, re, rl, rh⟩ := ddAdd_spec (a := G) (b := ddNeg lt) (A := 3) (α := 1 / 2 ^ 48)
    (B := 35) (β := 35 / 2 ^ 50) g1 g2 n1 n2 Gh Gl (by rw [nv1, abs_neg]; exact lth)
    (by rw [nv2, abs_neg]; exact ltl) (s60 _ (by norm_num)) (s60 _ (by norm_num))
    (s60 _ (by norm_num)) (s60 _ (by norm_num))
  set r := ddAdd G (ddNeg lt) with hr
  have Rl : |val r.2| ≤ 1 / 2 ^ 44 := rl.trans (by norm_num)
  have Rh : |val r.1| ≤ 39 := by
    have h := abs_le_of_sub rh
    have s := (abs_add_le _ _).trans (add_le_add Gh
      (show |val (ddNeg lt).1| ≤ 35 by rw [nv1, abs_neg]; exact lth))
    have c : (1 : ℝ) / 2 ^ 50 * (3 + 35) + 2 * (1 / 2 ^ 48 + 35 / 2 ^ 50) + 1 / 2 ^ 280 ≤ 1 := by
      norm_num
    linarith only [h, s, c]
  obtain ⟨s1, s2, se, sl, sh⟩ := ddAdd_spec (a := r) (b := ddNeg ly) (A := 39) (α := 1 / 2 ^ 44)
    (B := 38) (β := 38 / 2 ^ 50) r1 r2 m1 m2 Rh Rl (by rw [mv1, abs_neg]; exact lyh)
    (by rw [mv2, abs_neg]; exact lyl) (s60 _ (by norm_num)) (s60 _ (by norm_num))
    (s60 _ (by norm_num)) (s60 _ (by norm_num))
  set s := ddAdd r (ddNeg ly) with hs
  have Sl : |val s.2| ≤ 1 / 2 ^ 42 := sl.trans (by norm_num)
  have Sh : |val s.1| ≤ 78 := by
    have h := abs_le_of_sub sh
    have q := (abs_add_le _ _).trans (add_le_add Rh
      (show |val (ddNeg ly).1| ≤ 38 by rw [mv1, abs_neg]; exact lyh))
    have c : (1 : ℝ) / 2 ^ 50 * (39 + 38) + 2 * (1 / 2 ^ 44 + 38 / 2 ^ 50) + 1 / 2 ^ 280 ≤ 1 := by
      norm_num
    linarith only [h, q, c]
  have Y52 : Y ≤ 2 ^ 52 := ysmall.le
  have h60 : 40 * Y ≤ 2 ^ 60 := by
    have : (40 : ℝ) * 2 ^ 52 ≤ 2 ^ 60 := by norm_num
    linarith only [this, Y52]
  obtain ⟨u1, u2, ue, -, -⟩ := ddAdd_spec (a := s) (b := ddNeg st) (A := 78) (α := 1 / 2 ^ 42)
    (B := 40 * Y) (β := Y / 2 ^ 44) s1 s2 k1 k2 Sh Sl (by rw [kv1, abs_neg]; exact sth)
    (by rw [kv2, abs_neg]; exact stl) (s60 _ (by norm_num)) (s60 _ (by norm_num)) (p400 _ h60)
    (p400 _ (small44.trans (Y52.trans (by norm_num))))
  refine ⟨u1, u2, ?_⟩
  set u := ddAdd s (ddNeg st) with hu
  rw [nv1, nv2] at re
  rw [mv1, mv2] at se
  rw [kv1, kv2] at ue
  -- the errors of the sums
  have se1 : |val G.1 + val G.2 - (val (lgFCell nf t).1 + val (lgFCell nf t).2 +
      (val (lgFCell nf (-t)).1 + val (lgFCell nf (-t)).2))| ≤ 1 / 2 ^ 90 :=
    ge.trans (by norm_num)
  have se2 : |val r.1 + val r.2 - (val G.1 + val G.2 + (-val lt.1 + -val lt.2))| ≤
      1 / 2 ^ 90 := re.trans (by norm_num)
  have se3 : |val s.1 + val s.2 - (val r.1 + val r.2 + (-val ly.1 + -val ly.2))| ≤
      1 / 2 ^ 90 := se.trans (by norm_num)
  have se4 : |val u.1 + val u.2 - (val s.1 + val s.2 + (-val st.1 + -val st.2))| ≤
      Y / 2 ^ 92 := by
    refine ue.trans ?_
    have a : (1 : ℝ) / 2 ^ 102 * 78 + 1 / 2 ^ 50 * (1 / 2 ^ 42) + 1 / 2 ^ 280 ≤
        17 * (1 / 2 ^ 93) := by norm_num
    have b : (1 : ℝ) / 2 ^ 102 * 40 + 1 / 2 ^ 50 / 2 ^ 44 ≤ 1 / 2 ^ 93 := by norm_num
    have c := mul_le_mul_of_nonneg_right b Y0.le
    have d := mul_le_mul_of_nonneg_left (show (17 : ℝ) ≤ Y by linarith only [ylo])
      (show (0 : ℝ) ≤ 1 / 2 ^ 93 by positivity)
    have e : Y / 2 ^ 92 = 1 / 2 ^ 93 * Y + 1 / 2 ^ 93 * Y := by ring
    rw [e]
    linarith only [a, c, d]
  have tot : |val u.1 + val u.2 - L| ≤ 1 / 2 ^ 67 + 5 / 2 / 2 ^ 72 + 1 / 2 ^ 76 +
      Y / 2 ^ 77 := by
    have split : val u.1 + val u.2 - L =
        (val u.1 + val u.2 - (val s.1 + val s.2 + (-val st.1 + -val st.2))) +
        (val s.1 + val s.2 - (val r.1 + val r.2 + (-val ly.1 + -val ly.2))) +
        (val r.1 + val r.2 - (val G.1 + val G.2 + (-val lt.1 + -val lt.2))) +
        (val G.1 + val G.2 - (val (lgFCell nf t).1 + val (lgFCell nf t).2 +
          (val (lgFCell nf (-t)).1 + val (lgFCell nf (-t)).2))) +
        (val (lgFCell nf t).1 + val (lgFCell nf t).2 - Real.log (Real.Gamma (1 + val t))) +
        (val (lgFCell nf (-t)).1 + val (lgFCell nf (-t)).2 - Real.log (Real.Gamma (1 - val t))) -
        (val lt.1 + val lt.2 - Real.log (|val t|)) - (val ly.1 + val ly.2 - Real.log Y) -
        (val st.1 + val st.2 - Real.log (Real.Gamma Y)) := by rw [E]; ring
    rw [split]
    have tri : ∀ a b c d e f g h i : ℝ, |a + b + c + d + e + f - g - h - i| ≤
        |a| + |b| + |c| + |d| + |e| + |f| + |g| + |h| + |i| := by
      intro a b c d e f g h i
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      refine (abs_add_le _ _).trans (add_le_add ?_ le_rfl)
      exact abs_add_le _ _
    refine (tri _ _ _ _ _ _ _ _ _).trans ?_
    have n : (1 : ℝ) / 2 ^ 90 + 1 / 2 ^ 90 + 1 / 2 ^ 90 + 1 / 2 ^ 78 + 1 / 2 ^ 78 ≤
        1 / 2 ^ 76 := by norm_num
    have y1 : Y / 2 ^ 92 + Y / 2 ^ 90 + Y * (1 / 2 ^ 78) ≤ Y / 2 ^ 77 := by
      have k : (1 : ℝ) / 2 ^ 92 + 1 / 2 ^ 90 + 1 / 2 ^ 78 ≤ 1 / 2 ^ 77 := by norm_num
      have c := mul_le_mul_of_nonneg_left k Y0.le
      linarith only [c]
    have h52 : (5 : ℝ) / 4 / 2 ^ 72 + 5 / 4 / 2 ^ 72 = 5 / 2 / 2 ^ 72 := by ring
    linarith only [se1, se2, se3, se4, ae, be, c3, d3, e3, n, y1, h52]
  refine tot.trans ?_
  obtain ⟨far1, far2⟩ := far
  have aL : |L| = -L := abs_of_neg (lt_of_le_of_lt far1 (by norm_num))
  rcases le_total Y 80 with little | large
  · have l := div_le_div_of_nonneg_right (show 3 / 5 ≤ |L| by rw [aL]; linarith only [far1])
      (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
    have y := div_le_div_of_nonneg_right little (show (0 : ℝ) ≤ 2 ^ 77 by positivity)
    have n : (1 : ℝ) / 2 ^ 67 + 5 / 2 / 2 ^ 72 + 1 / 2 ^ 76 + 80 / 2 ^ 77 ≤ 3 / 5 / 2 ^ 66 := by
      norm_num
    linarith only [l, y, n]
  · have h := far2 large
    have l := div_le_div_of_nonneg_right (show Y / 2 ≤ |L| by rw [aL]; linarith only [h])
      (show (0 : ℝ) ≤ 2 ^ 66 by positivity)
    have n : (1 : ℝ) / 2 ^ 67 + 5 / 2 / 2 ^ 72 + 1 / 2 ^ 76 ≤ 80 / 2 / 2 ^ 66 / 2 := by norm_num
    have c := div_le_div_of_nonneg_right large (show (0 : ℝ) ≤ 2 * 2 ^ 66 * 2 by positivity)
    have k : (1 : ℝ) / 2 ^ 77 ≤ 1 / 2 / 2 ^ 66 / 2 := by norm_num
    have k' := mul_le_mul_of_nonneg_left k Y0.le
    have e1 : (80 : ℝ) / 2 / 2 ^ 66 / 2 = 80 / (2 * 2 ^ 66 * 2) := by ring
    have e2 : Y / (2 * 2 ^ 66 * 2) + Y / (2 * 2 ^ 66 * 2) = Y / 2 / 2 ^ 66 := by ring
    linarith only [l, n, c, k', e1, e2]

end Mathri.Lgamma
