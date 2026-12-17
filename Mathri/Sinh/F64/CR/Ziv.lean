/-
Ziv's rounding test of the fast paths of the correctly rounded binary64 `cosh`, `sinh` and `tanh`,
as `Mathri.Exp2.e64_ziv` on a wider range: for a positive `y ∈ [1/8, 2^40]` and `e = RN(h·κ)`, the
roundings `RN(h + RN(l - e))` and `RN(h + RN(l + e))` bracket `RN(y)` when `h + l` is within `δ`
of `y`, `δ + |l|·2^-53 ≤ (1 - 2^-9)·κ·y` and `|l| ≤ 2^-10·y` (`ch_zivG`, for `2^-64 ≤ κ ≤ 2^-56`);
when they agree they are `RN(y)`. `ch_ziv` is the test of `tanh`, with `κ = 2^-56`,
`δ ≤ 2^-57·y` and `|l| ≤ 2^-6·y`. `ziv_e`, the test of `sinh`'s polynomial and middle paths, takes
any width `e ≥ 0` with `δ + (|l| + e)·2^-53 + 2^-200 ≤ e`, for a width that follows the error
rather than `h`.
-/
module

import Mathri.Exp2.F64.CR.Fast
public import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `2^-56`, the width of the test. -/
def wE56 : Nat := 0x3c70000000000000

set_option maxRecDepth 10000 in
theorem wE56_spec : Fin64 (d64 wE56) ∧ val (d64 wE56) = 1 / 2 ^ 56 := by
  have := of_decodes (w := wE56) (q := 1 / 2 ^ 56) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `2^-62`, the width of the test of `cosh`'s middle path. -/
def wE62 : Nat := 0x3c10000000000000

set_option maxRecDepth 10000 in
theorem wE62_spec : Fin64 (d64 wE62) ∧ val (d64 wE62) = 1 / 2 ^ 62 := by
  have := of_decodes (w := wE62) (q := 1 / 2 ^ 62) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `2^-61`, the width of the test of the big path. -/
def wE61 : Nat := 0x3c20000000000000

set_option maxRecDepth 10000 in
theorem wE61_spec : Fin64 (d64 wE61) ∧ val (d64 wE61) = 1 / 2 ^ 61 := by
  have := of_decodes (w := wE61) (q := 1 / 2 ^ 61) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

theorem le_2_1023' {v : ℝ} (h : |v| ≤ 2 ^ 50) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (le_of_eq_of_le (by norm_num : (2 : ℝ) ^ 50 = 2 ^ (50 : ℤ))
    (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- **Ziv's rounding test** on a positive `y ∈ [1/8, 2^40]`. -/
theorem ch_ziv {h l E : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (hE : val E = 1 / 2 ^ 56) (hy : |val h + val l - y| ≤ δ) (hδ : δ ≤ y / 2 ^ 57)
    (hl : |val l| ≤ y / 2 ^ 6) (hlow : 1 / 8 ≤ y) (hy1 : y ≤ 2 ^ 40)
    (heq : val (h + (l - h * E)) = val (h + (l + h * E))) :
    Fin64 (h + (l - h * E)) ∧ val (h + (l - h * E)) = Model.roundAt fmt y := by
  have hu := u_val
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  set H := val h with hHd
  set L := val l with hLd
  obtain ⟨hyb1, hyb2⟩ := abs_le.1 hy
  obtain ⟨hlb1, hlb2⟩ := abs_le.1 hl
  have hp : 1 / 16 ≤ H := by linarith only [hyb1, hδ, hlb2, hlow]
  have hHy : y ≤ (1 + 1 / 2 ^ 5) * H := by linarith only [hyb1, hδ, hlb2, hlow]
  have hH : H ≤ 2 ^ 41 := by linarith only [hyb2, hδ, hlb1, hy1, hlow]
  have hL1 : |L| ≤ 2 ^ 34 := by linarith only [hl, hy1]
  have fe : Fin64 (h * E) := mul_fin fh fE (le_2_1023' (by
    rw [hE, abs_mul, abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)]; norm_num; linarith only [hH]))
  have ee : |val (h * E) - H * val E| ≤ u * |H * val E| + η := by
    rw [mul_val fe]; exact roundAt_err _
  rw [hE, hu, abs_of_pos (by positivity : (0 : ℝ) < H * (1 / 2 ^ 56))] at ee
  set ev := val (h * E) with hev
  obtain ⟨hey1, hey2⟩ := abs_le.1 ee
  have be : |ev| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hey1, hey2, hp, hH, hη]
  have f1 : Fin64 (l - h * E) := sub_fin fl fe (le_2_1023' (by
    have := abs_sub L ev; linarith only [this, hL1, be]))
  have f2 : Fin64 (l + h * E) := add_fin fl fe (le_2_1023' (by
    have := abs_add_le L ev; linarith only [this, hL1, be]))
  have e1 : |val (l - h * E) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have e2 : |val (l + h * E) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at e1 e2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  have hev0 : 0 ≤ ev := by linarith only [hey1, hp, hη]
  rw [abs_of_nonneg hev0] at a1 a2
  have b1 : |val (l - h * E)| ≤ 2 ^ 36 := by
    have := abs_sub_abs_le_abs_sub (val (l - h * E)) (L - ev)
    linarith only [this, e1, a1, hL1, be, hη, abs_of_nonneg hev0]
  have b2 : |val (l + h * E)| ≤ 2 ^ 36 := by
    have := abs_sub_abs_le_abs_sub (val (l + h * E)) (L + ev)
    linarith only [this, e2, a2, hL1, be, hη, abs_of_nonneg hev0]
  have g1 : Fin64 (h + (l - h * E)) := add_fin fh f1 (le_2_1023' (by
    rw [← hHd]
    have := abs_add_le H (val (l - h * E)); rw [abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)] at this
    linarith only [this, b1, hH]))
  have g2 : Fin64 (h + (l + h * E)) := add_fin fh f2 (le_2_1023' (by
    rw [← hHd]
    have := abs_add_le H (val (l + h * E)); rw [abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)] at this
    linarith only [this, b2, hH]))
  refine ⟨g1, ?_⟩
  set d1 := val (l - h * E)
  set d2 := val (l + h * E)
  obtain ⟨h1b1, h1b2⟩ := abs_le.1 e1
  obtain ⟨h2b1, h2b2⟩ := abs_le.1 e2
  have hLy : |L| ≤ y / 2 ^ 6 := hl
  have c1 : H + d1 ≤ y := by
    linarith only [h1b2, a1, hLy, hey1, hey2, hyb2, hδ, hHy, hp, hη, hev0]
  have c2 : y ≤ H + d2 := by
    linarith only [h2b1, a2, hLy, hey1, hey2, hyb1, hδ, hHy, hp, hη, hev0]
  have m1 := Model.roundAt_mono fmt c1
  have m2 := Model.roundAt_mono fmt c2
  rw [← add_val g1] at m1
  rw [← add_val g2, ← heq] at m2
  exact le_antisymm m1 m2

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
/-- **Ziv's rounding test** on a positive `y ∈ [1/8, 2^40]`, with the width `κ`. -/
theorem ch_zivG {h l E : Binary64} {y δ κ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fE : Fin64 E)
    (hE : val E = κ) (hκ0 : 1 / 2 ^ 64 ≤ κ) (hκ1 : κ ≤ 1 / 2 ^ 56)
    (hy : |val h + val l - y| ≤ δ) (hδ : δ ≤ y / 2 ^ 56) (hl : |val l| ≤ y / 2 ^ 10)
    (hm : δ + |val l| / 2 ^ 53 ≤ y * κ * (1 - 1 / 2 ^ 9)) (hlow : 1 / 8 ≤ y) (hy1 : y ≤ 2 ^ 40)
    (heq : val (h + (l - h * E)) = val (h + (l + h * E))) :
    Fin64 (h + (l - h * E)) ∧ val (h + (l - h * E)) = Model.roundAt fmt y := by
  have hu := u_val
  have hη := η_le
  have hη0 : (0 : ℝ) ≤ η := by positivity
  set H := val h with hHd
  set L := val l with hLd
  obtain ⟨hyb1, hyb2⟩ := abs_le.1 hy
  obtain ⟨hlb1, hlb2⟩ := abs_le.1 hl
  have hp : 1 / 16 ≤ H := by linarith only [hyb1, hδ, hlb2, hlow]
  have hH : H ≤ 2 ^ 41 := by linarith only [hyb2, hδ, hlb1, hy1, hlow]
  have hHlo : y - δ - |L| ≤ H := by linarith only [hyb1, le_abs_self L]
  have hHhi : H ≤ y + δ + |L| := by linarith only [hyb2, neg_abs_le L]
  have hκ : 0 < κ := lt_of_lt_of_le (by norm_num) hκ0
  have hHκ1 : (y - δ - |L|) * κ ≤ H * κ := mul_le_mul_of_nonneg_right hHlo hκ.le
  have hHκ2 : H * κ ≤ (y + δ + |L|) * κ := mul_le_mul_of_nonneg_right hHhi hκ.le
  have hδκ : δ * κ ≤ y / 2 ^ 56 * κ := mul_le_mul_of_nonneg_right hδ hκ.le
  have hLκ : |L| * κ ≤ y / 2 ^ 10 * κ := mul_le_mul_of_nonneg_right hl hκ.le
  have hyκ : 1 / 8 * (1 / 2 ^ 64) ≤ y * κ :=
    mul_le_mul hlow hκ0 (by norm_num) (by linarith only [hlow])
  have hyκ1 : y * κ ≤ 2 ^ 40 * (1 / 2 ^ 56) := mul_le_mul hy1 hκ1 hκ.le (by norm_num)
  have hHκ0 : 0 < H * κ := mul_pos (by linarith only [hp]) hκ
  have fe : Fin64 (h * E) := mul_fin fh fE (le_2_1023' (by
    rw [hE, abs_of_pos hHκ0]; linarith only [hHκ2, hδκ, hLκ, hyκ1]))
  have ee : |val (h * E) - H * κ| ≤ u * |H * κ| + η := by
    rw [mul_val fe, hE]; exact roundAt_err _
  rw [hu, abs_of_pos hHκ0] at ee
  set ev := val (h * E) with hev
  obtain ⟨hey1, hey2⟩ := abs_le.1 ee
  have hev0 : 0 ≤ ev := by linarith only [hey1, hHκ1, hδκ, hLκ, hyκ, hη]
  have be : |ev| ≤ 1 := by
    rw [abs_of_nonneg hev0]; linarith only [hey2, hHκ2, hδκ, hLκ, hyκ1, hη]
  have hL1 : |L| ≤ 2 ^ 34 := by linarith only [hl, hy1]
  have f1 : Fin64 (l - h * E) := sub_fin fl fe (le_2_1023' (by
    have := abs_sub L ev; linarith only [this, hL1, be]))
  have f2 : Fin64 (l + h * E) := add_fin fl fe (le_2_1023' (by
    have := abs_add_le L ev; linarith only [this, hL1, be]))
  have e1 : |val (l - h * E) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have e2 : |val (l + h * E) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at e1 e2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  rw [abs_of_nonneg hev0] at a1 a2
  have b1 : |val (l - h * E)| ≤ 2 ^ 36 := by
    have := abs_sub_abs_le_abs_sub (val (l - h * E)) (L - ev)
    linarith only [this, e1, a1, hL1, be, hη, abs_of_nonneg hev0]
  have b2 : |val (l + h * E)| ≤ 2 ^ 36 := by
    have := abs_sub_abs_le_abs_sub (val (l + h * E)) (L + ev)
    linarith only [this, e2, a2, hL1, be, hη, abs_of_nonneg hev0]
  have g1 : Fin64 (h + (l - h * E)) := add_fin fh f1 (le_2_1023' (by
    rw [← hHd]
    have := abs_add_le H (val (l - h * E)); rw [abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)] at this
    linarith only [this, b1, hH]))
  have g2 : Fin64 (h + (l + h * E)) := add_fin fh f2 (le_2_1023' (by
    rw [← hHd]
    have := abs_add_le H (val (l + h * E)); rw [abs_of_pos (by linarith only [hp] : (0 : ℝ) < H)] at this
    linarith only [this, b2, hH]))
  refine ⟨g1, ?_⟩
  set d1 := val (l - h * E)
  set d2 := val (l + h * E)
  obtain ⟨h1b1, h1b2⟩ := abs_le.1 e1
  obtain ⟨h2b1, h2b2⟩ := abs_le.1 e2
  have c1 : H + d1 ≤ y := by
    linarith only [h1b2, a1, hyb2, hey1, hHκ1, hδκ, hLκ, hm, hyκ, hη, hev0]
  have c2 : y ≤ H + d2 := by
    linarith only [h2b1, a2, hyb1, hey1, hHκ1, hδκ, hLκ, hm, hyκ, hη, hev0]
  have m1 := Model.roundAt_mono fmt c1
  have m2 := Model.roundAt_mono fmt c2
  rw [← add_val g1] at m1
  rw [← add_val g2, ← heq] at m2
  exact le_antisymm m1 m2

/-- `2^-50`, the width of the test of `sinh`'s polynomial path, relative to `n ≈ a³/6`. -/
def wE50 : Nat := 0x3cd0000000000000

set_option maxRecDepth 10000 in
theorem wE50_spec : Fin64 (d64 wE50) ∧ val (d64 wE50) = 1 / 2 ^ 50 := by
  have := of_decodes (w := wE50) (q := 1 / 2 ^ 50) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `2^-64`, the constant width of `tanh`'s exp fast path with FMA. -/
def wE64 : Nat := 0x3bf0000000000000

set_option maxRecDepth 10000 in
theorem wE64_spec : Fin64 (d64 wE64) ∧ val (d64 wE64) = 1 / 2 ^ 64 := by
  have := of_decodes (w := wE64) (q := 1 / 2 ^ 64) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `2^-63`, the constant width of `tanh`'s exp fast path without FMA. -/
def wE63 : Nat := 0x3c00000000000000

set_option maxRecDepth 10000 in
theorem wE63_spec : Fin64 (d64 wE63) ∧ val (d64 wE63) = 1 / 2 ^ 63 := by
  have := of_decodes (w := wE63) (q := 1 / 2 ^ 63) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `-11·2^-53`, the multiplier of `tanh`'s polynomial fast path's width (`e = RN(l·(-11·2^-53)) > 0`). -/
def wEM11 : Nat := 0xbcd6000000000000

set_option maxRecDepth 10000 in
theorem wEM11_spec : Fin64 (d64 wEM11) ∧ val (d64 wEM11) = -(11 / 2 ^ 53) := by
  have := of_decodes (w := wEM11) (q := -(11 / 2 ^ 53)) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxHeartbeats 1000000 in
/-- **Ziv's rounding test** with any width `e ≥ 0` that covers the error `δ` of `h + l` and the
roundings of `l ± e`: `RN(h + RN(l - e))` and `RN(h + RN(l + e))` bracket `RN(y)`. -/
theorem ziv_e {h l e : Binary64} {y δ : ℝ} (fh : Fin64 h) (fl : Fin64 l) (fe : Fin64 e)
    (hy : |val h + val l - y| ≤ δ) (he0 : 0 ≤ val e) (he1 : val e ≤ 1) (hl : |val l| ≤ 2 ^ 34)
    (hH : |val h| ≤ 2 ^ 41) (hm : δ + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val e)
    (heq : val (h + (l - e)) = val (h + (l + e))) :
    Fin64 (h + (l - e)) ∧ val (h + (l - e)) = Model.roundAt fmt y := by
  have hu := u_val
  have hη := η_le
  set H := val h with hHd
  set L := val l with hLd
  set ev := val e with hev
  obtain ⟨hyb1, hyb2⟩ := abs_le.1 hy
  have f1 : Fin64 (l - e) := sub_fin fl fe (le_2_1023' (by
    have := abs_sub L ev; rw [abs_of_nonneg he0] at this; linarith only [this, hl, he1]))
  have f2 : Fin64 (l + e) := add_fin fl fe (le_2_1023' (by
    have := abs_add_le L ev; rw [abs_of_nonneg he0] at this; linarith only [this, hl, he1]))
  have e1 : |val (l - e) - (L - ev)| ≤ u * |L - ev| + η := by
    rw [sub_val f1]; exact roundAt_err _
  have e2 : |val (l + e) - (L + ev)| ≤ u * |L + ev| + η := by
    rw [add_val f2]; exact roundAt_err _
  rw [hu] at e1 e2
  have a1 := abs_sub L ev
  have a2 := abs_add_le L ev
  rw [abs_of_nonneg he0] at a1 a2
  have b1 : |val (l - e)| ≤ 2 ^ 36 := by
    have := abs_sub_abs_le_abs_sub (val (l - e)) (L - ev)
    linarith only [this, e1, a1, hl, he1, hη]
  have b2 : |val (l + e)| ≤ 2 ^ 36 := by
    have := abs_sub_abs_le_abs_sub (val (l + e)) (L + ev)
    linarith only [this, e2, a2, hl, he1, hη]
  have g1 : Fin64 (h + (l - e)) := add_fin fh f1 (le_2_1023' (by
    have := abs_add_le H (val (l - e)); linarith only [this, b1, hH]))
  have g2 : Fin64 (h + (l + e)) := add_fin fh f2 (le_2_1023' (by
    have := abs_add_le H (val (l + e)); linarith only [this, b2, hH]))
  refine ⟨g1, ?_⟩
  obtain ⟨h1b1, h1b2⟩ := abs_le.1 e1
  obtain ⟨h2b1, h2b2⟩ := abs_le.1 e2
  have c1 : H + val (l - e) ≤ y := by
    linarith only [h1b2, a1, hyb2, hm, hη, he0, abs_nonneg (L - ev)]
  have c2 : y ≤ H + val (l + e) := by
    linarith only [h2b1, a2, hyb1, hm, hη, he0, abs_nonneg (L + ev)]
  have m1 := Model.roundAt_mono fmt c1
  have m2 := Model.roundAt_mono fmt c2
  rw [← add_val g1] at m1
  rw [← add_val g2, ← heq] at m2
  exact le_antisymm m1 m2

end Mathri.Sinh
