/-
The reduction of the first stages of the correctly rounded binary64 `exp`, `exp10`, `expm1`, `sinh`
and `cosh`, for any step `Λ` (`log 2/512` or `log10 2/512`) and any small integer bias `b` of the
shifter `S = 1.5·2^52 + b`:

    s  = fma(x, c, S)            is S + n with |n - x/Λ| ≤ 1/2 + 2^-29, for c ≈ 1/Λ
    nd = s - S                   exactly n
    zh = fma(-nd, H, x)          exactly x - n·H, for H = M/2^(g+52)
    r  = fma(-nd, Lo, zh)        within 2^-(g+54) + 2^-97 of x - n·Λ, for H + Lo ≈ Λ

and the word of `s` ends in `n + b` (`stepRed`; `stepRed1` without the last step). `zh` is exact because `x` is a multiple of
`2^-(g+53)`, unless `n = 0`, and `|zh| < 2^-g`.
-/
module

public import Mathri.F64.Ops
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.Exp2.F64.Err

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem le_two1023 {a : ℝ} (h : a ≤ 2 ^ (64 : ℕ)) : a ≤ (2 : ℝ) ^ (1023 : ℤ) :=
  h.trans two64_le

/-- The shifted argument: `s = S + n`. -/
private theorem stepS {x c S : Binary64} {p N : ℝ} {b : ℤ} (hx : Fin64 x) (hc : Fin64 c)
    (fS : Fin64 S) (vS : val S = 6755399441055744 + b) (hb : |b| ≤ 2 ^ 20)
    (hp : val x * val c = p) (hpN : |p| ≤ N) (hN : N + 1 ≤ 2 ^ 20) :
    ∃ n : ℤ, |(n : ℝ)| ≤ N + 1 ∧ |(n : ℝ) - p| ≤ 1 / 2 ∧
      Fin64 (ExecFloat.Binary.fma x c S - S) ∧ val (ExecFloat.Binary.fma x c S - S) = n ∧
      (ExecFloat.Binary.toNatBits (ExecFloat.Binary.fma x c S) : ℤ) % 4503599627370496 =
        2251799813685248 + b + n := by
  have hbR : |(b : ℝ)| ≤ 2 ^ 20 := by rw [← Int.cast_abs]; exact_mod_cast hb
  obtain ⟨b1, b2⟩ := abs_le.1 hbR
  obtain ⟨i1, i2⟩ := abs_le.1 hb
  obtain ⟨p1, p2⟩ := abs_le.1 hpN
  have hsf : Fin64 (ExecFloat.Binary.fma x c S) := fma_fin hx hc fS (by
    rw [hp, vS]
    refine le_two1023 ?_
    rw [abs_le]; constructor <;> norm_num at * <;> linarith only [b1, b2, p1, p2, hN])
  have hsv : val (ExecFloat.Binary.fma x c S) = Model.roundAt fmt (p + (6755399441055744 + b)) := by
    rw [fma_val hsf, hp, vS]
  set k0 : ℤ := ⌊p + 1 / 2⌋
  have ha : (k0 : ℝ) ≤ p + 1 / 2 := Int.floor_le _
  have hb' : p + 1 / 2 < k0 + 1 := Int.lt_floor_add_one _
  have k1 : -(2 ^ 20) - 1 < k0 := by
    have : (-(2 ^ 20) - 1 : ℝ) < k0 := by linarith only [hb', p1, hN]
    exact_mod_cast this
  have k2 : k0 < 2 ^ 20 + 1 := by
    have : (k0 : ℝ) < 2 ^ 20 + 1 := by linarith only [ha, p2, hN]
    exact_mod_cast this
  have hg : OnGrid (6755399441055744 + b + k0) := by
    have := onGrid_int (6755399441055744 + b + k0) (by rw [abs_lt]; constructor <;> omega)
    push_cast at this; exact this
  have hnear := round_nearest hg (p + (6755399441055744 + b))
  rw [← hsv] at hnear
  have hs1 : |val (ExecFloat.Binary.fma x c S) - (p + (6755399441055744 + b))| ≤ 1 / 2 := by
    refine hnear.trans ?_
    rw [show 6755399441055744 + (b : ℝ) + k0 - (p + (6755399441055744 + b)) = k0 - p by ring, abs_le]
    constructor <;> linarith only [ha, hb']
  have hsbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val (ExecFloat.Binary.fma x c S)| := by
    have := (abs_le.1 hs1).1
    have h52 : (2 : ℝ) ^ (52 : ℤ) = 4503599627370496 := by norm_num
    rw [h52, abs_of_nonneg (by norm_num at b1 hN; linarith only [this, p1, b1, hN])]
    norm_num at b1 hN; linarith only [this, p1, b1, hN]
  obtain ⟨m, hm⟩ := exists_int_of_le (hsv ▸ onGrid_roundAt _) 52 hsbig
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hm
  set n : ℤ := m - 6755399441055744 - b with hnd
  have hsn : val (ExecFloat.Binary.fma x c S) = 6755399441055744 + b + n := by
    rw [hm, hnd]; push_cast; ring
  have hnp : |(n : ℝ) - p| ≤ 1 / 2 := by
    rw [hsn, show 6755399441055744 + (b : ℝ) + n - (p + (6755399441055744 + b)) = n - p by ring] at hs1
    exact hs1
  have hna : |(n : ℝ)| ≤ N + 1 := by have := abs_le_of_sub hnp; linarith only [this, hpN]
  have hnZ : |n| ≤ 2 ^ 20 := by
    have : |(n : ℝ)| ≤ 2 ^ 20 := hna.trans hN
    rw [← Int.cast_abs] at this; exact_mod_cast this
  obtain ⟨n1, n2⟩ := abs_le.1 hnZ
  have e : val (ExecFloat.Binary.fma x c S) - val S = n := by rw [hsn, vS]; ring
  have hndf : Fin64 (ExecFloat.Binary.fma x c S - S) := sub_fin hsf fS (by
    rw [e]; exact le_two1023 (hna.trans (hN.trans (by norm_num))))
  refine ⟨n, hna, hnp, hndf, ?_, ?_⟩
  · rw [sub_exact hndf (by rw [e]; exact onGrid_int n (by rw [abs_lt]; constructor <;> omega)), e]
  · have := toNatBits_mod_normal (ExecFloat.Binary.fma x c S) hsf m 0
      (by rw [hm, zpow_zero, mul_one]) (by omega) (by omega) (by norm_num)
    rw [this]; omega

/-- `x - n·H` is a binary64 value. -/
private theorem stepGrid {X : ℝ} (hX : OnGrid X) (n : ℤ) (M g : ℕ) (hg : g ≤ 100)
    (hlt : |-(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + X| < 1 / 2 ^ g)
    (hbig : n ≠ 0 → 1 / 2 ^ (g + 1) ≤ |X|) :
    OnGrid (-(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + X) := by
  by_cases hn0 : n = 0
  · rw [hn0]; simpa using hX
  obtain ⟨m, hm⟩ := exists_int_of_le hX (-((g + 1 : ℕ) : ℤ))
    (by rw [zpow_neg, zpow_natCast, ← one_div]; exact hbig hn0)
  have hz : (2 : ℝ) ^ (-((g + 1 : ℕ) : ℤ) - 52) = 1 / 2 ^ (g + 53) := by
    rw [show -((g + 1 : ℕ) : ℤ) - 52 = -((g + 53 : ℕ) : ℤ) by push_cast; ring, zpow_neg,
      zpow_natCast, one_div]
  rw [hz] at hm
  have hp : (0 : ℝ) < 1 / 2 ^ (g + 53) := by positivity
  set N : ℤ := m - 2 * n * M with hN
  have e : -(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + X = N * (1 / 2 ^ (g + 53)) := by
    rw [hm, hN, show g + 53 = (g + 52) + 1 by ring, pow_succ]; push_cast
    field_simp; ring
  rw [e, abs_mul, abs_of_pos hp] at hlt
  have hN53 : |(N : ℝ)| < 2 ^ 53 := by
    have h2 : (1 : ℝ) / 2 ^ g = 2 ^ 53 * (1 / 2 ^ (g + 53)) := by rw [pow_add]; field_simp
    rw [h2] at hlt
    exact lt_of_mul_lt_mul_right hlt hp.le
  refine ⟨N, -((g + 53 : ℕ) : ℤ), ?_, ?_, by omega⟩
  · rw [e, zpow_neg, zpow_natCast, one_div]
  · rw [← Int.cast_abs] at hN53; exact_mod_cast hN53

/-- **The reduction with one step**: `zh = x - n·H` exactly. `l` is what `H` lacks of `Λ`. -/
theorem stepRed1 {x c S H : Binary64} {Λ l N : ℝ} {M g : ℕ} {b : ℤ} (hx : Fin64 x)
    (fc : Fin64 c) (fS : Fin64 S) (fH : Fin64 H)
    (vS : val S = 6755399441055744 + b) (vH : val H = (M : ℝ) / 2 ^ (g + 52))
    (hb : |b| ≤ 2 ^ 20) (hg : g ≤ 40) (hΛ0 : 0 < Λ)
    (hΛ1 : 1 / 2 ^ (g + 1) ≤ Λ * (1 / 2 - 1 / 2 ^ 29))
    (hΛ2 : Λ * (1 / 2 + 1 / 2 ^ 29) ≤ 3 / 4 * (1 / 2 ^ g))
    (hXC : |val x * val c| ≤ N) (hN : N + 1 ≤ 2 ^ 20)
    (hC : |val x * val c - val x / Λ| ≤ 1 / 2 ^ 29)
    (hl : (N + 1) * |l| ≤ 1 / 2 ^ (g + 10))
    (hδ : (N + 1) * |(M : ℝ) / 2 ^ (g + 52) + l - Λ| ≤ 1 / 2 ^ 98) :
    let s := ExecFloat.Binary.fma x c S
    let zh := ExecFloat.Binary.fma (-(s - S)) H x
    ∃ n : ℤ, |(n : ℝ)| ≤ N + 1 ∧ |(n : ℝ) - val x / Λ| ≤ 1 / 2 + 1 / 2 ^ 29 ∧
      Fin64 (s - S) ∧ val (s - S) = n ∧ Fin64 zh ∧
      val zh = -(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + val x ∧
      |-(n : ℝ) * l + (-(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + val x)| ≤ 1 / 2 ^ g ∧
      |(n : ℝ) * (Λ - ((M : ℝ) / 2 ^ (g + 52) + l))| ≤ 1 / 2 ^ 98 ∧
      |val x - n * Λ| ≤ Λ * (1 / 2 + 1 / 2 ^ 29) ∧
      (n ≠ 0 → Λ * (1 / 2 - 1 / 2 ^ 29) ≤ |val x|) ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + b + n := by
  intro s zh
  set X := val x with hXd
  obtain ⟨n, hna, hnp, hndf, hndv, hmod⟩ := stepS hx fc fS vS hb rfl hXC hN
  have hnd := hndv
  have hN0 : 0 ≤ N + 1 := (abs_nonneg _).trans hna
  -- n against X/Λ
  have hnY : |(n : ℝ) - X / Λ| ≤ 1 / 2 + 1 / 2 ^ 29 := by
    have := abs_sub_le (n : ℝ) (X * val c) (X / Λ)
    linarith only [this, hnp, hC]
  have hXY : X = Λ * (X / Λ) := by field_simp
  have hzt : |X - n * Λ| ≤ Λ * (1 / 2 + 1 / 2 ^ 29) := by
    have e : X - n * Λ = -(Λ * ((n : ℝ) - X / Λ)) := by
      rw [mul_sub, ← hXY]; ring
    rw [e, abs_neg, abs_mul, abs_of_pos hΛ0]
    exact mul_le_mul_of_nonneg_left hnY hΛ0.le
  have hbig : n ≠ 0 → Λ * (1 / 2 - 1 / 2 ^ 29) ≤ |X| := by
    intro hn0
    have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    have h1 : 1 / 2 - 1 / 2 ^ 29 ≤ |X / Λ| := by
      have := abs_sub_abs_le_abs_sub (n : ℝ) (X / Λ); linarith only [this, hn1, hnY]
    rw [hXY, abs_mul, abs_of_pos hΛ0]
    exact mul_le_mul_of_nonneg_left h1 hΛ0.le
  -- zh = x - n·H, exactly
  have hG : (0 : ℝ) < 1 / 2 ^ g := by positivity
  have hG10 : (1 : ℝ) / 2 ^ (g + 10) = 1 / 2 ^ g / 1024 := by rw [pow_add]; field_simp; norm_num
  have h98 : (1 : ℝ) / 2 ^ 98 ≤ 1 / 2 ^ g / 1024 := by
    rw [← hG10]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by omega))
  rw [hG10] at hl
  have hndn : val (-(s - S)) = -n := by rw [val_neg hndf, hndv]
  have hdl : |(n : ℝ) * (Λ - ((M : ℝ) / 2 ^ (g + 52) + l))| ≤ 1 / 2 ^ 98 := by
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul_of_nonneg_right hna (abs_nonneg _)).trans hδ
  have hnl : |(n : ℝ) * l| ≤ 1 / 2 ^ g / 1024 := by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_right hna (abs_nonneg _)).trans hl
  have ez : -(n : ℝ) * l + (-(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + X) =
      (X - n * Λ) + n * (Λ - ((M : ℝ) / 2 ^ (g + 52) + l)) := by ring
  have hza : |-(n : ℝ) * l + (-(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + X)| ≤ 1 / 2 ^ g := by
    rw [ez]; refine (abs_add_le _ _).trans ?_
    linarith only [hzt, hdl, hΛ2, h98, hG]
  have hzha : |-(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + X| < 1 / 2 ^ g := by
    have e : -(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + X =
        (X - n * Λ) + n * (Λ - ((M : ℝ) / 2 ^ (g + 52) + l)) + n * l := by ring
    rw [e]
    have a1 := abs_add_le ((X - n * Λ) + n * (Λ - ((M : ℝ) / 2 ^ (g + 52) + l))) (n * l)
    have a2 := abs_add_le (X - n * Λ) (n * (Λ - ((M : ℝ) / 2 ^ (g + 52) + l)))
    linarith only [a1, a2, hzt, hdl, hnl, hΛ2, h98, hG]
  have hG1 : (1 : ℝ) / 2 ^ g ≤ 2 ^ 64 :=
    (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
  have hzhf : Fin64 (ExecFloat.Binary.fma (-(s - S)) H x) := fma_fin (neg_fin hndf) fH hx (by
    rw [hndn, vH]; exact le_two1023 (hzha.le.trans hG1))
  have hzhv : val (ExecFloat.Binary.fma (-(s - S)) H x) =
      -(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + X := by
    rw [fma_exact hzhf (by
      rw [hndn, vH]; exact stepGrid (onGrid_val hx) n M g (by omega) hzha fun h => hΛ1.trans (hbig h)), hndn, vH]
  exact ⟨n, hna, hnY, hndf, hnd, hzhf, hzhv, hza, hdl, hzt, hbig, hmod⟩

/-- **The reduction.** -/
theorem stepRed {x c S H Lo : Binary64} {Λ l N : ℝ} {M g : ℕ} {b : ℤ} (hx : Fin64 x)
    (fc : Fin64 c) (fS : Fin64 S) (fH : Fin64 H) (fL : Fin64 Lo)
    (vS : val S = 6755399441055744 + b) (vH : val H = (M : ℝ) / 2 ^ (g + 52)) (vL : val Lo = l)
    (hb : |b| ≤ 2 ^ 20) (hg : g ≤ 40) (hΛ0 : 0 < Λ)
    (hΛ1 : 1 / 2 ^ (g + 1) ≤ Λ * (1 / 2 - 1 / 2 ^ 29))
    (hΛ2 : Λ * (1 / 2 + 1 / 2 ^ 29) ≤ 3 / 4 * (1 / 2 ^ g))
    (hXC : |val x * val c| ≤ N) (hN : N + 1 ≤ 2 ^ 20)
    (hC : |val x * val c - val x / Λ| ≤ 1 / 2 ^ 29)
    (hl : (N + 1) * |l| ≤ 1 / 2 ^ (g + 10))
    (hδ : (N + 1) * |(M : ℝ) / 2 ^ (g + 52) + l - Λ| ≤ 1 / 2 ^ 98) :
    let s := ExecFloat.Binary.fma x c S
    let r := ExecFloat.Binary.fma (-(s - S)) Lo (ExecFloat.Binary.fma (-(s - S)) H x)
    ∃ n : ℤ, |(n : ℝ)| ≤ N + 1 ∧ Fin64 r ∧
      |val r - (val x - n * Λ)| ≤ 1 / 2 ^ (g + 54) + 1 / 2 ^ 97 ∧
      |val x - n * Λ| ≤ Λ * (1 / 2 + 1 / 2 ^ 29) ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + b + n := by
  intro s r
  obtain ⟨n, hna, -, hndf, hndv, hzhf, hzhv, hza, hdl, hzt, -, hmod⟩ :=
    stepRed1 hx fc fS fH vS vH hb hg hΛ0 hΛ1 hΛ2 hXC hN hC hl hδ
  refine ⟨n, hna, ?_⟩
  set X := val x with hXd
  have hndn : val (-(s - S)) = -n := by rw [val_neg hndf, hndv]
  have hG1 : (1 : ℝ) / 2 ^ g ≤ 2 ^ 64 :=
    (div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num)) |>.trans (by norm_num)
  have ez : -(n : ℝ) * l + (-(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + X) =
      (X - n * Λ) + n * (Λ - ((M : ℝ) / 2 ^ (g + 52) + l)) := by ring
  -- r
  have hrf : Fin64 r := fma_fin (neg_fin hndf) fL hzhf (by
    rw [hndn, vL, hzhv]; exact le_two1023 (hza.trans hG1))
  have hrv : val r = Model.roundAt fmt
      (-(n : ℝ) * l + (-(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + X)) := by
    have := fma_val hrf; rw [hndn, vL, hzhv] at this; exact this
  have hr := rnd_binade (-(n : ℝ) * l + (-(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + X)) (-(g : ℤ) - 1)
    (by omega) (by rw [sub_add_cancel, zpow_neg, zpow_natCast, ← one_div]; exact hza)
  have h54 : (2 : ℝ) ^ (-(g : ℤ) - 1 - 53) = 1 / 2 ^ (g + 54) := by
    rw [show -(g : ℤ) - 1 - 53 = -((g + 54 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast,
      one_div]
  rw [← hrv, h54] at hr
  refine ⟨hrf, ?_, hzt, hmod⟩
  have e : val r - (X - n * Λ) =
      (val r - (-(n : ℝ) * l + (-(n : ℝ) * ((M : ℝ) / 2 ^ (g + 52)) + X))) +
        n * (Λ - ((M : ℝ) / 2 ^ (g + 52) + l)) := by rw [ez]; ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  linarith only [hr, hdl, η_le]

end Mathri.Exp
