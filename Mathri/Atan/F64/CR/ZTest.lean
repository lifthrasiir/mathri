/-
The rounding test that a two-stage binary64 program runs after its result: for `|L| ≤ |s|/4`,

    y = s + L,   r = L - (y - s) = s + L - y (exact),   accept y when fma(r, c, y) = y.

If `s + L` is within `eps·|y|` of `f` and `2^54·eps < 1 - 1/c`, an accepted `y` is `RN(f)`
(`zt_spec`). Acceptance gives `|r|·c ≤ |g - y|/2` for the grid points `g` on the side of `r`, so `f`
is nearer to `y` than to any of them; every other grid point is at least `2^-53·|y|` from `y`
(`zt_gap`).
-/
module

public import Mathri.F64.Ops
public import Mathri.F64.Word
import Mathri.F64.Exact
import Mathri.F64.Split
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.FastSum

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Distinct grid points are at least `2^-53·|y|` apart (`|y| ≥ 2^-900`). -/
theorem zt_gap {y g : ℝ} (hy : OnGrid y) (hg : OnGrid g) (h0 : 1 / 2 ^ 900 ≤ |y|) (hne : g ≠ y) :
    |y| / 2 ^ 53 ≤ |g - y| := by
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [abs_zero] at h0; exact absurd h0 (not_le.2 (by positivity))
  obtain ⟨E, hE1, hE2⟩ := exists_binade hy0
  obtain ⟨m, hm⟩ := exists_int_of_le hy E hE1
  have hp := two_zpow_pos (E - 53)
  have e52 : (2 : ℝ) ^ (E - 52) = 2 * 2 ^ (E - 53) := by
    rw [show E - 52 = E - 53 + 1 by ring, zpow_add₀ (by norm_num), zpow_one]; ring
  have eE : (2 : ℝ) ^ E = 2 ^ 53 * 2 ^ (E - 53) := by
    rw [show E = E - 53 + 53 by ring, zpow_add₀ (by norm_num)]
    rw [show E - 53 + 53 - 53 = E - 53 by ring]; norm_cast; ring
  have eE1 : (2 : ℝ) ^ (E + 1) = 2 ^ 54 * 2 ^ (E - 53) := by
    rw [zpow_add₀ (by norm_num), zpow_one, eE]; ring
  set q := (2 : ℝ) ^ (E - 53)
  rw [e52] at hm
  rw [eE1] at hE2
  rcases lt_or_ge |g| (2 ^ E) with hlt | hge
  · -- below the binade
    rw [eE] at hlt hE1
    have htri := abs_sub_abs_le_abs_sub y g
    rw [abs_sub_comm y g] at htri
    have hma : |y| = |(m : ℝ)| * (2 * q) := by
      rw [hm, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * q)]
    have hm1 : (2 : ℝ) ^ 52 ≤ |(m : ℝ)| := by
      rw [hma] at hE1; nlinarith only [hE1, hp]
    rcases eq_or_lt_of_le hm1 with he | hl
    · have hyq : |y| = 2 ^ 53 * q := by rw [hma, ← he]; ring
      rcases lt_or_ge |g| (2 ^ (E - 1)) with h1 | h1
      · have : (2 : ℝ) ^ (E - 1) = 2 ^ 52 * q := by
          rw [zpow_sub₀ (by norm_num), zpow_one, eE]; ring
        rw [this] at h1
        rw [hyq]; rw [hyq] at htri; linarith only [htri, h1, hp]
      · obtain ⟨k, hk⟩ := exists_int_of_le hg (E - 1) h1
        rw [show E - 1 - 52 = E - 53 by ring] at hk
        have hd : g - y = ((k - 2 * m : ℤ) : ℝ) * q := by rw [hk, hm]; push_cast; ring
        have hz : k - 2 * m ≠ 0 := by
          intro h; apply hne; rw [h] at hd; push_cast at hd; linarith only [hd]
        have h1' : (1 : ℝ) ≤ |((k - 2 * m : ℤ) : ℝ)| := by
          rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
        rw [hd, abs_mul, abs_of_pos hp, hyq]
        nlinarith only [h1', hp]
    · have hm2 : (2 : ℝ) ^ 52 + 1 ≤ |(m : ℝ)| := by
        rw [← Int.cast_abs] at hl ⊢
        have : (2 ^ 52 : ℤ) < |m| := by exact_mod_cast hl
        exact_mod_cast this
      have : (2 ^ 52 + 1) * (2 * q) ≤ |y| := by
        rw [hma]; exact mul_le_mul_of_nonneg_right hm2 (by positivity)
      linarith only [this, htri, hlt, hE2, hp]
  · obtain ⟨k, hk⟩ := exists_int_of_le hg E hge
    rw [e52] at hk
    have hd : g - y = ((k - m : ℤ) : ℝ) * (2 * q) := by rw [hk, hm]; push_cast; ring
    have hz : k - m ≠ 0 := by
      intro h; apply hne; rw [h] at hd; push_cast at hd; linarith only [hd]
    have h1' : (1 : ℝ) ≤ |((k - m : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hz
    rw [hd, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * q)]
    nlinarith only [h1', hp, hE2]

/-- One side of the test: `f` below the midpoint of `y` and a larger grid point `g`. -/
private theorem zt_side {y g r c f eps : ℝ} (hc : 1 ≤ c) (he : 2 ^ 54 * eps * c < c - 1)
    (hy0 : 0 < |y|) (hgap : |y| / 2 ^ 53 ≤ g - y)
    (hn : |y - (y + r * c)| ≤ |g - (y + r * c)|) (hf : f - (y + r) ≤ eps * |y|) :
    f < (y + g) / 2 := by
  have hg0 : 0 < g - y := lt_of_lt_of_le (by positivity) hgap
  have hc0 : 0 < c := by linarith only [hc]
  have h1 : r * c ≤ (g - y) / 2 := by
    by_contra h
    push Not at h
    have a1 : |y - (y + r * c)| = r * c := by
      rw [show y - (y + r * c) = -(r * c) by ring, abs_neg, abs_of_pos (by linarith only [h, hg0])]
    rw [a1] at hn
    rcases abs_cases (g - (y + r * c)) with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at hn <;>
      linarith only [hn, h, hg0]
  have h2 : eps * |y| * c < (c - 1) * (g - y) / 2 := by
    have k := mul_lt_mul_of_pos_right he hy0
    have k2 := mul_le_mul_of_nonneg_left hgap (sub_nonneg.2 hc)
    nlinarith only [k, k2]
  have h3 : (f - y) * c < (g - y) / 2 * c := by
    have := mul_le_mul_of_nonneg_right hf hc0.le
    nlinarith only [this, h1, h2]
  have := lt_of_mul_lt_mul_right h3 hc0.le
  linarith only [this]

/-- The accepted `y` is `RN(f)`, on real numbers. -/
theorem zt_real {y r c f eps : ℝ} (hy : OnGrid y) (h0 : 1 / 2 ^ 900 ≤ |y|) (hc : 1 ≤ c)
    (he : 2 ^ 54 * eps * c < c - 1) (hacc : Model.roundAt fmt (r * c + y) = y)
    (hf : |y + r - f| ≤ eps * |y|) : y = Model.roundAt fmt f := by
  have hy0 : 0 < |y| := lt_of_lt_of_le (by positivity) h0
  by_contra hne
  have hg := onGrid_roundAt f
  have hnear := round_nearest hy f
  set g := Model.roundAt fmt f
  have hgap := zt_gap hy hg h0 (Ne.symm hne)
  have hn := round_nearest hg (r * c + y)
  rw [hacc] at hn
  obtain ⟨f1, f2⟩ := abs_le.1 hf
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_of_pos (sub_pos.2 h)] at hgap
    have := zt_side (y := y) (g := g) hc he hy0 hgap (by rwa [add_comm y])
      (show f - (y + r) ≤ _ by linarith only [f1])
    have hnear' := sq_le_sq.2 hnear
    nlinarith only [hnear', this, h]
  · rw [abs_of_neg (sub_neg.2 h)] at hgap
    have := zt_side (y := -y) (g := -g) (r := -r) (f := -f) hc he (by rwa [abs_neg])
      (by rw [abs_neg]; linarith only [hgap])
      (by
        rw [show -y - (-y + -r * c) = -(y - (r * c + y)) by ring,
          show -g - (-y + -r * c) = -(g - (r * c + y)) by ring, abs_neg, abs_neg]
        exact hn) (by rw [abs_neg]; linarith only [f2])
    have hnear' := sq_le_sq.2 hnear
    nlinarith only [hnear', this, h]

/-- Sterbenz for either sign. -/
theorem zt_sterb {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v) (h : |v - u| ≤ |u| / 2) :
    OnGrid (v - u) := by
  have h' := abs_le.1 h
  rcases le_total 0 u with h0 | h0
  · rw [abs_of_nonneg h0] at h'
    rw [← sterbenz hv hu (by linarith only [h'.2, h0]) (by linarith only [h'.1, h0])]
    exact onGrid_roundAt _
  · rw [abs_of_nonpos h0] at h'
    have := sterbenz (onGrid_neg hu) (onGrid_neg hv) (by linarith only [h'.1, h'.2, h0])
      (by linarith only [h'.1, h'.2, h0])
    rw [show v - u = -u - -v by ring, ← this]
    exact onGrid_roundAt _

/-- The result and its residual. -/
def ztY (s L : Binary64) : Binary64 := s + L

/-- `fma(r, c, y)`: equal to `y` when the test accepts. -/
def ztT (s L c : Binary64) : Binary64 := ExecFloat.Binary.fma (L - (s + L - s)) c (s + L)

/-- The result `y` and its residual `L - (y - s)`, exact. -/
theorem zt_parts {s L : Binary64} (fs : Fin64 s) (fL : Fin64 L) (h0 : 1 / 2 ^ 190 ≤ |val s|)
    (h1 : |val s| ≤ 2 ^ 20) (hL : |val L| ≤ |val s| / 4) :
    Fin64 (s + L) ∧ |val (s + L)| ≤ 2 ^ 21 ∧ 1 / 2 ^ 200 ≤ |val (s + L)| ∧
      Fin64 (L - (s + L - s)) ∧ val (L - (s + L - s)) = val s + val L - val (s + L) ∧
      |val (L - (s + L - s))| ≤ 1 := by
  have hS1 : |val s + val L| ≤ 5 / 4 * |val s| := by
    have := abs_add_le (val s) (val L); linarith only [this, hL]
  have hS0 : 3 / 4 * |val s| ≤ |val s + val L| := by
    have := abs_sub_abs_le_abs_sub (val s) (-val L)
    rw [sub_neg_eq_add, abs_neg] at this; linarith only [this, hL]
  obtain ⟨fy, vy⟩ := add_ok fs fL (by linarith only [hS1, h1])
  have hr := rn_err (val s + val L)
  rw [← vy] at hr
  have hyb : |val (s + L)| ≤ 2 ^ 21 := by
    have := abs_le_of_sub hr; linarith only [this, hS1, h1]
  have hy0 : 1 / 2 ^ 200 ≤ |val (s + L)| := by
    have := abs_sub_abs_le_abs_sub (val s + val L) (val (s + L))
    rw [abs_sub_comm] at this
    linarith only [this, hr, hS0, hS1, h0]
  have hd : |val (s + L) - val s| ≤ |val s| / 2 := by
    have := abs_add_le (val (s + L) - (val s + val L)) (val L)
    rw [show val (s + L) - (val s + val L) + val L = val (s + L) - val s by ring] at this
    linarith only [this, hr, hS1, hL, h0]
  obtain ⟨fd, vd⟩ := sub_ex fy fs (zt_sterb (onGrid_val fs) (onGrid_val fy) hd)
    (by linarith only [hd, h1])
  have eR : val L - val (s + L - s) = val s + val L - val (s + L) := by rw [vd]; ring
  obtain ⟨fr, vr⟩ := sub_ex fL fd (by rw [eR, vy]; exact add_err_onGrid (onGrid_val fs) (onGrid_val fL))
    (by rw [eR, abs_sub_comm]; linarith only [hr, hS1, h1])
  rw [eR] at vr
  exact ⟨fy, hyb, hy0, fr, vr, by rw [vr, abs_sub_comm]; linarith only [hr, hS1, h1]⟩

/-- **The rounding test.** -/
theorem zt_spec {s L c : Binary64} {f eps : ℝ} (fs : Fin64 s) (fL : Fin64 L) (fc : Fin64 c)
    (h0 : 1 / 2 ^ 190 ≤ |val s|) (h1 : |val s| ≤ 2 ^ 20) (hL : |val L| ≤ |val s| / 4)
    (hc : 1 ≤ val c) (hc2 : val c ≤ 2) (he : 2 ^ 54 * eps * val c < val c - 1)
    (hf : |val s + val L - f| ≤ eps * |val (ztY s L)|) :
    Fin64 (ztY s L) ∧ (val (ztT s L c) = val (ztY s L) →
      val (ztY s L) = Model.roundAt fmt f) := by
  unfold ztT
  unfold ztY at *
  obtain ⟨fy, hyb, hy0, fr, vr, hrb⟩ := zt_parts fs fL h0 h1 hL
  have ff := fma_fin fr fc fy (by
    refine le_trans ?_ (show (2 : ℝ) ^ 22 ≤ 2 ^ (1023 : ℤ) by norm_num)
    have k := pm hrb (show |val c| ≤ 2 by rw [abs_of_pos (by linarith only [hc])]; exact hc2)
    have := abs_add_le (val (L - (s + L - s)) * val c) (val (s + L))
    linarith only [this, k, hyb])
  refine ⟨fy, fun hacc => ?_⟩
  rw [fma_val ff] at hacc
  exact zt_real (onGrid_val fy) (le_trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by norm_num))) hy0) hc he hacc
    (by rw [vr]; convert hf using 2; ring)

/-- What the test asks of `(s, L)` around `f`: an error of `eps·|f|`. -/
def ZNear (eps : ℝ) (s L : Binary64) (f : ℝ) : Prop :=
  Fin64 s ∧ Fin64 L ∧ |val s + val L - f| ≤ eps * |f| ∧ |val L| ≤ |f| / 2 ^ 8 ∧
    1 / 2 ^ 180 ≤ |f| ∧ |f| ≤ 2 ^ 12

/-- The conditions of the test, from an error relative to the result. -/
theorem ZNear.pre {s L : Binary64} {f eps : ℝ} (h : ZNear eps s L f) (h0' : 0 ≤ eps)
    (h1' : eps ≤ 1 / 2 ^ 55) : 1 / 2 ^ 190 ≤ |val s| ∧ |val s| ≤ 2 ^ 20 ∧ |val L| ≤ |val s| / 4 ∧
      |val s + val L - f| ≤ 1001 / 1000 * eps * |val (ztY s L)| := by
  obtain ⟨fs, fL, hE, hL, h0, h1⟩ := h
  have hf0 := abs_nonneg f
  have hE' : |val s + val L - f| ≤ |f| / 2 ^ 55 :=
    hE.trans (by have := mul_le_mul_of_nonneg_right h1' hf0; linarith only [this])
  have hs := abs_sub_abs_le_abs_sub f (f - val s)
  have hs' := abs_sub_abs_le_abs_sub (val s) (val s - f)
  rw [show f - (f - val s) = val s by ring] at hs
  rw [show val s - (val s - f) = f by ring] at hs'
  have hsf : |val s - f| ≤ |f| / 2 ^ 7 := by
    rw [show val s - f = (val s + val L - f) - val L by ring]
    have := abs_sub (val s + val L - f) (val L)
    linarith only [this, hE', hL, hf0]
  rw [abs_sub_comm f] at hs
  have hLs : |val L| ≤ |val s| / 4 := by linarith only [hL, hs, hsf, hf0]
  have hy : |f| ≤ 1001 / 1000 * |val (ztY s L)| := by
    unfold ztY
    obtain ⟨-, vy⟩ := add_ok fs fL (by
      have := abs_add_le (val s) (val L); linarith only [this, hL, hs', hsf, h1])
    have hr := rn_err (val s + val L)
    rw [← vy, abs_sub_comm] at hr
    have k1 := abs_sub_abs_le_abs_sub (val s + val L) (val (s + L))
    have k2 := abs_sub_abs_le_abs_sub f (val s + val L)
    rw [abs_sub_comm f] at k2
    have k3 := abs_le_of_sub hE'
    linarith only [k1, k2, k3, hr, hE', h0, hf0]
  exact ⟨by linarith only [hs, hsf, h0], by linarith only [hs', hsf, h1], hLs,
    hE.trans (by have := mul_le_mul_of_nonneg_left hy h0'; linarith only [this])⟩

/-- Equal words, equal values. -/
theorem zt_bits {a b : Binary64} (h : bits64 a = bits64 b) : a = b := by
  have hb := congrArg BitVec.toNat h
  rw [sp64_bits, sp64_bits] at hb
  rw [← ExecFloat.Binary.ofNatBits_toNatBits a, hb, ExecFloat.Binary.ofNatBits_toNatBits]

/-- **The rounding test for a relative error `eps`** of the result. -/
theorem zt_near {s L c : Binary64} {f eps : ℝ} (h : ZNear eps s L f) (h0' : 0 ≤ eps)
    (h1' : eps ≤ 1 / 2 ^ 55) (fc : Fin64 c) (hc : 1 ≤ val c) (hc2 : val c ≤ 2)
    (he : 2 ^ 54 * (1001 / 1000 * eps) * val c < val c - 1)
    (hacc : bits64 (ztT s L c) = bits64 (ztY s L)) :
    Fin64 (ztY s L) ∧ val (ztY s L) = Model.roundAt fmt f := by
  obtain ⟨k0, k1, k2, k3⟩ := h.pre h0' h1'
  obtain ⟨fy, h2⟩ := zt_spec (c := c) (f := f) (eps := 1001 / 1000 * eps) h.1 h.2.1 fc k0 k1 k2 hc hc2
    he k3
  exact ⟨fy, h2 (by rw [zt_bits hacc])⟩

/-- `1 + 2^-13`, the constant of the test for an error of `2^-68`. -/
def wCz : Nat := 0x3ff0008000000000

/-- `1 + 2^-9`, for an error of `2^-64`. -/
def wCy : Nat := 0x3ff0080000000000

theorem zt_near68 {s L : Binary64} {f : ℝ} (h : ZNear (1 / 2 ^ 68) s L f)
    (hacc : bits64 (ztT s L (d64 wCz)) = bits64 (ztY s L)) :
    Fin64 (ztY s L) ∧ val (ztY s L) = Model.roundAt fmt f := by
  have hd := of_decodes (w := wCz) (q := 1 + 1 / 2 ^ 13) (by decide +kernel)
  have vc : val (d64 wCz) = 1 + 1 / 2 ^ 13 := by rw [hd.2]; push_cast; ring
  exact zt_near h (by norm_num) (by norm_num) hd.1 (by rw [vc]; norm_num) (by rw [vc]; norm_num)
    (by rw [vc]; norm_num) hacc

theorem zt_near64 {s L : Binary64} {f : ℝ} (h : ZNear (1 / 2 ^ 64) s L f)
    (hacc : bits64 (ztT s L (d64 wCy)) = bits64 (ztY s L)) :
    Fin64 (ztY s L) ∧ val (ztY s L) = Model.roundAt fmt f := by
  have hd := of_decodes (w := wCy) (q := 1 + 1 / 2 ^ 9) (by decide +kernel)
  have vc : val (d64 wCy) = 1 + 1 / 2 ^ 9 := by rw [hd.2]; push_cast; ring
  exact zt_near h (by norm_num) (by norm_num) hd.1 (by rw [vc]; norm_num) (by rw [vc]; norm_num)
    (by rw [vc]; norm_num) hacc

end Mathri.Atan
