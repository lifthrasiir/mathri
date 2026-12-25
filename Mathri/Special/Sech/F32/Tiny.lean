/-
`csch x` and `coth x` next to the pole (`2^-128 < |x| < 2^-26`), where they lie within
`2^-50/|x|` of `1/x`, on one side of it.

A point `g ≠ 1/a` of the 25-bit grid (`Mathri.F32.g25`) differs from `1/a` by at least `2^-49/a`,
for a binary32 `a > 0` (`grid_gap`): `a` has 24 bits and `g` has 25, so `g·a` is a multiple of
`2^-j`, `j ≤ 49`, where it is near `1`. So no point of the grid lies strictly between `1/a` and what
is within `2^-50/a` of it (`cell_below`, `cell_above`). The kernel `(1/x)·(1 ∓ 2^-51)` stays on the
side of `csch x`, `coth x` (`rec_spec`), hence in its cell (`rec_cell`), powers of two included,
where `1/x` is itself on the grid.
-/
module

public import Mathri.Cbrt.F32.CellOf
public import Mathri.F64.Cvt
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Special.Sech

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.F64
open Mathri.F32 (g25)
open Mathri.Cbrt.F32 (CellOf)

set_option exponentiation.threshold 2000

/-! ## The grid around `1/a` -/

/-- `mM·2^s` with `mM < 2^49` is `1` or at least `2^-49` from it. -/
private theorem prod_gap {N : ℕ} (hN : N < 2 ^ 49) (s : ℤ) :
    ((N : ℝ) * 2 ^ s < 1 → (N : ℝ) * 2 ^ s ≤ 1 - 1 / 2 ^ 49) ∧
      (1 < (N : ℝ) * 2 ^ s → 1 + 1 / 2 ^ 49 ≤ (N : ℝ) * 2 ^ s) := by
  have hN' : (N : ℝ) + 1 ≤ 2 ^ 49 := by exact_mod_cast hN
  rcases le_or_gt 0 s with h | h
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
    have e : (N : ℝ) * 2 ^ ((k : ℕ) : ℤ) = ((N * 2 ^ k : ℕ) : ℝ) := by push_cast; rw [zpow_natCast]
    rw [e]
    constructor
    · intro h'
      have : N * 2 ^ k = 0 := by
        have : N * 2 ^ k < 1 := by exact_mod_cast h'
        omega
      rw [this]; norm_num
    · intro h'
      have : (2 : ℝ) ≤ ((N * 2 ^ k : ℕ) : ℝ) := by
        have : 1 < N * 2 ^ k := by exact_mod_cast h'
        exact_mod_cast this
      linarith only [this]
  · obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -s by omega)
    have hs : s = -(j : ℤ) := by omega
    have hp : (0 : ℝ) < 2 ^ j := by positivity
    have e : (N : ℝ) * 2 ^ s = (N : ℝ) / 2 ^ j := by
      rw [hs, zpow_neg, zpow_natCast, div_eq_mul_inv]
    rw [e, div_lt_one hp, one_lt_div hp]
    constructor
    · intro h'
      have h1 : (N : ℝ) + 1 ≤ 2 ^ j := by
        have : N < 2 ^ j := by exact_mod_cast h'
        exact_mod_cast this
      rw [div_le_iff₀ hp]
      rcases Nat.lt_or_ge 49 j with hj | hj
      · have : (2 : ℝ) ^ 50 ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hj
        linarith only [this, hN']
      · have : (2 : ℝ) ^ j ≤ 2 ^ 49 := pow_le_pow_right₀ (by norm_num) hj
        linarith only [this, h1]
    · intro h'
      have h1 : (2 : ℝ) ^ j + 1 ≤ N := by
        have : 2 ^ j < N := by exact_mod_cast h'
        exact_mod_cast this
      rw [le_div_iff₀ hp]
      have : (2 : ℝ) ^ j ≤ 2 ^ 49 := by linarith only [h1, hN']
      linarith only [this, h1]

/-- A point of the 25-bit grid as `M·2^K`, `M < 2^25`. -/
private theorem g25_form (n : ℕ) : ∃ (M : ℕ) (K : ℤ), M < 2 ^ 25 ∧ g25 n = (M : ℝ) * 2 ^ K := by
  unfold F32.g25
  split_ifs with h
  · exact ⟨n, _, by omega, rfl⟩
  · exact ⟨2 ^ 24 + n % 2 ^ 24, _, by omega, rfl⟩

/-- **The grid stays `2^-49/a` away from `1/a`**, or meets it. -/
theorem grid_gap {a : ℝ} (ha : F32.OnGrid a) (h0 : 0 < a) (n : ℕ) :
    (g25 n < a⁻¹ → g25 n ≤ a⁻¹ * (1 - 1 / 2 ^ 49)) ∧
      (a⁻¹ < g25 n → a⁻¹ * (1 + 1 / 2 ^ 49) ≤ g25 n) := by
  obtain ⟨m, e, rfl, hm, -⟩ := ha
  obtain ⟨M, K, hM, hg⟩ := g25_form n
  have hp : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
  have hm0 : 0 < m := by
    have : (0 : ℝ) < m := pos_of_mul_pos_left h0 hp.le
    exact_mod_cast this
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hm0.le
  have hk : k < 2 ^ 24 := by
    have := (abs_lt.1 hm).2; exact_mod_cast this
  have hN : M * k < 2 ^ 49 := by
    calc M * k ≤ M * 2 ^ 24 := Nat.mul_le_mul_left _ hk.le
      _ < 2 ^ 25 * 2 ^ 24 := Nat.mul_lt_mul_of_pos_right hM (by norm_num)
      _ = 2 ^ 49 := by norm_num
  have hprod : g25 n * (((k : ℤ) : ℝ) * 2 ^ e) = ((M * k : ℕ) : ℝ) * 2 ^ (K + e) := by
    rw [hg, zpow_add₀ (by norm_num)]; push_cast; ring
  obtain ⟨g1, g2⟩ := prod_gap hN (K + e)
  rw [← hprod] at g1 g2
  set a := ((k : ℤ) : ℝ) * 2 ^ e
  constructor
  · intro h
    have h' : g25 n * a < 1 := by rwa [← one_div, lt_div_iff₀ h0] at h
    rw [← div_eq_inv_mul, le_div_iff₀ h0]; exact g1 h'
  · intro h
    have h' : 1 < g25 n * a := by rwa [← one_div, div_lt_iff₀ h0] at h
    rw [← div_eq_inv_mul, div_le_iff₀ h0]; exact g2 h'

private theorem g25_top : g25 (2 ^ 24 * 300) = 2 ^ 173 := by
  unfold F32.g25; norm_num

private theorem g25_zero : g25 0 = 0 := by unfold F32.g25; norm_num

/-- The cell just below `1/a`. -/
theorem cell_below {a : ℝ} (ha : F32.OnGrid a) (h0 : 0 < a) (hb : a⁻¹ ≤ 2 ^ 173) :
    ∃ n, g25 n < a⁻¹ * (1 - 1 / 2 ^ 50) ∧ a⁻¹ ≤ g25 (n + 1) := by
  classical
  have hi : 0 < a⁻¹ := inv_pos.2 h0
  have hex : ∃ n, a⁻¹ ≤ g25 n := ⟨_, hb.trans g25_top.ge⟩
  have hf := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := fun h => by
    rw [h, g25_zero] at hf; exact absurd hf (not_le.2 hi)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨k, ?_, by rw [hk] at hf; exact hf⟩
  have hlt : g25 k < a⁻¹ := not_le.1 (Nat.find_min hex (by omega))
  refine ((grid_gap ha h0 k).1 hlt).trans_lt (mul_lt_mul_of_pos_left (by norm_num) hi)

/-- The cell just above `1/a`. -/
theorem cell_above {a : ℝ} (ha : F32.OnGrid a) (h0 : 0 < a) (hb : a⁻¹ < 2 ^ 173) :
    ∃ n, g25 n ≤ a⁻¹ ∧ a⁻¹ * (1 + 1 / 2 ^ 50) < g25 (n + 1) := by
  classical
  have hi : 0 < a⁻¹ := inv_pos.2 h0
  have hex : ∃ n, a⁻¹ < g25 n := ⟨_, hb.trans_eq g25_top.symm⟩
  have hf := Nat.find_spec hex
  have hn0 : Nat.find hex ≠ 0 := fun h => by
    rw [h, g25_zero] at hf; exact absurd hf (not_lt.2 hi.le)
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  refine ⟨k, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
  have h1 : a⁻¹ < g25 (k + 1) := by rw [hk] at hf; exact hf
  exact (mul_lt_mul_of_pos_left (by norm_num) hi).trans_le ((grid_gap ha h0 _).2 h1)

/-! ## The kernel `(1/x)·c` -/

/-- Two roundings of `(1/v)·c`, `c` near `1`: within `(2^-52 + 2^-60)/|v|`. -/
private theorem rec_real {b q p c : ℝ} (hc : |c| ≤ 1 + 1 / 2 ^ 50) (hb : 1 ≤ |b|)
    (h1 : |q - b| ≤ |b| / 2 ^ 53 + 1 / 2 ^ 200) (h2 : |p - q * c| ≤ |q * c| / 2 ^ 53 + 1 / 2 ^ 200) :
    |p - b * c| ≤ |b| * (1 / 2 ^ 52 + 1 / 2 ^ 60) := by
  have hq : |q| ≤ |b| * (1 + 1 / 2 ^ 52) := by
    have := abs_sub_abs_le_abs_sub q b
    linarith only [this, h1, hb]
  have h3 : |q * c| ≤ |b| * (1 + 1 / 2 ^ 49) := by
    rw [abs_mul]
    calc |q| * |c| ≤ |b| * (1 + 1 / 2 ^ 52) * (1 + 1 / 2 ^ 50) :=
          mul_le_mul hq hc (abs_nonneg _) (by positivity)
      _ = |b| * ((1 + 1 / 2 ^ 52) * (1 + 1 / 2 ^ 50)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by norm_num) (abs_nonneg _)
  have h4 : |q * c - b * c| ≤ |b| * (1 / 2 ^ 53 + 1 / 2 ^ 100) := by
    rw [← sub_mul, abs_mul]
    calc |q - b| * |c| ≤ (|b| / 2 ^ 53 + 1 / 2 ^ 200) * (1 + 1 / 2 ^ 50) :=
          mul_le_mul h1 hc (abs_nonneg _) (by positivity)
      _ ≤ _ := by
          have e : (|b| / 2 ^ 53 + 1 / 2 ^ 200) * (1 + 1 / 2 ^ 50) =
            |b| * ((1 + 1 / 2 ^ 50) / 2 ^ 53) + (1 + 1 / 2 ^ 50) / 2 ^ 200 := by ring
          rw [e]; norm_num; linarith only [hb]
  have h5 := abs_sub_le p (q * c) (b * c)
  linarith only [h5, h4, h2, h3, hb]

/-- The value of `(1/x)·c` in binary64, for `2^-149 ≤ |x| ≤ 1`. -/
theorem rec_spec {x : Binary32} (hx : F32.Fin32 x) (h1 : |F32.val x| ≤ 1)
    (h2 : 2 ^ (-149 : ℤ) ≤ |F32.val x|) {w : ℕ} {c : ℝ} (hw : Fin64 (f64w w)) (hv : val (f64w w) = c)
    (hc : |c| ≤ 1 + 1 / 2 ^ 50) :
    Fin64 (f64w wOne64 / extF x * f64w w) ∧
      |val (f64w wOne64 / extF x * f64w w) - (F32.val x)⁻¹ * c| ≤
        |(F32.val x)⁻¹| * (1 / 2 ^ 52 + 1 / 2 ^ 60) := by
  obtain ⟨fx, vx⟩ := ext_spec hx
  obtain ⟨f1, v1⟩ := wOne64_spec
  change Fin64 (f64w wOne64) at f1
  change val (f64w wOne64) = 1 at v1
  have h0 : 0 < |F32.val x| := lt_of_lt_of_le (by positivity) h2
  have hx0 : F32.val x ≠ 0 := abs_pos.1 h0
  have hb1 : 1 ≤ |(F32.val x)⁻¹| := by rw [abs_inv]; exact (one_le_inv₀ h0).2 h1
  have hb2 : |(F32.val x)⁻¹| ≤ 2 ^ 149 := by
    rw [abs_inv]; refine (inv_anti₀ (by positivity) h2).trans ?_; norm_num
  have big : (2 : ℝ) ^ 160 ≤ 2 ^ (1023 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have fq : Fin64 (f64w wOne64 / extF x) := div_fin f1 fx (by rw [vx]; exact hx0) (by
    rw [v1, vx, one_div]; refine hb2.trans (le_trans ?_ big); norm_num)
  have vq := div_val (a := f64w wOne64) fx fq
  rw [v1, vx, one_div] at vq
  have eq := rn_err (F32.val x)⁻¹
  rw [← vq] at eq
  have hq : |val (f64w wOne64 / extF x)| ≤ 2 ^ 151 := by
    have := abs_sub_abs_le_abs_sub (val (f64w wOne64 / extF x)) (F32.val x)⁻¹
    norm_num at this eq hb2 ⊢; linarith only [this, eq, hb2]
  have fp : Fin64 (f64w wOne64 / extF x * f64w w) := mul_fin fq hw (by
    rw [hv, abs_mul]
    calc _ ≤ (2 : ℝ) ^ 151 * (1 + 1 / 2 ^ 50) := mul_le_mul hq hc (abs_nonneg _) (by positivity)
      _ ≤ 2 ^ 160 := by norm_num
      _ ≤ _ := big)
  have vp := mul_val fp
  rw [hv] at vp
  have ep := rn_err (val (f64w wOne64 / extF x) * c)
  rw [← vp] at ep
  exact ⟨fp, rec_real hc hb1 eq ep⟩

/-! ## The cell of `T` near `1/x` -/

/-- A binary32 past the word of `2^-128`. -/
theorem abs_ge_pole {x : Binary32} (hx : F32.Fin32 x)
    (h : 0x00200001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) :
    2097153 * 2 ^ (-149 : ℤ) ≤ |F32.val x| := by
  have hw := F32.bits32_lt x
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 23
  · rw [F32.val_of_word_sub x (by omega), abs_mul, abs_mul]
    have e : |(if ExecFloat.Binary.toNatBits x / 2 ^ 31 = 1 then (-1 : ℝ) else 1)| = 1 := by
      split_ifs <;> simp
    rw [e, one_mul, Nat.abs_cast, abs_of_pos (zpow_pos (by norm_num) _)]
    refine mul_le_mul_of_nonneg_right ?_ (zpow_pos (by norm_num) _).le
    exact_mod_cast (by omega : 2097153 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 23)
  · rw [F32.abs_val_word hx (by omega)]
    refine le_trans ?_ (F32.wordAbs32_bounds _).1
    calc (2097153 : ℝ) * 2 ^ (-149 : ℤ) ≤ 2 ^ (-126 : ℤ) := by norm_num
      _ ≤ _ := zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- **The kernel next to the pole**: `T` between `1/x` and `(1/x)·(1 + s·2^-50)`, `s = -1` or `1`,
and the binary64 `(1/x)·(1 + s·2^-51)` lie in one cell. -/
theorem rec_cell {x : Binary32} (hx : F32.Fin32 x) (hlt : |F32.val x| < 1 / 2 ^ 26)
    (h : 0x00200001 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31) {w : ℕ} {T : ℝ}
    (hs : T < 0 ↔ F32.val x < 0)
    (hw : (Fin64 (f64w w) ∧ val (f64w w) = 1 - 1 / 2 ^ 51 ∧
        |F32.val x|⁻¹ * (1 - 1 / 2 ^ 50) < |T| ∧ |T| < |F32.val x|⁻¹) ∨
      (Fin64 (f64w w) ∧ val (f64w w) = 1 + 1 / 2 ^ 51 ∧
        |F32.val x|⁻¹ < |T| ∧ |T| < |F32.val x|⁻¹ * (1 + 1 / 2 ^ 50))) :
    CellOf T (f64w wOne64 / extF x * f64w w) := by
  have hge := abs_ge_pole hx h
  have h0 : 0 < |F32.val x| := lt_of_lt_of_le (by positivity) hge
  have hx0 : F32.val x ≠ 0 := abs_pos.1 h0
  have hg : F32.OnGrid |F32.val x| := by
    rw [← F32.val_abs hx]; exact F32.onGrid_val (F32.abs_fin hx)
  have hb : |F32.val x|⁻¹ ≤ (2097153 * 2 ^ (-149 : ℤ))⁻¹ := inv_anti₀ (by positivity) hge
  have hbm : |F32.val x|⁻¹ * (1 + 1 / 2 ^ 50) ≤ F32.maxR := by
    rw [F32.maxR, F32.posMax_eq]
    refine (mul_le_mul_of_nonneg_right hb (by norm_num)).trans ?_
    norm_num
  have hb173 : |F32.val x|⁻¹ < 2 ^ 173 := hb.trans_lt (by norm_num)
  have hi : 0 < |F32.val x|⁻¹ := inv_pos.2 h0
  -- the value of the kernel, with the sign of `x`
  have key : ∀ c : ℝ, 1 / 2 ≤ c → |c| ≤ 1 + 1 / 2 ^ 50 → Fin64 (f64w w) → val (f64w w) = c →
      Fin64 (f64w wOne64 / extF x * f64w w) ∧
      (val (f64w wOne64 / extF x * f64w w) < 0 ↔ F32.val x < 0) ∧
      |F32.val x|⁻¹ * (c - (1 / 2 ^ 52 + 1 / 2 ^ 60)) ≤ |val (f64w wOne64 / extF x * f64w w)| ∧
      |val (f64w wOne64 / extF x * f64w w)| ≤ |F32.val x|⁻¹ * (c + (1 / 2 ^ 52 + 1 / 2 ^ 60)) := by
    intro c hc1 hc fw vw
    obtain ⟨fy, ey⟩ := rec_spec hx (hlt.le.trans (by norm_num))
      (le_trans (by linarith only [show (0 : ℝ) < 2 ^ (-149 : ℤ) by positivity]) hge) fw vw hc
    refine ⟨fy, ?_⟩
    set y := val (f64w wOne64 / extF x * f64w w)
    have hpc : 0 < |F32.val x|⁻¹ * (c - (1 / 2 ^ 52 + 1 / 2 ^ 60)) :=
      mul_pos hi (by norm_num; linarith only [hc1])
    rw [abs_inv] at ey
    obtain ⟨e1, e2⟩ := abs_le.1 ey
    rcases lt_or_gt_of_ne hx0 with hn | hp
    · have hv : (F32.val x)⁻¹ = -|F32.val x|⁻¹ := by rw [abs_of_neg hn, inv_neg, neg_neg]
      rw [hv] at e1 e2
      have hy : y < 0 := by linarith only [e2, hpc]
      rw [abs_of_neg hy]
      exact ⟨⟨fun _ => hn, fun _ => hy⟩, by linarith only [e2], by linarith only [e1]⟩
    · have hv : (F32.val x)⁻¹ = |F32.val x|⁻¹ := by rw [abs_of_pos hp]
      rw [hv] at e1 e2
      have hy : 0 < y := by linarith only [e1, hpc]
      rw [abs_of_pos hy]
      exact ⟨⟨fun h => absurd h (not_lt.2 hy.le), fun h => absurd h (not_lt.2 hp.le)⟩,
        by linarith only [e1], by linarith only [e2]⟩
  rcases hw with ⟨fw, vw, t1, t2⟩ | ⟨fw, vw, t1, t2⟩
  · obtain ⟨fy, ys, y1, y2⟩ := key _ (by norm_num) (by rw [abs_of_pos] <;> norm_num) fw vw
    obtain ⟨n, n1, n2⟩ := cell_below hg h0 hb173.le
    have y1' := lt_of_lt_of_le (mul_lt_mul_of_pos_left (show (1 - 1 / 2 ^ 50 : ℝ) <
      1 - 1 / 2 ^ 51 - (1 / 2 ^ 52 + 1 / 2 ^ 60) by norm_num) hi) y1
    have y2' : |val (f64w wOne64 / extF x * f64w w)| < |F32.val x|⁻¹ :=
      lt_of_le_of_lt y2 (mul_lt_of_lt_one_right hi (by norm_num))
    refine ⟨fy, abs_pos.1 (lt_trans (mul_pos hi (by norm_num)) y1'), ys.trans hs.symm,
      y2'.le.trans (le_trans (le_mul_of_one_le_right hi.le (by norm_num)) hbm), n, ?_, ?_, ?_, ?_⟩
    · exact n1.trans y1'
    · exact y2'.trans_le n2
    · exact n1.trans t1
    · exact t2.trans_le n2
  · obtain ⟨fy, ys, y1, y2⟩ := key _ (by norm_num) (by rw [abs_of_pos] <;> norm_num) fw vw
    obtain ⟨n, n1, n2⟩ := cell_above hg h0 hb173
    have y1' : |F32.val x|⁻¹ < |val (f64w wOne64 / extF x * f64w w)| :=
      lt_of_lt_of_le (lt_mul_of_one_lt_right hi (by norm_num)) y1
    have y2' := lt_of_le_of_lt y2 (mul_lt_mul_of_pos_left (show
      1 + 1 / 2 ^ 51 + (1 / 2 ^ 52 + 1 / 2 ^ 60) < (1 + 1 / 2 ^ 50 : ℝ) by norm_num) hi)
    refine ⟨fy, abs_pos.1 (hi.trans y1'), ys.trans hs.symm, y2'.le.trans hbm, n, ?_, ?_, ?_, ?_⟩
    · exact n1.trans_lt y1'
    · exact y2'.trans n2
    · exact n1.trans_lt t1
    · exact t2.trans n2

end Mathri.Special.Sech
