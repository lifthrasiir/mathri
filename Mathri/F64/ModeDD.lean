/-
Double-doubles in any rounding mode.

* `f2s_first_onGrid`: the first step of Fast2Sum is exact in any mode: for grid points `s`, `t`
  with `|t| ≤ |s|`, `s - round(s + t)` is a grid point (Sterbenz, or `s + t` itself exact).
* `twoProdM`: TwoProd in any mode, `fma(a, b, -(a·b))` with every operation in the mode `m` is the
  error of the product exactly (`mul_err_onGridM`: it is a grid point, the rounding staying
  between the two multiples of the spacing around `a·b`).
* `fixDD m h l = y + (e + e)` for `y = h + l`, `e = (h - y) + l`, every operation in the mode `m`:
  for `|l| ≤ |h|/4` it is `fixR m (h + l)` (`fixDD_val`), as `h - y` (Sterbenz) and `e + e` are
  exact; so a double-double within `(2^-54 - 2^-60)·|v|` of `v` ends faithful in round-down,
  round-up and round-toward-zero (`fixDD_faithful`, `Mathri.F64.fixR_faithful`).
-/
module

public import Mathri.F64.ModeFix
public import Mathri.F64.Mode
import Mathri.F64.FastSum
import Mathri.F64.Err

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The correction of a double-double: `y + (e + e)` for `y = h + l`, `e = (h - y) + l`. -/
noncomputable def fixDD (m : Mode) (h l : Binary64) : Binary64 :=
  let y := ExecFloat.Binary.add h l m
  let e := ExecFloat.Binary.add (ExecFloat.Binary.sub h y m) l m
  ExecFloat.Binary.add y (ExecFloat.Binary.add e e m) m

/-- A rounding in any mode is a grid point. -/
theorem onGrid_roundAtM (m : Mode) (z : ℝ) : OnGrid (Model.roundAt fmt z m) :=
  (onGrid_iff _).1 (Model.genericFormat_roundAt fmt z m)

/-- Half a grid point from `2^-1000` up is a grid point. -/
private theorem onGrid_half {s : ℝ} (hs : OnGrid s) (h : (2 : ℝ) ^ (-1000 : ℤ) ≤ |s|) :
    OnGrid (s / 2) := by
  obtain ⟨M, e, rfl, hM, he⟩ := hs
  rcases eq_or_lt_of_le he with he | he
  · exfalso
    rw [← he, abs_mul, abs_of_pos (two_zpow_pos _)] at h
    have hM' : |(M : ℝ)| < 2 ^ 53 := by rw [← Int.cast_abs]; exact_mod_cast hM
    have := mul_lt_mul_of_pos_right hM' (two_zpow_pos (-1074))
    have e2 : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) < 2 ^ (-1000 : ℤ) := by
      rw [show (2 : ℝ) ^ 53 = 2 ^ (53 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  · refine ⟨M, e - 1, ?_, hM, by omega⟩
    rw [zpow_sub₀ (by norm_num), zpow_one]; ring

/-- The positive case of `f2s_first_onGrid`. -/
private theorem f2s_pos (m : Mode) {s t : ℝ} (hs : OnGrid s) (ht : OnGrid t) (hs0 : 0 < s)
    (hts : |t| ≤ s) (hsb : (2 : ℝ) ^ (-1000 : ℤ) ≤ s) :
    OnGrid (s - Model.roundAt fmt (s + t) m) := by
  have hst := abs_le.1 hts
  rcases le_or_gt 0 t with h0 | h0
  · have l1 : s ≤ Model.roundAt fmt (s + t) m := by
      have := Model.roundAt_mono fmt (show s ≤ s + t by linarith) m
      rwa [roundAtM_of_onGrid m hs] at this
    have l2 : Model.roundAt fmt (s + t) m ≤ 2 * s := by
      have := Model.roundAt_mono fmt (show s + t ≤ 2 * s by linarith) m
      rwa [roundAtM_of_onGrid m (onGrid_two_mul hs)] at this
    have := sterbenz hs (onGrid_roundAtM m (s + t)) (by linarith) l2
    rw [← this]; exact onGrid_roundAt _
  · by_cases hh : s / 2 ≤ s + t
    · have g2 := onGrid_half hs (by rw [abs_of_pos hs0]; exact hsb)
      have l1 : s / 2 ≤ Model.roundAt fmt (s + t) m := by
        have := Model.roundAt_mono fmt hh m
        rwa [roundAtM_of_onGrid m g2] at this
      have l2 : Model.roundAt fmt (s + t) m ≤ s := by
        have := Model.roundAt_mono fmt (show s + t ≤ s by linarith) m
        rwa [roundAtM_of_onGrid m hs] at this
      have := sterbenz hs (onGrid_roundAtM m (s + t)) (by linarith) (by linarith)
      rw [← this]; exact onGrid_roundAt _
    · have := sterbenz hs (onGrid_neg ht) (by linarith) (by linarith)
      rw [sub_neg_eq_add] at this
      have g : OnGrid (s + t) := by rw [← this]; exact onGrid_roundAt _
      rw [roundAtM_of_onGrid m g, show s - (s + t) = -t by ring]
      exact onGrid_neg ht

/-- **The first step of Fast2Sum in any mode**: `s - round(s + t)` is a grid point for grid
points with `|t| ≤ |s|` and `|s| ≥ 2^-1000`. -/
theorem f2s_first_onGrid (m : Mode) {s t : ℝ} (hs : OnGrid s) (ht : OnGrid t) (hts : |t| ≤ |s|)
    (hsb : (2 : ℝ) ^ (-1000 : ℤ) ≤ |s|) : OnGrid (s - Model.roundAt fmt (s + t) m) := by
  rcases lt_or_gt_of_ne (show s ≠ 0 by rintro rfl; simp at hsb; linarith [two_zpow_pos (-1000)])
    with hn | hp
  · rw [abs_of_neg hn] at hts hsb
    have := f2s_pos m.negate (onGrid_neg hs) (onGrid_neg ht) (by linarith) (by rwa [abs_neg]) hsb
    have e : Model.roundAt fmt (-s + -t) m.negate = -Model.roundAt fmt (s + t) m := by
      rw [show -s + -t = -(s + t) by ring, Model.roundAt_neg fmt (s + t) m.negate]
      cases m <;> rfl
    rw [e, show -s - -Model.roundAt fmt (s + t) m = -(s - Model.roundAt fmt (s + t) m) by ring]
      at this
    simpa using onGrid_neg this
  · rw [abs_of_pos hp] at hts hsb
    exact f2s_pos m hs ht hp hts hsb


/-! ## TwoProd -/

set_option maxRecDepth 20000 in
/-- A positive 106-bit multiple of `2^e` rounds in any mode with an error that is a grid point. -/
private theorem round_err_onGridM_pos (m : Mode) (N e : ℤ) (hN0 : 0 < N) (hN : N < 2 ^ 106)
    (he : -1074 ≤ e) :
    OnGrid (Model.roundAt fmt ((N : ℝ) * 2 ^ e) m - N * 2 ^ e) := by
  by_cases hs : N < 2 ^ 53
  · rw [roundAtM_of_onGrid m (onGrid_of_int N e (by rw [abs_of_pos hN0]; exact hs) he), sub_self]
    exact onGrid_zero
  push Not at hs
  have hv0 : (N : ℝ) * 2 ^ e ≠ 0 := mul_ne_zero (by exact_mod_cast hN0.ne') (two_zpow_pos e).ne'
  obtain ⟨E, h1, h2⟩ := exists_binade hv0
  have hz0 : 0 < (N : ℝ) * 2 ^ e := mul_pos (by exact_mod_cast hN0) (two_zpow_pos e)
  rw [abs_of_pos hz0] at h1 h2
  have e24 : ∀ k : ℤ, (2 : ℝ) ^ (e + k) = (2 : ℝ) ^ k * 2 ^ e := fun k => by
    rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_comm]
  have hEl : e + 53 ≤ E := by
    have : (2 : ℝ) ^ (e + 53) ≤ (N : ℝ) * 2 ^ e := by
      rw [e24]; apply mul_le_mul_of_nonneg_right _ (two_zpow_pos e).le
      rw [show (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 by norm_num]; exact_mod_cast hs
    by_contra hc
    have : (2 : ℝ) ^ (E + 1) ≤ 2 ^ (e + 53) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hEu : E < e + 106 := by
    have : (2 : ℝ) ^ E < 2 ^ (e + 106) := by
      refine lt_of_le_of_lt h1 ?_
      rw [e24]; apply mul_lt_mul_of_pos_right _ (two_zpow_pos e)
      rw [show (2 : ℝ) ^ (106 : ℤ) = 2 ^ 106 by norm_num]; exact_mod_cast hN
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
  -- `d = E - 52 - e ∈ [1, 53]`, `N = q·2^d + r`
  set d := E - 52 - e with hd
  have hd1 : 1 ≤ d := by omega
  have hd53 : d ≤ 53 := by omega
  set D : ℤ := 2 ^ d.toNat with hDd
  have hDpos : 0 < D := by positivity
  have hDR : (D : ℝ) * 2 ^ e = 2 ^ (E - 52) := by
    rw [hDd]; push_cast
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; omega
  set q := N / D
  have hqr : N = q * D + N % D := by
    exact (Int.ediv_mul_add_emod N D).symm
  have hr0 : 0 ≤ N % D := Int.emod_nonneg _ hDpos.ne'
  have hr1 : N % D < D := Int.emod_lt_of_pos _ hDpos
  -- `2^52 ≤ q < 2^53`
  have hE1 : (2 : ℝ) ^ E = 2 ^ 52 * ((D : ℝ) * 2 ^ e) := by
    rw [hDR, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hE2 : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * ((D : ℝ) * 2 ^ e) := by
    rw [hDR, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have hq52 : 2 ^ 52 * D ≤ N := by
    rw [hE1, ← mul_assoc] at h1
    have := le_of_mul_le_mul_right h1 (two_zpow_pos e)
    exact_mod_cast this
  have hq53 : N < 2 ^ 53 * D := by
    rw [hE2, ← mul_assoc] at h2
    have := lt_of_mul_lt_mul_right h2 (two_zpow_pos e).le
    exact_mod_cast this
  replace hq52 : 2 ^ 52 ≤ q := (Int.le_ediv_iff_mul_le hDpos).2 (by linarith)
  replace hq53 : q < 2 ^ 53 := (Int.ediv_lt_iff_lt_mul hDpos).2 (by linarith)
  -- the two multiples of `2^(E-52)` around `N·2^e`
  have hE52 : -1074 ≤ E - 52 := by omega
  have g0 : OnGrid ((q : ℝ) * 2 ^ (E - 52)) :=
    onGrid_of_int_le q _ (by rw [abs_of_pos (by omega)]; omega) hE52
  have g1 : OnGrid (((q + 1 : ℤ) : ℝ) * 2 ^ (E - 52)) :=
    onGrid_of_int_le (q + 1) _ (by rw [abs_of_pos (by omega)]; omega) hE52
  have hN' : (N : ℝ) * 2 ^ e = q * 2 ^ (E - 52) + ((N % D : ℤ) : ℝ) * 2 ^ e := by
    rw [← hDR]; conv_lhs => rw [hqr]
    push_cast; ring
  have hrR0 : (0 : ℝ) ≤ ((N % D : ℤ) : ℝ) * 2 ^ e :=
    mul_nonneg (by exact_mod_cast hr0) (two_zpow_pos e).le
  have hrR1 : ((N % D : ℤ) : ℝ) * 2 ^ e ≤ 2 ^ (E - 52) := by
    rw [← hDR]; apply mul_le_mul_of_nonneg_right _ (two_zpow_pos e).le
    exact_mod_cast hr1.le
  obtain ⟨b0, b1⟩ := roundAtM_between (z := (N : ℝ) * 2 ^ e) m g0 g1 (by linarith) (by push_cast; linarith)
  push_cast at b1
  set y := Model.roundAt fmt ((N : ℝ) * 2 ^ e) m
  -- `y` is a multiple of `2^(E-52)`
  have hyE : (2 : ℝ) ^ E ≤ |y| := by
    have : (2 : ℝ) ^ E ≤ (q : ℝ) * 2 ^ (E - 52) := by
      rw [hE1, hDR]
      apply mul_le_mul_of_nonneg_right _ (two_zpow_pos _).le
      exact_mod_cast hq52
    rw [abs_of_pos (by linarith [two_zpow_pos E])]; linarith
  obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_roundAtM m ((N : ℝ) * 2 ^ e)) E hyE
  have hk : y - N * 2 ^ e = ((n * D - N : ℤ) : ℝ) * 2 ^ e := by
    have hn' : y = n * 2 ^ (E - 52) := hn
    rw [hn', ← hDR]; push_cast; ring
  rw [hk]
  apply onGrid_of_int_le _ e _ he
  have hb : |y - N * 2 ^ e| ≤ 2 ^ (E - 52) := by
    rw [abs_le]; constructor <;> nlinarith [two_zpow_pos (E - 52)]
  rw [hk, abs_mul, abs_of_pos (two_zpow_pos e), ← hDR] at hb
  have h3 := le_of_mul_le_mul_right hb (two_zpow_pos e)
  have hD53 : (D : ℝ) ≤ 2 ^ 53 := by
    rw [hDd]; push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  rw [← Int.cast_abs] at h3
  have h4 : ((|n * D - N| : ℤ) : ℝ) ≤ 2 ^ 53 := h3.trans hD53
  exact_mod_cast h4

set_option maxRecDepth 20000 in
/-- **The error of a product, rounded in any mode, is a grid point** when the factors are not too
small: `2^Ea ≤ |a|`, `2^Eb ≤ |b|`, `Ea + Eb ≥ -968`. -/
theorem mul_err_onGridM (m : Mode) {a b : ℝ} (ha : OnGrid a) (hb : OnGrid b) {Ea Eb : ℤ}
    (hEa : (2 : ℝ) ^ Ea ≤ |a|) (hEb : (2 : ℝ) ^ Eb ≤ |b|) (hE : -968 ≤ Ea + Eb) :
    OnGrid (Model.roundAt fmt (a * b) m - a * b) := by
  have ha0 : a ≠ 0 := by intro h; rw [h, abs_zero] at hEa; linarith [two_zpow_pos Ea]
  have hb0 : b ≠ 0 := by intro h; rw [h, abs_zero] at hEb; linarith [two_zpow_pos Eb]
  obtain ⟨A, hA1, hA2⟩ := exists_binade ha0
  obtain ⟨B, hB1, hB2⟩ := exists_binade hb0
  have hAa : Ea ≤ A := by
    by_contra h
    have : (2 : ℝ) ^ (A + 1) ≤ 2 ^ Ea := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  have hBb : Eb ≤ B := by
    by_contra h
    have : (2 : ℝ) ^ (B + 1) ≤ 2 ^ Eb := zpow_le_zpow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨na, hna⟩ := exists_int_of_le ha A hA1
  obtain ⟨nb, hnb⟩ := exists_int_of_le hb B hB1
  have hbound : ∀ {v : ℝ} {n : ℤ} {E : ℤ}, v = n * 2 ^ (E - 52) → |v| < 2 ^ (E + 1) →
      |n| < 2 ^ 53 := by
    intro v n E hv h2
    rw [hv, abs_mul, abs_of_pos (two_zpow_pos _)] at h2
    have : (2 : ℝ) ^ (E + 1) = 2 ^ 53 * 2 ^ (E - 52) := by
      rw [← zpow_natCast, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; push_cast; ring
    rw [this] at h2
    have := lt_of_mul_lt_mul_right h2 (two_zpow_pos _).le
    rw [← Int.cast_abs] at this; exact_mod_cast this
  have hna' := hbound hna hA2
  have hnb' := hbound hnb hB2
  have hN : |na * nb| < 2 ^ 106 := by
    rw [abs_mul]
    calc |na| * |nb| < 2 ^ 53 * 2 ^ 53 := by
          apply mul_lt_mul'' hna' hnb' (abs_nonneg _) (abs_nonneg _)
      _ = 2 ^ 106 := by norm_num
  have hN0 : na * nb ≠ 0 := by
    intro h
    have h' : (na : ℝ) * nb = 0 := by exact_mod_cast h
    have : a * b = 0 := by
      rw [hna, hnb]; linear_combination (2 ^ (A - 52) * 2 ^ (B - 52) : ℝ) * h'
    exact mul_ne_zero ha0 hb0 this
  have hprod : a * b = ((na * nb : ℤ) : ℝ) * 2 ^ (A - 52 + (B - 52)) := by
    rw [hna, hnb, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]; push_cast; ring
  rw [hprod]
  have he : -1074 ≤ A - 52 + (B - 52) := by omega
  rcases lt_or_gt_of_ne hN0 with hn | hp
  · have := round_err_onGridM_pos m.negate (-(na * nb)) _ (by omega) (by rw [abs_lt] at hN; omega) he
    have e : Model.roundAt fmt (((-(na * nb) : ℤ) : ℝ) * 2 ^ (A - 52 + (B - 52))) m.negate =
        -Model.roundAt fmt (((na * nb : ℤ) : ℝ) * 2 ^ (A - 52 + (B - 52))) m := by
      rw [show (((-(na * nb) : ℤ) : ℝ) * 2 ^ (A - 52 + (B - 52))) =
        -(((na * nb : ℤ) : ℝ) * 2 ^ (A - 52 + (B - 52))) by push_cast; ring,
        Model.roundAt_neg fmt _ m.negate]
      cases m <;> rfl
    rw [e] at this
    have := onGrid_neg this
    convert this using 1; push_cast; ring
  · exact round_err_onGridM_pos m _ _ hp (by rw [abs_lt] at hN; omega) he

theorem fmaM_val {a b c : Binary64} (m : Mode) (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      val (ExecFloat.Binary.fma a b c m) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

private theorem big1000 : (2 : ℝ) ^ (1000 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
  rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1000 : ℤ) * 2 ^ (23 : ℤ) by
    rw [← zpow_add₀ (by norm_num)]; norm_num]
  exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le

set_option maxRecDepth 8000 in
/-- **TwoProd in any mode**: `fma(a, b, -RM(a·b))` is the error of the product, exactly, for a
product of at most `2^1000`, zero or with both factors at least `2^-60`. -/
theorem twoProdM' (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (hab : |val a * val b| ≤ 2 ^ (1000 : ℤ))
    (h0 : val a * val b = 0 ∨ (1 / 2 ^ 60 ≤ |val a| ∧ 1 / 2 ^ 60 ≤ |val b|)) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      Fin64 (ExecFloat.Binary.fma a b (-(ExecFloat.Binary.mul a b m)) m) ∧
      val (ExecFloat.Binary.fma a b (-(ExecFloat.Binary.mul a b m)) m) =
        val a * val b - val (ExecFloat.Binary.mul a b m) := by
  have hbig := big1000
  have hP : (0 : ℝ) < 2 ^ (1000 : ℤ) := two_zpow_pos _
  obtain ⟨hf, hv⟩ := mulM_spec m fa fb (by linarith only [hab, hbig, hP])
  set p := ExecFloat.Binary.mul a b m
  have hn := val_neg hf
  have herr := roundAtM_err m (val a * val b)
  rw [← hv] at herr
  have hR : |val p| ≤ 2 * 2 ^ (1000 : ℤ) + 1 := by
    have := abs_le_of_sub herr
    have : 2 * u * |val a * val b| + 2 * η ≤ 2 ^ (1000 : ℤ) + 1 := by
      have := η_le; rw [u_eq]; nlinarith [abs_nonneg (val a * val b)]
    linarith
  have hg : OnGrid (val a * val b + val (-p)) := by
    rw [hn, hv, ← sub_eq_add_neg]
    rcases h0 with h0 | ⟨ha, hb⟩
    · rw [h0, roundAtM_of_onGrid m onGrid_zero, sub_zero]; exact onGrid_zero
    · have := mul_err_onGridM m (onGrid_val fa) (onGrid_val fb) (Ea := -60) (Eb := -60)
        (by rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact ha)
        (by rw [show (2 : ℝ) ^ (-60 : ℤ) = 1 / 2 ^ 60 by norm_num]; exact hb) (by norm_num)
      have := onGrid_neg this
      rwa [neg_sub] at this
  obtain ⟨hff, hfv⟩ := fmaM_val m fa fb (neg_fin hf) (by
    rw [hn, ← sub_eq_add_neg]
    have := abs_sub (val a * val b) (val p)
    have h1 : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
    linarith only [hab, hR, this, hbig, h1])
  refine ⟨hf, hff, ?_⟩
  rw [hfv, roundAtM_of_onGrid m hg, hn]; ring

set_option maxRecDepth 8000 in
/-- **TwoProd in any mode**: `fma(a, b, -RM(a·b))` is the error of the product, exactly, for a
product of at most `4`, zero or with both factors at least `2^-60`. -/
theorem twoProdM (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (hab : |val a * val b| ≤ 4)
    (h0 : val a * val b = 0 ∨ (1 / 2 ^ 60 ≤ |val a| ∧ 1 / 2 ^ 60 ≤ |val b|)) :
    Fin64 (ExecFloat.Binary.mul a b m) ∧
      Fin64 (ExecFloat.Binary.fma a b (-(ExecFloat.Binary.mul a b m)) m) ∧
      val (ExecFloat.Binary.fma a b (-(ExecFloat.Binary.mul a b m)) m) =
        val a * val b - val (ExecFloat.Binary.mul a b m) :=
  twoProdM' m fa fb (hab.trans (by norm_num)) h0

private theorem two_eta_le' {t : ℝ} (ht : (2 : ℝ) ^ (-1000 : ℤ) ≤ t) : 2 * η ≤ t / 2 ^ 70 := by
  have : 2 * η = 2 ^ (-1000 : ℤ) / 2 ^ 74 := by
    unfold η
    rw [show (2 : ℝ) ^ (-1000 : ℤ) = 2 ^ (-1075 : ℤ) * 2 ^ (75 : ℤ) by
      rw [← zpow_add₀ (by norm_num)]; norm_num]
    norm_num
  rw [this]
  have h0 : (0 : ℝ) < 2 ^ (-1000 : ℤ) := two_zpow_pos _
  have : (2 : ℝ) ^ (-1000 : ℤ) / 2 ^ 74 ≤ 2 ^ (-1000 : ℤ) / 2 ^ 70 :=
    div_le_div_of_nonneg_left h0.le (by norm_num) (by norm_num)
  exact this.trans (div_le_div_of_nonneg_right ht (by norm_num))

/-- Sterbenz around `u`: `v` within `|u|/2` of `u`. -/
private theorem sterbenz_abs {u v : ℝ} (hu : OnGrid u) (hv : OnGrid v) (h : |v - u| ≤ |u| / 2) :
    OnGrid (u - v) := by
  have h' := abs_le.1 h
  rcases le_or_gt 0 u with h0 | h0
  · rw [abs_of_nonneg h0] at h'
    have := sterbenz hu hv (by linarith only [h'.1]) (by linarith only [h'.2, h0])
    rw [← this]; exact onGrid_roundAt _
  · rw [abs_of_neg h0] at h'
    have := sterbenz (onGrid_neg hu) (onGrid_neg hv) (by linarith only [h'.2])
      (by linarith only [h'.1, h0])
    rw [show -u - -v = -(u - v) by ring] at this
    have g : OnGrid (-(u - v)) := by rw [← this]; exact onGrid_roundAt _
    simpa using onGrid_neg g

/-- **The correction of a double-double** computes `fixR m (h + l)`, for `|l| ≤ |h|/4` and `h`
between `2^-1000` and `2^1000` in magnitude. -/
theorem fixDD_val (m : Mode) {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l)
    (hh1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h|) (hh2 : |val h| ≤ 2 ^ (1000 : ℤ))
    (hl : |val l| ≤ |val h| / 4) :
    Fin64 (fixDD m h l) ∧ val (fixDD m h l) = fixR m (val h + val l) := by
  set H := val h
  set V := H + val l with hVd
  have hH0 : 0 < |H| := lt_of_lt_of_le (two_zpow_pos _) hh1
  have hbig := big1000
  have hη := two_eta_le' hh1
  have hVH : |V - H| ≤ |H| / 4 := by rw [hVd, add_sub_cancel_left]; exact hl
  have hVa : |V| ≤ 5 / 4 * |H| := by
    have := abs_add_le H (val l); rw [← hVd] at this; linarith only [this, hl]
  obtain ⟨fy, vy⟩ := addM_spec m fh fl (hVa.trans (by linarith only [hh2, hbig, hH0]))
  set y := ExecFloat.Binary.add h l m
  have hyV : |val y - V| ≤ |H| / 2 ^ 49 := by
    have he := roundAtM_err m V
    rw [← vy, u_val] at he
    have := mul_le_mul_of_nonneg_left hVa (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    linarith only [he, this, hη, hH0]
  -- d = h - y, exactly
  have hg : OnGrid (H - val y) := sterbenz_abs (onGrid_val fh) (onGrid_val fy) (by
    have := abs_sub_le (val y) V H; linarith only [this, hyV, hVH, hH0])
  have hHy : |H - val y| ≤ |H| := by
    have := abs_sub_le H V (val y)
    rw [abs_sub_comm H V, abs_sub_comm V (val y)] at this
    linarith only [this, hyV, hVH, hH0]
  obtain ⟨fd, vd⟩ := subM_exact m fh fy (by
    rw [show H - val y = H - val y from rfl]; linarith only [hHy, hh2, hbig, hH0]) hg
  set d := ExecFloat.Binary.sub h y m
  have hVy : |V - val y| ≤ |H| / 2 ^ 49 := by rw [abs_sub_comm]; exact hyV
  have hdl : val d + val l = V - val y := by rw [vd, hVd]; ring
  obtain ⟨fe, ve⟩ := addM_spec m fd fl (by
    rw [hdl]; linarith only [hVy, hh2, hbig, hH0])
  rw [hdl] at ve
  set e := ExecFloat.Binary.add d l m
  have hea : |val e| ≤ |H| / 2 ^ 47 := by
    have he := roundAtM_err m (V - val y)
    rw [← ve, u_val] at he
    have := abs_le_of_sub he
    have h2 := mul_le_mul_of_nonneg_left hVy (by norm_num : (0 : ℝ) ≤ 2 * (1 / 2 ^ 53))
    linarith only [this, h2, hη, hVy, hH0]
  obtain ⟨fee, vee⟩ := addM_exact m fe fe (by
    have := abs_add_le (val e) (val e); linarith only [this, hea, hh2, hbig, hH0])
    (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fe))
  set ee := ExecFloat.Binary.add e e m
  have hya : |val y| ≤ 2 * |H| := by
    have := abs_sub_abs_le_abs_sub (val y) V; linarith only [this, hyV, hVa, hH0]
  obtain ⟨fr, vr⟩ := addM_spec m fy fee (by
    rw [vee]
    have := abs_add_le (val y) (val e + val e)
    have := abs_add_le (val e) (val e)
    linarith only [this, ‹|val y + (val e + val e)| ≤ |val y| + |val e + val e|›, hya, hea, hh2,
      hbig, hH0])
  refine ⟨fr, ?_⟩
  change val (ExecFloat.Binary.add y ee m) = _
  rw [vr, vee, ve, vy, ← two_mul]
  rfl

/-- **A double-double close to `v` ends faithful**: `h + l` within `(2^-54 - 2^-60)·|v|` of `v`,
`|v| ≥ 2^-1000`, in round-down, round-up and round-toward-zero. -/
theorem fixDD_faithful {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h l : Binary64}
    (fh : Fin64 h) (fl : Fin64 l) (hh1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val h|)
    (hh2 : |val h| ≤ 2 ^ (1000 : ℤ)) (hl : |val l| ≤ |val h| / 4) {v : ℝ}
    (hv : (2 : ℝ) ^ (-1000 : ℤ) ≤ |v|) (hV : |val h + val l - v| ≤ (1 / 2 ^ 54 - 1 / 2 ^ 60) * |v|) :
    Fin64 (fixDD m h l) ∧ |val (fixDD m h l) - v| ≤ ulp v := by
  obtain ⟨f, e⟩ := fixDD_val m fh fl hh1 hh2 hl
  exact ⟨f, by rw [e]; exact fixR_faithful hm hv hV⟩

/-- `fixDD` of two zeros is zero. -/
theorem fixDD_zero (m : Mode) {h l : Binary64} (fh : Fin64 h) (fl : Fin64 l)
    (h0 : val h = 0) (l0 : val l = 0) : Fin64 (fixDD m h l) ∧ val (fixDD m h l) = 0 := by
  have b : ∀ {a b : Binary64}, val a = 0 → val b = 0 → |val a + val b| ≤ 2 ^ (1023 : ℤ) :=
    fun ha hb => by rw [ha, hb, add_zero, abs_zero]; positivity
  have b' : ∀ {a b : Binary64}, val a = 0 → val b = 0 → |val a - val b| ≤ 2 ^ (1023 : ℤ) :=
    fun ha hb => by rw [ha, hb, sub_zero, abs_zero]; positivity
  have g : ∀ {a b : Binary64}, val a = 0 → val b = 0 → OnGrid (val a + val b) :=
    fun ha hb => by rw [ha, hb, add_zero]; exact onGrid_zero
  have g' : ∀ {a b : Binary64}, val a = 0 → val b = 0 → OnGrid (val a - val b) :=
    fun ha hb => by rw [ha, hb, sub_zero]; exact onGrid_zero
  obtain ⟨fy, vy⟩ := addM_exact m fh fl (b h0 l0) (g h0 l0)
  rw [h0, l0, add_zero] at vy
  obtain ⟨fd, vd⟩ := subM_exact m fh fy (b' h0 vy) (g' h0 vy)
  rw [h0, vy, sub_zero] at vd
  obtain ⟨fe, ve⟩ := addM_exact m fd fl (b vd l0) (g vd l0)
  rw [vd, l0, add_zero] at ve
  obtain ⟨fee, vee⟩ := addM_exact m fe fe (b ve ve) (g ve ve)
  rw [ve, add_zero] at vee
  obtain ⟨fr, vr⟩ := addM_exact m fy fee (b vy vee) (g vy vee)
  rw [vy, vee, add_zero] at vr
  exact ⟨fr, vr⟩

end Mathri.F64
