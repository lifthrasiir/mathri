/-
The reduction of the binary32 `tgamma` kernel in any rounding mode `m` (`Mathri.Tgamma.redT`,
`redKO`): for a finite binary32 `x` with `2^-18 ≤ |x|` and `-42.5 ≤ x < 36`, with `Y = x - 5/2`
and `k = ⌊Y⌋`:

    y0 = z - 5/2        exact: `x` is a multiple of `2^-41` below 64
    s = y0 + 1.5·2^52   `1.5·2^52 + i` with `i` the integer `⌊Y⌋` or `⌊Y⌋ + 1`
    s - 1.5·2^52        exactly `i`; the low word of `s` is `i` modulo `2^32`
    d = y0 - i          exact, `-1 < d < 1`
    d < 0:  t = d + 1/2, i = k + 1;   d ≥ 0:  t = d - 1/2, i = k      both exact

so that `t = x - k - 3` and `redKO` is `k + 64`.
-/
module

public import Mathri.Tgamma.F32.Fn
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

theorem w25_spec : Fin64 (f64w w25) ∧ val (f64w w25) = 5 / 2 := by
  have := of_decodes (w := w25) (q := 5 / 2) (by decide +kernel)
  refine ⟨this.1, ?_⟩; rw [this.2]; push_cast; norm_num

theorem wSH_spec : Fin64 (f64w wSH) ∧ val (f64w wSH) = 6755399441055744 := by
  have := of_decodes (w := wSH) (q := 6755399441055744) (by decide +kernel)
  exact_mod_cast this

theorem wHalf_spec : Fin64 (f64w wHalf) ∧ val (f64w wHalf) = 1 / 2 := by
  have := of_decodes (w := wHalf) (q := 1 / 2) (by decide +kernel)
  refine ⟨this.1, ?_⟩; rw [this.2]; push_cast; norm_num

theorem wZero_spec : Fin64 (f64w wZero) ∧ val (f64w wZero) = 0 := by
  have := of_decodes (w := wZero) (q := 0) (by decide +kernel)
  exact_mod_cast this

private theorem big (v : ℝ) (h : |v| ≤ 2 ^ 60) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (by rw [show (2 : ℝ) ^ (1023 : ℤ) = 2 ^ (1023 : ℕ) by norm_cast]; norm_num)

/-- A binary32 of magnitude at least `2^-18` is a multiple of `2^-41`. -/
theorem mult41 {x : Binary32} (hx : F32.Fin32 x) (h : 1 / 2 ^ 18 ≤ |F32.val x|) :
    ∃ n : ℤ, F32.val x = n * 2 ^ (-41 : ℤ) := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) (-18) (by
    rw [show (2 : ℝ) ^ (-18 : ℤ) = 1 / 2 ^ 18 by norm_num]; exact h)
  exact ⟨n, by rw [hn]; norm_num⟩

set_option maxHeartbeats 1000000 in
/-- **The reduction in any mode.** -/
theorem red_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hsm : 1 / 2 ^ 18 ≤ |F32.val x|)
    (hlo : -85 / 2 ≤ F32.val x) (hhi : F32.val x < 36) :
    ∃ k : ℤ, (k : ℝ) ≤ F32.val x - 5 / 2 ∧ F32.val x - 5 / 2 < k + 1 ∧ -45 ≤ k ∧ k ≤ 33 ∧
      Fin64 (redT m (extM m x)) ∧ val (redT m (extM m x)) = F32.val x - k - 3 ∧
      (redKO m (extM m x)).toNat = (k + 64).toNat := by
  set X := F32.val x with hXd
  obtain ⟨hzf, hzv⟩ := extM_spec m hx
  rw [← hXd] at hzv
  set z := extM m x with hzd
  obtain ⟨h25f, h25v⟩ := w25_spec
  obtain ⟨hSf, hSv⟩ := wSH_spec
  obtain ⟨hHf, hHv⟩ := wHalf_spec
  obtain ⟨h0f, h0v⟩ := wZero_spec
  obtain ⟨n, hn⟩ := mult41 hx hsm
  rw [← hXd] at hn
  have h41 : (2 : ℝ) ^ (-41 : ℤ) = 1 / 2199023255552 := by norm_num
  have hnlo : (-2 ^ 47 : ℤ) < n := by
    have : (-2 ^ 47 : ℝ) < n := by rw [hn, h41] at hlo; linarith only [hlo]
    exact_mod_cast this
  have hnhi : n < (2 ^ 47 : ℤ) := by
    have : (n : ℝ) < 2 ^ 47 := by rw [hn, h41] at hhi; linarith only [hhi]
    exact_mod_cast this
  -- y0 = X - 5/2, exact
  have hY : val z - val (f64w w25) = ((n - 5 * 2 ^ 40 : ℤ) : ℝ) * 2 ^ (-41 : ℤ) := by
    rw [hzv, h25v, hn]; push_cast; rw [h41]; ring
  obtain ⟨hy0f, hy0v⟩ := subM_exact m hzf h25f (big _ (by
      rw [hzv, h25v, abs_le]; constructor <;> linarith only [hlo, hhi]))
    (by rw [hY]; exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
  rw [hzv, h25v] at hy0v
  have hy0f' : Fin64 (redY0 m z) := hy0f
  have hy0v' : val (redY0 m z) = X - 5 / 2 := hy0v
  clear hy0f hy0v
  set Y := X - 5 / 2 with hYd
  -- s = y0 + SH lies between SH + ⌊Y⌋ and SH + ⌊Y⌋ + 1
  set k : ℤ := ⌊Y⌋ with hkd
  have hk1 : (k : ℝ) ≤ Y := Int.floor_le _
  have hk2 : Y < k + 1 := Int.lt_floor_add_one _
  have hklo : -45 ≤ k := by
    have : (-46 : ℝ) < k := by linarith only [hlo, hYd, hk2]
    have : (-46 : ℤ) < k := by exact_mod_cast this
    omega
  have hkhi : k ≤ 33 := by
    have : (k : ℝ) < 34 := by linarith only [hhi, hYd, hk1]
    have : k < 34 := by exact_mod_cast this
    omega
  have hg0 : OnGrid (6755399441055744 + (k : ℝ)) := by
    have := onGrid_int (6755399441055744 + k) (by rw [abs_lt]; constructor <;> omega)
    push_cast at this; exact this
  have hg1 : OnGrid (6755399441055744 + ((k + 1 : ℤ) : ℝ)) := by
    have := onGrid_int (6755399441055744 + (k + 1)) (by rw [abs_lt]; constructor <;> omega)
    push_cast at this ⊢; exact this
  have hsum : |val (redY0 m z) + val (f64w wSH)| ≤ 2 ^ (1023 : ℤ) :=
    big _ (by rw [hy0v', hSv, abs_le]; constructor <;> linarith only [hlo, hYd, hhi])
  have hsf : Fin64 (redS m z) := (addM_spec m hy0f' hSf hsum).1
  have hsv' : val (redS m z) = Model.roundAt fmt (Y + 6755399441055744) m := by
    have := (addM_spec m hy0f' hSf hsum).2
    rw [hy0v', hSv] at this; exact this
  obtain ⟨hb0, hb1⟩ := roundAtM_between m hg0 hg1 (z := Y + 6755399441055744) (by linarith only [hk1])
    (by push_cast; linarith only [hk2])
  rw [← hsv'] at hb0 hb1
  have hsbig : (2 : ℝ) ^ (52 : ℤ) ≤ |val (redS m z)| := by
    rw [abs_of_nonneg (by linarith only [hlo, hYd, hk2, hb0]), show (2 : ℝ) ^ (52 : ℤ) = 4503599627370496 by norm_num]
    have : (-45 : ℝ) ≤ k := by exact_mod_cast hklo
    linarith only [hb0, this]
  obtain ⟨i', hi'⟩ := exists_int_of_le (onGrid_val hsf) 52 hsbig
  rw [show (52 : ℤ) - 52 = 0 by norm_num, zpow_zero, mul_one] at hi'
  set i : ℤ := i' - 6755399441055744 with hid
  have hsi : val (redS m z) = 6755399441055744 + i := by rw [hi', hid]; push_cast; ring
  have hik : k ≤ i ∧ i ≤ k + 1 := by
    rw [hsi] at hb0 hb1
    push_cast at hb1
    constructor
    · have : (k : ℝ) ≤ i := by linarith only [hb0]
      exact_mod_cast this
    · have : (i : ℝ) ≤ k + 1 := by linarith only [hb1]
      exact_mod_cast this
  -- s - SH = i, exact
  have hSS := subM_exact m hsf hSf (big _ (by
      rw [hsi, hSv, show (6755399441055744 : ℝ) + i - 6755399441055744 = i by ring, abs_le]
      have : (-45 : ℝ) ≤ i := by exact_mod_cast (show (-45 : ℤ) ≤ i by omega)
      have : (i : ℝ) ≤ 34 := by exact_mod_cast (show i ≤ 34 by omega)
      constructor <;> linarith))
    (by rw [hsi, hSv, show (6755399441055744 : ℝ) + i - 6755399441055744 = i by ring]
        exact onGrid_int i (by rw [abs_lt]; constructor <;> omega))
  have hif : Fin64 (sub64M m (redS m z) (f64w wSH)) := hSS.1
  have hiv : val (sub64M m (redS m z) (f64w wSH)) = i := by
    rw [hSS.2, hsi, hSv]; ring
  clear hSS
  -- d = y0 - i, exact
  have hYi : val (redY0 m z) - val (sub64M m (redS m z) (f64w wSH)) =
      ((n - 5 * 2 ^ 40 - i * 2 ^ 41 : ℤ) : ℝ) * 2 ^ (-41 : ℤ) := by
    rw [hy0v', hiv, hYd, hn]; push_cast; rw [h41]; ring
  have hstrict : i = k + 1 → (k : ℝ) < Y := by
    intro hik1
    rcases hk1.lt_or_eq with h | h
    · exact h
    · exfalso
      have hs : val (redS m z) = 6755399441055744 + k := by
        rw [hsv', ← h, add_comm]; exact roundAtM_of_onGrid m hg0
      rw [hsi, hik1] at hs; push_cast at hs; linarith only [hs]
  have hdi : -1 < Y - i ∧ Y - i < 1 := by
    have : (k : ℝ) ≤ i := by exact_mod_cast hik.1
    have : (i : ℝ) ≤ k + 1 := by exact_mod_cast hik.2
    constructor
    · rcases (show i = k ∨ i = k + 1 by omega) with h | h
      · rw [h]; linarith only [hk1]
      · have := hstrict h; rw [h]; push_cast; linarith only [this]
    · linarith
  have hDD := subM_exact m hy0f' hif (big _ (by
      rw [hy0v', hiv, abs_le]; constructor <;> linarith only [hdi]))
    (by rw [hYi]; exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
  have hdf' : Fin64 (redD m z) := hDD.1
  have hdv' : val (redD m z) = Y - i := by
    have := hDD.2; rw [hy0v', hiv] at this; exact this
  clear hDD
  -- the word of s
  have hbits := toNatBits_int (redS m z) hsf (6755399441055744 + i) (by rw [hsi]; push_cast; ring)
    (by omega) (by omega)
  have hkw : (redKW m z).toNat = ((2251799813685248 + i) % 4294967296).toNat := by
    unfold redKW
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    have h1 : (ExecFloat.Binary.toNatBits (redS m z) : ℤ) % 4294967296 =
        ((ExecFloat.Binary.toNatBits (redS m z) : ℤ) % 4503599627370496) % 4294967296 := by
      rw [Int.emod_emod_of_dvd _ (by norm_num)]
    rw [hbits] at h1
    have h2 : ExecFloat.Binary.toNatBits (redS m z) % 2 ^ 64 % 2 ^ 32 =
        ExecFloat.Binary.toNatBits (redS m z) % 4294967296 := by
      rw [Nat.mod_mod_of_dvd _ (by norm_num)]; norm_num
    rw [h2]
    have h3 : ((ExecFloat.Binary.toNatBits (redS m z) % 4294967296 : ℕ) : ℤ) =
        (6755399441055744 + i - 4503599627370496) % 4294967296 := by push_cast; exact h1
    omega
  refine ⟨k, hk1, hk2, hklo, hkhi, ?_⟩
  by_cases hneg : Y - i < 0
  · -- i = k + 1
    have hik' : i = k + 1 := by
      have : (i : ℝ) > k := by linarith only [hk1, hneg]
      have : i > k := by exact_mod_cast this
      omega
    have hlt : redD m z < f64w wZero := (lt_iff hdf' h0f).2 (by rw [hdv', h0v]; exact hneg)
    have ht : val (redD m z) + val (f64w wHalf) = ((n - 5 * 2 ^ 40 - i * 2 ^ 41 + 2 ^ 40 : ℤ) : ℝ) *
        2 ^ (-41 : ℤ) := by
      rw [hdv', hHv, hYd, hn]; push_cast; rw [h41]; ring
    obtain ⟨htf, htv⟩ := addM_exact m hdf' hHf (big _ (by
        rw [hdv', hHv, abs_le]; constructor <;> linarith only [hdi, hneg]))
      (by rw [ht]; exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
    refine ⟨?_, ?_, ?_⟩
    · unfold redT; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt)]; exact htf
    · unfold redT; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), htv, hdv', hHv, hik']; push_cast; ring
    · unfold redKO; rw [ite_eq_left_of_eq_true _ _ (eq_true hlt), BitVec.toNat_add, hkw]
      simp only [BitVec.toNat_ofNat]
      rw [hik']; omega
  · have hik' : i = k := by
      have : (i : ℝ) ≤ Y := by linarith only [hneg]
      have : (i : ℝ) < k + 1 := by linarith only [hk2, this]
      have : i < k + 1 := by exact_mod_cast this
      omega
    have hnlt : ¬ redD m z < f64w wZero := by
      rw [lt_iff hdf' h0f, hdv', h0v]; exact hneg
    have ht : val (redD m z) - val (f64w wHalf) = ((n - 5 * 2 ^ 40 - i * 2 ^ 41 - 2 ^ 40 : ℤ) : ℝ) *
        2 ^ (-41 : ℤ) := by
      rw [hdv', hHv, hYd, hn]; push_cast; rw [h41]; ring
    obtain ⟨htf, htv⟩ := subM_exact m hdf' hHf (big _ (by
        rw [hdv', hHv, abs_le]; constructor <;> linarith only [hneg, hdi]))
      (by rw [ht]; exact onGrid_of_int _ _ (by rw [abs_lt]; constructor <;> omega) (by norm_num))
    refine ⟨?_, ?_, ?_⟩
    · unfold redT; rw [ite_eq_right_of_eq_false _ _ (eq_false hnlt)]; exact htf
    · unfold redT; rw [ite_eq_right_of_eq_false _ _ (eq_false hnlt), htv, hdv', hHv, hik']; ring
    · unfold redKO; rw [ite_eq_right_of_eq_false _ _ (eq_false hnlt), BitVec.toNat_add, hkw]
      simp only [BitVec.toNat_ofNat]
      rw [hik']; omega

end Mathri.Tgamma
