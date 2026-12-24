/-
**Dekker's product of a tiny factor**: for `|a| ≤ 2^-484` and `|b| ≤ 2`, `dkP a b RN(ab)` is
within `8·2^-1075` of `ab - RN(ab)` (`dkP_tiny`). `dkP_spec` is exact only for both factors at
least `2^-484`, `dkP_near` bounds the error by `2^-300`; this one keeps a relative bound on the
double-double product of a tiny `zh` in `Mathri.Log2.ddLog2N` (`ddl_prodN`). Measured: at most
`3·2^-1075` over 2·10^7 random `a ∈ [2^-1074, 2^-484]`, `b ∈ [1/4, 2]`.
-/
module

public import Mathri.F64.TwoProd
import all Mathri.F64.TwoProd
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.EFT

@[expose] public section

namespace Mathri.F64

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem tk_rn_small {z : ℝ} (hz : |z| < 2 ^ (-1021 : ℤ)) :
    |Model.roundAt fmt z - z| ≤ 2 * η := by
  set s : ℝ := 2 ^ (-1074 : ℤ) with hs
  have hs0 : 0 < s := two_zpow_pos _
  have h53 : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ 53 * s := by
    rw [hs, ← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
  have hη : s = 2 * η := by
    show s = 2 * (2 : ℝ) ^ (-1075 : ℤ)
    rw [hs, show (-1074 : ℤ) = 1 + -1075 by norm_num, zpow_add₀ two_ne_zero, zpow_one]
  set n := ⌊z / s⌋ with hn
  have l1 : (n : ℝ) * s ≤ z := (le_div_iff₀ hs0).1 (Int.floor_le _)
  have l2 : z < ((n : ℝ) + 1) * s := (div_lt_iff₀ hs0).1 (Int.lt_floor_add_one _)
  obtain ⟨z1, z2⟩ := abs_lt.1 hz
  rw [h53] at z1 z2
  have b1 : -(2 ^ 53 : ℤ) ≤ n := by
    rw [hn, Int.le_floor, le_div_iff₀ hs0]; push_cast; linarith only [z1]
  have b2 : n < 2 ^ 53 := by
    rw [hn, Int.floor_lt, div_lt_iff₀ hs0]; push_cast; linarith only [z2]
  have g1 : OnGrid ((n : ℝ) * s) :=
    onGrid_of_int_le n (-1074) (abs_le.2 ⟨b1, by omega⟩) le_rfl
  have g2 : OnGrid (((n + 1 : ℤ) : ℝ) * s) :=
    onGrid_of_int_le (n + 1) (-1074) (abs_le.2 ⟨by omega, by omega⟩) le_rfl
  push_cast at g2
  have m1 := Model.roundAt_mono fmt l1
  have m2 := Model.roundAt_mono fmt l2.le
  rw [roundAt_of_onGrid g1] at m1
  rw [roundAt_of_onGrid g2] at m2
  rw [abs_le]
  constructor <;> linarith only [l1, l2, m1, m2, hη]

private theorem tk_int {x : Binary64} (fx : Fin64 x) : ∃ n : ℤ, val x = n * 2 ^ (-1074 : ℤ) := by
  obtain ⟨m, e, h, -, he⟩ := onGrid_val fx
  refine ⟨m * 2 ^ (e + 1074).toNat, ?_⟩
  rw [h]; push_cast
  rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ two_ne_zero]
  congr 2; omega

private theorem tk_grid {n : ℤ} (h : |(n : ℝ) * 2 ^ (-1074 : ℤ)| ≤ 2 ^ (-1021 : ℤ)) :
    OnGrid ((n : ℝ) * 2 ^ (-1074 : ℤ)) := by
  refine onGrid_of_int_le n (-1074) ?_ le_rfl
  have e : (2 : ℝ) ^ (-1021 : ℤ) = 2 ^ 53 * 2 ^ (-1074 : ℤ) := by
    rw [← zpow_natCast, ← zpow_add₀ two_ne_zero]; norm_num
  rw [e, abs_mul, abs_of_pos (two_zpow_pos (-1074))] at h
  have := le_of_mul_le_mul_right h (two_zpow_pos (-1074))
  exact_mod_cast this

private theorem tk_fin {v : ℝ} (h : |v| ≤ 2 ^ (-1021 : ℤ)) : |v| ≤ 2 ^ (1023 : ℤ) :=
  h.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))

/-- A sum of at most `2^-1021` is exact. -/
private theorem tk_add {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (h : |val x + val y| ≤ 2 ^ (-1021 : ℤ)) : Fin64 (x + y) ∧ val (x + y) = val x + val y := by
  obtain ⟨n, hn⟩ := tk_int fx
  obtain ⟨k, hk⟩ := tk_int fy
  have e : val x + val y = ((n + k : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) := by rw [hn, hk]; push_cast; ring
  have f := add_fin fx fy (tk_fin h)
  exact ⟨f, add_exact f (by rw [e] at h ⊢; exact tk_grid h)⟩

private theorem tk_sub {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (h : |val x - val y| ≤ 2 ^ (-1021 : ℤ)) : Fin64 (x - y) ∧ val (x - y) = val x - val y := by
  obtain ⟨n, hn⟩ := tk_int fx
  obtain ⟨k, hk⟩ := tk_int fy
  have e : val x - val y = ((n - k : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) := by rw [hn, hk]; push_cast; ring
  have f := sub_fin fx fy (tk_fin h)
  exact ⟨f, sub_exact f (by rw [e] at h ⊢; exact tk_grid h)⟩

/-- A product `N·2^e` with `|N| ≤ 2^52` is rounded with an error of at most `2η`. -/
private theorem tk_prod {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (n e : ℤ)
    (hv : val x * val y = n * 2 ^ e) (hn : |n| ≤ 2 ^ 52) (he : e ≤ 900) :
    Fin64 (x * y) ∧ |val (x * y) - val x * val y| ≤ 2 * η ∧ |val x * val y| ≤ 2 ^ (e + 52) := by
  have hb : |val x * val y| ≤ 2 ^ (e + 52) := by
    have hn' : |(n : ℝ)| ≤ 2 ^ 52 := by rw [← Int.cast_abs]; exact_mod_cast hn
    rw [hv, abs_mul, abs_of_pos (two_zpow_pos e), zpow_add₀ two_ne_zero, mul_comm ((2 : ℝ) ^ e)]
    exact mul_le_mul_of_nonneg_right (hn'.trans_eq (by norm_num)) (two_zpow_pos e).le
  have f := mul_fin fx fy (hb.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
  refine ⟨f, ?_, hb⟩
  rw [mul_val f]
  by_cases h : -1074 ≤ e
  · rw [hv, roundAt_of_onGrid (onGrid_of_int n e (lt_of_le_of_lt hn (by norm_num)) h), sub_self,
      abs_zero]
    positivity
  · refine tk_rn_small (lt_of_le_of_lt hb (zpow_lt_zpow_right₀ (by norm_num) (by omega)))

set_option maxRecDepth 100000 in
/-- `a = M·2^E` and its high half `K·2^(E+27)`, normal or subnormal. -/
private theorem tk_rep {a : Binary64} (fa : Fin64 a) (ha1 : |val a| ≤ 2 ^ (500 : ℤ)) :
    ∃ M K E : ℤ, val a = (M : ℝ) * 2 ^ E ∧ Fin64 (dkH a) ∧
      val (dkH a) = (K : ℝ) * 2 ^ (E + 27) ∧ |M| < 2 ^ 53 ∧
      |M - 2 ^ 27 * K| ≤ 2 ^ 26 ∧ |K| ≤ 2 ^ 26 ∧ -1074 ≤ E ∧ E ≤ 448 ∧
      (E ≠ -1074 → 2 ^ 52 ≤ |M|) := by
  set w := ExecFloat.Binary.toNatBits a with hwdef
  have hw64 : w < 2 ^ 64 := toNatBits_lt64 a
  set m := w % 2 ^ 63 with hm
  have hf2 : m / 2 ^ 52 ≤ 1523 := by
    by_cases h52 : 2 ^ 52 ≤ m
    · have hv := val_word fa h52
      rw [← hwdef, ← hm] at hv
      have habs : |val a| = wordAbs m := by
        rw [hv, abs_mul, abs_of_pos (wordAbs_pos _)]; split_ifs <;> simp
      have := ((wordAbs_bounds m).1.trans_eq habs.symm).trans ha1
      have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 this
      omega
    · omega
  have hmf : m < 2047 * 2 ^ 52 := by omega
  set m' := (m + 2 ^ 26) / 2 ^ 27 * 2 ^ 27 with hm'
  set s : ℕ := if w < 2 ^ 63 then 0 else 2 ^ 63 with hs
  have hws : w = s + m := by rw [hs, hm]; split_ifs <;> omega
  have ht : ExecFloat.Binary.toNatBits (dkH a) = s + m' := by
    have hq : w / 2 ^ 63 * 2 ^ 63 = s := by
      rw [hs]
      split_ifs with h
      · rw [Nat.div_eq_of_lt h, zero_mul]
      · rw [show w / 2 ^ 63 = 1 from
          Nat.div_eq_of_lt_le (by rw [one_mul]; exact not_lt.1 h) hw64, one_mul]
    have h := dkH_word a (by rw [← hwdef, ← hm]; exact hmf)
    rw [← hwdef, ← hm] at h
    rw [h, hq]
  have fh : Fin64 (dkH a) := by unfold Fin64; rw [fin_iff_word64, ht, hs]; split_ifs <;> omega
  set σ : ℤ := if w < 2 ^ 63 then 1 else -1 with hσ
  have hσa : |σ| = 1 := by rw [hσ]; split_ifs <;> simp
  -- the value of a finite word, normal or not
  have key : ∀ (x : Binary64), Fin64 x → ∀ t : ℕ, t < 2047 * 2 ^ 52 →
      ExecFloat.Binary.toNatBits x = s + t →
      val x = (σ : ℝ) * (if 2 ^ 52 ≤ t then wordAbs t else (t : ℝ) * 2 ^ (-1074 : ℤ)) := by
    intro x fx t htl hx
    have e1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 = t := by rw [hx, hs]; split_ifs <;> omega
    have hsg : (ExecFloat.Binary.toNatBits x < 2 ^ 63) ↔ (w < 2 ^ 63) := by
      rw [hx, hs]; split_ifs <;> omega
    have hσ' : ((if w < 2 ^ 63 then 1 else -1 : ℝ)) = (σ : ℝ) := by rw [hσ]; split_ifs <;> simp
    split_ifs with h52
    · rw [val_word fx (by rw [e1]; exact h52), e1, ← hσ']
      exact congrArg (· * _) (if_congr hsg rfl rfl)
    · have ex : ExecFloat.Binary.toNatBits x / 2 ^ 52 % 2048 = 0 := by
        rw [hx, hs]; split_ifs <;> omega
      have e2 : ExecFloat.Binary.toNatBits x % 2 ^ 52 = t := by rw [hx, hs]; split_ifs <;> omega
      have e3 : (if ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 then (-1 : ℝ) else 1) = σ := by
        rw [← hσ']
        by_cases hw : w < 2 ^ 63
        · have : ¬ ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 := by
            rw [hx, hs, ite_eq_left hw]; omega
          rw [ite_eq_right this, ite_eq_left hw]
        · have : ExecFloat.Binary.toNatBits x / 2 ^ 63 = 1 := by
            rw [hx, hs, ite_eq_right hw]; omega
          rw [ite_eq_left this, ite_eq_right hw]
      rw [val_of_word_sub x ex, e3, e2, mul_assoc]
  have hv := key a fa m hmf (by rw [← hwdef]; exact hws)
  have hm'f : m' < 2047 * 2 ^ 52 := by omega
  have vh := key (dkH a) fh m' hm'f ht
  by_cases h52 : 2 ^ 52 ≤ m
  · have h52' : 2 ^ 52 ≤ m' := by omega
    rw [ite_eq_left h52] at hv
    rw [ite_eq_left h52'] at vh
    have hf1 : 1 ≤ m / 2 ^ 52 := by omega
    set M0 : ℕ := 2 ^ 52 + m % 2 ^ 52 with hM0
    set K0 : ℕ := (M0 + 2 ^ 26) / 2 ^ 27 with hK0
    refine ⟨σ * M0, σ * K0, ((m / 2 ^ 52 : ℕ) : ℤ) - 1075, ?_, fh, ?_, ?_, ?_, ?_, by omega,
      by omega, ?_⟩
    · rw [hv]; unfold wordAbs; rw [Int.cast_mul, Int.cast_natCast, ← hM0]; ring
    · rw [vh]
      unfold wordAbs
      rcases (show (m' / 2 ^ 52 = m / 2 ^ 52 ∧ 2 ^ 52 + m' % 2 ^ 52 = K0 * 2 ^ 27) ∨
          (m' / 2 ^ 52 = m / 2 ^ 52 + 1 ∧ m' % 2 ^ 52 = 0 ∧ K0 = 2 ^ 26) by omega)
        with ⟨e1, e2⟩ | ⟨e1, e2, e3⟩
      · rw [e1, e2, z1]; push_cast; simp only [zpow_ofNat]; ring
      · rw [e1, e2, e3, show (((m / 2 ^ 52 + 1 : ℕ)) : ℤ) - 1075 =
          ((m / 2 ^ 52 : ℕ) : ℤ) - 1075 + 1 by push_cast; ring, z1, z1]
        push_cast; simp only [zpow_one]; ring
    · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega
    · rw [show σ * (M0 : ℤ) - 2 ^ 27 * (σ * K0) = σ * (M0 - 2 ^ 27 * K0) by ring, abs_mul, hσa,
        one_mul, abs_le]
      constructor <;> omega
    · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega
    · intro _; rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega
  · rw [ite_eq_right h52] at hv
    set K0 : ℕ := (m + 2 ^ 26) / 2 ^ 27 with hK0
    refine ⟨σ * m, σ * K0, -1074, ?_, fh, ?_, ?_, ?_, ?_, le_rfl, by norm_num,
      fun h => absurd rfl h⟩
    · rw [hv, Int.cast_mul, Int.cast_natCast]; ring
    · have e : (if 2 ^ 52 ≤ m' then wordAbs m' else (m' : ℝ) * 2 ^ (-1074 : ℤ)) =
          (K0 : ℝ) * 2 ^ (-1074 + 27 : ℤ) := by
        have hm'' : (m' : ℝ) = K0 * 2 ^ 27 := by
          have h : m' = K0 * 2 ^ 27 := by rw [hm', hK0]
          rw [h]; push_cast; ring
        have e2 : (K0 : ℝ) * 2 ^ (-1074 + 27 : ℤ) = (m' : ℝ) * 2 ^ (-1074 : ℤ) := by
          rw [hm'', zpow_add₀ two_ne_zero, show (2 : ℝ) ^ (27 : ℤ) = 2 ^ 27 by norm_num]; ring
        rw [e2]
        split_ifs with h
        · have h' : m' = 2 ^ 52 := by omega
          unfold wordAbs
          rw [h']; norm_num
        · rfl
      rw [vh, e, Int.cast_mul, Int.cast_natCast]; ring
    · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega
    · rw [show σ * (m : ℤ) - 2 ^ 27 * (σ * K0) = σ * (m - 2 ^ 27 * K0) by ring, abs_mul, hσa,
        one_mul, abs_le]
      constructor <;> omega
    · rw [abs_mul, hσa, one_mul]; push_cast; rw [abs_of_nonneg (by positivity)]; omega

/-- The exponent of a representation of a value of at most `2^j`. -/
private theorem tk_exp {M E j : ℤ} {a : ℝ} (hv : a = M * 2 ^ E) (hn : E ≠ -1074 → 2 ^ 52 ≤ |M|)
    (ha : |a| ≤ 2 ^ j) (hj : -1074 ≤ j - 52) : E ≤ j - 52 := by
  by_cases h : E = -1074
  · omega
  have h1 : (2 : ℝ) ^ (52 + E) ≤ |a| := by
    rw [hv, abs_mul, abs_of_pos (two_zpow_pos E), zpow_add₀ two_ne_zero]
    apply mul_le_mul_of_nonneg_right _ (two_zpow_pos E).le
    rw [← Int.cast_abs, show (2 : ℝ) ^ (52 : ℤ) = ((2 ^ 52 : ℤ) : ℝ) by norm_num]
    exact_mod_cast hn h
  have := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans ha)
  omega

/-- A bound `2^52·2^k` on `|N|·2^E` for `E ≤ e`. -/
private theorem tk_term {N : ℤ} {E e : ℤ} (hN : |N| ≤ 2 ^ 52) (hE : E ≤ e) :
    |(N : ℝ) * 2 ^ E| ≤ 2 ^ (52 + e) := by
  have hN' : |(N : ℝ)| ≤ 2 ^ 52 := by rw [← Int.cast_abs]; exact_mod_cast hN
  rw [abs_mul, abs_of_pos (two_zpow_pos E), zpow_add₀ two_ne_zero]
  exact mul_le_mul (hN'.trans_eq (by norm_num)) (zpow_le_zpow_right₀ (by norm_num) hE)
    (two_zpow_pos E).le (by positivity)

private theorem tk_KL {x y : ℤ} (hx : |x| ≤ 2 ^ 26) (hy : |y| ≤ 2 ^ 26) : |x * y| ≤ 2 ^ 52 := by
  rw [abs_mul]; calc |x| * |y| ≤ 2 ^ 26 * 2 ^ 26 := mul_le_mul hx hy (abs_nonneg _) (by norm_num)
    _ = 2 ^ 52 := by norm_num

/-- The case `E ≤ -1102`: every sum is below `2^-1021`, so exact. -/
private theorem tk_low {a b ah al bh bl : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fah : Fin64 ah)
    (fal : Fin64 al) (fbh : Fin64 bh) (fbl : Fin64 bl) {Ka La Kb Lb E : ℤ}
    (hKK : |Ka * Kb| ≤ 2 ^ 52) (hKL : |Ka * Lb| ≤ 2 ^ 52) (hLK : |La * Kb| ≤ 2 ^ 52)
    (hLL : |La * Lb| ≤ 2 ^ 52)
    (p1 : val ah * val bh = ((Ka * Kb : ℤ) : ℝ) * 2 ^ (E + 54))
    (p2 : val ah * val bl = ((Ka * Lb : ℤ) : ℝ) * 2 ^ (E + 27))
    (p3 : val al * val bh = ((La * Kb : ℤ) : ℝ) * 2 ^ (E + 27))
    (p4 : val al * val bl = ((La * Lb : ℤ) : ℝ) * 2 ^ E)
    (hab : val a * val b = val ah * val bh + val ah * val bl + val al * val bh +
      val al * val bl)
    (hab' : |val a * val b| ≤ 2 ^ (-996 : ℤ)) (hE : E ≤ -1102) :
    let p := a * b
    let q := ((ah * bh - p) + (ah * bl + al * bh)) + al * bl
    Fin64 p ∧ Fin64 q ∧ |val q - (val a * val b - val p)| ≤ 8 * η := by
  intro p q
  have fp : Fin64 p := mul_fin fa fb (hab'.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have vp : val p = Model.roundAt fmt (val a * val b) := mul_val fp
  have ep := roundAt_err (val a * val b)
  rw [← vp, show u = 1 / 2 ^ 53 by norm_num [u]] at ep
  have ep' : |val a * val b - val p| ≤ 2 ^ (-1049 : ℤ) + η := by
    rw [abs_sub_comm]
    refine ep.trans (add_le_add ?_ le_rfl)
    have := mul_le_mul_of_nonneg_left hab' (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    exact this.trans_eq (by norm_num)
  obtain ⟨f1, e1, -⟩ := tk_prod fah fbh _ _ p1 hKK (by omega)
  obtain ⟨f2, e2, -⟩ := tk_prod fah fbl _ _ p2 hKL (by omega)
  obtain ⟨f3, e3, -⟩ := tk_prod fal fbh _ _ p3 hLK (by omega)
  obtain ⟨f4, e4, -⟩ := tk_prod fal fbl _ _ p4 hLL (by omega)
  have b2 : |val ah * val bl| ≤ 2 ^ (-1023 : ℤ) := by
    rw [p2]; exact tk_term hKL (show E + 27 ≤ -1075 by omega)
  have b3 : |val al * val bh| ≤ 2 ^ (-1023 : ℤ) := by
    rw [p3]; exact tk_term hLK (show E + 27 ≤ -1075 by omega)
  have b4 : |val al * val bl| ≤ 2 ^ (-1050 : ℤ) := by rw [p4]; exact tk_term hLL hE
  have hη : η = (2 : ℝ) ^ (-1075 : ℤ) := rfl
  have big : (2 : ℝ) ^ (-1023 : ℤ) + 2 ^ (-1023 : ℤ) + 2 ^ (-1048 : ℤ) ≤ 2 ^ (-1021 : ℤ) := by
    norm_num
  have small : (2 : ℝ) ^ (-1050 : ℤ) + 2 ^ (-1049 : ℤ) + 9 * 2 ^ (-1075 : ℤ) ≤
      2 ^ (-1048 : ℤ) := by norm_num
  have b0 : (0 : ℝ) ≤ 2 ^ (-1023 : ℤ) := by positivity
  rw [abs_le] at e1 e2 e3 e4 b2 b3 b4 ep'
  obtain ⟨g1, v1⟩ := tk_sub f1 fp (by
    rw [abs_le]; constructor <;> linarith only [hab, e1.1, e1.2, ep'.1, ep'.2, b2.1, b2.2, b3.1,
      b3.2, b4.1, b4.2, big, small, hη])
  obtain ⟨g2, v2⟩ := tk_add f2 f3 (by
    rw [abs_le]; constructor <;> linarith only [e2.1, e2.2, e3.1, e3.2, b2.1, b2.2, b3.1,
      b3.2, b4.1, b4.2, big, small, hη, ep'.1, ep'.2])
  have d1 : |val (ah * bh - p) + val (ah * bl + al * bh)| ≤ 2 ^ (-1048 : ℤ) := by
    rw [v1, v2, abs_le]
    constructor <;> linarith only [hab, e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, ep'.1, ep'.2, b4.1,
      b4.2, small, hη]
  have l48 : (2 : ℝ) ^ (-1048 : ℤ) ≤ 2 ^ (-1021 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g3, v3⟩ := tk_add g1 g2 (d1.trans l48)
  have d2 : val (ah * bh - p + (ah * bl + al * bh)) + val (al * bl) - (val a * val b - val p) =
      (val (ah * bh) - val ah * val bh) + (val (ah * bl) - val ah * val bl) +
      (val (al * bh) - val al * val bh) + (val (al * bl) - val al * val bl) := by
    rw [v3, v1, v2, hab]; ring
  have d3 : |val (ah * bh - p + (ah * bl + al * bh)) + val (al * bl) -
      (val a * val b - val p)| ≤ 8 * η := by
    rw [d2, abs_le]
    constructor <;> linarith only [e1.1, e1.2, e2.1, e2.2, e3.1, e3.2, e4.1, e4.2]
  have d4 : |val (ah * bh - p + (ah * bl + al * bh)) + val (al * bl)| ≤ 2 ^ (-1021 : ℤ) := by
    have := abs_sub_abs_le_abs_sub (val (ah * bh - p + (ah * bl + al * bh)) + val (al * bl))
      (val a * val b - val p)
    have h9 : (2 : ℝ) ^ (-1049 : ℤ) + 9 * 2 ^ (-1075 : ℤ) ≤ 2 ^ (-1021 : ℤ) := by norm_num
    have := abs_le.2 ep'
    linarith only [‹|val (ah * bh - p + (ah * bl + al * bh)) + val (al * bl)| - _ ≤ _›, d3, this,
      h9, hη]
  obtain ⟨g4, v4⟩ := tk_add g3 f4 d4
  exact ⟨fp, g4, by unfold q; rw [v4]; exact d3⟩

/-- The case `E ≥ -1101`: every operation is exact except `al·bl` and the last sum. -/
private theorem tk_high {a b ah al bh bl : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fah : Fin64 ah)
    (fal : Fin64 al) (fbh : Fin64 bh) (fbl : Fin64 bl) {Ka La Kb Lb Ma Mb E : ℤ}
    (hKK : |Ka * Kb| ≤ 2 ^ 52) (hKL : |Ka * Lb| ≤ 2 ^ 52) (hLK : |La * Kb| ≤ 2 ^ 52)
    (hLL : |La * Lb| ≤ 2 ^ 52)
    (hMa : Ma = 2 ^ 27 * Ka + La) (hMb : Mb = 2 ^ 27 * Kb + Lb)
    (hMM1 : 2 ^ 104 ≤ |Ma * Mb|) (hMM2 : |Ma * Mb| < 2 ^ 106)
    (p1 : val ah * val bh = ((Ka * Kb : ℤ) : ℝ) * 2 ^ (E + 54))
    (p2 : val ah * val bl = ((Ka * Lb : ℤ) : ℝ) * 2 ^ (E + 27))
    (p3 : val al * val bh = ((La * Kb : ℤ) : ℝ) * 2 ^ (E + 27))
    (p4 : val al * val bl = ((La * Lb : ℤ) : ℝ) * 2 ^ E)
    (hab' : val a * val b = ((Ma * Mb : ℤ) : ℝ) * 2 ^ E) (hE : -1101 ≤ E) (hE' : E ≤ -500) :
    let p := a * b
    let q := ((ah * bh - p) + (ah * bl + al * bh)) + al * bl
    Fin64 p ∧ Fin64 q ∧ |val q - (val a * val b - val p)| ≤ 8 * η := by
  intro p q
  have habs : |val a * val b| = |((Ma * Mb : ℤ) : ℝ)| * 2 ^ E := by
    rw [hab', abs_mul, abs_of_pos (two_zpow_pos E)]
  have hMr : |((Ma * Mb : ℤ) : ℝ)| < 2 ^ 106 := by rw [← Int.cast_abs]; exact_mod_cast hMM2
  have hbig : |val a * val b| ≤ 2 ^ (106 + E) := by
    rw [habs, zpow_add₀ two_ne_zero]
    exact mul_le_mul_of_nonneg_right (hMr.le.trans_eq (by norm_num)) (two_zpow_pos E).le
  have fp : Fin64 p := mul_fin fa fb (hbig.trans (zpow_le_zpow_right₀ (by norm_num) (by omega)))
  have vp : val p = Model.roundAt fmt (val a * val b) := mul_val fp
  have hlow : (2 : ℝ) ^ (E + 104) ≤ |val p| := by
    have g : OnGrid ((2 : ℝ) ^ (E + 104)) := by
      simpa using onGrid_of_int 1 (E + 104) (by norm_num) (by omega)
    have hm : (2 : ℝ) ^ (E + 104) ≤ |val a * val b| := by
      rw [habs, zpow_add₀ two_ne_zero, mul_comm ((2 : ℝ) ^ E)]
      apply mul_le_mul_of_nonneg_right _ (two_zpow_pos E).le
      rw [← Int.cast_abs, show (2 : ℝ) ^ (104 : ℤ) = ((2 ^ 104 : ℤ) : ℝ) by norm_num]
      exact_mod_cast hMM1
    rcases le_total 0 (val a * val b) with h | h
    · rw [abs_of_nonneg h] at hm
      have := Model.roundAt_mono fmt hm
      rw [roundAt_of_onGrid g, ← vp] at this
      exact this.trans (le_abs_self _)
    · rw [abs_of_nonpos h] at hm
      have hm' : val a * val b ≤ -(2 : ℝ) ^ (E + 104) := by linarith only [hm]
      have := Model.roundAt_mono fmt hm'
      rw [roundAt_of_onGrid (onGrid_neg g), ← vp] at this
      exact (by linarith only [this] : (2 : ℝ) ^ (E + 104) ≤ -val p).trans (neg_le_abs _)
  obtain ⟨P, hP⟩ := exists_int_of_le (onGrid_val fp) _ hlow
  rw [show E + 104 - 52 = E + 52 by ring] at hP
  set d : ℤ := Ma * Mb - P * 2 ^ 52 with hd
  have hdd : val a * val b - val p = (d : ℝ) * 2 ^ E := by
    rw [hab', hP, z1, hd]; push_cast; simp only [zpow_ofNat]; ring
  -- `|d| ≤ 2^53 + 2^26`
  have hdb : |d| ≤ 2 ^ 53 + 2 ^ 26 := by
    have ep : |(d : ℝ)| * 2 ^ E ≤ 1 / 2 ^ 53 * |val a * val b| + η := by
      have h := roundAt_err (val a * val b)
      rw [← vp, show u = 1 / 2 ^ 53 by norm_num [u], abs_sub_comm, hdd] at h
      rwa [abs_mul (d : ℝ), abs_of_pos (two_zpow_pos E)] at h
    have h1 : 1 / 2 ^ 53 * |val a * val b| ≤ 2 ^ 53 * 2 ^ E := by
      have := mul_le_mul_of_nonneg_left hbig (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
      refine this.trans_eq ?_
      rw [zpow_add₀ two_ne_zero]; norm_num; ring
    have h2 : η ≤ 2 ^ 26 * 2 ^ E := by
      show (2 : ℝ) ^ (-1075 : ℤ) ≤ _
      rw [show (2 : ℝ) ^ 26 = 2 ^ (26 : ℤ) by norm_num, ← zpow_add₀ two_ne_zero]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h3 : |(d : ℝ)| * 2 ^ E ≤ (2 ^ 53 + 2 ^ 26) * 2 ^ E :=
      (ep.trans (add_le_add h1 h2)).trans_eq (add_mul _ _ _).symm
    have h4 := le_of_mul_le_mul_right h3 (two_zpow_pos E)
    rw [← Int.cast_abs] at h4
    exact_mod_cast h4
  obtain ⟨f1, v1⟩ := mul_int fah fbh _ (E + 54) p1 (hKK.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨f2, v2⟩ := sub_int f1 fp (4 * Ka * Kb - P) (E + 52) (by
      rw [v1, hP]; dkzc) (by
      have e : 2 ^ 52 * (4 * Ka * Kb - P) =
          d - 2 ^ 27 * (Ka * Lb) - 2 ^ 27 * (La * Kb) - La * Lb := by
        rw [hd, hMa, hMb]; ring
      generalize Ka * Lb = x at e hKL
      generalize La * Kb = x' at e hLK
      generalize La * Lb = y at e hLL
      generalize 4 * Ka * Kb - P = n at e ⊢
      rw [abs_le] at hKL hLK hLL hdb ⊢; omega)
    (by omega) (by omega)
  obtain ⟨f3, v3⟩ := mul_int fah fbl _ (E + 27) p2 (hKL.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨f4, v4⟩ := mul_int fal fbh _ (E + 27) p3 (hLK.trans (by norm_num)) (by omega) (by omega)
  obtain ⟨f5, v5⟩ := add_int f3 f4 (Ka * Lb + La * Kb) (E + 27) (by rw [v3, v4]; dkzc)
    (by rw [abs_le] at hKL hLK ⊢; constructor <;> omega) (by omega) (by omega)
  obtain ⟨f6, v6⟩ := add_int f2 f5 (2 ^ 25 * (4 * Ka * Kb - P) + (Ka * Lb + La * Kb)) (E + 27) (by
      rw [v2, v5]; dkzc) (by
      have e : 2 ^ 27 * (2 ^ 25 * (4 * Ka * Kb - P) + (Ka * Lb + La * Kb)) = d - La * Lb := by
        rw [hd, hMa, hMb]; ring
      generalize La * Lb = y at e hLL
      generalize 2 ^ 25 * (4 * Ka * Kb - P) + (Ka * Lb + La * Kb) = n at e ⊢
      rw [abs_le] at hLL hdb ⊢; omega)
    (by omega) (by omega)
  obtain ⟨f7, e7, -⟩ := tk_prod fal fbl _ E p4 hLL (by omega)
  have e : (2 : ℤ) ^ 27 * (2 ^ 25 * (4 * Ka * Kb - P) + (Ka * Lb + La * Kb)) + La * Lb = d := by
    rw [hd, hMa, hMb]; ring
  have hsum : val (ah * bh - p + (ah * bl + al * bh)) + val al * val bl = (d : ℝ) * 2 ^ E := by
    rw [v6, p4, ← e]; dkzc
  by_cases hc : -1072 ≤ E
  · have hdb' : |d| ≤ 2 ^ 53 := by
      have := dk_prod_err (N := Ma * Mb) (P := P) (E := E) (p := val p) hMM2 hc
        (by rw [vp, hab']) hP
      exact this
    obtain ⟨g7, w7⟩ := mul_int fal fbl _ E p4 (hLL.trans (by norm_num)) (by omega) (by omega)
    obtain ⟨f8, v8⟩ := add_int f6 g7 d E (by rw [w7, ← p4]; exact hsum) hdb' (by omega) (by omega)
    refine ⟨fp, f8, ?_⟩
    unfold q
    rw [v8, hdd, sub_self, abs_zero]; positivity
  · have hEu : E ≤ -1073 := by omega
    set x := val (ah * bh - p + (ah * bl + al * bh)) + val (al * bl) with hx
    have hxd : |x - (val a * val b - val p)| ≤ 2 * η := by
      have : x - (val a * val b - val p) = val (al * bl) - val al * val bl := by
        rw [hx, hdd, ← hsum]; ring
      rw [this]; exact e7
    have hD : |val a * val b - val p| ≤ (2 ^ 53 + 2 ^ 26) * 2 ^ (-1073 : ℤ) := by
      rw [hdd, abs_mul, abs_of_pos (two_zpow_pos E)]
      refine mul_le_mul ?_ (zpow_le_zpow_right₀ (by norm_num) hEu) (two_zpow_pos E).le
        (by positivity)
      rw [← Int.cast_abs]; exact_mod_cast hdb
    have hxb : |x| ≤ (2 ^ 53 + 2 ^ 26) * 2 ^ (-1073 : ℤ) + 2 * η := by
      have := abs_sub_abs_le_abs_sub x (val a * val b - val p)
      linarith only [this, hxd, hD]
    have h73 : (2 : ℝ) ^ (-1073 : ℤ) = 4 * η := by
      show _ = 4 * (2 : ℝ) ^ (-1075 : ℤ)
      rw [show (-1073 : ℤ) = 2 + -1075 by norm_num, zpow_add₀ two_ne_zero]
      norm_num
    rw [h73] at hxb
    have hη0 : (0 : ℝ) ≤ η := by positivity
    have hη1 : η ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    have f8 : Fin64 q := add_fin f6 f7 (by
      refine hxb.trans (le_trans ?_ (show (2 : ℝ) ^ 60 ≤ 2 ^ (1023 : ℤ) by norm_num))
      linarith only [hη1, hη0])
    have v8 : val q = Model.roundAt fmt x := add_val f8
    refine ⟨fp, f8, ?_⟩
    have ex := roundAt_err x
    rw [← v8, show u = 1 / 2 ^ 53 by norm_num [u]] at ex
    have h1 := mul_le_mul_of_nonneg_left hxb (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have h2 := abs_sub_le (val q) x (val a * val b - val p)
    show _ ≤ 8 * η
    generalize η = H at ex h1 h2 hxd hη0 ⊢
    linarith only [ex, h1, h2, hxd, hη0]

/-- **Dekker's product of a tiny factor is within `8·2^-1075`** of the product's error. -/
theorem dkP_tiny {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ (-484 : ℤ))
    (hb : |val b| ≤ 2) :
    Fin64 (a * b) ∧ Fin64 (dkP a b (a * b)) ∧
      |val (dkP a b (a * b)) - (val a * val b - val (a * b))| ≤ 8 * 2 ^ (-1075 : ℤ) := by
  have h500 : (2 : ℝ) ^ (-484 : ℤ) ≤ 2 ^ (500 : ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h2500 : (2 : ℝ) ≤ 2 ^ (500 : ℤ) := by norm_num
  obtain ⟨Ma, Ka, Ea, hva, fha, vha, hMa2, hLa, hKa, hEa1, hEa2, hMa1⟩ :=
    tk_rep fa (ha.trans h500)
  obtain ⟨Mb, Kb, Eb, hvb, fhb, vhb, hMb2, hLb, hKb, hEb1, hEb2, hMb1⟩ :=
    tk_rep fb (hb.trans h2500)
  have xa : Ea = -1074 ∨ Ea ≤ -536 := by
    by_cases h : Ea = -1074
    · exact Or.inl h
    · exact Or.inr (by have := tk_exp hva hMa1 ha (by norm_num); omega)
  have xb : Eb = -1074 ∨ Eb ≤ -51 := by
    by_cases h : Eb = -1074
    · exact Or.inl h
    · have h1 : |val b| ≤ 2 ^ (1 : ℤ) := by rwa [zpow_one]
      exact Or.inr (by have := tk_exp hvb hMb1 h1 (by norm_num); omega)
  set La : ℤ := Ma - 2 ^ 27 * Ka with hLad
  set Lb : ℤ := Mb - 2 ^ 27 * Kb with hLbd
  obtain ⟨E, hEd⟩ : ∃ E, E = Ea + Eb := ⟨_, rfl⟩
  have hab' : val a * val b = ((Ma * Mb : ℤ) : ℝ) * 2 ^ E := by
    rw [hva, hvb, hEd]; dkzc
  have hKK := tk_KL hKa hKb
  have hKL := tk_KL hKa hLb
  have hLK := tk_KL hLa hKb
  have hLL := tk_KL hLa hLb
  obtain ⟨fla, vla⟩ := sub_int fa fha La Ea (by rw [hva, vha, hLad]; dkzc)
    (hLa.trans (by norm_num)) hEa1 (by omega)
  obtain ⟨flb, vlb⟩ := sub_int fb fhb Lb Eb (by rw [hvb, vhb, hLbd]; dkzc)
    (hLb.trans (by norm_num)) hEb1 (by omega)
  have p1 : val (dkH a) * val (dkH b) = ((Ka * Kb : ℤ) : ℝ) * 2 ^ (E + 54) := by
    rw [vha, vhb, hEd]; dkzc
  have p2 : val (dkH a) * val (b - dkH b) = ((Ka * Lb : ℤ) : ℝ) * 2 ^ (E + 27) := by
    rw [vha, vlb, hEd]; dkzc
  have p3 : val (a - dkH a) * val (dkH b) = ((La * Kb : ℤ) : ℝ) * 2 ^ (E + 27) := by
    rw [vla, vhb, hEd]; dkzc
  have p4 : val (a - dkH a) * val (b - dkH b) = ((La * Lb : ℤ) : ℝ) * 2 ^ E := by
    rw [vla, vlb, hEd]; dkzc
  rcases le_or_gt E (-1102) with hE | hE
  · have hsplit : val a * val b = val (dkH a) * val (dkH b) + val (dkH a) * val (b - dkH b) +
        val (a - dkH a) * val (dkH b) + val (a - dkH a) * val (b - dkH b) := by
      have ea : val (a - dkH a) = val a - val (dkH a) := by rw [vla, hva, vha, hLad]; dkzc
      have eb : val (b - dkH b) = val b - val (dkH b) := by rw [vlb, hvb, vhb, hLbd]; dkzc
      rw [ea, eb]; ring
    have hab : |val a * val b| ≤ 2 ^ (-996 : ℤ) := by
      have hM : |Ma * Mb| ≤ 2 ^ 106 := by
        rw [abs_mul]
        calc |Ma| * |Mb| ≤ 2 ^ 53 * 2 ^ 53 :=
              mul_le_mul hMa2.le hMb2.le (abs_nonneg _) (by norm_num)
          _ = 2 ^ 106 := by norm_num
      have hM' : |((Ma * Mb : ℤ) : ℝ)| ≤ 2 ^ 106 := by rw [← Int.cast_abs]; exact_mod_cast hM
      rw [hab', abs_mul, abs_of_pos (two_zpow_pos E)]
      refine (mul_le_mul hM' (zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hE)
        (two_zpow_pos E).le (by positivity)).trans_eq ?_
      norm_num
    exact tk_low fa fb fha fla fhb flb hKK hKL hLK hLL p1 p2 p3 p4 hsplit hab hE
  · have na : Ea ≠ -1074 := by omega
    have nb : Eb ≠ -1074 := by omega
    have hMM1 : 2 ^ 104 ≤ |Ma * Mb| := by
      rw [abs_mul]; calc (2 : ℤ) ^ 104 = 2 ^ 52 * 2 ^ 52 := by norm_num
        _ ≤ |Ma| * |Mb| := mul_le_mul (hMa1 na) (hMb1 nb) (by norm_num) (abs_nonneg _)
    have hMM2 : |Ma * Mb| < 2 ^ 106 := by
      rw [abs_mul]
      calc |Ma| * |Mb| < 2 ^ 53 * 2 ^ 53 := mul_lt_mul'' hMa2 hMb2 (abs_nonneg _) (abs_nonneg _)
        _ = 2 ^ 106 := by norm_num
    exact tk_high fa fb fha fla fhb flb hKK hKL hLK hLL (Ma := Ma) (Mb := Mb) (by rw [hLad]; ring)
      (by rw [hLbd]; ring) hMM1 hMM2 p1 p2 p3 p4 hab' (by omega) (by omega)

end Mathri.F64
