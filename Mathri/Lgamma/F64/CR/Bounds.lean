/-
The bounds the correctly rounded binary64 `lgamma` needs on the finite inputs without a pole, `1`
or `2`:

* `lg_low`: `2^-60 ≤ |log |Γ(x)||`;
* `lg_lt_max`: `|log |Γ(x)||` is below the largest finite binary64 up to `lgammaTop`;
* `lg_ge_ovf`: `2^1024 ≤ log Γ(x)` past `lgammaTop`;

and the words: `val_word_g54` (the binary64 word `k ≥ 0` is the grid point `2k`), `val_wsval`.
-/
module

public import Mathri.Lgamma.F64.CR.AccZPath
public import Mathri.Lgamma.F64.CR.FastPStirTop
public import Mathri.Lgamma.F64.CR.TMD
public import Mathri.Lgamma.F64.CR.AccLAux
public import Mathri.Lgamma.F64.CR.AccLow
public import Mathri.Pow.Spec
public import Mathri.F64.CellRound
import Mathri.Lgamma.F64.CR.AccCert
import Mathri.Lgamma.F64.CR.AccRel
import Mathri.Lgamma.F64.Wrap
import Mathri.Tgamma.F64.NegErr
import Mathri.F64.Abs
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open FloatLib.Numerics
open Mathri.Log2 (ln2L3 ln2_mem3)

set_option exponentiation.threshold 2000
set_option maxRecDepth 8000

/-! ## The grid and the words -/

theorem g54_strictMono : StrictMono g54 :=
  strictMono_nat_of_lt_succ fun n => (g54_order n).2.1

/-- The value of the binary64 word `w` is `wsval w`. -/
theorem val_wsval {x : Binary64} (hx : Fin64 x) :
    val x = wsval (ExecFloat.Binary.toNatBits x) := by
  set w := ExecFloat.Binary.toNatBits x with hw
  have hs := val_word_sign x hx
  have fa : Fin64 (ExecFloat.Binary.abs x) := abs_fin hx
  have va := val_abs hx
  have ba : ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) = w % 2 ^ 63 :=
    toNatBits_abs64 x
  have hlt : w % 2 ^ 63 < 0x7ff0000000000000 := by
    have := (fin_iff_word64 x).1 hx
    omega
  have ew : wval w = wval (w % 2 ^ 63) := by
    have : wME w = (decide (2 ^ 63 ≤ w), (wME (w % 2 ^ 63)).2) := by
      unfold wME
      dsimp only
      rw [show w % 2 ^ 63 % 2 ^ 52 = w % 2 ^ 52 by omega,
        show w % 2 ^ 63 / 2 ^ 52 % 2048 = w / 2 ^ 52 % 2048 by omega]
    unfold wval
    rw [this]
  have eabs : |val x| = wval w := by
    rw [ew, wval_eq_wordVal hlt, ← ba, ← va]
    exact val_eq_wordVal fa (by rw [ba]; exact Nat.mod_lt _ (by positivity))
  unfold wsval
  rw [show (wME w).1 = decide (2 ^ 63 ≤ w) from rfl]
  by_cases h : 2 ^ 63 ≤ w
  · have v0 : val x ≤ 0 := hs.2.1 h
    rw [ite_eq_left (decide_eq_true h), ← eabs, abs_of_nonpos v0]; ring
  · have v0 : 0 ≤ val x := hs.1 (by omega)
    rw [ite_eq_right (by rw [decide_eq_true_eq]; exact h), ← eabs, abs_of_nonneg v0, one_mul]

/-- The binary64 word `k` below `+∞` is the grid point `2k`. -/
theorem val_word_g54 {k : ℕ} (hk : k < 0x7ff0000000000000) :
    Fin64 (ExecFloat.Binary.ofNatBits k : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits k : Binary64) = g54 (2 * k) := by
  have f : Fin64 (ExecFloat.Binary.ofNatBits k : Binary64) := fin_of_word hk
  refine ⟨f, ?_⟩
  have hb : ExecFloat.Binary.toNatBits (ExecFloat.Binary.ofNatBits k : Binary64) = k :=
    bits_lt64 k (by omega)
  rw [val_wsval f, hb]
  unfold wsval wval wME
  dsimp only
  rw [ite_eq_right (by rw [decide_eq_true_eq]; omega), one_mul,
    show k / 2 ^ 52 % 2048 = k / 2 ^ 52 by omega]
  unfold g54
  by_cases h : k < 2 ^ 52
  · have e : k / 2 ^ 52 = 0 := by omega
    rw [e, ite_eq_left (show 2 * k < 2 ^ 53 by omega)]
    have em : k % 2 ^ 52 = k := Nat.mod_eq_of_lt h
    rw [em, show ((max 0 1 : ℕ) : ℤ) - 1075 = -1075 + 1 by norm_num, zpow_add₀ two_ne_zero]
    push_cast
    ring
  · have e : k / 2 ^ 52 ≠ 0 := by omega
    rw [ite_eq_right e, ite_eq_right (show ¬ 2 * k < 2 ^ 53 by omega),
      show 2 * k / 2 ^ 53 = k / 2 ^ 52 by omega,
      show 2 * k % 2 ^ 53 = 2 * (k % 2 ^ 52) by omega,
      show max (k / 2 ^ 52) 1 = k / 2 ^ 52 by omega,
      show ((k / 2 ^ 52 : ℕ) : ℤ) - 1075 = ((k / 2 ^ 52 : ℕ) : ℤ) - 1076 + 1 by ring,
      zpow_add₀ two_ne_zero, zpow_one, Nat.cast_add (2 ^ 53), Nat.cast_mul 2,
      Nat.cast_add (k % 2 ^ 52), Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
    ring

/-- The largest finite binary64, on the grid. -/
theorem g54_max : g54 (2 * 0x7fefffffffffffff) = max64 := by
  rw [max64_def, ← (val_word_g54 (k := 0x7fefffffffffffff) (by norm_num)).2]
  have d : decodes 0x7fefffffffffffff (2 ^ 1024 - 2 ^ 971) = true := by decide +kernel
  have := (of_decodes d).2
  push_cast at this
  exact this

/-! ## Past `lgammaTop` -/

private theorem ovf_ok : (2 ^ 62 + 1 : ℚ) ≤ (6567216112423336 : ℚ) * (1014 * ln2L3 +
    (Enclosure.logInterval (RationalInterval.point (6567216112423336 / 2 ^ 52)) 100).lo - 1) := by
  decide +kernel

/-- From the binary64 value after `lgammaTop` on, `log Γ(x) ≥ 2^1024`. -/
theorem lg_ge_ovf {x : ℝ} (hx : 6567216112423336 * 2 ^ 962 ≤ x) :
    2 ^ 1024 ≤ Real.log (Real.Gamma x) := by
  set T : ℝ := 6567216112423336 * 2 ^ 962 with hT
  have T2 : 2 ≤ T := by
    rw [hT]
    exact le_trans (by norm_num : (2 : ℝ) ≤ 6567216112423336 * 1)
      (mul_le_mul_of_nonneg_left (one_le_pow₀ (by norm_num)) (by norm_num))
  have mono : Real.log (Real.Gamma T) ≤ Real.log (Real.Gamma x) := by
    refine Real.log_le_log (Real.Gamma_pos_of_pos (lt_of_lt_of_le two_pos T2)) ?_
    exact Real.Gamma_strictMonoOn_Ici.monotoneOn T2 (T2.trans hx) hx
  refine le_trans ?_ mono
  have s := (abs_le.1 (stir_near T2)).1
  unfold Mathri.Real.stirMain at s
  set r : ℚ := 6567216112423336 / 2 ^ 52 with hr
  have hr0 : 0 < (RationalInterval.point r).lo := by
    show (0 : ℚ) < r; rw [hr]; positivity
  have hlog := (Enclosure.contains_logInterval hr0 (RationalInterval.contains_point r) 100).1
  have hrR : (r : ℝ) = 6567216112423336 / 2 ^ 52 := by rw [hr]; push_cast; rfl
  have eT2 : T = (r : ℝ) * 2 ^ 1014 := by
    rw [hT, hrR, div_mul_eq_mul_div, eq_div_iff (by positivity), mul_assoc, ← pow_add]
  have r0 : (0 : ℝ) < (r : ℝ) := by rw [hrR]; positivity
  have elog : Real.log T = Real.log (r : ℝ) + 1014 * Real.log 2 := by
    rw [eT2, Real.log_mul r0.ne' (by positivity), Real.log_pow]; norm_num
  set H : ℚ := (Enclosure.logInterval (RationalInterval.point r) 100).lo with hH
  have lT : 1014 * (ln2L3 : ℝ) + (H : ℝ) ≤ Real.log T := by
    rw [elog]
    have := mul_le_mul_of_nonneg_left ln2_mem3.1 (show (0 : ℝ) ≤ 1014 by norm_num)
    linarith only [this, hlog]
  have c := (Rat.cast_le (K := ℝ)).2 ovf_ok
  rw [← hr, ← hH] at c
  push_cast at c
  have T0 : (0 : ℝ) < T := lt_of_lt_of_le two_pos T2
  have l2p : 0 ≤ Real.log (2 * Real.pi) / 2 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * Real.pi by linarith only [Real.pi_gt_three])
    linarith only [this]
  have lTup : Real.log T ≤ 2 ^ 11 := by
    have h : T ≤ 2 ^ 1015 := by
      rw [hT, show (2 : ℝ) ^ 1015 = 2 ^ 53 * 2 ^ 962 by rw [← pow_add]]
      exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have := Real.log_le_log T0 h
    rw [Real.log_pow] at this
    have l2 := Real.log_two_lt_d9
    push_cast at this
    linarith only [this, l2]
  have big : (2 : ℝ) ^ 62 * 2 ^ 962 = 2 ^ 1024 := by rw [← pow_add]
  have e1 : (2 : ℝ) ^ 1024 + 2 ^ 962 ≤ T * (1014 * (ln2L3 : ℝ) + H - 1) := by
    have m := mul_le_mul_of_nonneg_right c (show (0 : ℝ) ≤ 2 ^ 962 by positivity)
    have a : ((2 : ℝ) ^ 62 + 1) * 2 ^ 962 = 2 ^ 1024 + 2 ^ 962 := by
      rw [add_mul, one_mul, big]
    have b : (6567216112423336 : ℝ) * (1014 * (ln2L3 : ℝ) + H - 1) * 2 ^ 962 =
        T * (1014 * (ln2L3 : ℝ) + H - 1) := by rw [hT]; ring
    linarith only [m, a, b]
  have e2 := mul_le_mul_of_nonneg_left (sub_le_sub_right lT 1) T0.le
  have small : (2 : ℝ) ^ 11 ≤ 2 ^ 962 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have big1 : (1 : ℝ) ≤ 2 ^ 11 := by norm_num
  have e3 : (T - 1 / 2) * Real.log T - T + Real.log (2 * Real.pi) / 2 =
      T * (Real.log T - 1) - Real.log T / 2 + Real.log (2 * Real.pi) / 2 := by ring
  clear_value T
  linarith only [s, e1, e2, e3, lTup, l2p, small, big1]

/-! ## Below the largest binary64 -/

/-- `1/2 ≤ Γ(s) ≤ 2` on `[1, 3]`, so `|log Γ(s)| ≤ 1`. -/
private theorem lg13 {s : ℝ} (h1 : 1 ≤ s) (h3 : s ≤ 3) : |Real.log (Real.Gamma s)| ≤ 1 := by
  have s0 : 0 < s := lt_of_lt_of_le one_pos h1
  have G := Real.Gamma_pos_of_pos s0
  have r := Real.Gamma_add_one s0.ne'
  have mono := Real.Gamma_strictMonoOn_Ici.monotoneOn
  have g3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; rfl
  have g2 : Real.Gamma 2 = 1 := Real.Gamma_two
  have up : Real.Gamma s ≤ 2 := by
    have a : Real.Gamma (s + 1) ≤ Real.Gamma 4 :=
      mono (by simp only [Set.mem_Ici]; linarith only [h1])
        (by simp only [Set.mem_Ici]; norm_num) (by linarith only [h3])
    have g4 : Real.Gamma 4 = 6 := by
      rw [show (4 : ℝ) = (3 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; rfl
    rcases le_or_gt 2 s with h2 | h2
    · have := mono (show s ∈ Set.Ici (2 : ℝ) from h2)
        (show (3 : ℝ) ∈ Set.Ici (2 : ℝ) by simp only [Set.mem_Ici]; norm_num) h3
      rwa [g3] at this
    · have b : Real.Gamma (s + 1) ≤ Real.Gamma 3 :=
        mono (by simp only [Set.mem_Ici]; linarith only [h1])
          (by simp only [Set.mem_Ici]; norm_num) (by linarith only [h2])
      rw [r, g3] at b
      have c := mul_le_mul_of_nonneg_right h1 G.le
      linarith only [b, c]
  have lo : 1 / 2 ≤ Real.Gamma s := by
    rcases le_or_gt 2 s with h2 | h2
    · have := mono (show (2 : ℝ) ∈ Set.Ici (2 : ℝ) from le_refl _)
        (show s ∈ Set.Ici (2 : ℝ) from h2) h2
      rw [g2] at this; linarith only [this]
    · have b : Real.Gamma 2 ≤ Real.Gamma (s + 1) :=
        mono (by simp only [Set.mem_Ici]; norm_num)
          (by simp only [Set.mem_Ici]; linarith only [h1]) (by linarith only [h1])
      rw [r, g2] at b
      have c := mul_le_mul_of_nonneg_right h2.le G.le
      linarith only [b, c]
  have e1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have e2 : 2 ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
  rw [abs_le]
  constructor
  · rw [Real.le_log_iff_exp_le G, Real.exp_neg]
    refine le_trans ?_ lo
    rw [one_div]
    exact inv_anti₀ two_pos e2
  · rw [Real.log_le_iff_le_exp G]
    exact up.trans e2

/-- `log Γ(y)` for `1 ≤ y ≤ lgammaTop + 1`, roughly. -/
private theorem lg_one_le {y : ℝ} (h1 : 1 ≤ y) (ht : y ≤ Mathri.TMD.lgammaTop) :
    |Real.log (Real.Gamma y)| ≤ max64 - 2 ^ 961 := by
  have big : (2 : ℝ) ^ 961 + 1 ≤ max64 := by
    rw [max64_def]; norm_num
  rcases le_or_gt y 3 with h3 | h3
  · exact (lg13 h1 h3).trans (by linarith only [big])
  have h2 : 2 ≤ y := by linarith only [h3]
  have le := lg_le_max h2 ht
  have g3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; rfl
  have lo : 0 ≤ Real.log (Real.Gamma y) := by
    refine Real.log_nonneg ?_
    have := Real.Gamma_strictMonoOn_Ici.monotoneOn
      (show (3 : ℝ) ∈ Set.Ici (2 : ℝ) by simp only [Set.mem_Ici]; norm_num)
      (show y ∈ Set.Ici (2 : ℝ) from h2) h3.le
    rw [g3] at this; linarith only [this]
  rw [abs_of_nonneg lo]
  refine le.trans ?_
  rw [max64_def]
  have a : ((2 : ℝ) ^ 62 - 2 ^ 9) * 2 ^ 962 = 2 ^ 1024 - 2 ^ 971 := by
    rw [sub_mul, ← pow_add, ← pow_add]
  linarith only [a]

/-- `log Γ(y)` for a moderate `y`. -/
private theorem lg_mod {y : ℝ} (h1 : 1 ≤ y) (ht : y ≤ 2 ^ 53) :
    |Real.log (Real.Gamma y)| ≤ 2 ^ 60 := by
  rcases le_or_gt y 3 with h3 | h3
  · exact (lg13 h1 h3).trans (by norm_num)
  have h2 : (2 : ℝ) ≤ y := by linarith only [h3]
  have mono := Real.Gamma_strictMonoOn_Ici.monotoneOn
  have g3 : Real.Gamma 3 = 2 := by
    rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]; rfl
  have lo : 1 ≤ Real.Gamma y := by
    have := mono (show (3 : ℝ) ∈ Set.Ici (2 : ℝ) by simp only [Set.mem_Ici]; norm_num)
      (show y ∈ Set.Ici (2 : ℝ) from h2) h3.le
    rw [g3] at this; linarith only [this]
  -- `N = 2^53` stays a variable: the kernel must not evaluate `N^N`
  obtain ⟨N, hN⟩ : ∃ N : ℕ, (N : ℝ) = 2 ^ 53 :=
    ⟨2 ^ 53, by rw [Nat.cast_pow, Nat.cast_ofNat]⟩
  have N2 : (2 : ℝ) ≤ (N : ℝ) + 1 := by
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have one : (1 : ℝ) ≤ N := by rw [hN]; exact one_le_pow₀ one_le_two
    linarith only [one]
  have up : Real.Gamma y ≤ (N : ℝ) ^ N := by
    have c : y ≤ (N : ℝ) + 1 := by rw [hN]; exact ht.trans (le_add_of_nonneg_right zero_le_one)
    have a := mono (show y ∈ Set.Ici (2 : ℝ) from h2)
      (show (N : ℝ) + 1 ∈ Set.Ici (2 : ℝ) from N2) c
    rw [Real.Gamma_nat_eq_factorial] at a
    exact a.trans (le_of_le_of_eq (Nat.cast_le.2 (Nat.factorial_le_pow N)) (Nat.cast_pow N N))
  rw [abs_of_nonneg (Real.log_nonneg lo)]
  refine (Real.log_le_log (lt_of_lt_of_le one_pos lo) up).trans ?_
  rw [Real.log_pow, hN, Real.log_pow]
  have l2 := Real.log_two_lt_d9
  have c : ((53 : ℕ) : ℝ) * Real.log 2 ≤ 2 ^ 6 := by
    rw [Nat.cast_ofNat]; linarith only [l2]
  have d := mul_le_mul_of_nonneg_left c (show (0 : ℝ) ≤ (2 : ℝ) ^ 53 by positivity)
  refine d.trans (le_trans ?_ (pow_le_pow_right₀ one_le_two (show 59 ≤ 60 by norm_num)))
  rw [← pow_add]

/-- A positive binary64 is at least `2^-1074`. -/
private theorem pos_low {x : Binary64} (hx : Fin64 x) (h : 0 < val x) :
    |Real.log (val x)| ≤ 800 ∨ 1 ≤ val x := by
  rcases le_or_gt 1 (val x) with h1 | h1
  · exact Or.inr h1
  refine Or.inl ?_
  have low : (2 : ℝ) ^ (-1074 : ℤ) ≤ val x := by
    obtain ⟨m, e, he, -, hk⟩ := onGrid_val hx
    have z : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
    have m0 : 0 < m := by
      have : (0 : ℝ) < m := by
        rw [he] at h; exact pos_of_mul_pos_left h z.le
      exact_mod_cast this
    have m1 : (1 : ℝ) ≤ m := by exact_mod_cast m0
    rw [he]
    refine (zpow_le_zpow_right₀ (by norm_num) hk).trans ?_
    exact le_mul_of_one_le_left z.le m1
  have l := Real.log_le_log (by positivity) low
  rw [Real.log_zpow] at l
  have u := Real.log_nonpos h.le h1.le
  have l2 := Real.log_two_lt_d9
  push_cast at l
  rw [abs_of_nonpos u]
  linarith only [l, l2]

/-- **`|log |Γ(x)||` is below the largest binary64** up to `lgammaTop`, with the room of a
rounding error. -/
theorem lg_le_top {x : Binary64} (hx : Fin64 x) (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ))
    (ht : val x ≤ Mathri.TMD.lgammaTop) : |lgam (val x)| ≤ max64 - 2 ^ 961 := by
  set X := val x with hX
  have big : (2 : ℝ) ^ 961 + 2 ^ 62 ≤ max64 := by rw [max64_def]; norm_num
  have small : (2000 : ℝ) < 2 ^ 62 := by norm_num
  have x0 : X ≠ 0 := by simpa using hreg 0
  rcases lt_or_gt_of_ne x0 with hn | hp
  swap
  · have e : lgam X = Real.log (Real.Gamma X) := lgam_pos_eq hp
    rw [e]
    rcases pos_low hx hp with hl | h1
    swap
    · exact lg_one_le h1 ht
    rcases le_or_gt 1 X with h1 | h1
    · exact lg_one_le h1 ht
    have r := Real.Gamma_add_one x0
    have G := Real.Gamma_pos_of_pos hp
    have e2 : Real.log (Real.Gamma X) = Real.log (Real.Gamma (X + 1)) - Real.log X := by
      rw [r, Real.log_mul x0 G.ne']; ring
    have a := lg13 (s := X + 1) (by linarith only [hp]) (by linarith only [h1])
    have b := abs_sub (Real.log (Real.Gamma (X + 1))) (Real.log X)
    rw [e2]
    linarith only [a, b, hl, small, big]
  -- negative: a non-integer below `2^52` in magnitude
  have x52 : -X < 2 ^ 52 := by
    by_contra h
    have hx52 : (2 : ℝ) ^ (52 : ℤ) ≤ |val x| := by
      rw [← hX, abs_of_neg hn]; exact le_of_eq_of_le (by norm_num) (not_lt.1 h)
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val hx) 52 hx52
    rw [← hX] at hm
    norm_num at hm
    have m0 : m ≤ 0 := by
      have : (m : ℝ) < 0 := by rw [← hm]; exact hn
      have : m < 0 := by exact_mod_cast this
      omega
    refine hreg (-m).toNat ?_
    rw [hm]
    have : (((-m).toNat : ℕ) : ℝ) = -(m : ℝ) := by
      have h2 : ((-m).toNat : ℤ) = -m := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h2
    rw [this, neg_neg]
  set n : ℤ := round X with hnd
  set t : ℝ := X - n with htd
  have ht2 : |t| ≤ 1 / 2 := abs_sub_round X
  have ht0 : t ≠ 0 := by
    intro h
    have e : X = (n : ℝ) := by rw [htd] at h; linarith only [h]
    have n0 : n ≤ 0 := by
      have : (n : ℝ) < 0 := by rw [← e]; exact hn
      have : n < 0 := by exact_mod_cast this
      omega
    refine hreg (-n).toNat ?_
    have h2 : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
    have h3 : (((-n).toNat : ℕ) : ℝ) = -(n : ℝ) := by exact_mod_cast h2
    rw [h3, neg_neg, e]
  have tlow : 1 / 2 ^ 1074 ≤ |t| := by
    obtain ⟨m, e, he, -, hk⟩ := onGrid_val hx
    rw [← hX] at he
    have low : (1 : ℝ) / 2 ^ 1074 ≤ 2 ^ (min e 0) := by
      have := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
        (show (-1074 : ℤ) ≤ min e 0 by omega)
      refine le_trans (le_of_eq ?_) this
      rw [zpow_neg, one_div]; norm_cast
    have mul : ∃ K : ℤ, t = K * 2 ^ (min e 0) := by
      have p : (2 : ℝ) ^ (min e 0) * 2 ^ (-(min e 0)).toNat = 1 := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero,
          add_neg_cancel, zpow_zero]
      have q : (2 : ℝ) ^ e = 2 ^ (e - min e 0).toNat * 2 ^ (min e 0) := by
        rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), ← zpow_add₀ two_ne_zero]
        congr 1; omega
      refine ⟨m * 2 ^ (e - min e 0).toNat - n * 2 ^ (-(min e 0)).toNat, ?_⟩
      push_cast
      rw [sub_mul, mul_assoc (n : ℝ), mul_comm ((2 : ℝ) ^ (-(min e 0)).toNat), p, mul_one,
        mul_assoc (m : ℝ), ← q, htd, he]
    obtain ⟨K, hK⟩ := mul
    have z : (0 : ℝ) < 2 ^ (min e 0) := zpow_pos (by norm_num) _
    have K0 : K ≠ 0 := by
      intro h; apply ht0; rw [hK, h, Int.cast_zero, zero_mul]
    have K1 : (1 : ℝ) ≤ |(K : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs K0
    rw [hK, abs_mul, abs_of_pos z]
    exact low.trans (le_mul_of_one_le_left z.le K1)
  have e := lgam_refl (x := X) (t := t) (n := n) hn (by rw [htd]; ring) ht0 ht2
  have g1 : 0 < Real.Gamma (1 + t) := Real.Gamma_pos_of_pos (by
    have := (abs_le.1 ht2).1; linarith only [this])
  have g2 : 0 < Real.Gamma (1 - t) := Real.Gamma_pos_of_pos (by
    have := (abs_le.1 ht2).2; linarith only [this])
  have p1 := Mathri.Tgamma.gg_ge_one ht0 ht2
  have p2 := gg_le ht0 ht2
  have l1 : 0 ≤ Real.log (Real.Gamma (1 + t)) + Real.log (Real.Gamma (1 - t)) := by
    rw [← Real.log_mul g1.ne' g2.ne']; exact Real.log_nonneg p1
  have l2 : Real.log (Real.Gamma (1 + t)) + Real.log (Real.Gamma (1 - t)) ≤ 2 := by
    rw [← Real.log_mul g1.ne' g2.ne', Real.log_le_iff_le_exp (mul_pos g1 g2)]
    refine p2.trans ?_
    have e1 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith only [this]
    have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    have m := mul_le_mul e1 e1 zero_le_two (Real.exp_pos 1).le
    have := Real.pi_lt_four
    linarith only [e2, m, this]
  have ltl : abs (Real.log |t|) ≤ 800 := by
    have a0 : 0 < |t| := abs_pos.2 ht0
    have l := Real.log_le_log (by positivity) tlow
    rw [one_div, Real.log_inv, Real.log_pow] at l
    have u := Real.log_nonpos a0.le (ht2.trans (by norm_num))
    have l2' := Real.log_two_lt_d9
    push_cast at l
    rw [abs_of_nonpos u]
    linarith only [l, l2']
  have m := lg_mod (y := 1 - X) (by linarith only [hn])
    (by
      have e : (2 : ℝ) ^ 53 = 2 * 2 ^ 52 := by norm_num
      have one : (1 : ℝ) ≤ 2 ^ 52 := by norm_num
      linarith only [x52, e, one])
  have mb := abs_le.1 m
  have tb := abs_le.1 ltl
  have h62 : (802 : ℝ) + 2 ^ 60 ≤ 2 ^ 62 := by norm_num
  rw [e, abs_le]
  constructor <;> linarith only [l1, l2, mb.1, mb.2, tb.1, tb.2, h62, big]

theorem lg_lt_max {x : Binary64} (hx : Fin64 x) (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ))
    (ht : val x ≤ Mathri.TMD.lgammaTop) : |lgam (val x)| < max64 :=
  lt_of_le_of_lt (lg_le_top hx hreg ht) (sub_lt_self _ (by positivity))

/-! ## The lower bound -/

/-- **`|log |Γ(x)|| ≥ 2^-60`** on a binary64 `x` without a pole, `1` or `2`. -/
theorem lg_low {x : Binary64} (hx : Fin64 x) (hreg : ∀ n : ℕ, val x ≠ -(n : ℝ))
    (h1 : val x ≠ 1) (h2 : val x ≠ 2) : 1 / 2 ^ 60 ≤ |lgam (val x)| := by
  set X := val x with hX
  have x0 : X ≠ 0 := by simpa using hreg 0
  have s60 : (1 : ℝ) / 2 ^ 60 ≤ 1 / 1024 := by norm_num
  rcases lt_or_ge |X| (1 / 2) with hs | hs
  · exact le_trans (by norm_num) (lgam_small_lb hs x0)
  rcases le_or_gt 32 X with h32 | h32
  · exact le_trans (le_trans (by norm_num) h32) (le_trans (lgam_ge_self h32) (le_abs_self _))
  -- a multiple of `2^-53`
  have grid : ∀ c : ℕ, X ≠ c → 1 / 2 ^ 53 ≤ |X - c| := by
    intro c hc
    have hb : (2 : ℝ) ^ (-1 : ℤ) ≤ |val x| := by
      rw [← hX]; exact le_of_eq_of_le (by norm_num) hs
    obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val hx) (-1) hb
    rw [← hX, show (-1 : ℤ) - 52 = -53 by norm_num, zpow_neg] at hm
    have e53 : (2 : ℝ) ^ (53 : ℤ) = 2 ^ 53 := by norm_num
    rw [e53, ← div_eq_mul_inv] at hm
    have e : X - c = ((m - c * 2 ^ 53 : ℤ) : ℝ) / 2 ^ 53 := by
      rw [hm]; push_cast; field_simp
      norm_num [mul_comm]
    have ne : m - c * 2 ^ 53 ≠ 0 := by
      intro h; apply hc; rw [h, Int.cast_zero, zero_div] at e; linarith only [e]
    rw [e, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 53)]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs ne
  rcases le_or_gt (1 / 2) X with hp | hp
  · have near : ∀ i : ℕ, i = 8 ∨ i = 16 → ∀ c : ℕ,
        (F64.CR.AccData.gcells.getD i ⟨0, 0, [], 0, 0, 0, 0, 0⟩).c = c →
        X ≠ c → |X - c| ≤ 1 / 32 → 1 / 2 ^ 60 ≤ |lgam X| := by
      intro i hi c hcc hne hn
      set g := (F64.CR.AccData.gcells.getD i ⟨0, 0, [], 0, 0, 0, 0, 0⟩).rel with hg
      have ok : g.ok1 = true := by
        rcases hi with rfl | rfl
        · exact F64.CR.AccCert.cell8_ok1 _
        · exact F64.CR.AccCert.cell16_ok1 _
      have hr : (1 : ℚ) / 32 ≤ g.r := by
        have : (1 : ℚ) / 32 ≤ (F64.CR.AccData.gcells.getD i ⟨0, 0, [], 0, 0, 0, 0, 0⟩).r := by
          rcases hi with rfl | rfl <;> decide +kernel
        exact this
      have hrR : (1 : ℝ) / 32 ≤ g.r := by
        have := (Rat.cast_le (K := ℝ)).2 hr; push_cast at this; exact this
      have ec : (g.c : ℝ) = c := by
        have : g.c = (c : ℚ) := hcc
        rw [this]; push_cast; rfl
      have h := (GCellA.ok1_spec ok (z := X - c) (hn.trans hrR)).2
      rw [ec, add_sub_cancel] at h
      have p : 0 < X := lt_of_lt_of_le (by norm_num) hp
      rw [lgam_pos_eq p]
      refine le_trans ?_ h
      refine le_trans ?_ (div_le_div_of_nonneg_right (grid c hne) (by norm_num))
      norm_num
    by_cases n1 : |X - 1| ≤ 1 / 32
    · exact near 8 (.inl rfl) 1 (by decide +kernel) (by exact_mod_cast h1)
        (by exact_mod_cast n1)
    by_cases n2 : |X - 2| ≤ 1 / 32
    · exact near 16 (.inr rfl) 2 (by decide +kernel) (by exact_mod_cast h2)
        (by exact_mod_cast n2)
    exact s60.trans (lgam_cell_lb hp (not_le.1 n1) (not_le.1 n2))
  -- `X ≤ -1/2`
  have hn : X ≤ -1 / 2 := by
    rcases lt_or_gt_of_ne x0 with h | h
    · rw [abs_of_neg h] at hs; linarith only [hs]
    · rw [abs_of_pos h] at hs; linarith only [hs, hp]
  have w0 := val_wsval hx
  rw [← hX] at w0
  have wf : (wFix (ExecFloat.Binary.toNatBits x) : ℝ) = 2 ^ 192 * X := by
    rw [w0]
    refine (wFix_spec _).2 ?_
    rw [← w0]
    exact le_trans (by norm_num) hs
  by_cases hz : ∀ y ∈ F64.CR.AccData.zcells, zEval y (wFix (ExecFloat.Binary.toNatBits x)) = none
  · have miss := zc_miss wf hz
    have hg : X ≤ -16 → ∃ N : ℤ, X = N * 2 ^ (-48 : ℤ) := by
      intro h16
      have hb : (2 : ℝ) ^ (4 : ℤ) ≤ |val x| := by
        rw [← hX, abs_of_neg (by linarith only [h16])]; norm_num; linarith only [h16]
      obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_val hx) 4 hb
      exact ⟨m, by rw [← hX] at hm; rw [hm]; norm_num⟩
    exact le_trans (by norm_num) (lgam_neg_lb hn hreg hg miss)
  · obtain ⟨y, hy⟩ := not_forall.1 hz
    obtain ⟨hmem, hsome⟩ := Classical.not_imp.1 hy
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 hsome
    have := (zEval_spec_low y hmem v hv).2
    rwa [← w0] at this

end Mathri.Lgamma
