/-
**Stirling's path** of the fast binary64 `tgamma`, `8.5 ≤ x < tgammaTop` (`tgFastStir_spec`):
`e^{stirDD(x, lnDD x)}` within `2^-66·Γ(x)`. `stir_ln_spec`, shared with the reflection, bounds
`log Γ(y)` for `y ≤ 177`, and `exp_path` turns a bound on the logarithm into one on `e^L`.
-/
module

public import Mathri.Tgamma.F64.CR.Fast
public import Mathri.Tgamma.F64.CR.FastLo
public import Mathri.Lgamma.F64.CR.FastExp
public import Mathri.Lgamma.F64.CR.FastLn
public import Mathri.Lgamma.F64.CR.FastStirK
import Mathri.Lgamma.F64.CR.FastStirC
import Mathri.Lgamma.F64.CR.FastStirTail
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats
open Mathri.Lgamma

set_option exponentiation.threshold 2000

/-- `log Γ(y)` for `8.5 ≤ y ≤ 177`. -/
theorem lgamma_le_739 {y : ℝ} (hy : 2 ≤ y) (hy2 : y ≤ 177) :
    0 ≤ Real.log (Real.Gamma y) ∧ Real.log (Real.Gamma y) ≤ 739 := by
  have mono := Real.Gamma_strictMonoOn_Ici.monotoneOn
  have h1 : Real.Gamma 2 ≤ Real.Gamma y := mono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hy) hy
  have h2 : Real.Gamma y ≤ Real.Gamma 177 :=
    mono (Set.mem_Ici.2 hy) (Set.mem_Ici.2 (by norm_num)) hy2
  rw [Real.Gamma_two] at h1
  have e : Real.Gamma 177 = (Nat.factorial 176 : ℝ) := by
    have := Real.Gamma_nat_eq_factorial 176
    norm_num only [Nat.cast_ofNat] at this ⊢
    exact this
  have f : (Nat.factorial 176 : ℝ) ≤ 2 ^ 1065 := by
    have : Nat.factorial 176 ≤ 2 ^ 1065 := by norm_num [Nat.factorial_succ]
    exact_mod_cast this
  refine ⟨Real.log_nonneg h1, ?_⟩
  have h3 := Real.log_le_log (lt_of_lt_of_le one_pos h1) ((h2.trans_eq e).trans f)
  rw [Real.log_pow] at h3
  have l2 := Real.log_two_lt_d9
  push_cast at h3
  linarith only [h3, l2]

private theorem zero_word : Fin64 (fw 0) ∧ val (fw 0) = 0 := by
  obtain ⟨f, v⟩ := of_decodes (w := 0) (q := 0) (by decide +kernel)
  rw [Rat.cast_zero] at v
  exact ⟨f, v⟩

/-- The low part of `stirDD`, for `y ≤ 177`: at most `2^-40`. -/
private theorem stir_lo (nf : Bool) {y : Binary64} {ly : Binary64 × Binary64} (fy : Fin64 y)
    (fh : Fin64 ly.1) (fl : Fin64 ly.2) (hy : 17 / 2 ≤ val y) (hy2 : val y ≤ 177)
    (hl1 : |val ly.1| ≤ 100) (hl2 : |val ly.2| ≤ 1 / 2 ^ 44)
    (hv : |val (stirDD nf y ly).1 + val (stirDD nf y ly).2| ≤ 740)
    (hl : |val (stirDD nf y ly).2| ≤ val y / 2 ^ 44) :
    |val (stirDD nf y ly).2| ≤ 1 / 2 ^ 41 := by
  set Y := val y with hY
  have Y0 : 0 < Y := by linarith only [hy]
  have hy52 : Y < 2 ^ 52 := lt_of_le_of_lt hy2 (by norm_num)
  set one : Binary64 := fw 0x3ff0000000000000 with hone
  set half : Binary64 := fw 0x3fe0000000000000 with hhalf
  set r := one / y with hrd
  set rr := if nf then (one - r * y) - pdTP nf r y (r * y) else pdMA nf (-r) y one with hrr
  set rl := rr * r with hrl
  obtain ⟨fr, frl, er, r0, rle, -, rlb⟩ := st_inv nf fy hy hy52
  rw [← hone, ← hrd] at fr er r0 rle
  rw [← hone, ← hrd] at frl rlb
  rw [← hrr, ← hrl] at frl rlb
  rw [← hY] at er rle
  set x := 1 / Y with hx
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 2 / 17 := by rw [hx, div_le_iff₀ Y0]; linarith only [hy]
  have xl : 1 / 2 ^ 8 ≤ x := one_div_le_one_div_of_le Y0 (hy2.trans (by norm_num))
  have er' : |val r - x| ≤ x * (101 / 100 / 2 ^ 53) := by
    refine er.trans ?_
    have eta : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 8 * (1 / 100 / 2 ^ 53) := by norm_num
    have m := mul_le_mul_of_nonneg_right xl (show (0 : ℝ) ≤ 1 / 100 / 2 ^ 53 by positivity)
    have e : x * (101 / 100 / 2 ^ 53) = x / 2 ^ 53 + x * (1 / 100 / 2 ^ 53) := by ring
    linarith only [eta, m, e]
  obtain ⟨fT, -, Tb⟩ := st_tail nf fr x0.le x1 er' r0
  set T := r * r * hornD nf (r * r) ((List.range 15).map fun k => fcw (11 + k)) with hT
  obtain ⟨fa1, fa6, -, a1b, a6b, f7, f8, -, b7, b8⟩ := stHead
  have h400 : ∀ z : ℝ, z ≤ 2 ^ 20 → z ≤ 2 ^ 400 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h64 : ∀ z : ℝ, z ≤ 2 ^ 20 → z ≤ 2 ^ 64 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  -- `S`
  have r1 : |val r| ≤ 1 := by
    rw [abs_of_nonneg r0]
    refine rle.trans ?_
    have := mul_le_mul_of_nonneg_right x1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 50 by positivity)
    exact this.trans (by norm_num)
  have c55 : (1 : ℝ) / 2 ^ 55 ≤ 1 := by norm_num
  obtain ⟨s1, s2, -, slo, shi⟩ := ddAddD_spec (a := (fcw 10, fcw 6)) (b := T)
    (A := 1) (α := 1) (B := 1) fa1 fa6 fT (a1b.trans (by norm_num)) (a6b.trans c55)
    (Tb.trans (by norm_num)) (h400 _ (by norm_num)) (h400 _ (by norm_num))
    (h400 _ (by norm_num))
  set S := ddAddD (fcw 10, fcw 6) T with hS
  have slo1 : |val S.2| ≤ 1 := slo.trans (by norm_num)
  have shi1 : |val S.1| ≤ 2 := by
    have h1 := abs_sub_abs_le_abs_sub (val S.1) (val (fcw 10) + val T)
    have h2 := abs_add_le (val (fcw 10)) (val T)
    have c : (1 : ℝ) / 2 ^ 50 * (1 + 1) + 2 * 1 + 1 / 2 ^ 280 ≤ 21 / 10 := by norm_num
    have h3 : |val (fcw 10)| + |val T| ≤ 1 / 10 := by
      linarith only [a1b, Tb, show (84 : ℝ) / 1000 + 1 / 20000 ≤ 1 / 10 by norm_num]
    have shi' : |val S.1 - (val (fcw 10) + val T)| ≤ 1 / 2 ^ 49 + 2 * |val (fcw 6)| +
        1 / 2 ^ 280 := by
      obtain ⟨-, -, -, -, h⟩ := ddAddD_spec (a := (fcw 10, fcw 6)) (b := T)
        (A := 1) (α := |val (fcw 6)|) (B := 1) fa1 fa6 fT (a1b.trans (by norm_num)) le_rfl
        (Tb.trans (by norm_num)) (h400 _ (by norm_num))
        (h400 _ ((a6b.trans c55).trans (by norm_num))) (h400 _ (by norm_num))
      refine h.trans (le_of_eq ?_); ring
    have c2 : (1 : ℝ) / 2 ^ 49 + 2 * (1 / 2 ^ 55) + 1 / 2 ^ 280 ≤ 1 := by norm_num
    linarith only [h1, h2, h3, shi', a6b, c2]
  have rlb1 : |val rl| ≤ 1 := rlb.trans (by norm_num)
  obtain ⟨p1, p2, -, plo, -⟩ := ddMul_spec nf (a := S) (b := (r, rl)) (A := 2) (α := 1)
    (B := 1) (β := 1 / 2 ^ 52) s1 s2 fr frl shi1 slo1 r1 rlb (h64 _ (by norm_num))
    (h64 _ (by norm_num)) (h64 _ (by norm_num)) (h64 _ (by norm_num))
  set P := ddMul nf S (r, rl) with hP
  -- `a`
  have hhv : ExecFloat.Binary.toRat? half = some (1 / 2) := by
    change ExecFloat.Binary.toRat? (fw 0x3fe0000000000000) = some (1 / 2)
    decide +kernel
  have fhalf : Fin64 half :=
    FloatLib.Floats.Formats.BinaryInterchange.Model.Algebraic.isFinite_of_toRat?_eq_some
      (value := ExecFloat.Binary.toModel half) hhv
  have vhalf : val half = 1 / 2 := by
    have h : val half = ((1 / 2 : ℚ) : ℝ) := ExecFloat.Binary.toReal_of_toRat?_eq_some hhv
    rw [h]; push_cast; rfl
  have big1 : ∀ z : ℝ, z ≤ 2 ^ 20 → z ≤ 2 ^ 1000 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have yh : |val y - val half| ≤ 177 := by
    rw [← hY, vhalf, abs_of_nonneg (by linarith only [hy])]; linarith only [hy2]
  obtain ⟨fm, -, em⟩ := op_sub fy fhalf (yh.trans (big1 _ (by norm_num)))
  have mY : |val (y - half)| ≤ 200 := by
    have h1 := abs_sub_abs_le_abs_sub (val (y - half)) (val y - val half)
    have h2 := mul_le_mul_of_nonneg_left yh (show (0 : ℝ) ≤ 1 / 2 ^ 53 by positivity)
    have c : (1 : ℝ) / 2 ^ 53 * 177 + 1 / 2 ^ 1000 + 177 ≤ 200 := by norm_num
    linarith only [h1, h2, em, yh, c]
  obtain ⟨a1, a2, -, alo, ahi⟩ := ddMulD_spec nf (a := ly) (b := y - half)
    (A := 100) (α := 1 / 2 ^ 44) (B := 200) fh fl fm hl1 hl2 mY (h64 _ (by norm_num))
    (h64 _ (by norm_num)) (h64 _ (by norm_num))
  set a := ddMulD nf ly (y - half) with ha
  have a2b : |val a.2| ≤ 1 := alo.trans (by norm_num)
  have a1b' : |val a.1| ≤ 30000 := by
    have h1 := abs_sub_abs_le_abs_sub (val a.1) (val ly.1 * val (y - half))
    have h2 := mul_le_mul hl1 mY (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 100)
    rw [← abs_mul] at h2
    have c : ((1 : ℝ) / 2 ^ 50 * 100 + 2 * (1 / 2 ^ 44)) * 200 + 1 / 2 ^ 280 ≤ 1 := by norm_num
    linarith only [h1, h2, ahi, c]
  -- `b = a - y`
  have fny : Fin64 (-y) := neg_fin fy
  have vny : |val (-y)| ≤ 177 := by
    rw [val_neg fy, abs_neg, ← hY, abs_of_pos Y0]; exact hy2
  obtain ⟨b1, b2, -, blo, bhi⟩ := ddAddD_spec (a := a) (b := -y)
    (A := 30000) (α := 1) (B := 177) a1 a2 fny a1b' a2b vny (h400 _ (by norm_num))
    (h400 _ (by norm_num)) (h400 _ (by norm_num))
  set b := ddAddD a (-y) with hb
  have b2b : |val b.2| ≤ 1 := blo.trans (by norm_num)
  have b1b : |val b.1| ≤ 31000 := by
    have h1 := abs_sub_abs_le_abs_sub (val b.1) (val a.1 + val (-y))
    have h2 := abs_add_le (val a.1) (val (-y))
    have c : (1 : ℝ) / 2 ^ 50 * (30000 + 177) + 2 * 1 + 1 / 2 ^ 280 ≤ 3 := by norm_num
    linarith only [h1, h2, a1b', vny, bhi, c]
  -- `c = b + log(2π)/2`
  obtain ⟨c1, c2, -, clo, chi⟩ := ddAdd_spec (a := b) (b := (fcw 7, fcw 8))
    (A := 31000) (α := 1) (B := 1) (β := 1) b1 b2 f7 f8 b1b b2b b7
    (b8.trans (by norm_num)) (h400 _ (by norm_num)) (h400 _ (by norm_num))
    (h400 _ (by norm_num)) (h400 _ (by norm_num))
  set c := ddAdd b (fcw 7, fcw 8) with hc
  have c2b : |val c.2| ≤ 1 := clo.trans (by norm_num)
  have c1b : |val c.1| ≤ 32000 := by
    have h1 := abs_sub_abs_le_abs_sub (val c.1) (val b.1 + val (fcw 7))
    have h2 := abs_add_le (val b.1) (val (fcw 7))
    have n : (1 : ℝ) / 2 ^ 50 * (31000 + 1) + 2 * (1 + 1) + 1 / 2 ^ 280 ≤ 5 := by norm_num
    linarith only [h1, h2, b1b, b7, chi, n]
  have P1 : |val P.1| ≤ 3 := by
    obtain ⟨-, -, -, -, h⟩ := ddMul_spec nf (a := S) (b := (r, rl)) (A := 2) (α := 1 / 2 ^ 40)
      (B := 1) (β := 1 / 2 ^ 52) s1 s2 fr frl shi1
      (slo.trans (by
        have h6 := a6b
        have c : (1 : ℝ) / 2 ^ 51 * (1 + 1) + 1 / 2 ^ 50 * 1 + 1 / 2 ^ 280 ≤ 1 / 2 ^ 40 := by
          norm_num
        exact c)) r1 rlb (h64 _ (by norm_num)) (h64 _ (by norm_num)) (h64 _ (by norm_num))
      (h64 _ (by norm_num))
    have h1 := abs_sub_abs_le_abs_sub (val P.1) (val S.1 * val r)
    have h2 := mul_le_mul shi1 r1 (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    rw [← abs_mul] at h2
    have n : (1 : ℝ) / 2 ^ 50 * (2 * 1) + 2 * (2 * (1 / 2 ^ 52) + 1 / 2 ^ 40 * 1) + 1 / 2 ^ 280
        ≤ 1 := by norm_num
    linarith only [h1, h2, h, n]
  have P2 : |val P.2| ≤ 1 / 2 ^ 40 := by
    obtain ⟨-, -, -, h, -⟩ := ddMul_spec nf (a := S) (b := (r, rl)) (A := 2) (α := 1 / 2 ^ 48)
      (B := 1) (β := 1 / 2 ^ 52) s1 s2 fr frl shi1
      (slo.trans (by
        have n : (1 : ℝ) / 2 ^ 51 * (1 + 1) + 1 / 2 ^ 50 * 1 + 1 / 2 ^ 280 ≤ 1 / 2 ^ 48 := by
          norm_num
        exact n)) r1 rlb (h64 _ (by norm_num)) (h64 _ (by norm_num)) (h64 _ (by norm_num))
      (h64 _ (by norm_num))
    exact h.trans (by norm_num)
  have eq : stirDD nf y ly = ddAdd c P := rfl
  rw [eq] at hv hl ⊢
  have hlo := fd_add_lo (a := c) (b := P) c1 c2 p1 p2 (h400 _ (c1b.trans (by norm_num))) c2b
    (h400 _ (P1.trans (by norm_num))) (P2.trans (by norm_num))
  -- a first bound on `c.2`
  have c2s : |val c.2| ≤ 1 / 2 ^ 30 := clo.trans (by norm_num)
  have H : |val (ddAdd c P).1| ≤ 741 := by
    have h1 := abs_sub_abs_le_abs_sub (val (ddAdd c P).1)
      (val (ddAdd c P).1 + val (ddAdd c P).2)
    rw [sub_add_cancel_left, abs_neg] at h1
    have n : (177 : ℝ) / 2 ^ 44 ≤ 1 := by norm_num
    have h2 : Y / 2 ^ 44 ≤ 177 / 2 ^ 44 := by gcongr
    linarith only [h1, hv, hl, h2, n]
  have n : (1 : ℝ) / 2 ^ 51 * 741 + 1 / 2 ^ 49 * (1 / 2 ^ 30 + 1 / 2 ^ 40) + 1 / 2 ^ 900 ≤
      1 / 2 ^ 41 := by norm_num
  have m1 := mul_le_mul_of_nonneg_left H (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
  have m2 := mul_le_mul_of_nonneg_left (add_le_add c2s P2)
    (show (0 : ℝ) ≤ 1 / 2 ^ 49 by positivity)
  linarith only [hlo, m1, m2, n]

/-- **Stirling's `log Γ(y)` from `lnDD y`**, `8.5 ≤ y ≤ 177`. -/
theorem stir_ln_spec (nf : Bool) {y : Binary64} (fy : Fin64 y) (hy : 17 / 2 ≤ val y)
    (hy2 : val y ≤ 177) :
    let L := stirDD nf y (lnDD nf (y, fw 0))
    Fin64 L.1 ∧ Fin64 L.2 ∧
      |val L.1 + val L.2 - Real.log (Real.Gamma (val y))| ≤
        1 / 2 ^ 67 + 177 * (1 / 2 ^ 90 + 1 / 2 ^ 78) ∧
      |val L.1| ≤ 740 ∧ |val L.2| ≤ 1 / 2 ^ 41 := by
  intro L
  set Y := val y with hY
  have Y0 : 0 < Y := by linarith only [hy]
  obtain ⟨f0, v0⟩ := zero_word
  have hpos : (2 : ℝ) ^ (-1022 : ℤ) ≤ val (y, fw 0).1 := by
    have n : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 := zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num)
    exact n.trans (by change (1 : ℝ) ≤ Y; linarith only [hy])
  obtain ⟨l1, l2, le, llo⟩ := lnDD_spec nf (a := (y, fw 0)) fy f0 hpos (by
    change |val (fw 0)| ≤ Y / 2 ^ 50
    rw [v0, abs_zero]; positivity)
  change |_ - Real.log (Y + val (fw 0))| ≤ _ at le
  change |_| ≤ (1 + |Real.log (Y + val (fw 0))|) / 2 ^ 50 at llo
  rw [v0, add_zero] at le llo
  set ly := lnDD nf (y, fw 0) with hly
  have lY : 0 ≤ Real.log Y ∧ Real.log Y ≤ 6 := by
    refine ⟨Real.log_nonneg (by linarith only [hy]), ?_⟩
    have h1 : Real.log Y ≤ Real.log (2 ^ 8) := Real.log_le_log Y0 (hy2.trans (by norm_num))
    rw [Real.log_pow] at h1
    have l2 := Real.log_two_lt_d9
    push_cast at h1
    linarith only [h1, l2]
  have ly2 : |val ly.2| ≤ 1 / 2 ^ 47 := by
    refine llo.trans ?_
    rw [abs_of_nonneg lY.1]
    have n : (1 + 6 : ℝ) / 2 ^ 50 ≤ 1 / 2 ^ 47 := by norm_num
    exact le_trans (by gcongr; exact lY.2) n
  have ly2' : |val ly.2| ≤ 1 / 2 ^ 44 := ly2.trans (by norm_num)
  have ly1 : |val ly.1| ≤ 100 := by
    have h1 := abs_sub_abs_le_abs_sub (val ly.1 + val ly.2) (Real.log Y)
    have h2 : |val ly.1| ≤ |val ly.1 + val ly.2| + |val ly.2| := by
      have := abs_sub (val ly.1 + val ly.2) (val ly.2)
      rwa [add_sub_cancel_right] at this
    rw [abs_of_nonneg lY.1] at h1
    have n : (1 : ℝ) / 2 ^ 78 + 1 / 2 ^ 44 ≤ 1 := by norm_num
    linarith only [h1, h2, le, ly2', n, lY.2]
  obtain ⟨g1, g2, ge, glo⟩ := stirDD_spec nf fy l1 l2 hy
    (lt_of_le_of_lt hy2 (by norm_num)) ly2' (ε := 1 / 2 ^ 78) (by norm_num) le
  rw [← hY] at ge glo
  have lg := lgamma_le_739 (y := Y) (by linarith only [hy]) hy2
  have err : |val L.1 + val L.2 - Real.log (Real.Gamma Y)| ≤
      1 / 2 ^ 67 + 177 * (1 / 2 ^ 90 + 1 / 2 ^ 78) := by
    refine ge.trans ?_
    have e : 1 / 2 ^ 67 + Y / 2 ^ 90 + Y * (1 / 2 ^ 78) =
        1 / 2 ^ 67 + Y * (1 / 2 ^ 90 + 1 / 2 ^ 78) := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right hy2
      (show (0 : ℝ) ≤ 1 / 2 ^ 90 + 1 / 2 ^ 78 by positivity)
    linarith only [this]
  have small : (1 : ℝ) / 2 ^ 67 + 177 * (1 / 2 ^ 90 + 1 / 2 ^ 78) ≤ 1 / 2 := by norm_num
  have hv : |val L.1 + val L.2| ≤ 7395 / 10 := by
    have h1 := abs_sub_abs_le_abs_sub (val L.1 + val L.2) (Real.log (Real.Gamma Y))
    rw [abs_of_nonneg lg.1] at h1
    linarith only [h1, err, small, lg.2]
  have lo := stir_lo nf fy l1 l2 hy hy2 ly1 ly2' (hv.trans (by norm_num)) glo
  refine ⟨g1, g2, err, ?_, lo⟩
  have h2 : |val L.1| ≤ |val L.1 + val L.2| + |val L.2| := by
    have := abs_sub (val L.1 + val L.2) (val L.2)
    rwa [add_sub_cancel_right] at this
  have n : (1 : ℝ) / 2 ^ 41 ≤ 1 / 2 := by norm_num
  linarith only [h2, hv, lo, n]

/-- **`e^L` from a bound on `L`**: with `L` within `2^-66 - 2^-70` of `log G`. -/
theorem exp_path (nf : Bool) {L : Binary64 × Binary64} (fh : Fin64 L.1) (fl : Fin64 L.2)
    (hL : |val L.1| ≤ 745) (hl : |val L.2| ≤ 1 / 2 ^ 40) {G δ : ℝ} (G0 : 0 < G)
    (hδ : |val L.1 + val L.2 - Real.log G| ≤ δ) (hδ2 : δ ≤ 1 / 2 ^ 66 - 1 / 2 ^ 70) :
    let r := expDD nf L
    Fin64 r.1.1 ∧ Fin64 r.1.2 ∧ |(val r.1.1 + val r.1.2) * 2 ^ r.2 - G| ≤ G / 2 ^ 66 ∧
      99 / 100 ≤ val r.1.1 ∧ val r.1.1 ≤ 201 / 100 ∧ |val r.1.2| ≤ 1 / 2 ^ 48 := by
  intro r
  obtain ⟨a, b, e, c, d, f⟩ := expDD_spec nf fh fl hL hl
  refine ⟨a, b, ?_, c, d, f⟩
  set x := val L.1 + val L.2 - Real.log G with hx
  have eE : Real.exp (val L.1 + val L.2) = G * Real.exp x := by
    rw [hx, show val L.1 + val L.2 = Real.log G + (val L.1 + val L.2 - Real.log G) by ring,
      Real.exp_add, Real.exp_log G0]
    ring_nf
  rw [eE] at e
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans hδ
  have x1 : |x| ≤ 1 := by
    have n : (1 : ℝ) / 2 ^ 66 - 1 / 2 ^ 70 ≤ 1 := by norm_num
    exact hδ.trans (hδ2.trans n)
  have hq := Real.abs_exp_sub_one_sub_id_le x1
  have sq : x ^ 2 ≤ 1 / 2 ^ 130 := by
    rw [← sq_abs]
    have h : |x| ≤ 1 / 2 ^ 65 := by
      have n : (1 : ℝ) / 2 ^ 66 - 1 / 2 ^ 70 ≤ 1 / 2 ^ 65 := by norm_num
      exact hδ.trans (hδ2.trans n)
    have := pow_le_pow_left₀ (abs_nonneg x) h 2
    exact this.trans (le_of_eq (by rw [div_pow, one_pow, ← pow_mul]))
  have h1 : |Real.exp x - 1| ≤ δ + 1 / 2 ^ 130 := by
    have := abs_add_le (Real.exp x - 1 - x) x
    rw [sub_add_cancel] at this
    linarith only [this, hq, sq, hδ]
  have h2 : Real.exp x ≤ 2 := by
    have := (abs_le.1 h1).2
    have n : (1 : ℝ) / 2 ^ 66 - 1 / 2 ^ 70 + 1 / 2 ^ 130 ≤ 1 := by norm_num
    linarith only [this, hδ2, n]
  have t := abs_sub_le ((val r.1.1 + val r.1.2) * 2 ^ r.2) (G * Real.exp x) G
  have h3 : |G * Real.exp x - G| = G * |Real.exp x - 1| := by
    rw [← abs_of_pos G0, ← abs_mul, abs_of_pos G0]; ring_nf
  have h4 := mul_le_mul_of_nonneg_left h1 G0.le
  have h5 := mul_le_mul_of_nonneg_left h2 G0.le
  have n : δ + 1 / 2 ^ 130 + 2 / 2 ^ 78 ≤ 1 / 2 ^ 66 := by
    have n' : (1 : ℝ) / 2 ^ 66 - 1 / 2 ^ 70 + 1 / 2 ^ 130 + 2 / 2 ^ 78 ≤ 1 / 2 ^ 66 := by
      norm_num
    linarith only [n', hδ2]
  have h6 := mul_le_mul_of_nonneg_left n G0.le
  have e1 : G * (δ + 1 / 2 ^ 130 + 2 / 2 ^ 78) =
      G * (δ + 1 / 2 ^ 130) + G * 2 / 2 ^ 78 := by ring
  have e2 : G * (1 / 2 ^ 66) = G / 2 ^ 66 := by ring
  linarith only [t, e, h3, h4, h5, h6, e1, e2]

/-- **Stirling's path**: within `2^-66·Γ(x)` (measured `2^-69.5`). -/
theorem tgFastStir_spec (nf : Bool) {x : Binary64} (fx : Fin64 x) (hx : 17 / 2 ≤ val x)
    (hx1 : val x < Mathri.TMD.tgammaTop) :
    let r := tgFastStir nf x
    Fin64 r.1.1 ∧ Fin64 r.1.2 ∧
      |(val r.1.1 + val r.1.2) * 2 ^ r.2 - Real.Gamma (val x)| ≤ Real.Gamma (val x) / 2 ^ 66 ∧
      99 / 100 ≤ val r.1.1 ∧ val r.1.1 ≤ 201 / 100 ∧ |val r.1.2| ≤ 1 / 2 ^ 48 := by
  intro r
  have hx2 : val x ≤ 177 := by
    have n : Mathri.TMD.tgammaTop ≤ 177 := by
      unfold Mathri.TMD.tgammaTop; norm_num
    exact hx1.le.trans n
  obtain ⟨a, b, e, c, d⟩ := stir_ln_spec nf fx hx hx2
  have G0 : 0 < Real.Gamma (val x) := Real.Gamma_pos_of_pos (by linarith only [hx])
  exact exp_path nf a b (c.trans (by norm_num)) (d.trans (by norm_num)) G0 e (by norm_num)

end Mathri.Tgamma
