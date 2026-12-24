/-
Stirling's series of the fast paths (`Mathri.Lgamma.stirDD`): for `8.5 ≤ y < 2^52` and a
double-double `ly` within `ε` of `log y`, within `2^-67 + y·2^-90 + y·ε` of `log Γ(y)`
(`stirDD_spec`).

`r = 1/y` as a double-double (`st_inv`), the fifteen terms in `q = r²` (`st_tail`), `s1 + q·S(q)`
times `r` (the sixteen corrections of `Mathri.Real.stirCorrK`), and the main term
`(y - 1/2)·ly - y + log(2π)/2`; the remainder is `Mathri.Real.abs_stirEK_le`.
-/
module

public import Mathri.Lgamma.F64.CR.FastStirTail

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

private theorem of_toRat {x : Binary64} {q : ℚ} (h : ExecFloat.Binary.toRat? x = some q) :
    Fin64 x ∧ val x = q :=
  ⟨FloatLib.Floats.Formats.BinaryInterchange.Model.Algebraic.isFinite_of_toRat?_eq_some
    (value := ExecFloat.Binary.toModel x) h, ExecFloat.Binary.toReal_of_toRat?_eq_some h⟩

/-! ## Stirling's formula -/

private theorem stirA_zero : stirA 0 = 1 / 12 := by
  unfold stirA
  rw [show 2 * 0 + 2 = 2 from rfl, bernoulli_two]
  norm_num

/-- The remainder after the sixteen corrections, at `y ≥ 8.5`. -/
private theorem st_rem {Y : ℝ} (hY : 17 / 2 ≤ Y) : |stirEK 16 Y| ≤ 48 / 10 ^ 23 := by
  have Y0 : 0 < Y := by linarith only [hY]
  refine (abs_stirEK_le (by norm_num) Y0).trans ?_
  have h1 : (17 / 2 : ℝ) ^ (2 * 16 - 1) ≤ Y ^ (2 * 16 - 1) := pow_le_pow_left₀ (by norm_num) hY _
  have h2 : (2 * (31415 / 10000) : ℝ) ^ (2 * 16) ≤ (2 * Real.pi) ^ (2 * 16) := by
    have := Real.pi_gt_d4
    exact pow_le_pow_left₀ (by norm_num) (by linarith only [this]) _
  have D : stirDK 16 ≤
      4 * ((2 * 16 - 1).factorial : ℝ) / (2 * (31415 / 10000)) ^ (2 * 16) := by
    unfold stirDK
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2
  have B : (0 : ℝ) < ((2 * 16 - 1 : ℕ) : ℝ) * (17 / 2) ^ (2 * 16 - 1) := by positivity
  refine (div_le_div₀ (by positivity) D B
    (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _))).trans ?_
  norm_num [Nat.factorial]

/-- `y - 1/2` is a grid point. -/
private theorem st_half {y : Binary64} (fy : Fin64 y) (hy : 17 / 2 ≤ val y)
    (hy2 : val y < 2 ^ 52) : OnGrid (val y - 1 / 2) := by
  set Y := val y with hY
  obtain ⟨m, e, hm, hm', he⟩ := onGrid_val fy
  rw [← hY] at hm
  rcases le_or_gt 0 e with e0 | e0
  · obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le e0
    rw [zpow_natCast] at hm
    set k : ℤ := m * 2 ^ n with hk
    have hk' : Y = k := by rw [hm, hk]; push_cast; ring
    have k1 : k < 2 ^ 52 := by exact_mod_cast hk' ▸ hy2
    have k0 : 8 < k := by
      have : (8 : ℝ) < k := by rw [← hk']; linarith only [hy]
      exact_mod_cast this
    refine ⟨2 * k - 1, -1, ?_, ?_, by norm_num⟩
    · rw [hk', zpow_neg_one]; push_cast; ring
    · rw [abs_of_pos (by omega)]; omega
  · obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ -e - 1 by omega)
    have ee : e = -(n + 1 : ℕ) := by push_cast; omega
    have P2n : (0 : ℝ) < 2 ^ n := by positivity
    have key : Y - 1 / 2 = ((m - 2 ^ n : ℤ) : ℝ) * 2 ^ e := by
      rw [hm, ee, zpow_neg, zpow_natCast, pow_succ]
      push_cast; field_simp
    refine ⟨m - 2 ^ n, e, key, ?_, he⟩
    have pos : (0 : ℝ) < ((m - 2 ^ n : ℤ) : ℝ) := by
      refine pos_of_mul_pos_left ?_ (two_zpow_pos e).le
      rw [← key]; linarith only [hy]
    have pos' : 0 < m - 2 ^ n := by exact_mod_cast pos
    have : (0 : ℤ) ≤ 2 ^ n := by positivity
    have := abs_lt.1 hm'
    rw [abs_of_pos pos']; omega

/-- **The series part** `s = (s1 + T)·(r + rl)`. -/
private theorem st_prod (nf : Bool) {r rl T : Binary64} (fr : Fin64 r) (frl : Fin64 rl)
    (fT : Fin64 T) {x X F : ℝ} (x0 : 0 < x) (x1 : x ≤ 2 / 17) (xl : 1 / 2 ^ 52 ≤ x)
    (rle : val r ≤ x * (1 + 1 / 2 ^ 50)) (r0 : 0 ≤ val r)
    (rsum : |val r + val rl - x| ≤ 1 / 2 ^ 100) (rlb : |val rl| ≤ 1 / 2 ^ 52)
    (eT : |val T - X * F| ≤ 48 / 10 ^ 21) (Tb : |val T| ≤ 1 / 20000) :
    let P := ddMul nf (ddAddD (fcw 10, fcw 6) T) (r, rl)
    Fin64 P.1 ∧ Fin64 P.2 ∧ |val P.1| ≤ 11 / 1000 ∧ |val P.2| ≤ 1 / 2 ^ 56 ∧
      |val P.1 + val P.2 - x * (1 / 12 + X * F)| ≤ 58 / 10 ^ 22 := by
  intro P0
  obtain ⟨fa1, fa6, ea, a1b, a6b, -, -, -, -, -⟩ := stHead
  have h400 : ∀ z : ℝ, z ≤ 2 ^ 60 → z ≤ 2 ^ 400 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h64 : ∀ z : ℝ, z ≤ 2 ^ 60 → z ≤ 2 ^ 64 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have small : ∀ z : ℝ, z ≤ 1 → z ≤ 2 ^ 60 := fun z h => h.trans (one_le_pow₀ (by norm_num))
  -- `S = s1 + q·S(q)`
  obtain ⟨g1, g2, serr, slo, shi⟩ := ddAddD_spec (a := (fcw 10, fcw 6)) (b := T)
    (A := 84 / 1000) (α := 1 / 2 ^ 55) (B := 1 / 20000) fa1 fa6 fT a1b a6b Tb
    (h400 _ (small _ (by norm_num))) (h400 _ (small _ (by norm_num)))
    (h400 _ (small _ (by norm_num)))
  set S := ddAddD (fcw 10, fcw 6) T with hS
  change |val S.1 + val S.2 - (val (fcw 10) + val (fcw 6) + val T)| ≤ _ at serr
  change |val S.2| ≤ _ at slo
  change |val S.1 - (val (fcw 10) + val T)| ≤ _ at shi
  have S2 : |val S.2| ≤ 1 / 2 ^ 52 := slo.trans (by norm_num)
  have S1 : |val S.1| ≤ 85 / 1000 := by
    have h1 := abs_le_of_sub shi
    have h2 := abs_add_le (val (fcw 10)) (val T)
    have n : (1 : ℝ) / 2 ^ 50 * (84 / 1000 + 1 / 20000) + 2 * (1 / 2 ^ 55) + 1 / 2 ^ 280 +
        (84 / 1000 + 1 / 20000) ≤ 85 / 1000 := by norm_num
    linarith only [h1, h2, a1b, Tb, n]
  have Serr : |val S.1 + val S.2 - (1 / 12 + X * F)| ≤ 49 / 10 ^ 21 := by
    have e : val S.1 + val S.2 - (1 / 12 + X * F) =
        (val S.1 + val S.2 - (val (fcw 10) + val (fcw 6) + val T)) +
        (val (fcw 10) + val (fcw 6) - 1 / 12) + (val T - X * F) := by ring
    have s' : |val S.1 + val S.2 - (val (fcw 10) + val (fcw 6) + val T)| ≤ 1 / 2 ^ 100 :=
      serr.trans (by norm_num)
    have n : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 100 + 48 / 10 ^ 21 ≤ 49 / 10 ^ 21 := by norm_num
    rw [e]
    refine le_trans ?_ n
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add s' ea)) eT)
  -- `s = S·(r + rl)`
  have rb : |val r| ≤ 1 / 8 := by
    rw [abs_of_nonneg r0]
    have := mul_le_mul_of_nonneg_right x1 (show (0 : ℝ) ≤ 1 + 1 / 2 ^ 50 by positivity)
    exact rle.trans (this.trans (by norm_num))
  obtain ⟨m1, m2, merr, mlo, mhi⟩ := ddMul_spec nf (a := S) (b := (r, rl))
    (A := 85 / 1000) (α := 1 / 2 ^ 52) (B := 1 / 8) (β := 1 / 2 ^ 52)
    g1 g2 fr frl S1 S2 rb rlb (h64 _ (small _ (by norm_num))) (h64 _ (small _ (by norm_num)))
    (h64 _ (small _ (by norm_num))) (h64 _ (small _ (by norm_num)))
  set P := ddMul nf S (r, rl) with hP
  change Fin64 P.1 ∧ Fin64 P.2 ∧ _
  change |val P.1 + val P.2 - (val S.1 + val S.2) * (val r + val rl)| ≤ _ at merr
  change |val P.2| ≤ _ at mlo
  change |val P.1 - val S.1 * val r| ≤ _ at mhi
  have P2 : |val P.2| ≤ 1 / 2 ^ 56 := mlo.trans (by norm_num)
  have P1 : |val P.1| ≤ 11 / 1000 := by
    have h1 := abs_le_of_sub mhi
    have h2 : |val S.1 * val r| ≤ 85 / 1000 * (1 / 8) := by
      rw [abs_mul]; exact mul_le_mul S1 rb (abs_nonneg _) (by norm_num)
    have n : (1 : ℝ) / 2 ^ 50 * (85 / 1000 * (1 / 8)) + 2 * (85 / 1000 * (1 / 2 ^ 52) +
        1 / 2 ^ 52 * (1 / 8)) + 1 / 2 ^ 280 + 85 / 1000 * (1 / 8) ≤ 11 / 1000 := by norm_num
    linarith only [h1, h2, n]
  set C := x * (1 / 12 + X * F) with hC
  have Perr : |val P.1 + val P.2 - C| ≤ 58 / 10 ^ 22 := by
    have h1 : |val P.1 + val P.2 - (val S.1 + val S.2) * (val r + val rl)| ≤ 1 / 2 ^ 98 :=
      merr.trans (by norm_num)
    have rs : |val r + val rl| ≤ x * (1 + 1 / 2 ^ 40) := by
      have h := abs_le_of_sub rsum
      rw [abs_of_pos x0] at h
      have m := mul_le_mul_of_nonneg_right xl (show (0 : ℝ) ≤ 1 / 2 ^ 40 by positivity)
      have n : (1 : ℝ) / 2 ^ 100 ≤ 1 / 2 ^ 52 * (1 / 2 ^ 40) := by norm_num
      have e : x * (1 + 1 / 2 ^ 40) = x + x * (1 / 2 ^ 40) := by ring
      linarith only [h, m, n, e]
    have Sm : |1 / 12 + X * F| ≤ 1 := by
      have h := abs_le_of_sub (x := 1 / 12 + X * F) (y := val S.1 + val S.2) (a := 49 / 10 ^ 21)
        ((abs_sub_comm _ _).trans_le Serr)
      have h2 := abs_add_le (val S.1) (val S.2)
      have n : (85 : ℝ) / 1000 + 1 / 2 ^ 52 + 49 / 10 ^ 21 ≤ 1 := by norm_num
      linarith only [h, h2, S1, S2, n]
    have e : (val S.1 + val S.2) * (val r + val rl) - C =
        (val S.1 + val S.2 - (1 / 12 + X * F)) * (val r + val rl) +
        (1 / 12 + X * F) * (val r + val rl - x) := by rw [hC]; ring
    have h2 : |(val S.1 + val S.2) * (val r + val rl) - C| ≤
        49 / 10 ^ 21 * (2 / 17 * (1 + 1 / 2 ^ 40)) + 1 * (1 / 2 ^ 100) := by
      rw [e]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul]
        exact mul_le_mul Serr (rs.trans (mul_le_mul_of_nonneg_right x1 (by positivity)))
          (abs_nonneg _) (by positivity)
      · rw [abs_mul]; exact mul_le_mul Sm rsum (abs_nonneg _) zero_le_one
    have h3 := abs_sub_le (val P.1 + val P.2) ((val S.1 + val S.2) * (val r + val rl)) C
    have n : (1 : ℝ) / 2 ^ 98 + (49 / 10 ^ 21 * (2 / 17 * (1 + 1 / 2 ^ 40)) +
        1 * (1 / 2 ^ 100)) ≤ 58 / 10 ^ 22 := by norm_num
    linarith only [h1, h2, h3, n]
  change Fin64 P.1 ∧ Fin64 P.2 ∧ |val P.1| ≤ 11 / 1000 ∧ |val P.2| ≤ 1 / 2 ^ 56 ∧
    |val P.1 + val P.2 - C| ≤ 58 / 10 ^ 22
  exact ⟨m1, m2, P1, P2, Perr⟩

/-- **Stirling's series** `log Γ(y)` from `ly ≈ log y`. -/
theorem stirDD_spec (nf : Bool) {y : Binary64} {ly : Binary64 × Binary64} (fy : Fin64 y)
    (fh : Fin64 ly.1) (fl : Fin64 ly.2) (hy : 17 / 2 ≤ val y) (hy2 : val y < 2 ^ 52)
    (hl2 : |val ly.2| ≤ 1 / 2 ^ 44) {ε : ℝ} (hε : ε ≤ 1 / 2 ^ 40)
    (hly : |val ly.1 + val ly.2 - Real.log (val y)| ≤ ε) :
    Fin64 (stirDD nf y ly).1 ∧ Fin64 (stirDD nf y ly).2 ∧
      |val (stirDD nf y ly).1 + val (stirDD nf y ly).2 - Real.log (Real.Gamma (val y))| ≤
        1 / 2 ^ 67 + val y / 2 ^ 90 + val y * ε ∧
      |val (stirDD nf y ly).2| ≤ val y / 2 ^ 44 := by
  set Y := val y with hY
  have Y0 : 0 < Y := by linarith only [hy]
  have Y1 : 1 ≤ Y := by linarith only [hy]
  have ε0 : 0 ≤ ε := (abs_nonneg _).trans hly
  set one : Binary64 := fw 0x3ff0000000000000 with hone
  set half : Binary64 := fw 0x3fe0000000000000 with hhalf
  set r := one / y with hrd
  set rr := if nf then (one - r * y) - pdTP nf r y (r * y) else pdMA nf (-r) y one with hrr
  set rl := rr * r with hrl
  obtain ⟨fr, frl, er, r0, rle, rsum, rlb⟩ := st_inv nf fy hy hy2
  rw [← hone, ← hrd] at fr er r0 rle
  rw [← hone, ← hrd] at frl rsum rlb
  rw [← hrr, ← hrl] at frl rsum rlb
  rw [← hY] at er rle rsum
  set x := 1 / Y with hx
  have x0 : 0 < x := by positivity
  have x1 : x ≤ 2 / 17 := by rw [hx, div_le_iff₀ Y0]; linarith only [hy]
  have xl : 1 / 2 ^ 52 ≤ x := one_div_le_one_div_of_le Y0 hy2.le
  have er' : |val r - x| ≤ x * (101 / 100 / 2 ^ 53) := by
    refine er.trans ?_
    have eta : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 52 * (1 / 100 / 2 ^ 53) := by norm_num
    have m := mul_le_mul_of_nonneg_right xl (show (0 : ℝ) ≤ 1 / 100 / 2 ^ 53 by positivity)
    have e : x * (101 / 100 / 2 ^ 53) = x / 2 ^ 53 + x * (1 / 100 / 2 ^ 53) := by ring
    linarith only [eta, m, e]
  obtain ⟨fT, eT, Tb⟩ := st_tail nf fr x0.le x1 er' r0
  set T := r * r * hornD nf (r * r) ((List.range 15).map fun k => fcw (11 + k)) with hT
  set X := x ^ 2 with hX
  set F := ∑ k ∈ Finset.range 15, stirA (k + 1) * X ^ k with hF
  obtain ⟨fa1, fa6, ea, a1b, a6b, f7, f8, e78, b7, b8⟩ := stHead
  have h400 : ∀ z : ℝ, z ≤ 2 ^ 60 → z ≤ 2 ^ 400 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have h64 : ∀ z : ℝ, z ≤ 2 ^ 60 → z ≤ 2 ^ 64 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have small : ∀ z : ℝ, z ≤ 1 → z ≤ 2 ^ 60 := fun z h => h.trans (one_le_pow₀ (by norm_num))
  obtain ⟨m1, m2, P1, P2, Perr⟩ := st_prod nf fr frl fT x0 x1 xl rle r0 rsum rlb eT Tb
  set S := ddAddD (fcw 10, fcw 6) T with hS
  set P := ddMul nf S (r, rl) with hP
  set C := x * (1 / 12 + X * F) with hC
  -- `a = ly·(y - 1/2)`
  have hhv : ExecFloat.Binary.toRat? half = some (1 / 2) := by
    change ExecFloat.Binary.toRat? (fw 0x3fe0000000000000) = some (1 / 2)
    decide +kernel
  obtain ⟨fhalf, vhalf'⟩ := of_toRat hhv
  have vhalf : val half = 1 / 2 := by rw [vhalf']; push_cast; rfl
  have gsub : OnGrid (Y - 1 / 2) := st_half fy hy hy2
  have big1 : ∀ z : ℝ, z ≤ 2 ^ 60 → z ≤ 2 ^ 1000 :=
    fun z h => h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have Y52 : Y ≤ 2 ^ 52 := hy2.le
  obtain ⟨fm, vm, -⟩ := op_sub fy fhalf (by
    rw [← hY, vhalf, abs_of_nonneg (by linarith only [hy])]
    exact big1 _ (le_trans (by linarith only [Y52]) (show (2 : ℝ) ^ 52 ≤ 2 ^ 60 by norm_num)))
  rw [← hY, vhalf, roundAt_of_onGrid gsub] at vm
  have mY : |val (y - half)| ≤ Y := by
    rw [vm, abs_of_nonneg (by linarith only [hy])]; linarith only
  have mY64 : Y ≤ 2 ^ 64 := h64 _ (Y52.trans (by norm_num))
  have lY : 2 ≤ Real.log Y ∧ Real.log Y ≤ 37 := by
    have l2 := Real.log_two_gt_d9
    have l2' := Real.log_two_lt_d9
    constructor
    · have h1 : Real.log 8 ≤ Real.log Y := Real.log_le_log (by norm_num) (by linarith only [hy])
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at h1
      push_cast at h1
      linarith only [h1, l2]
    · have h1 : Real.log Y ≤ Real.log (2 ^ 52) := Real.log_le_log Y0 Y52
      rw [Real.log_pow] at h1
      push_cast at h1
      linarith only [h1, l2']
  have c40 : (1 : ℝ) / 2 ^ 40 ≤ 1 / 100 := by norm_num
  have c44 : (1 : ℝ) / 2 ^ 44 ≤ 1 / 100 := by norm_num
  have ly1 : |val ly.1| ≤ 38 := by
    have h1 := abs_le.1 (hly.trans (hε.trans c40))
    have h2 := abs_le.1 (hl2.trans c44)
    rw [abs_le]
    constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2, lY.1, lY.2]
  obtain ⟨a1, a2, aerr, alo, ahi⟩ := ddMulD_spec nf (a := ly) (b := y - half)
    (A := 38) (α := 1 / 2 ^ 44) (B := Y) fh fl fm ly1 hl2 mY (h64 _ (by norm_num))
    (h64 _ (small _ (by norm_num))) mY64
  set a := ddMulD nf ly (y - half) with ha
  rw [vm] at aerr ahi
  have Ys' : ∀ c d : ℝ, c + 1 / 2 ^ 270 ≤ d → c * Y + 1 / 2 ^ 280 ≤ d * Y := by
    intro c d h
    have h1 := mul_le_mul_of_nonneg_right h Y0.le
    have h2 : (1 : ℝ) / 2 ^ 280 ≤ 1 / 2 ^ 270 * Y :=
      (show (1 : ℝ) / 2 ^ 280 ≤ 1 / 2 ^ 270 by norm_num).trans
        (le_mul_of_one_le_right (by positivity) Y1)
    have e : (c + 1 / 2 ^ 270) * Y = c * Y + 1 / 2 ^ 270 * Y := by ring
    linarith only [h1, h2, e]
  have aerr' : |val a.1 + val a.2 - (val ly.1 + val ly.2) * (Y - 1 / 2)| ≤ 1 / 2 ^ 92 * Y := by
    refine aerr.trans ?_
    exact Ys' _ _ (by norm_num)
  have alo' : |val a.2| ≤ 1 / 2 ^ 44 * Y := alo.trans (Ys' _ _ (by norm_num))
  have a1b : |val a.1| ≤ 39 * Y := by
    have h1 := abs_le_of_sub (ahi.trans (Ys' _ (1 / 2 ^ 40) (by norm_num)))
    have h2 : |val ly.1 * (Y - 1 / 2)| ≤ 38 * Y := by
      rw [abs_mul, abs_of_nonneg (by linarith only [hy] : (0 : ℝ) ≤ Y - 1 / 2)]
      exact mul_le_mul ly1 (by linarith only) (by linarith only [hy]) (by norm_num)
    have m := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 40 + 38 ≤ 39 by norm_num) Y0.le
    have e : (1 / 2 ^ 40 + 38) * Y = 1 / 2 ^ 40 * Y + 38 * Y := by ring
    linarith only [h1, h2, m, e]
  have Y400 : ∀ c : ℝ, 0 ≤ c → c ≤ 100 → c * Y ≤ 2 ^ 400 := by
    intro c c0 c1
    refine h400 _ ((mul_le_mul c1 Y52 Y0.le (by norm_num)).trans (by norm_num))
  -- `b = a - y`
  have fny : Fin64 (-y) := neg_fin fy
  have vny : val (-y) = -Y := by rw [val_neg fy, ← hY]
  obtain ⟨b1, b2, berr, blo, bhi⟩ := ddAddD_spec (a := a) (b := -y)
    (A := 39 * Y) (α := 1 / 2 ^ 44 * Y) (B := Y) a1 a2 fny a1b alo'
    (by rw [vny, abs_neg, abs_of_pos Y0]) (Y400 _ (by norm_num) (by norm_num))
    (Y400 _ (by positivity) (by norm_num))
    (by have := Y400 1 zero_le_one (by norm_num); rwa [one_mul] at this)
  set b := ddAddD a (-y) with hb
  rw [vny] at berr bhi
  have berr' : |val b.1 + val b.2 - (val a.1 + val a.2 + -Y)| ≤ 1 / 2 ^ 93 * Y := by
    refine berr.trans ?_
    have e : 1 / 2 ^ 102 * (39 * Y + Y) + 1 / 2 ^ 50 * (1 / 2 ^ 44 * Y) =
        (40 / 2 ^ 102 + 1 / 2 ^ 94) * Y := by ring
    rw [e]; exact Ys' _ _ (by norm_num)
  have blo' : |val b.2| ≤ 1 / 2 ^ 44 * Y := by
    refine blo.trans ?_
    have e : 1 / 2 ^ 51 * (39 * Y + Y) + 1 / 2 ^ 50 * (1 / 2 ^ 44 * Y) =
        (40 / 2 ^ 51 + 1 / 2 ^ 94) * Y := by ring
    rw [e]; exact Ys' _ _ (by norm_num)
  have b1b : |val b.1| ≤ 41 * Y := by
    have e : 1 / 2 ^ 50 * (39 * Y + Y) + 2 * (1 / 2 ^ 44 * Y) =
        (40 / 2 ^ 50 + 2 / 2 ^ 44) * Y := by ring
    rw [e] at bhi
    have h1 := abs_le_of_sub (bhi.trans (Ys' _ (1 / 2 ^ 40) (by norm_num)))
    have h2 := abs_add_le (val a.1) (-Y)
    rw [abs_neg, abs_of_pos Y0] at h2
    have m := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 40 + 40 ≤ 41 by norm_num) Y0.le
    have e2 : (1 / 2 ^ 40 + 40) * Y = 1 / 2 ^ 40 * Y + 40 * Y := by ring
    linarith only [h1, h2, a1b, m, e2]
  -- `c = b + log(2π)/2`
  obtain ⟨c1, c2, cerr, clo, chi⟩ := ddAdd_spec (a := b) (b := (fcw 7, fcw 8))
    (A := 41 * Y) (α := 1 / 2 ^ 44 * Y) (B := 1) (β := 1 / 2 ^ 50) b1 b2 f7 f8 b1b blo' b7 b8
    (Y400 _ (by norm_num) (by norm_num)) (Y400 _ (by positivity) (by norm_num))
    (h400 _ (small _ le_rfl)) (h400 _ (small _ (by norm_num)))
  set c := ddAdd b (fcw 7, fcw 8) with hc
  change |val c.1 + val c.2 - (val b.1 + val b.2 + (val (fcw 7) + val (fcw 8)))| ≤ _ at cerr
  change |val c.1 - (val b.1 + val (fcw 7))| ≤ _ at chi
  have one_le : ∀ t : ℝ, 0 ≤ t → t ≤ t * Y := fun t t0 => le_mul_of_one_le_right t0 Y1
  have cerr' : |val c.1 + val c.2 - (val b.1 + val b.2 + (val (fcw 7) + val (fcw 8)))| ≤
      1 / 2 ^ 93 * Y := by
    refine cerr.trans ?_
    have h1 := one_le (1 / 2 ^ 102) (by positivity)
    have h2 := one_le (1 / 2 ^ 100) (by positivity)
    have e : 1 / 2 ^ 102 * (41 * Y + 1) + 1 / 2 ^ 50 * (1 / 2 ^ 44 * Y + 1 / 2 ^ 50) =
        (41 / 2 ^ 102 + 1 / 2 ^ 94) * Y + 1 / 2 ^ 102 + 1 / 2 ^ 100 := by ring
    have h3 : (41 / 2 ^ 102 + 1 / 2 ^ 94) * Y + 1 / 2 ^ 102 * Y + 1 / 2 ^ 100 * Y =
        (41 / 2 ^ 102 + 1 / 2 ^ 94 + 1 / 2 ^ 102 + 1 / 2 ^ 100) * Y := by ring
    rw [e]
    refine le_trans (add_le_add (add_le_add (add_le_add le_rfl h1) h2) le_rfl) ?_
    rw [h3]; exact Ys' _ _ (by norm_num)
  have clo' : |val c.2| ≤ 1 / 2 ^ 44 * Y := by
    refine clo.trans ?_
    have h1 := one_le (1 / 2 ^ 51) (by positivity)
    have h2 := one_le (1 / 2 ^ 100) (by positivity)
    have e : 1 / 2 ^ 51 * (41 * Y + 1) + 1 / 2 ^ 50 * (1 / 2 ^ 44 * Y + 1 / 2 ^ 50) =
        (41 / 2 ^ 51 + 1 / 2 ^ 94) * Y + 1 / 2 ^ 51 + 1 / 2 ^ 100 := by ring
    have h3 : (41 / 2 ^ 51 + 1 / 2 ^ 94) * Y + 1 / 2 ^ 51 * Y + 1 / 2 ^ 100 * Y =
        (41 / 2 ^ 51 + 1 / 2 ^ 94 + 1 / 2 ^ 51 + 1 / 2 ^ 100) * Y := by ring
    rw [e]
    refine le_trans (add_le_add (add_le_add (add_le_add le_rfl h1) h2) le_rfl) ?_
    rw [h3]; exact Ys' _ _ (by norm_num)
  have c1b : |val c.1| ≤ 43 * Y := by
    have h0 : |val c.1 - (val b.1 + val (fcw 7))| ≤ 1 / 2 ^ 40 * Y := by
      refine chi.trans ?_
      have h1 := one_le (1 / 2 ^ 50) (by positivity)
      have h2 := one_le (2 / 2 ^ 50) (by positivity)
      have e : 1 / 2 ^ 50 * (41 * Y + 1) + 2 * (1 / 2 ^ 44 * Y + 1 / 2 ^ 50) =
          (41 / 2 ^ 50 + 2 / 2 ^ 44) * Y + 1 / 2 ^ 50 + 2 / 2 ^ 50 := by ring
      have h3 : (41 / 2 ^ 50 + 2 / 2 ^ 44) * Y + 1 / 2 ^ 50 * Y + 2 / 2 ^ 50 * Y =
          (41 / 2 ^ 50 + 2 / 2 ^ 44 + 1 / 2 ^ 50 + 2 / 2 ^ 50) * Y := by ring
      rw [e]
      refine le_trans (add_le_add (add_le_add (add_le_add le_rfl h1) h2) le_rfl) ?_
      rw [h3]; exact Ys' _ _ (by norm_num)
    have h1 := abs_le_of_sub h0
    have h2 := abs_add_le (val b.1) (val (fcw 7))
    have m := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 40 + 42 ≤ 43 by norm_num) Y0.le
    have e : (1 / 2 ^ 40 + 42) * Y = 1 / 2 ^ 40 * Y + 42 * Y := by ring
    linarith only [h1, h2, b1b, b7, m, e, Y1]
  obtain ⟨o1, o2, oerr, olo, -⟩ := ddAdd_spec (a := c) (b := P)
    (A := 43 * Y) (α := 1 / 2 ^ 44 * Y) (B := 11 / 1000) (β := 1 / 2 ^ 56)
    c1 c2 m1 m2 c1b clo' P1 P2 (Y400 _ (by norm_num) (by norm_num))
    (Y400 _ (by positivity) (by norm_num)) (h400 _ (small _ (by norm_num)))
    (h400 _ (small _ (by norm_num)))
  have eq : stirDD nf y ly = ddAdd c P := by
    unfold stirDD
    simp only [← hone, ← hhalf, ← hrd, ← hrr, ← hrl, ← hT, ← hS, ← hP, ← ha, ← hb, ← hc]
  rw [eq]
  set o := ddAdd c P with ho
  have oerr' : |val o.1 + val o.2 - (val c.1 + val c.2 + (val P.1 + val P.2))| ≤
      1 / 2 ^ 93 * Y := by
    refine oerr.trans ?_
    have h1 := one_le (1 / 2 ^ 108) (by positivity)
    have h2 := one_le (1 / 2 ^ 105) (by positivity)
    have e : 1 / 2 ^ 102 * (43 * Y + 11 / 1000) + 1 / 2 ^ 50 * (1 / 2 ^ 44 * Y + 1 / 2 ^ 56) =
        (43 / 2 ^ 102 + 1 / 2 ^ 94) * Y + 11 / 1000 / 2 ^ 102 + 1 / 2 ^ 106 := by ring
    have h3 : (11 : ℝ) / 1000 / 2 ^ 102 ≤ 1 / 2 ^ 108 := by norm_num
    have h4 : (1 : ℝ) / 2 ^ 106 ≤ 1 / 2 ^ 105 := by norm_num
    have h5 : (43 / 2 ^ 102 + 1 / 2 ^ 94) * Y + 1 / 2 ^ 108 * Y + 1 / 2 ^ 105 * Y =
        (43 / 2 ^ 102 + 1 / 2 ^ 94 + 1 / 2 ^ 108 + 1 / 2 ^ 105) * Y := by ring
    rw [e]
    refine le_trans (add_le_add (add_le_add (add_le_add le_rfl (h3.trans h1)) (h4.trans h2))
      le_rfl) ?_
    rw [h5]; exact Ys' _ _ (by norm_num)
  have olo' : |val o.2| ≤ Y / 2 ^ 44 := by
    have h1 := one_le (1 / 2 ^ 51) (by positivity)
    have e : 1 / 2 ^ 51 * (43 * Y + 11 / 1000) + 1 / 2 ^ 50 * (1 / 2 ^ 44 * Y + 1 / 2 ^ 56) =
        (43 / 2 ^ 51 + 1 / 2 ^ 94) * Y + (1 / 2 ^ 51 * (11 / 1000) + 1 / 2 ^ 106) := by ring
    have h3 : (1 : ℝ) / 2 ^ 51 * (11 / 1000) + 1 / 2 ^ 106 ≤ 1 / 2 ^ 51 := by norm_num
    have h5 : (43 / 2 ^ 51 + 1 / 2 ^ 94) * Y + 1 / 2 ^ 51 * Y =
        (43 / 2 ^ 51 + 1 / 2 ^ 94 + 1 / 2 ^ 51) * Y := by ring
    rw [show Y / 2 ^ 44 = 1 / 2 ^ 44 * Y by ring]
    refine olo.trans ?_
    rw [e]
    refine le_trans (add_le_add (add_le_add le_rfl (h3.trans h1)) le_rfl) ?_
    rw [h5]; exact Ys' _ _ (by norm_num)
  refine ⟨o1, o2, ?_, olo'⟩
  -- Stirling
  have corr : stirCorrK 16 Y = C := by
    have e : ∀ i, stirA i / Y ^ (2 * i + 1) = x * (stirA i * X ^ i) := by
      intro i
      rw [hX, hx, ← pow_mul, pow_succ, div_pow, one_pow]; ring
    unfold stirCorrK
    rw [Finset.sum_congr rfl fun i _ => e i, ← Finset.mul_sum, Finset.sum_range_succ',
      pow_zero, mul_one, stirA_zero, hC, hF, Finset.mul_sum]
    congr 1
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_succ]; ring
  have lg : Real.log (Real.Gamma Y) =
      (Y - 1 / 2) * Real.log Y + -Y + Real.log (2 * Real.pi) / 2 + C + stirEK 16 Y := by
    have h : stirEK 16 Y = Real.log (Real.Gamma Y) - stirMain Y - stirCorrK 16 Y := rfl
    have h2 : stirMain Y = (Y - 1 / 2) * Real.log Y - Y + Real.log (2 * Real.pi) / 2 := rfl
    rw [h, h2, corr]; ring
  have lyε : |(val ly.1 + val ly.2) * (Y - 1 / 2) - (Y - 1 / 2) * Real.log Y| ≤ Y * ε := by
    have e : (val ly.1 + val ly.2) * (Y - 1 / 2) - (Y - 1 / 2) * Real.log Y =
        (Y - 1 / 2) * (val ly.1 + val ly.2 - Real.log Y) := by ring
    rw [e, abs_mul, abs_of_nonneg (by linarith only [hy] : (0 : ℝ) ≤ Y - 1 / 2)]
    exact mul_le_mul (by linarith only) hly (abs_nonneg _) Y0.le
  have d : val o.1 + val o.2 - Real.log (Real.Gamma Y) =
      (val o.1 + val o.2 - (val c.1 + val c.2 + (val P.1 + val P.2))) +
      (val c.1 + val c.2 - (val b.1 + val b.2 + (val (fcw 7) + val (fcw 8)))) +
      (val b.1 + val b.2 - (val a.1 + val a.2 + -Y)) +
      (val a.1 + val a.2 - (val ly.1 + val ly.2) * (Y - 1 / 2)) +
      ((val ly.1 + val ly.2) * (Y - 1 / 2) - (Y - 1 / 2) * Real.log Y) +
      (val (fcw 7) + val (fcw 8) - Real.log (2 * Real.pi) / 2) +
      (val P.1 + val P.2 - C) - stirEK 16 Y := by
    rw [lg]; ring
  have rem := st_rem hy
  have tot : |val o.1 + val o.2 - Real.log (Real.Gamma Y)| ≤
      1 / 2 ^ 93 * Y + 1 / 2 ^ 93 * Y + 1 / 2 ^ 93 * Y + 1 / 2 ^ 92 * Y + Y * ε + 1 / 2 ^ 100 +
        58 / 10 ^ 22 + 48 / 10 ^ 23 := by
    rw [d]
    refine (abs_sub _ _).trans (add_le_add ?_ rem)
    refine (abs_add_le _ _).trans (add_le_add ?_ Perr)
    refine (abs_add_le _ _).trans (add_le_add ?_ e78)
    refine (abs_add_le _ _).trans (add_le_add ?_ lyε)
    refine (abs_add_le _ _).trans (add_le_add ?_ aerr')
    refine (abs_add_le _ _).trans (add_le_add ?_ berr')
    exact (abs_add_le _ _).trans (add_le_add oerr' cerr')
  refine tot.trans ?_
  have m := mul_le_mul_of_nonneg_right
    (show (1 : ℝ) / 2 ^ 93 + 1 / 2 ^ 93 + 1 / 2 ^ 93 + 1 / 2 ^ 92 ≤ 1 / 2 ^ 90 by norm_num) Y0.le
  have n : (1 : ℝ) / 2 ^ 100 + 58 / 10 ^ 22 + 48 / 10 ^ 23 ≤ 1 / 2 ^ 67 := by norm_num
  have e : (1 / 2 ^ 93 + 1 / 2 ^ 93 + 1 / 2 ^ 93 + 1 / 2 ^ 92) * Y =
      1 / 2 ^ 93 * Y + 1 / 2 ^ 93 * Y + 1 / 2 ^ 93 * Y + 1 / 2 ^ 92 * Y := by ring
  have e2 : (1 : ℝ) / 2 ^ 90 * Y = Y / 2 ^ 90 := by ring
  linarith only [m, n, e, e2]

end Mathri.Lgamma
