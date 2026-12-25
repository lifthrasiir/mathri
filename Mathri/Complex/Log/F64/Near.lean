/-
`(1 + d)² + b² - 1 = 2d + d² + b²` in binary64, near the unit circle (`nearF`, for `|d| ≤ 1` and
`|b| ≤ 3/2`), within `9/4·2^-53` of itself and an absolute `10·2^-1075` (`nearF_spec`), whatever
cancels. The squares are exact as the sums of two values each (Dekker), and

- for `|d| < 2^-120` the sum `2d + b²` of three values is either `0` or at least `2^10 d²`, on the
  grid of its terms, so `d²` can be added to its rounded value;
- otherwise the exact value is `0` or at least `2^-235` of the terms, and five passes of 2Sum give
  it (`sum5F 5`); two do where the result is not below `2^-60`.

It is `0` for `|d| ≥ 2^-120` only at `d = -1`, `|b| = 1`: the unit circle has no other points with
binary64 coordinates off the axes (`circle`).
-/
module

public import Mathri.Complex.Log.F64.Sum5
public import Mathri.F64.TwoProd
import Mathri.F64.TwoProdTiny
import Mathri.F64.Split
import Mathri.F64.Sign
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Complex.Log

open FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.IR Mathri.F64
open Mathri.NoFma (IsMul)

set_option exponentiation.threshold 2000

/-! ## The program -/

/-- The words of `2^-120` and `2^-60`. -/
def wTau : ℕ := 0x3870000000000000
def wQuick : ℕ := 0x3c30000000000000

/-- `|a|` for a finite `a`. -/
def absF (a : Binary64) : Binary64 := if decide (a < d64 0) = true then -a else a

def absE {Γ : List Ty} (a : Var Γ .f64) : Exp Γ .f64 :=
  .ite (.lt64 (.var a) (.f64 0)) (.neg64 (.var a)) (.var a)

/-- `2d + d² + b²`. -/
def nearF (d b : Binary64) : Binary64 :=
  let D := d + d
  let p2 := b * b
  let e2 := dkP b b p2
  let p1 := d * d
  if decide (absF d < d64 wTau) = true then sum3F D p2 e2 + p1
  else
    let e1 := dkP d d p1
    let r := sum5F 2 D p2 p1 e2 e1
    if decide (absF r < d64 wQuick) = true then sum5F 5 D p2 p1 e2 e1 else r

/-- A call of Dekker's product. -/
def dkCall {Γ : List Ty} (a b p : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64, .f64]) "clog_dk" .hot (dkPCall (v# 2) (v# 1) (v# 0))
    (.tcons a (.tcons b (.tcons p .tnil)))

theorem dkCall_eval {Γ : List Ty} (a b p : Exp Γ .f64) (pool : ℕ → Binary32) (ρ : Env Γ) :
    (dkCall a b p).evalP pool ρ = dkP (a.evalP pool ρ) (b.evalP pool ρ) (p.evalP pool ρ) :=
  dkPCall_eval _ _ _ _ _

/-- `nearF` on the parameters `d`, `b`. -/
def nearIR : Exp [.f64, .f64] .f64 :=
  .let_ "D" (.add64 (v# 1) (v# 1)) <|
  .let_ "p2" (.mul64 (v# 1) (v# 1)) <|
  .let_ "e2" (dkCall (v# 2) (v# 2) (v# 0)) <|
  .let_ "" (.mul64 (v# 4) (v# 4)) <|
  -- `[p1, e2, p2, D, b, d]`
  .ite (.lt64 (absE (.succ (.succ (.succ (.succ (.succ .zero)))))) (.f64 wTau))
    (.add64 (sum3E (v# 3) (v# 2) (v# 1)) (v# 0)) <|
  .let_ "" (dkCall (v# 5) (v# 5) (v# 0)) <|
  .let_ "r" (sum5E 2 (v# 4) (v# 3) (v# 1) (v# 2) (v# 0)) <|
  .ite (.lt64 (absE .zero) (.f64 wQuick)) (sum5E 5 (v# 5) (v# 4) (v# 2) (v# 3) (v# 1)) (v# 0)

/-- A call of `nearIR`. -/
def nearE {Γ : List Ty} (d b : Exp Γ .f64) : Exp Γ .f64 :=
  .call (ps := [.f64, .f64]) "clog_near" .hot nearIR (.tcons d (.tcons b .tnil))

/-! ## The grid -/

private theorem isMul_1074 {x : ℝ} (h : OnGrid x) : IsMul (-1074) x := by
  obtain ⟨m, e, rfl, -, he⟩ := h
  exact IsMul.mono ⟨m, rfl⟩ he

/-- A nonzero value of the binade `k` is a multiple of `2^(k-52)`. -/
private theorem binade {x : ℝ} (h : OnGrid x) (h0 : x ≠ 0) :
    ∃ k : ℤ, (2 : ℝ) ^ k ≤ |x| ∧ |x| < 2 ^ (k + 1) ∧ IsMul (k - 52) x := by
  have hx := abs_pos.2 h0
  have h1 := Int.zpow_log_le_self (b := 2) (by norm_num) hx
  have h2 := Int.lt_zpow_succ_log_self (b := 2) (by norm_num) |x|
  push_cast at h1 h2
  exact ⟨Int.log 2 |x|, h1, h2, exists_int_of_le h _ h1⟩

private theorem zlt {a b : ℤ} (h : (2 : ℝ) ^ a < 2 ^ b) : a < b :=
  (zpow_lt_zpow_iff_right₀ (by norm_num)).1 h

private theorem zle {a b : ℤ} (h : a ≤ b) : (2 : ℝ) ^ a ≤ 2 ^ b :=
  zpow_le_zpow_right₀ (by norm_num) h

private theorem sq_lt_pow {x : ℝ} {k : ℤ} (h : |x| < 2 ^ (k + 1)) : x ^ 2 < 2 ^ (2 * k + 2) := by
  rw [← sq_abs, show 2 * k + 2 = (k + 1) + (k + 1) by ring, zpow_add₀ (by norm_num), ← pow_two]
  exact pow_lt_pow_left₀ h (abs_nonneg _) (by norm_num)

private theorem isMul_sq {K : ℤ} {x : ℝ} (h : IsMul K x) : IsMul (2 * K) (x ^ 2) := by
  rw [pow_two, two_mul]; exact h.mul h

/-- `2d + b²` is `0` or far above `d²`. -/
private theorem small_gap {d b : ℝ} (gd : OnGrid d) (gb : OnGrid b) (hd : |d| < 2 ^ (-120 : ℤ)) :
    2 * d + b ^ 2 = 0 ∨ 2 ^ 10 * d ^ 2 ≤ |2 * d + b ^ 2| := by
  by_cases d0 : d = 0
  · right; rw [d0]; norm_num; exact sq_nonneg b
  obtain ⟨k, k1, k2, kd⟩ := binade gd d0
  have hk : k < -120 := zlt (k1.trans_lt hd)
  have hd2 := sq_lt_pow k2
  by_cases hb : b ^ 2 ≤ |d|
  · right
    have h1 : |d| ≤ |2 * d + b ^ 2| := by
      have a := abs_sub_abs_le_abs_sub (2 * d) (-(b ^ 2))
      rw [abs_mul, abs_two, abs_neg, abs_of_nonneg (sq_nonneg b), sub_neg_eq_add] at a
      linarith only [a, hb]
    refine le_trans ?_ h1
    rw [← sq_abs, pow_two]
    have h3 := mul_le_mul_of_nonneg_right hd.le (abs_nonneg d)
    have h4 : (2 : ℝ) ^ (-120 : ℤ) ≤ 1 / 2 ^ 10 := by norm_num
    have h5 := h3.trans (mul_le_mul_of_nonneg_right h4 (abs_nonneg d))
    linarith only [h5]
  · have hb := not_le.1 hb
    have b0 : b ≠ 0 := by rintro rfl; norm_num at hb; linarith only [hb, abs_nonneg d]
    obtain ⟨j, j1, j2, jb⟩ := binade gb b0
    have hj : k < 2 * j + 2 := zlt (k1.trans_lt (hb.trans (sq_lt_pow j2)))
    have m1 : IsMul (k - 105) (2 * d) := by
      have h2 := kd.add kd
      rw [← two_mul] at h2; exact h2.mono (by omega)
    have m2 : IsMul (k - 105) (b ^ 2) := (isMul_sq jb).mono (by omega)
    refine (m1.add m2).ge.imp_right fun h => ?_
    have h1 : (2 : ℝ) ^ 10 * 2 ^ (2 * k + 2) = 2 ^ (2 * k + 12) := by
      rw [show 2 * k + 12 = 10 + (2 * k + 2) by ring, zpow_add₀ (by norm_num) 10]; congr 1
    have h2 := zle (show 2 * k + 12 ≤ k - 105 by omega)
    linarith only [h, h1, h2, hd2]

/-- `2d + d² + b²` is `0` or not far below its terms. -/
private theorem large_gap {d b : ℝ} (gd : OnGrid d) (gb : OnGrid b) (hd : 2 ^ (-120 : ℤ) ≤ |d|)
    (hd1 : |d| ≤ 1) :
    2 * d + d ^ 2 + b ^ 2 = 0 ∨ 8 * (|d| + b ^ 2) ≤ 2 ^ 235 * |2 * d + d ^ 2 + b ^ 2| := by
  have d0 : d ≠ 0 := by
    rintro rfl; rw [abs_zero] at hd; exact absurd hd (not_le.2 (by positivity))
  have hs := sq_nonneg b
  have hds : d ^ 2 ≤ |d| := by
    rw [← sq_abs, pow_two]; exact mul_le_of_le_one_left (abs_nonneg d) hd1
  have hds0 := sq_nonneg d
  have hda := abs_nonneg d
  by_cases h1 : b ^ 2 ≤ |d| / 2
  · right
    have a := abs_sub_abs_le_abs_sub (2 * d) (-(d ^ 2 + b ^ 2))
    rw [abs_mul, abs_two, abs_neg, abs_of_nonneg (add_nonneg hds0 hs), sub_neg_eq_add,
      ← add_assoc] at a
    linarith only [a, h1, hds, hda, hs]
  by_cases h2 : 4 * |d| ≤ b ^ 2
  · right
    have a := le_abs_self (2 * d + d ^ 2 + b ^ 2)
    have c := neg_abs_le d
    linarith only [a, c, h2, hda, hds0, hs]
  have h1 := not_le.1 h1
  have h2 := not_le.1 h2
  obtain ⟨k, k1, k2, kd⟩ := binade gd d0
  have hk : -120 < k + 1 := zlt (hd.trans_lt k2)
  have hk0 : k < 1 := zlt (k1.trans_lt (hd1.trans_lt (by norm_num)))
  have b0 : b ≠ 0 := by rintro rfl; norm_num at h1; linarith only [h1, hda]
  obtain ⟨j, j1, j2, jb⟩ := binade gb b0
  have hj : k - 1 < 2 * j + 2 := by
    refine zlt (lt_of_le_of_lt ?_ (h1.trans (sq_lt_pow j2)))
    rw [zpow_sub_one₀ (by norm_num)]; linarith only [k1]
  have m1 : IsMul (2 * k - 106) (2 * d) := by
    have h2 := kd.add kd
    rw [← two_mul] at h2; exact h2.mono (by omega)
  have m2 : IsMul (2 * k - 106) (d ^ 2) := (isMul_sq kd).mono (by omega)
  have m3 : IsMul (2 * k - 106) (b ^ 2) := (isMul_sq jb).mono (by omega)
  refine ((m1.add m2).add m3).ge.imp_right fun h => ?_
  have e1 : (2 : ℝ) ^ (k + 1) * 40 ≤ 2 ^ (k + 7) := by
    rw [show k + 7 = (k + 1) + 6 by ring, zpow_add₀ (by norm_num) (k + 1)]
    exact mul_le_mul_of_nonneg_left (by norm_num) (two_zpow_pos _).le
  have e2 : (2 : ℝ) ^ 235 * 2 ^ (2 * k - 106) = 2 ^ (2 * k + 129) := by
    rw [show 2 * k + 129 = 235 + (2 * k - 106) by ring, zpow_add₀ (by norm_num) 235]; congr 1
  have e3 := zle (show k + 7 ≤ 2 * k + 129 by omega)
  have e4 := mul_le_mul_of_nonneg_left h (by positivity : (0 : ℝ) ≤ 2 ^ 235)
  linarith only [e1, e2, e3, e4, h2, k2]

/-! ## The unit circle -/

private theorem four_pow (K : ℕ) : ∀ m n : ℤ, m ^ 2 + n ^ 2 = 4 ^ K → m = 0 ∨ n = 0 := by
  induction K with
  | zero =>
    intro m n h
    by_contra hc
    push Not at hc
    have h1 := Int.one_le_abs hc.1
    have h2 := Int.one_le_abs hc.2
    rw [← sq_abs m, ← sq_abs n] at h
    nlinarith only [h, h1, h2]
  | succ K ih =>
    intro m n h
    have em : ∀ x : ℤ, x ^ 2 % 4 = 0 ∧ x % 2 = 0 ∨ x ^ 2 % 4 = 1 := by
      intro x
      rcases Int.emod_two_eq_zero_or_one x with hx | hx
      · left
        obtain ⟨y, rfl⟩ := Int.dvd_of_emod_eq_zero hx
        exact ⟨by rw [mul_pow]; omega, hx⟩
      · right
        obtain ⟨y, hy⟩ : ∃ y, x = 2 * y + 1 := ⟨x / 2, by omega⟩
        rw [hy, show (2 * y + 1) ^ 2 = 4 * (y ^ 2 + y) + 1 by ring]; omega
    have hp : (4 : ℤ) ^ (K + 1) = 4 * 4 ^ K := by rw [pow_succ]; ring
    rw [hp] at h
    have hm := em m
    have hn := em n
    obtain ⟨m', hm'⟩ := Int.dvd_of_emod_eq_zero (show m % 2 = 0 by omega)
    obtain ⟨n', hn'⟩ := Int.dvd_of_emod_eq_zero (show n % 2 = 0 by omega)
    have h3 : m' ^ 2 + n' ^ 2 = 4 ^ K := by
      rw [hm', hn'] at h; linarith only [h]
    rcases ih m' n' h3 with h4 | h4
    · left; rw [hm', h4]; rfl
    · right; rw [hn', h4]; rfl

/-- The unit circle has no points with binary64 coordinates off the axes. -/
private theorem circle {d b : ℝ} (gd : OnGrid d) (gb : OnGrid b) (h0 : d ≠ 0) (h1 : |d| ≤ 1)
    (h : 2 * d + d ^ 2 + b ^ 2 = 0) : d = -1 ∧ |b| = 1 := by
  obtain ⟨m, hm⟩ := isMul_1074 gd
  obtain ⟨n, hn⟩ := isMul_1074 gb
  have e1 : 1 + d = ((2 ^ 1074 + m : ℤ) : ℝ) * 2 ^ (-1074 : ℤ) := by
    rw [hm]; push_cast; rw [add_mul]; congr 1; norm_num
  have hs : (1 + d) ^ 2 + b ^ 2 = 1 := by linear_combination h
  have hi : (2 ^ 1074 + m : ℤ) ^ 2 + n ^ 2 = 4 ^ 1074 := by
    have h2 : (((2 ^ 1074 + m : ℤ) ^ 2 + n ^ 2 : ℤ) : ℝ) * (2 ^ (-1074 : ℤ) * 2 ^ (-1074 : ℤ)) =
        ((4 ^ 1074 : ℤ) : ℝ) * (2 ^ (-1074 : ℤ) * 2 ^ (-1074 : ℤ)) := by
      have h3 : ((4 ^ 1074 : ℤ) : ℝ) * (2 ^ (-1074 : ℤ) * 2 ^ (-1074 : ℤ)) = 1 := by norm_num
      rw [h3, ← hs, e1, hn, Int.cast_add, Int.cast_pow, Int.cast_pow]; ring
    exact_mod_cast mul_right_cancel₀ (by positivity) h2
  rcases four_pow _ _ _ hi with h2 | h2
  · rw [h2, Int.cast_zero, zero_mul] at e1
    have hd : d = -1 := by linarith only [e1]
    refine ⟨hd, ?_⟩
    rw [hd] at hs
    have : |b| ^ 2 = 1 := by rw [sq_abs]; linarith only [hs]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) (by norm_num)).1 this
  · exfalso
    rw [h2, Int.cast_zero, zero_mul] at hn
    rw [hn] at h
    have : d * (2 + d) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h3 | h3
    · exact h0 h3
    · rw [show d = -2 by linarith only [h3]] at h1; norm_num at h1

/-! ## The parts -/

theorem absF_spec {a : Binary64} (fa : Fin64 a) : Fin64 (absF a) ∧ val (absF a) = |val a| := by
  have z : Fin64 (d64 0) ∧ val (d64 0) = 0 := by
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  unfold absF
  by_cases h : a < d64 0
  · rw [ite_eq_left (decide_eq_true h)]
    have := (lt_iff fa z.1).1 h
    rw [z.2] at this
    exact ⟨neg_fin fa, by rw [val_neg fa, abs_of_neg this]⟩
  · rw [ite_eq_right (by simpa using h)]
    have := mt (lt_iff fa z.1).2 h
    rw [z.2] at this
    exact ⟨fa, by rw [abs_of_nonneg (not_lt.1 this)]⟩

/-- The square as two values. -/
private theorem dk_sq {b : Binary64} (fb : Fin64 b) (hb : |val b| ≤ 3 / 2) :
    Fin64 (b * b) ∧ Fin64 (dkP b b (b * b)) ∧ val (b * b) = Model.roundAt fmt (val b ^ 2) ∧
      ∃ δ : ℝ, val (b * b) + val (dkP b b (b * b)) = val b ^ 2 + δ ∧ |δ| ≤ 8 * halfSub ∧
        (2 ^ (-484 : ℤ) ≤ |val b| → δ = 0) := by
  have h500 : (2 : ℝ) ≤ 2 ^ (500 : ℤ) := by norm_num
  by_cases h : (2 : ℝ) ^ (-484 : ℤ) ≤ |val b|
  · have hbb : |val b * val b| ≤ 2 ^ (1000 : ℤ) := by
      rw [abs_mul]
      have := mul_le_mul hb hb (abs_nonneg _) (by norm_num)
      exact this.trans (by norm_num)
    obtain ⟨f1, f2, v⟩ := dkP_spec fb fb h (by linarith only [hb, h500]) h
      (by linarith only [hb, h500]) hbb
    exact ⟨f1, f2, by rw [mul_val f1, pow_two], 0, by rw [v]; ring,
      by rw [abs_zero]; exact mul_nonneg (by norm_num) halfSub_facts.1.le, fun _ => rfl⟩
  · obtain ⟨f1, f2, v⟩ := dkP_tiny fb fb (not_le.1 h).le (by linarith only [hb])
    exact ⟨f1, f2, by rw [mul_val f1, pow_two], _, by ring, v, fun h' => absurd h' h⟩

private theorem dbl {d : Binary64} (fd : Fin64 d) (h : |val d| ≤ 1) :
    Fin64 (d + d) ∧ val (d + d) = 2 * val d := by
  have g : OnGrid (val d + val d) := by
    obtain ⟨m, e, hv, hm, he⟩ := onGrid_val fd
    refine ⟨m, e + 1, ?_, hm, by omega⟩
    rw [hv, zpow_add₀ (by norm_num)]; ring
  have hs := abs_add_le (val d) (val d)
  have big : (2 : ℝ) ≤ 2 ^ 1000 := by norm_num
  obtain ⟨f, v, -⟩ := op_add fd fd (by linarith only [hs, h, big])
  exact ⟨f, by rw [v, roundAt_of_onGrid g]; ring⟩

/-! ## The error -/

/-- The branch of a small `d`, on reals. -/
private theorem small_real {d2 T1 δ s q r e : ℝ} (hd2 : 0 ≤ d2) (he : 0 ≤ e)
    (hδ : |δ| ≤ 8 * e)
    (hg : T1 = 0 ∨ 2 ^ 10 * d2 ≤ |T1|) (hs : |s - (T1 + δ)| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * |T1 + δ|)
    (hq : |q - d2| ≤ 1 / 2 ^ 53 * d2 + e) (hr : |r - (s + q)| ≤ 1 / 2 ^ 53 * |s + q|) :
    |r - (T1 + d2)| ≤ 9 / 4 * (1 / 2 ^ 53) * |T1 + d2| + 10 * e := by
  have t1 := abs_add_le T1 δ
  have eq : r - (T1 + d2) = (r - (s + q)) + ((s - (T1 + δ)) + (δ + (q - d2))) := by ring
  have h1 := abs_add_le (r - (s + q)) ((s - (T1 + δ)) + (δ + (q - d2)))
  have h2 := abs_add_le (s - (T1 + δ)) (δ + (q - d2))
  have h3 := abs_add_le δ (q - d2)
  have h4 : |s + q| ≤ |T1 + d2| + (|s - (T1 + δ)| + (|δ| + |q - d2|)) := by
    have a := abs_add_le (T1 + d2) ((s - (T1 + δ)) + (δ + (q - d2)))
    rw [show T1 + d2 + ((s - (T1 + δ)) + (δ + (q - d2))) = s + q by ring] at a
    linarith only [a, h2, h3]
  rw [eq]
  have h5 : |T1| ≤ (1 + 1 / 2 ^ 9) * |T1 + d2| ∧ d2 ≤ (1 / 2 ^ 9) * |T1 + d2| ∨
      T1 = 0 ∧ d2 = |T1 + d2| := by
    rcases hg with h | h
    · right; exact ⟨h, by rw [h, zero_add, abs_of_nonneg hd2]⟩
    · left
      have a := abs_sub_abs_le_abs_sub T1 (-d2)
      rw [abs_neg, abs_of_nonneg hd2, sub_neg_eq_add] at a
      constructor <;> linarith only [a, h, hd2]
  rcases h5 with ⟨h5, h6⟩ | ⟨h5, h6⟩
  · linarith only [h1, h2, h3, h4, h5, h6, hs, hq, hr, hδ, t1, he, hd2]
  · have t1 : |T1 + δ| ≤ |δ| := by rw [h5, zero_add]
    linarith only [h1, h2, h3, h4, h6, hs, hq, hr, hδ, t1, he, hd2]

set_option maxRecDepth 100000 in
/-- At `d = -1`, `|b| = 1`. -/
private theorem near_axis {d b : Binary64} (hd : val d = -1)
    (hb : |val b| = 1) : Fin64 (nearF d b) ∧ val (nearF d b) = 0 := by
  have w1 : Fin64 (d64 0xbff0000000000000) ∧ val (d64 0xbff0000000000000) = -1 := by
    have := of_decodes (w := 0xbff0000000000000) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have w2 : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have inj : ∀ {x y : Binary64}, val x = val y → val y ≠ 0 → x = y := by
    intro x y hv h0
    have := Model.eq_of_toReal_eq_of_nonzero (x := ExecFloat.Binary.toModel x)
      (y := ExecFloat.Binary.toModel y) hv (fun h => h0 (by rw [← hv]; exact h))
    rw [← ExecFloat.Binary.ofNatBits_toNatBits x, ← ExecFloat.Binary.ofNatBits_toNatBits y]
    show ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toModel x).bits.toNat = _
    rw [this]; rfl
  have ed : d = d64 0xbff0000000000000 := inj (by rw [hd, w1.2]) (by rw [w1.2]; norm_num)
  have key : ∀ x : Binary64, x = d64 0 → Fin64 x ∧ val x = 0 := by
    rintro x rfl
    have := of_decodes (w := 0) (q := 0) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 hb with h | h
  · have eb : b = d64 0x3ff0000000000000 := inj (by rw [h, w2.2]) (by rw [w2.2]; norm_num)
    rw [ed, eb]; exact key _ (by decide +kernel)
  · have eb : b = d64 0xbff0000000000000 := inj (by rw [h, w1.2]) (by rw [w1.2]; norm_num)
    rw [ed, eb]; exact key _ (by decide +kernel)

/-- The passes: the sizes of the terms. -/
private theorem terms_le {d b2 p1 p2 e2 δ e : ℝ} (hd1 : |d| ≤ 1) (hb0 : 0 ≤ b2)
    (hd : 2 ^ (-120 : ℤ) ≤ |d|) (hes : e ≤ 1 / 2 ^ 400)
    (hp1 : |p1 - d ^ 2| ≤ 1 / 2 ^ 53 * d ^ 2 + e) (hp2 : |p2 - b2| ≤ 1 / 2 ^ 53 * b2 + e)
    (h2 : p2 + e2 = b2 + δ) (hδ : |δ| ≤ 8 * e) :
    |2 * d| + |p2| + |p1| + |e2| ≤ 8 * (|d| + b2) := by
  have hds : d ^ 2 ≤ |d| := by
    rw [← sq_abs, pow_two]; exact mul_le_of_le_one_left (abs_nonneg d) hd1
  have a1 := abs_sub_abs_le_abs_sub p1 (d ^ 2)
  have a2 := abs_sub_abs_le_abs_sub p2 b2
  rw [abs_of_nonneg (sq_nonneg d)] at a1
  rw [abs_of_nonneg hb0] at a2
  have a3 : |e2| ≤ |p2 - b2| + |δ| := by
    have := abs_sub δ (p2 - b2)
    rw [show δ - (p2 - b2) = e2 by linarith only [h2]] at this
    linarith only [this]
  have hsm : (1 : ℝ) / 2 ^ 120 = 2 ^ (-120 : ℤ) := by norm_num
  rw [← hsm] at hd
  rw [abs_mul, abs_two]
  linarith only [a1, a2, a3, hds, hp1, hp2, hδ, hes, hd, hb0, abs_nonneg d]

/-- **`2d + d² + b²`**, relatively accurate. -/
theorem nearF_spec {d b : Binary64} (fd : Fin64 d) (fb : Fin64 b) (hd : |val d| ≤ 1)
    (hb : |val b| ≤ 3 / 2) :
    Fin64 (nearF d b) ∧
      |val (nearF d b) - (2 * val d + val d ^ 2 + val b ^ 2)| ≤
        9 / 4 * (1 / 2 ^ 53) * |2 * val d + val d ^ 2 + val b ^ 2| + 10 * halfSub := by
  obtain ⟨fD, vD⟩ := dbl fd hd
  obtain ⟨fp2, fe2, vp2, δ, h2, hδ, -⟩ := dk_sq fb hb
  obtain ⟨fp1, fe1, vp1, δ1, h1, -, hδ1⟩ := dk_sq fd (by linarith only [hd])
  have wt : Fin64 (d64 wTau) ∧ val (d64 wTau) = 2 ^ (-120 : ℤ) := by
    have := of_decodes (w := wTau) (q := 1 / 2 ^ 120) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have wq : Fin64 (d64 wQuick) ∧ val (d64 wQuick) = 1 / 2 ^ 60 := by
    have := of_decodes (w := wQuick) (q := 1 / 2 ^ 60) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨fa, va⟩ := absF_spec fd
  have hη : 0 ≤ halfSub := halfSub_facts.1.le
  have hη2 : halfSub ≤ 1 / 2 ^ 400 := halfSub_facts.2.1.trans (by norm_num)
  have hb2 : val b ^ 2 ≤ 9 / 4 := by
    rw [← sq_abs]; nlinarith only [hb, abs_nonneg (val b)]
  have hd2 : val d ^ 2 ≤ |val d| := by
    rw [← sq_abs, pow_two]; exact mul_le_of_le_one_left (abs_nonneg _) hd
  have hb0 := sq_nonneg (val b)
  have hd0 := sq_nonneg (val d)
  have hda := abs_nonneg (val d)
  -- the roundings of the squares
  have r1 : |val (d * d) - val d ^ 2| ≤ 1 / 2 ^ 53 * val d ^ 2 + halfSub := by
    have := rn_err (val d ^ 2)
    rwa [← vp1, abs_of_nonneg hd0] at this
  have r2 : |val (b * b) - val b ^ 2| ≤ 1 / 2 ^ 53 * val b ^ 2 + halfSub := by
    have := rn_err (val b ^ 2)
    rwa [← vp2, abs_of_nonneg hb0] at this
  have bp1 : |val (d * d)| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val (d * d)) (val d ^ 2)
    rw [abs_of_nonneg hd0] at this
    linarith only [this, r1, hd2, hd, hη2]
  have bp2 : |val (b * b)| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val (b * b)) (val b ^ 2)
    rw [abs_of_nonneg hb0] at this
    linarith only [this, r2, hb2, hη2]
  have be2 : |val (dkP b b (b * b))| ≤ 8 := by
    have := abs_sub (val b ^ 2 + δ) (val (b * b))
    rw [show val b ^ 2 + δ - val (b * b) = val (dkP b b (b * b)) by linarith only [h2]] at this
    have a := abs_add_le (val b ^ 2) δ
    rw [abs_of_nonneg hb0] at a
    linarith only [this, a, bp2, hb2, hδ, hη2]
  have bD : |val (d + d)| ≤ 2 := by rw [vD, abs_mul, abs_two]; linarith only [hd]
  by_cases hs : absF d < d64 wTau
  · -- a small `d`
    have hs' := (lt_iff fa wt.1).1 hs
    rw [va, wt.2] at hs'
    have e : nearF d b = sum3F (d + d) (b * b) (dkP b b (b * b)) + d * d :=
      ite_eq_left (decide_eq_true hs)
    have big : (8 : ℝ) ≤ 2 ^ 898 := by norm_num
    have big' : (100 : ℝ) ≤ 2 ^ 1000 := by norm_num
    obtain ⟨f3, h3⟩ := sum3F_near fD fp2 fe2 (by linarith only [bD, big])
      (by linarith only [bp2, big]) (by linarith only [be2, big])
    rw [vD, show 2 * val d + val (b * b) + val (dkP b b (b * b)) =
      (2 * val d + val b ^ 2) + δ by linarith only [h2]] at h3
    have b3 : |val (sum3F (d + d) (b * b) (dkP b b (b * b)))| ≤ 50 := by
      have a := abs_sub_abs_le_abs_sub (val (sum3F (d + d) (b * b) (dkP b b (b * b))))
        ((2 * val d + val b ^ 2) + δ)
      have c := abs_add_le (2 * val d + val b ^ 2) δ
      have c' := abs_add_le (2 * val d) (val b ^ 2)
      rw [abs_mul, abs_two, abs_of_nonneg hb0] at c'
      linarith only [a, c, c', h3, hd, hb2, hδ, hη2]
    have a4 := abs_add_le (val (sum3F (d + d) (b * b) (dkP b b (b * b)))) (val (d * d))
    obtain ⟨f4, v4, -⟩ := op_add f3 fp1 (by linarith only [a4, b3, bp1, big'])
    have r4 := add_rel (onGrid_val f3) (onGrid_val fp1)
    rw [← v4] at r4
    rw [e]
    refine ⟨f4, ?_⟩
    have := small_real hd0 hη hδ
      (small_gap (onGrid_val fd) (onGrid_val fb) hs') h3 r1 r4
    rwa [show 2 * val d + val b ^ 2 + val d ^ 2 = 2 * val d + val d ^ 2 + val b ^ 2 by ring] at this
  · -- the passes
    have hs' := mt (lt_iff fa wt.1).2 hs
    rw [va, wt.2] at hs'
    have hs' := not_lt.1 hs'
    have d0 : val d ≠ 0 := by
      intro h; rw [h, abs_zero] at hs'; exact absurd hs' (not_le.2 (by positivity))
    have hδ1 := hδ1 ((zle (by norm_num)).trans hs')
    rw [hδ1, add_zero] at h1
    rcases large_gap (onGrid_val fd) (onGrid_val fb) hs' hd with h0 | hgap
    · obtain ⟨x1, x2⟩ := circle (onGrid_val fd) (onGrid_val fb) d0 hd h0
      obtain ⟨f, v⟩ := near_axis x1 x2
      exact ⟨f, by rw [v, h0]; norm_num; exact hη⟩
    have hS := terms_le hd hb0 hs' hη2 r1 r2 h2 hδ
    rw [← vD] at hS
    set T := 2 * val d + val d ^ 2 + val b ^ 2 with hT
    have hsum : val (d + d) + val (b * b) + val (d * d) + val (dkP b b (b * b)) +
        val (dkP d d (d * d)) = T + δ := by rw [vD, hT]; linarith only [h1, h2]
    have hS2 : 8 * (|val d| + val b ^ 2) ≤ 26 := by linarith only [hd, hb2]
    have hTδ := abs_add_le T δ
    have hTb : |T| ≤ 6 := by
      have a := abs_add_le (2 * val d + val d ^ 2) (val b ^ 2)
      have a' := abs_add_le (2 * val d) (val d ^ 2)
      rw [abs_mul, abs_two, abs_of_nonneg hd0] at a'
      rw [abs_of_nonneg hb0] at a
      linarith only [a, a', hd, hd2, hb2, hT]
    have be1 : |val (dkP d d (d * d))| ≤ 8 := by
      have := abs_sub (val d ^ 2) (val (d * d))
      rw [show val d ^ 2 - val (d * d) = val (dkP d d (d * d)) by linarith only [h1],
        abs_of_nonneg hd0] at this
      linarith only [this, bp1, hd2, hd]
    have big : (26 : ℝ) ≤ 2 ^ 19 := by norm_num
    have hT0 := abs_nonneg T
    -- a result with an error `c` beyond the relative one
    have fin : ∀ (r : Binary64) (c : ℝ), |val r - (T + δ)| ≤ (1 / 2 ^ 53 + 1 / 2 ^ 90) * |T + δ| + c →
        c ≤ 1 / 2 ^ 58 * |T| → |val r - T| ≤ 9 / 4 * (1 / 2 ^ 53) * |T| + 10 * halfSub := by
      intro r c h hc
      have a := abs_add_le (val r - (T + δ)) δ
      rw [show val r - (T + δ) + δ = val r - T by ring] at a
      linarith only [a, h, hc, hTδ, hδ, hη, hT0]
    obtain ⟨g2, k2⟩ := sum5F_near 2 fD fp2 fp1 fe2 fe1 hS (hS2.trans big)
      (by linarith only [be1, big]) hsum (by linarith only [hTδ, hTb, hδ, hη2, big])
    obtain ⟨g5, k5⟩ := sum5F_near 5 fD fp2 fp1 fe2 fe1 hS (hS2.trans big)
      (by linarith only [be1, big]) hsum (by linarith only [hTδ, hTb, hδ, hη2, big])
    set r := sum5F 2 (d + d) (b * b) (d * d) (dkP b b (b * b)) (dkP d d (d * d)) with hr
    have e : nearF d b = if decide (absF r < d64 wQuick) = true then
        sum5F 5 (d + d) (b * b) (d * d) (dkP b b (b * b)) (dkP d d (d * d)) else r :=
      ite_eq_right (by simpa using hs)
    rw [e]
    obtain ⟨fr, vr⟩ := absF_spec g2
    by_cases hq : absF r < d64 wQuick
    · rw [ite_eq_left (decide_eq_true hq)]
      refine ⟨g5, fin _ _ k5 ?_⟩
      have : (1 : ℝ) / 2 ^ 48 * (1 / 2 ^ 49) ^ 5 = 1 / 2 ^ 293 := by norm_num
      rw [this]
      linarith only [hgap, hT0]
    · rw [ite_eq_right (by simpa using hq)]
      have hq' := mt (lt_iff fr wq.1).2 hq
      rw [vr, wq.2] at hq'
      have hq' := not_lt.1 hq'
      refine ⟨g2, fin _ _ k2 ?_⟩
      have e2 : (1 : ℝ) / 2 ^ 48 * (1 / 2 ^ 49) ^ 2 = 1 / 2 ^ 146 := by norm_num
      rw [e2] at k2 ⊢
      have a := abs_sub_abs_le_abs_sub (val r) (T + δ)
      linarith only [a, k2, hq', hTδ, hδ, hη2, hS2, hT0]

theorem nearIR_eval (d b : Binary64) (pool : ℕ → Binary32)
    (hp : pool = fun w => ExecFloat.Binary.ofNatBits w) :
    nearIR.evalP pool (.cons b (.cons d .nil)) = nearF d b := by
  have h5 : ∀ (n : ℕ) {Γ : List Ty} (q1 q2 q3 q4 q5 : Exp Γ .f64) (ρ : Env Γ),
      (sum5E n q1 q2 q3 q4 q5).evalP pool ρ = sum5F n (q1.evalP pool ρ) (q2.evalP pool ρ)
        (q3.evalP pool ρ) (q4.evalP pool ρ) (q5.evalP pool ρ) := by
    subst hp
    exact fun n Γ q1 q2 q3 q4 q5 ρ => sum5E_eval n q1 q2 q3 q4 q5 ρ
  have h3 : ∀ {Γ : List Ty} (q1 q2 q3 : Exp Γ .f64) (ρ : Env Γ),
      (sum3E q1 q2 q3).evalP pool ρ = sum3F (q1.evalP pool ρ) (q2.evalP pool ρ) (q3.evalP pool ρ) := by
    subst hp
    exact fun q1 q2 q3 ρ => sum3E_eval q1 q2 q3 ρ
  unfold nearIR nearF
  simp only [Exp.evalP, dkCall_eval, h5, h3, absE, Env.get]
  rfl

theorem nearE_eval {Γ : List Ty} (d b : Exp Γ .f64) (ρ : Env Γ) :
    (nearE d b).eval ρ = nearF (d.eval ρ) (b.eval ρ) :=
  nearIR_eval _ _ _ rfl

end Mathri.Complex.Log
