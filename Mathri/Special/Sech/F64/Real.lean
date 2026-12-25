/-
Real facts behind the binary64 `csch` and `coth` next to `0` (`Mathri.Special.Sech.F64.Fn`):

* `csch_poly`, `coth_poly`: on `(0, 1/8]`, `1/a + a·P(a²)` is within `2^-58/a` of `csch a`, `coth a`,
  with `P` the first six coefficients of the Laurent series, rounded to binary64 (`csP`, `ctP`);
* `quot_real`: the quotient `(n + nl)/(S + L)` of two double-doubles by one division, its remainder
  and a second division: within `2^-90` relatively before the last addition.

`(1/a + a·P)·sinh a - 1` (`- cosh a`) is written with Taylor's polynomials of `e^±a` to degree 13 as
`s·R(s)`, `s = a²`, and `|R(s)| ≤ Σ|r_i|/64^i` (`Mathri.Sinh.hb_abs_le`).
-/
module

public import Mathri.Real.Tanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

namespace Mathri.Special.Sech

open Finset Mathri.Sinh

/-- `csch a ≈ 1/a + a·P(a²)`. -/
noncomputable def csP : List ℚ :=
  [-6004799503160661 / 2 ^ 55, 1401119884070821 / 2 ^ 56, -4727588180266171 / 2 ^ 61,
    7747144501855533 / 2 ^ 65, -3148644587964827 / 2 ^ 67, 2554029863644925 / 2 ^ 70]

/-- `coth a ≈ 1/a + a·P(a²)`. -/
noncomputable def ctP : List ℚ :=
  [6004799503160661 / 2 ^ 54, -6405119470038039 / 2 ^ 58, 4880091024790887 / 2 ^ 61,
    -7808145639665419 / 2 ^ 65, 3154806319056735 / 2 ^ 67, -5110555115529855 / 2 ^ 71]

/-- `(1 + s·P(s))·sinhc(s) - 1 = s·R(s)` for `csch`. -/
def csRes : List ℚ :=
  [1 / 108086391056891904, 1 / 540431955284459520, 239 / 726340547902313594880, 5119 /
    104593038897933157662720, 103703 / 23010468557545294685798400, 142109 /
    652660562723102903815372800, 349761003837787637587 / 1595392486656473764882022400,
    822742720021962089639 / 57434129519633055535752806400, 5389770055272915677 /
    14358532379908263883938201600, 334546271986884883 / 61263071487608592571469660160,
    93309875506222421 / 1837892144628257777144089804800, 102161194545797 /
    294062743140521244343054368768]

/-- `(1 + s·P(s))·sinhc(s) - cosh(s) = s·R(s)` for `coth`. -/
def ctRes : List ℚ :=
  [-1 / 54043195528445952, -17 / 4323455642275676160, -37 / 242113515967437864960, 439 /
    104593038897933157662720, 673 / 920418742301811787431936, 686353 /
    4786177459969421294646067200, -699575688676847956147 / 3190784973312947529764044800,
    -4064024129214151643 / 283625330961150891534581760, -9585015184437956533 /
    25526279786503580238112358400, -1434329473769023001 / 262556020661179682449155686400,
    -12446161615295827 / 245052285950434370285878640640, -113567891456219 /
    326736381267245827047838187520]

/-- `sinh` and `cosh` by Taylor's polynomials of degree 13. -/
theorem sinh_cosh_taylor {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    |Real.sinh a - a * expSd (a ^ 2)| ≤ a ^ 14 / 2 ^ 32 ∧
      |Real.cosh a - expCs (a ^ 2)| ≤ a ^ 14 / 2 ^ 32 := by
  have key : ∀ x : ℝ, |x| ≤ 1 →
      |Real.exp x - (expCs (x ^ 2) + x * expSd (x ^ 2))| ≤ |x| ^ 14 / 2 ^ 32 := by
    intro x h
    have e := Real.exp_bound h (n := 14) (by norm_num)
    have s1 : ∑ i ∈ range 14, x ^ i / (i.factorial : ℝ) = expCs (x ^ 2) + x * expSd (x ^ 2) := by
      simp only [sum_range_succ, sum_range_zero, Nat.factorial, expCs, expSd]; push_cast; ring
    rw [s1] at e
    refine e.trans ?_
    have hf : ((Nat.succ 14 : ℕ) : ℝ) / ((Nat.factorial 14 : ℕ) * ((14 : ℕ) : ℝ)) ≤ 1 / 2 ^ 32 := by
      rw [show Nat.factorial 14 = 87178291200 from rfl]; norm_num
    refine (mul_le_mul_of_nonneg_left hf (by positivity)).trans_eq (by ring)
  have e1 := key a (by rw [abs_of_nonneg h0]; exact h1)
  have e2 := key (-a) (by rw [abs_neg, abs_of_nonneg h0]; exact h1)
  rw [abs_of_nonneg h0] at e1
  rw [abs_neg, abs_of_nonneg h0, neg_sq] at e2
  obtain ⟨l1, r1⟩ := abs_le.1 e1
  obtain ⟨l2, r2⟩ := abs_le.1 e2
  rw [Real.sinh_eq, Real.cosh_eq, abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith only [l1, l2, r1, r2]

/-- What both functions share: `(1/a + a·P(a²))·sinh a` within `2^-58` of `c`, where
`(1 + s·P(s))·sinhc(s) - C(s) = s·R(s)` and `c` is `C(a²)` up to Taylor's remainder. -/
private theorem near_pole {P R : List ℚ} {C : ℝ → ℝ} {B : ℚ} {a c : ℝ} (h0 : 0 < a)
    (h1 : a ≤ 1 / 8) (hP : hbAbs P (1 / 64) ≤ 1)
    (hR : ∀ s : ℝ, expSd s * (1 + s * hb P s) - C s = s * hb R s) (hB : hbAbs R (1 / 64) ≤ B)
    (hB' : B ≤ 1 / 2 ^ 55) (hc : |c - C (a ^ 2)| ≤ a ^ 14 / 2 ^ 32) :
    |(a⁻¹ + a * hb P (a ^ 2)) * Real.sinh a - c| ≤ 1 / 2 ^ 58 := by
  have hs0 : 0 ≤ a ^ 2 := sq_nonneg a
  have hs1 : a ^ 2 ≤ 1 / 64 := by nlinarith only [h0, h1]
  have hs1' : a ^ 2 ≤ ((1 / 64 : ℚ) : ℝ) := by push_cast; exact hs1
  have bP : |hb P (a ^ 2)| ≤ 1 := (hb_abs_le P hs0 hs1').trans (by exact_mod_cast hP)
  have bR : |hb R (a ^ 2)| ≤ 1 / 2 ^ 55 := by
    have h := (Rat.cast_le (K := ℝ)).2 (hB.trans hB')
    push_cast at h
    exact (hb_abs_le R hs0 hs1').trans h
  obtain ⟨t1, -⟩ := sinh_cosh_taylor h0.le (h1.trans (by norm_num))
  have a13 : a ^ 13 ≤ 1 / 2 ^ 39 := by
    calc a ^ 13 ≤ (1 / 8) ^ 13 := pow_le_pow_left₀ h0.le h1 13
      _ = 1 / 2 ^ 39 := by norm_num
  have e : (a⁻¹ + a * hb P (a ^ 2)) * Real.sinh a - c =
      a⁻¹ * (1 + a ^ 2 * hb P (a ^ 2)) * (Real.sinh a - a * expSd (a ^ 2)) +
        a ^ 2 * hb R (a ^ 2) - (c - C (a ^ 2)) := by
    rw [← hR]; field_simp; ring
  have b1 : |a⁻¹ * (1 + a ^ 2 * hb P (a ^ 2)) * (Real.sinh a - a * expSd (a ^ 2))| ≤
      1 / 2 ^ 70 := by
    have h2 : |1 + a ^ 2 * hb P (a ^ 2)| ≤ 2 := by
      have : |a ^ 2 * hb P (a ^ 2)| ≤ 1 / 64 * 1 := by
        rw [abs_mul, abs_of_nonneg hs0]
        exact mul_le_mul hs1 bP (abs_nonneg _) (by norm_num)
      have := abs_le.1 this
      rw [abs_le]; constructor <;> linarith only [this.1, this.2]
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.2 h0)]
    calc a⁻¹ * |1 + a ^ 2 * hb P (a ^ 2)| * |Real.sinh a - a * expSd (a ^ 2)|
        ≤ a⁻¹ * 2 * (a ^ 14 / 2 ^ 32) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h2 (inv_pos.2 h0).le) t1 (abs_nonneg _)
            (by positivity)
      _ = a ^ 13 / 2 ^ 31 := by field_simp
      _ ≤ 1 / 2 ^ 70 := by
          rw [div_le_iff₀ (by norm_num)]; refine a13.trans (by norm_num)
  have b2 : |a ^ 2 * hb R (a ^ 2)| ≤ 1 / 2 ^ 61 := by
    rw [abs_mul, abs_of_nonneg hs0]
    refine (mul_le_mul hs1 bR (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have b3 : |c - C (a ^ 2)| ≤ 1 / 2 ^ 70 := by
    refine hc.trans ?_
    have : a ^ 14 = a ^ 13 * a := by ring
    rw [this, div_le_iff₀ (by norm_num)]
    calc a ^ 13 * a ≤ 1 / 2 ^ 39 * (1 / 8) := mul_le_mul a13 h1 h0.le (by norm_num)
      _ ≤ 1 / 2 ^ 70 * 2 ^ 32 := by norm_num
  rw [e]
  obtain ⟨l1, r1⟩ := abs_le.1 b1
  obtain ⟨l2, r2⟩ := abs_le.1 b2
  obtain ⟨l3, r3⟩ := abs_le.1 b3
  rw [abs_le]
  constructor
  · norm_num at l1 l2 r3 ⊢; linarith only [l1, l2, r3]
  · norm_num at r1 r2 l3 ⊢; linarith only [r1, r2, l3]

private theorem over_sinh {a t c : ℝ} (h0 : 0 < a) (h : |t * Real.sinh a - c| ≤ 1 / 2 ^ 58) :
    |t - c / Real.sinh a| ≤ a⁻¹ / 2 ^ 58 := by
  have hs : a ≤ Real.sinh a := Real.self_le_sinh_iff.2 h0.le
  have hs0 : 0 < Real.sinh a := h0.trans_le hs
  rw [show t - c / Real.sinh a = (t * Real.sinh a - c) / Real.sinh a by field_simp, abs_div,
    abs_of_pos hs0, div_le_iff₀ hs0]
  refine h.trans ?_
  have : 1 ≤ a⁻¹ * Real.sinh a := by rw [inv_mul_eq_div, one_le_div h0]; exact hs
  calc (1 : ℝ) / 2 ^ 58 = 1 * (1 / 2 ^ 58) := by ring
    _ ≤ a⁻¹ * Real.sinh a * (1 / 2 ^ 58) := mul_le_mul_of_nonneg_right this (by norm_num)
    _ = _ := by ring

set_option maxRecDepth 10000 in
/-- **`csch` next to `0`.** -/
theorem csch_poly {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 8) :
    |a⁻¹ + a * hb csP (a ^ 2) - (Real.sinh a)⁻¹| ≤ a⁻¹ / 2 ^ 58 := by
  have := near_pole (P := csP) (R := csRes) (C := fun _ => 1) (B := 1 / 2 ^ 56) (c := 1) h0 h1
    (by simp only [csP, hbAbs]; norm_num [abs_of_nonneg, abs_of_nonpos])
    (fun s => by simp only [csP, csRes, hb, expSd]; push_cast; ring)
    (by simp only [csRes, hbAbs]; norm_num [abs_of_nonneg, abs_of_nonpos])
    (by norm_num) (by rw [sub_self, abs_zero]; positivity)
  have := over_sinh h0 this
  rwa [one_div] at this

set_option maxRecDepth 10000 in
/-- **`coth` next to `0`.** -/
theorem coth_poly {a : ℝ} (h0 : 0 < a) (h1 : a ≤ 1 / 8) :
    |a⁻¹ + a * hb ctP (a ^ 2) - (Real.tanh a)⁻¹| ≤ a⁻¹ / 2 ^ 58 := by
  have := near_pole (P := ctP) (R := ctRes) (C := expCs) (B := 1 / 2 ^ 55) (c := Real.cosh a) h0 h1
    (by simp only [ctP, hbAbs]; norm_num [abs_of_nonneg, abs_of_nonpos])
    (fun s => by simp only [ctP, ctRes, hb, expSd, expCs]; push_cast; ring)
    (by simp only [ctRes, hbAbs]; norm_num [abs_of_nonneg, abs_of_nonpos])
    (by norm_num) (sinh_cosh_taylor h0.le (h1.trans (by norm_num))).2
  have := over_sinh h0 this
  rwa [Real.tanh_eq_sinh_div_cosh, inv_div]

/-! ## The quotient of two double-doubles -/

/-- `(n + nl)/(S + L)` by `q ≈ n/S`, the remainder `r ≈ n - q·S + nl - q·L` and `ql ≈ r/S`: each
hypothesis is one step, relative to its size. -/
theorem quot_real {n nl S L q m k r ql : ℝ} (hS : 0 < S) (hn : 0 < n) (hnl : |nl| ≤ n / 2 ^ 52)
    (hL : |L| ≤ S / 2 ^ 52) (hq : |q - n / S| ≤ n / S / 2 ^ 52)
    (hm : |m - q * L| ≤ |q * L| / 2 ^ 52 + n / 2 ^ 120)
    (hk : |k - (nl - m)| ≤ |nl - m| / 2 ^ 52 + n / 2 ^ 120)
    (hr : |r - (n - q * S + k)| ≤ |n - q * S + k| / 2 ^ 52 + n / 2 ^ 104)
    (hql : |ql - r / S| ≤ |r / S| / 2 ^ 52 + n / S / 2 ^ 120) :
    |q + ql - (n + nl) / (S + L)| ≤ n / S / 2 ^ 90 := by
  -- scale to `n = S = 1`
  set Q := n / S with hQ
  have hQ0 : 0 < Q := div_pos hn hS
  have hnQ : n = Q * S := by rw [hQ]; field_simp
  have hSL : 0 < S + L := by
    have := (abs_le.1 hL).1
    norm_num at this; linarith only [this, hS]
  have bq : |q| ≤ Q * (1 + 1 / 2 ^ 52) := by
    have := abs_sub_abs_le_abs_sub q Q
    rw [abs_of_pos hQ0] at this; linarith only [this, hq]
  have bqL : |q * L| ≤ n / 2 ^ 51 := by
    rw [abs_mul, hnQ]
    calc |q| * |L| ≤ Q * (1 + 1 / 2 ^ 52) * (S / 2 ^ 52) :=
          mul_le_mul bq hL (abs_nonneg _) (by positivity)
      _ = Q * S * ((1 + 1 / 2 ^ 52) / 2 ^ 52) := by ring
      _ ≤ Q * S * (1 / 2 ^ 51) := mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
      _ = _ := by ring
  have bX : |n - q * S| ≤ n / 2 ^ 52 := by
    rw [show n - q * S = -((q - Q) * S) by rw [hnQ]; ring, abs_neg, abs_mul, abs_of_pos hS]
    calc |q - Q| * S ≤ Q / 2 ^ 52 * S := mul_le_mul_of_nonneg_right hq hS.le
      _ = n / 2 ^ 52 := by rw [hnQ]; ring
  obtain ⟨m1, m2⟩ := abs_le.1 hm
  obtain ⟨x1, x2⟩ := abs_le.1 bqL
  obtain ⟨n1, n2⟩ := abs_le.1 hnl
  have bnm : |nl - m| ≤ n / 2 ^ 50 := by
    norm_num at *
    rw [abs_le]; constructor <;> linarith only [m1, m2, x1, x2, n1, n2, bqL, hn]
  obtain ⟨k1, k2⟩ := abs_le.1 hk
  obtain ⟨c1, c2⟩ := abs_le.1 bnm
  obtain ⟨X1, X2⟩ := abs_le.1 bX
  have bxk : |n - q * S + k| ≤ n / 2 ^ 49 := by
    norm_num at *
    rw [abs_le]; constructor <;> linarith only [k1, k2, c1, c2, X1, X2, bnm, hn]
  obtain ⟨r1, r2⟩ := abs_le.1 hr
  set R := n - q * S + (nl - q * L) with hR
  have hrR : |r - R| ≤ n / 2 ^ 99 := by
    norm_num at *
    rw [abs_le]; constructor <;>
      linarith only [r1, r2, k1, k2, m1, m2, bxk, bnm, bqL, hn, hR]
  have bR : |R| ≤ n / 2 ^ 49 := by
    norm_num at *
    rw [abs_le]; constructor <;> linarith only [X1, X2, x1, x2, n1, n2, hR, hn]
  have br : |r / S| ≤ Q / 2 ^ 48 := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    have := abs_sub_abs_le_abs_sub r R
    rw [show Q / 2 ^ 48 * S = n / 2 ^ 48 by rw [hnQ]; ring]
    norm_num at *
    linarith only [this, hrR, bR, hn]
  have key : q + ql - (n + nl) / (S + L) =
      (ql - r / S) + (r - R) / S + R / S * (L / (S + L)) := by
    rw [hR]; field_simp; ring
  have t1 : |(r - R) / S| ≤ Q / 2 ^ 99 := by
    rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]
    exact hrR.trans_eq (by rw [hnQ]; ring)
  have t2 : |R / S * (L / (S + L))| ≤ Q / 2 ^ 99 := by
    have h1 : |R / S| ≤ Q / 2 ^ 49 := by
      rw [abs_div, abs_of_pos hS, div_le_iff₀ hS]; exact bR.trans_eq (by rw [hnQ]; ring)
    have h2 : |L / (S + L)| ≤ 1 / 2 ^ 51 := by
      rw [abs_div, abs_of_pos hSL, div_le_iff₀ hSL]
      have := (abs_le.1 hL).1
      norm_num at *; linarith only [this, hL, hS]
    rw [abs_mul]
    refine (mul_le_mul h1 h2 (abs_nonneg _) (by positivity)).trans ?_
    rw [show Q / 2 ^ 49 * (1 / 2 ^ 51) = Q / 2 ^ 100 by ring]
    exact div_le_div_of_nonneg_left hQ0.le (by norm_num) (by norm_num)
  rw [key]
  have := abs_add_three (ql - r / S) ((r - R) / S) (R / S * (L / (S + L)))
  norm_num at *
  linarith only [this, hql, br, t1, t2, hQ0]

end Mathri.Special.Sech
