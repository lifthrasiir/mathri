/-
The quotient of two double-doubles by the program's steps (`Mathri.Sech.quotF`), a binary64 product
split by Dekker's method for the remainder: `(n + nl)/(S + L) + c` within an ulp of `T` when it is
within `2^-55·T` of `T` (`quotF_spec`), from `Mathri.Sech.quot_real`; and the renormalization
(`f2sF_spec`).
-/
module

public import Mathri.Sech.F64.Fn
public import Mathri.Sech.F64.Real
import Mathri.F64.Exact
import Mathri.F64.Dd.F2s

@[expose] public section

namespace Mathri.Sech

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `s + l` renormalized: the same sum, the low part at most `2^-52` of the high one. -/
theorem f2sF_spec {s l : Binary64} (fs : Fin64 s) (fl : Fin64 l) (hs : |val s| ≤ 2 ^ 60)
    (hl : |val l| ≤ |val s|) :
    Fin64 (f2sF (s, l)).1 ∧ Fin64 (f2sF (s, l)).2 ∧
      val (f2sF (s, l)).1 + val (f2sF (s, l)).2 = val s + val l ∧
      |val (f2sF (s, l)).2| ≤ |val (f2sF (s, l)).1| / 2 ^ 52 := by
  obtain ⟨f1, f2, -, h1, h2⟩ := ddl_f2s fs fl hs (.inl hl)
  exact ⟨f1, f2, h1, h2⟩

/-- One rounding, `2^-53` and `2^-200`, against what `quot_real` allows. -/
private theorem bump {A n : ℝ} (hA : 0 ≤ A) (hn : 1 / 2 ^ 51 ≤ n) :
    A / 2 ^ 53 + 1 / 2 ^ 200 ≤ A / 2 ^ 52 + n / 2 ^ 120 := by
  norm_num at *; linarith only [hA, hn]

private theorem small_abs {z : ℝ} {c : ℝ} (h : |z| ≤ c) (hc : c ≤ 2 ^ 64) : |z| ≤ 2 ^ 64 := h.trans hc

set_option maxHeartbeats 1000000 in
/-- **The quotient is faithful.** -/
theorem quotF_spec {n nl S L c : Binary64} (fn : Fin64 n) (fnl : Fin64 nl) (fS : Fin64 S)
    (fL : Fin64 L) (fc : Fin64 c) (hn1 : 1 / 2 ≤ val n) (hn2 : val n ≤ 2 ^ 50)
    (hS1 : 1 / 2 ^ 50 ≤ val S) (hS2 : val S ≤ 2 ^ 50) (hQ : val n / val S ≤ 2 ^ 52)
    (hnl : |val nl| ≤ val n / 2 ^ 52)
    (hL : |val L| ≤ val S / 2 ^ 52) (hc : |val c| ≤ val n / val S / 2 ^ 5) {T : ℝ} (hT0 : 0 < T)
    (hT : |(val n + val nl) / (val S + val L) + val c - T| ≤ T / 2 ^ 55) :
    Fin64 (quotF n nl S L c) ∧ |val (quotF n nl S L c) - T| ≤ ulp T := by
  have hn0 : 0 < val n := lt_of_lt_of_le (by norm_num) hn1
  have hS0 : 0 < val S := lt_of_lt_of_le (by norm_num) hS1
  set Q := val n / val S with hQd
  have hQ0 : 0 < Q := div_pos hn0 hS0
  have hnQ : val n = Q * val S := by rw [hQd]; field_simp
  have hQ1 : 1 / 2 ^ 51 ≤ Q := by
    rw [hQd, le_div_iff₀ hS0]
    calc 1 / 2 ^ 51 * val S ≤ 1 / 2 ^ 51 * 2 ^ 50 := mul_le_mul_of_nonneg_left hS2 (by norm_num)
      _ = 1 / 2 := by norm_num
      _ ≤ val n := hn1
  -- `q`
  obtain ⟨fq, vq⟩ := div_ok fn fS hS0.ne' (by
    rw [← hQd, abs_of_pos hQ0]; exact hQ.trans (by norm_num))
  have eq := rn_err (val n / val S)
  rw [← vq, ← hQd, abs_of_pos hQ0] at eq
  have eq' : |val (n / S) - Q| ≤ Q / 2 ^ 53 * (1 + 1 / 2 ^ 40) := by
    refine eq.trans ?_
    norm_num at hQ1 ⊢; linarith only [hQ1]
  obtain ⟨q1, q2⟩ := abs_le.1 eq'
  have hq1 : Q / 2 ≤ val (n / S) := by norm_num at *; linarith only [q1, hQ0]
  have hq2 : val (n / S) ≤ 2 * Q := by norm_num at *; linarith only [q2, hQ0]
  have hq0 : 0 < val (n / S) := lt_of_lt_of_le (by linarith only [hQ0]) hq1
  -- `X = n - q·S`
  have bX : |val n - val (n / S) * val S| ≤ val n / 2 ^ 52 := by
    rw [show val n - val (n / S) * val S = -((val (n / S) - Q) * val S) by rw [hnQ]; ring, abs_neg,
      abs_mul, abs_of_pos hS0]
    calc |val (n / S) - Q| * val S ≤ Q / 2 ^ 53 * (1 + 1 / 2 ^ 40) * val S :=
          mul_le_mul_of_nonneg_right eq' hS0.le
      _ = val n * ((1 + 1 / 2 ^ 40) / 2 ^ 53) := by rw [hnQ]; ring
      _ ≤ val n * (1 / 2 ^ 52) := mul_le_mul_of_nonneg_left (by norm_num) hn0.le
      _ = _ := by ring
  obtain ⟨X1, X2⟩ := abs_le.1 bX
  -- `p` and its error
  have e484 : (2 : ℝ) ^ (-484 : ℤ) ≤ 1 / 2 ^ 60 := by
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e500 : (2 : ℝ) ^ 64 ≤ 2 ^ (500 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have e1000 : (2 : ℝ) ^ 64 ≤ 2 ^ (1000 : ℤ) := by
    rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hqS0 : 0 < val (n / S) * val S := mul_pos hq0 hS0
  have hqS : val (n / S) * val S ≤ 2 ^ 51 := by norm_num at *; linarith only [X1, hn2]
  obtain ⟨fp, fe, ve⟩ := dkP_spec fq fS
    (by rw [abs_of_pos hq0]; refine e484.trans (le_trans ?_ hq1); norm_num at *; linarith only [hQ1])
    (by rw [abs_of_pos hq0]; refine le_trans (hq2.trans ?_) e500; norm_num at *; linarith only [hQ])
    (by rw [abs_of_pos hS0]; exact e484.trans (le_trans (by norm_num) hS1))
    (by rw [abs_of_pos hS0]; exact (hS2.trans (by norm_num)).trans e500)
    (by rw [abs_of_pos hqS0]; exact (hqS.trans (by norm_num)).trans e1000)
  have vp := mul_val fp
  have ep := rn_err (val (n / S) * val S)
  rw [← vp, abs_of_pos hqS0] at ep
  obtain ⟨p1, p2⟩ := abs_le.1 ep
  -- `n - p`, exact
  obtain ⟨f1, v1⟩ := sub_sterb fn fp
    (by norm_num at *; linarith only [p1, X2, hn1]) (by norm_num at *; linarith only [p2, X1, hn1])
    (hn2.trans (by norm_num))
  -- `d = (n - p) - e`
  have hd : val (n - n / S * S) - val (dkP (n / S) S (n / S * S)) =
      val n - val (n / S) * val S := by rw [v1, ve]; ring
  obtain ⟨f2, v2⟩ := sub_ok f1 fe (by
    rw [hd]; refine small_abs bX ?_; norm_num at *; linarith only [hn2])
  rw [hd] at v2
  have e2 := rn_err (val n - val (n / S) * val S)
  rw [← v2] at e2
  -- `m`, `k`, `r`
  have bqL : |val (n / S) * val L| ≤ val n / 2 ^ 51 := by
    rw [abs_mul, abs_of_pos hq0]
    calc val (n / S) * |val L| ≤ 2 * Q * (val S / 2 ^ 52) :=
          mul_le_mul hq2 hL (abs_nonneg _) (by linarith only [hQ0])
      _ = val n / 2 ^ 51 := by rw [hnQ]; ring
  obtain ⟨f3, v3⟩ := mul_ok fq fL (small_abs bqL (by norm_num at *; linarith only [hn2]))
  have e3 := rn_err (val (n / S) * val L)
  rw [← v3] at e3
  obtain ⟨m1, m2⟩ := abs_le.1 e3
  obtain ⟨x1, x2⟩ := abs_le.1 bqL
  obtain ⟨n1, n2⟩ := abs_le.1 hnl
  have bnm : |val nl - val (n / S * L)| ≤ val n / 2 ^ 50 := by
    norm_num at *
    rw [abs_le]; constructor <;> linarith only [m1, m2, x1, x2, n1, n2, bqL, hn1]
  obtain ⟨f4, v4⟩ := sub_ok fnl f3 (small_abs bnm (by norm_num at *; linarith only [hn2]))
  have e4 := rn_err (val nl - val (n / S * L))
  rw [← v4] at e4
  obtain ⟨k1, k2⟩ := abs_le.1 e4
  obtain ⟨d1, d2⟩ := abs_le.1 e2
  obtain ⟨c1, c2⟩ := abs_le.1 bnm
  set X := val n - val (n / S) * val S with hX
  set d := n - n / S * S - dkP (n / S) S (n / S * S) with hdd
  set k := nl - n / S * L with hkd
  have bdk : |val d + val k| ≤ val n / 2 ^ 48 := by
    norm_num at *
    rw [abs_le]; constructor <;> linarith only [d1, d2, k1, k2, c1, c2, X1, X2, bnm, bX, hn1]
  obtain ⟨f5, v5⟩ := add_ok f2 f4 (small_abs bdk (by norm_num at *; linarith only [hn2]))
  have e5 := rn_err (val d + val k)
  rw [← v5] at e5
  obtain ⟨r1, r2⟩ := abs_le.1 e5
  have br : |val (d + k)| ≤ val n / 2 ^ 47 := by
    have := abs_le.1 bdk
    norm_num at *
    rw [abs_le]; constructor <;> linarith only [r1, r2, this.1, this.2, bdk, hn1]
  -- `ql = r/S`
  have brS : |val (d + k) / val S| ≤ Q / 2 ^ 47 := by
    rw [abs_div, abs_of_pos hS0, div_le_iff₀ hS0]
    exact br.trans_eq (by rw [hnQ]; ring)
  obtain ⟨f6, v6⟩ := div_ok f5 fS hS0.ne' (small_abs brS (by norm_num at *; linarith only [hQ]))
  have e6 := rn_err (val (d + k) / val S)
  rw [← v6] at e6
  have key := quot_real (n := val n) (nl := val nl) (S := val S) (L := val L) (q := val (n / S))
    (m := val (n / S * L)) (k := val k) (r := val (d + k)) (ql := val ((d + k) / S)) hS0 hn0 hnl hL
    (by rw [← hQd]; refine eq'.trans ?_; norm_num at *; linarith only [hQ0])
    (e3.trans (bump (abs_nonneg _) (le_trans (by norm_num) hn1)))
    (e4.trans (bump (abs_nonneg _) (le_trans (by norm_num) hn1)))
    (by
      have t := abs_sub_le (val (d + k)) (val d + val k) (X + val k)
      rw [show val d + val k - (X + val k) = val d - X by ring] at t
      have t2 := abs_sub_abs_le_abs_sub (val d + val k) (X + val k)
      rw [show val d + val k - (X + val k) = val d - X by ring] at t2
      norm_num at *; linarith only [t, t2, e5, e2, bX, abs_nonneg (X + val k), hn1])
    (by rw [← hQd]; exact e6.trans (bump (abs_nonneg _) hQ1))
  rw [← hQd] at key
  have bql : |val ((d + k) / S)| ≤ Q / 2 ^ 46 := by
    have := abs_sub_abs_le_abs_sub (val ((d + k) / S)) (val (d + k) / val S)
    norm_num at *; linarith only [this, e6, brS, hQ1]
  -- the correction and the last addition
  have bt : |val ((d + k) / S) + val c| ≤ Q / 2 ^ 4 := by
    have := abs_add_le (val ((d + k) / S)) (val c)
    norm_num at *; linarith only [this, bql, hc, hQ0]
  obtain ⟨f7, v7⟩ := add_ok f6 fc (small_abs bt (by norm_num at *; linarith only [hQ]))
  have e7 := rn_err (val ((d + k) / S) + val c)
  rw [← v7] at e7
  have bt' : |val ((d + k) / S + c)| ≤ Q := by
    have := abs_sub_abs_le_abs_sub (val ((d + k) / S + c)) (val ((d + k) / S) + val c)
    norm_num at *; linarith only [this, e7, bt, hQ1]
  obtain ⟨f8, v8⟩ := add_ok fq f7 (by
    have := abs_add_le (val (n / S)) (val ((d + k) / S + c))
    rw [abs_of_pos hq0] at this
    norm_num at *; linarith only [this, bt', hq2, hQ])
  refine ⟨f8, ?_⟩
  show |val (n / S + ((d + k) / S + c)) - T| ≤ ulp T
  rw [v8]
  apply faithful
  have hu := ulp_ge T
  rw [abs_of_pos hT0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  -- `Q ≤ 2·T`
  set V := (val n + val nl) / (val S + val L) with hV
  obtain ⟨T1, T2⟩ := abs_le.1 hT
  obtain ⟨K1, K2⟩ := abs_le.1 key
  obtain ⟨E1, E2⟩ := abs_le.1 e7
  obtain ⟨C1, C2⟩ := abs_le.1 hc
  obtain ⟨B1, B2⟩ := abs_le.1 bql
  have hQT : Q ≤ 2 * T := by norm_num at *; linarith only [K1, K2, q1, B1, B2, T1, T2, C1, C2, hQ0]
  norm_num at *
  rw [abs_le]; constructor <;> linarith only [K1, K2, E1, E2, T1, T2, bt, hu, hQT, hQ1, hQ0]

end Mathri.Sech
