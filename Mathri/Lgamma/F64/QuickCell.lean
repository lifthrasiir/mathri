/-
A cell of the quick kernels of the binary64 `tgamma` and `lgamma`: on `|z| ≤ 1/64`, a polynomial
`[c₀h, c₀l, c₁h, c₁l, c₂, …, c₁₀]` with two double-double coefficients (`Mathri.Lgamma.qCell`):

    q = c₂ + … + c₁₀·z⁸         Estrin's scheme in binary64 (`tailD`)
    a = z·q + c₁l
    p = z·c₁h,  (h, e) = Fast2Sum(c₀h, p)
    l = z·a + (e + (z·c₁h - p) + c₀l)

`h + l` is within `2^-12·(4·W + 5·S)·2^-53` of the polynomial up to terms in `2^-100`, with
`S = Σ |c_{j+2}|/64^j` and `W = Σ (j+1)·|c_{j+2}|/64^j` (`qCell_spec`); `l` is not normalised, about
`2^-12·S`.
-/
module

public import Mathri.Lgamma.F64.CR.FastTail
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- A cell at `z`. -/
def qCell (nf : Bool) (ws : List Nat) (z : Binary64) : Binary64 × Binary64 :=
  let q := tailD nf z ((ws.drop 4).map fw)
  let a := pdMA nf z q (fw (ws.getD 3 0))
  let p := z * fw (ws.getD 2 0)
  let s := f2s (fw (ws.getD 0 0)) p
  (s.1, pdMA nf z a (s.2 + pdTP nf z (fw (ws.getD 2 0)) p + fw (ws.getD 1 0)))

/-- The polynomial of a cell. -/
noncomputable def qPv (ws : List Nat) (z : ℝ) : ℝ :=
  (val (fw (ws.getD 0 0)) + val (fw (ws.getD 1 0))) +
    z * ((val (fw (ws.getD 2 0)) + val (fw (ws.getD 3 0))) +
      z * rv z ((ws.drop 4).map fun w => val (fw w)))

private theorem two900 {x : ℝ} (h : x ≤ 2 ^ 50) : x ≤ 2 ^ 900 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- `z·x` for `|z| ≤ 1/64`. -/
private theorem mulz {z x X : ℝ} (hz : |z| ≤ 1 / 64) (hx : |x| ≤ X) : |z * x| ≤ X / 64 := by
  rw [abs_mul]
  exact (mul_le_mul hz hx (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))

/-- The start of a cell: the Fast2Sum is exact. -/
theorem f2s_start {c p : Binary64} (fc : Fin64 c) (fp : Fin64 p) (hc : |val c| ≤ 2 ^ 50)
    (h : val c = 0 ∨ (|val p| ≤ |val c| ∧ 1 / 2 ^ 1000 ≤ |val c|)) (hp : |val p| ≤ 2 ^ 50) :
    Fin64 (f2s c p).1 ∧ Fin64 (f2s c p).2 ∧
      val (f2s c p).1 = Model.roundAt fmt (val c + val p) ∧
      val (f2s c p).1 + val (f2s c p).2 = val c + val p := by
  rcases h with h | ⟨h1, h2⟩
  · have big : (2 : ℝ) ^ 50 ≤ 2 ^ 64 := by norm_num
    obtain ⟨f1, v1⟩ := add_ex fc fp (by rw [h, zero_add]; exact onGrid_val fp)
      (by rw [h, zero_add]; exact hp.trans big)
    obtain ⟨f2, v2⟩ := sub_ex f1 fc (by rw [v1, h, zero_add, sub_zero]; exact onGrid_val fp)
      (by rw [v1, h, zero_add, sub_zero]; exact hp.trans big)
    obtain ⟨f3, v3⟩ := sub_ex fp f2
      (by rw [v2, v1, h, zero_add, sub_zero, sub_self]; exact onGrid_zero)
      (by rw [v2, v1, h, zero_add, sub_zero, sub_self, abs_zero]; positivity)
    refine ⟨f1, f3, ?_, ?_⟩
    · change val (c + p) = _
      rw [v1, h, zero_add, roundAt_of_onGrid (onGrid_val fp)]
    · change val (c + p) + val (p - (c + p - c)) = _
      rw [v3, v2, v1]; ring
  · exact f2s_exact fc fp (hc.trans (by norm_num)) h1 h2

/-- **A cell at `z`.** -/
theorem qCell_spec (nf : Bool) {ws : List Nat} {z : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ 1 / 64) {A0 A1 : ℝ} {Bs : List ℝ}
    (f0 : Fin64 (fw (ws.getD 0 0))) (f1 : Fin64 (fw (ws.getD 1 0)))
    (f2 : Fin64 (fw (ws.getD 2 0))) (f3 : Fin64 (fw (ws.getD 3 0)))
    (h0 : |val (fw (ws.getD 0 0))| ≤ A0) (h1 : |val (fw (ws.getD 1 0))| ≤ (A0 + A1) / 2 ^ 40)
    (h2 : |val (fw (ws.getD 2 0))| ≤ A1) (h3 : |val (fw (ws.getD 3 0))| ≤ A1 / 2 ^ 52)
    (hB : WordsLe (ws.drop 4) Bs) (b0 : A0 ≤ 2 ^ 40) (b1 : A1 ≤ 2 ^ 40) (bB : Bs.sum ≤ 2 ^ 40)
    (hlen : ws.length ≤ 1000)
    (hs : val (fw (ws.getD 0 0)) = 0 ∨
      (A1 / 63 ≤ |val (fw (ws.getD 0 0))| ∧ 1 / 2 ^ 900 ≤ |val (fw (ws.getD 0 0))|)) :
    let S := hornSum (1 / 64) Bs
    Fin64 (qCell nf ws z).1 ∧ Fin64 (qCell nf ws z).2 ∧
      |val (qCell nf ws z).1 + val (qCell nf ws z).2 - qPv ws (val z)| ≤
        1 / 2 ^ 12 * (4 * hornW (1 / 64) Bs + 5 * S) / 2 ^ 53 + (A0 + A1) / 2 ^ 90 +
          1 / 2 ^ 280 ∧
      |val (qCell nf ws z).2| ≤ (1 + 1 / 2 ^ 20) / 2 ^ 12 * S + (A0 + A1) / 2 ^ 38 + 1 / 2 ^ 270 ∧
      |val (qCell nf ws z).1 - val (fw (ws.getD 0 0))| ≤ A1 / 63 + A0 / 2 ^ 50 + 1 / 2 ^ 270 := by
  intro S
  have Z0 : (0 : ℝ) ≤ 1 / 64 := by norm_num
  have A00 : 0 ≤ A0 := (abs_nonneg _).trans h0
  have A10 : 0 ≤ A1 := (abs_nonneg _).trans h2
  have hbs := words_nonneg hB
  have S0 : 0 ≤ S := hornSum_nonneg Z0 hbs
  have Sle : S ≤ 2 ^ 40 := (hornSum_le_sum Z0 (by norm_num) hbs).trans bB
  obtain ⟨SW, WS⟩ := hornW_bounds Z0 (by norm_num) hbs
  have hlB : (Bs.length : ℝ) ≤ 1000 := by
    have : Bs.length ≤ 1000 := by
      rw [← hB.length_eq]; simp only [List.length_drop]; omega
    exact_mod_cast this
  have WS' : hornW (1 / 64) Bs ≤ 1000 * S := WS.trans (mul_le_mul_of_nonneg_right hlB S0)
  -- `q`
  obtain ⟨fq, eq⟩ := tailD_spec nf fz hz (by norm_num) hB (bB.trans (by norm_num))
    (by simp only [List.length_drop]; omega)
  have hQ := rv_le hz hB
  set W := hornW (1 / 64) Bs
  set q := tailD nf z ((ws.drop 4).map fw) with hqd
  set Q := rv (val z) ((ws.drop 4).map fun w => val (fw w)) with hQd
  set c0 := fw (ws.getD 0 0) with hc0
  set c1 := fw (ws.getD 1 0) with hc1
  set c2 := fw (ws.getD 2 0) with hc2
  set c3 := fw (ws.getD 3 0) with hc3
  have hq : |val q| ≤ (1 + 1 / 2 ^ 40) * S + 1 / 2 ^ 800 := by
    have := abs_le_of_sub eq
    linarith only [this, hQ, WS', S0]
  -- `a = z·q + c₃`
  have zq := mulz hz hq
  have zq1 : |val z * val q| ≤ 2 ^ 41 := by
    refine zq.trans ?_
    have n : ((1 + 1 / 2 ^ 40) * 2 ^ 40 + 1 / 2 ^ 800) / 64 ≤ (2 : ℝ) ^ 41 := by norm_num
    linarith only [n, Sle]
  have c3b : |val c3| ≤ 2 ^ 40 := h3.trans (by linarith only [b1, A10])
  obtain ⟨fa, ea⟩ := op_ma' nf fz fq f3 (two900 (zq1.trans (by norm_num)))
    (two900 (c3b.trans (by norm_num)))
  set a := pdMA nf z q c3 with had
  have s1 := abs_add_le (val z * val q) (val c3)
  have ha : |val a| ≤ (1 + 1 / 2 ^ 30) / 64 * S + A1 / 2 ^ 51 + 1 / 2 ^ 790 := by
    have := abs_le_of_sub ea
    have n : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 795 := by norm_num
    have n' : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 795 := by norm_num
    have n'' : (1 : ℝ) / 2 ^ 795 * 8 ≤ 1 / 2 ^ 790 := by norm_num
    linarith only [this, s1, zq, h3, S0, A10, n, n', n'']
  -- `p`, and the Fast2Sum
  have zc := mulz hz h2
  have big64 : (2 : ℝ) ^ 40 ≤ 2 ^ 64 := by norm_num
  obtain ⟨fp, fpe, epe⟩ := op_tp nf fz f2 (hz.trans (by norm_num)) (h2.trans (b1.trans big64))
  have ep := rerr (val z * val c2)
  rw [← mul_val fp] at ep
  set p := z * c2 with hpd
  set pe := pdTP nf z c2 p with hped
  have hp : |val p| ≤ (1 + 1 / 2 ^ 53) / 64 * A1 + 1 / 2 ^ 1000 := by
    have := abs_le_of_sub ep
    linarith only [this, zc]
  have hpe : |val pe| ≤ 1 / 2 ^ 53 / 64 * A1 + 1 / 2 ^ 289 := by
    have h := abs_le_of_sub epe
    rw [abs_sub_comm] at ep
    have n : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 290 ≤ 1 / 2 ^ 289 := by norm_num
    linarith only [h, ep, zc, n]
  have p50 : |val p| ≤ 2 ^ 50 := by
    have n : (1 + 1 / 2 ^ 53) / 64 * 2 ^ 40 + 1 / 2 ^ 1000 ≤ (2 : ℝ) ^ 50 := by norm_num
    linarith only [hp, b1, n]
  obtain ⟨g1, g2, gv, gs⟩ := f2s_start f0 fp (h0.trans (b0.trans (by norm_num))) (by
    rcases hs with h | ⟨h, h'⟩
    · exact .inl h
    · refine .inr ⟨?_, le_trans (by norm_num) h'⟩
      have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 * (1 / 2 ^ 900) := by norm_num
      have n' := mul_le_mul_of_nonneg_left h' (show (0 : ℝ) ≤ 1 / 2 ^ 90 by positivity)
      linarith only [hp, h, n, n', A10]) p50
  set s := f2s c0 p with hsd
  have hsum : |val c0 + val p| ≤ A0 + (1 + 1 / 2 ^ 53) / 64 * A1 + 1 / 2 ^ 1000 :=
    (abs_add_le _ _).trans (by linarith only [h0, hp])
  have er := rerr (val c0 + val p)
  rw [← gv] at er
  have hse : |val s.2| ≤ 1 / 2 ^ 53 * (A0 + 1 / 60 * A1) + 1 / 2 ^ 900 := by
    have e : val s.2 = -(val s.1 - (val c0 + val p)) := by linarith only [gs]
    rw [e, abs_neg]
    have n : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
    linarith only [er, hsum, A10, n]
  -- the low words
  have hl1 : |val s.2 + val pe| ≤ 1 / 2 ^ 53 * (A0 + 1 / 30 * A1) + 1 / 2 ^ 288 := by
    refine (abs_add_le _ _).trans ?_
    have n : (1 : ℝ) / 2 ^ 900 + 1 / 2 ^ 289 ≤ 1 / 2 ^ 288 := by norm_num
    linarith only [hse, hpe, A10, n]
  have hl1' : |val s.2 + val pe| ≤ 1 := by
    have n : (1 : ℝ) / 2 ^ 53 * (2 ^ 40 + 1 / 30 * 2 ^ 40) + 1 / 2 ^ 288 ≤ 1 := by norm_num
    linarith only [hl1, b0, b1, n]
  obtain ⟨fw1, vw1, ew1⟩ := op_add g2 fpe (hl1'.trans (by norm_num))
  set w1 := s.2 + pe with hw1
  have hw1b : |val w1| ≤ 1 / 2 ^ 52 * (A0 + 1 / 30 * A1) + 1 / 2 ^ 287 := by
    have h := abs_le_of_sub ew1
    have n : (1 : ℝ) / 2 ^ 288 * 2 = 1 / 2 ^ 287 := by norm_num
    have n' : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 53 * (1 / 2 ^ 288) ≤ 1 / 2 ^ 288 := by norm_num
    linarith only [h, hl1, A00, A10, n, n']
  have hl2 : |val w1 + val c1| ≤ (A0 + A1) / 2 ^ 39 + 1 / 2 ^ 287 := by
    refine (abs_add_le _ _).trans ?_
    linarith only [hw1b, h1, A00, A10]
  have hl2' : |val w1 + val c1| ≤ 2 ^ 10 := by
    have n : ((2 : ℝ) ^ 40 + 2 ^ 40) / 2 ^ 39 + 1 / 2 ^ 287 ≤ 2 ^ 10 := by norm_num
    linarith only [hl2, b0, b1, n]
  obtain ⟨fw2, vw2, ew2⟩ := op_add fw1 f1 (hl2'.trans (by norm_num))
  set w2 := w1 + c1 with hw2
  have hw2b : |val w2| ≤ (1 + 1 / 2 ^ 50) * ((A0 + A1) / 2 ^ 39) + 1 / 2 ^ 286 := by
    have h := abs_le_of_sub ew2
    have n : (1 : ℝ) / 2 ^ 1000 + (1 + 1 / 2 ^ 53) * (1 / 2 ^ 287) ≤ 1 / 2 ^ 286 := by norm_num
    linarith only [h, hl2, A00, A10, n]
  -- `l`
  have za := mulz hz ha
  have za1 : |val z * val a| ≤ 2 ^ 41 := by
    have n : ((1 + 1 / 2 ^ 30) / 64 * 2 ^ 40 + 2 ^ 40 / 2 ^ 51 + 1 / 2 ^ 790) / 64 ≤
      (2 : ℝ) ^ 41 := by norm_num
    linarith only [za, n, Sle, b1]
  have w2b : |val w2| ≤ 2 ^ 41 := by
    have n : (1 + 1 / 2 ^ 50) * (((2 : ℝ) ^ 40 + 2 ^ 40) / 2 ^ 39) + 1 / 2 ^ 286 ≤ 2 ^ 41 := by
      norm_num
    linarith only [hw2b, n, b0, b1]
  obtain ⟨fl, el⟩ := op_ma' nf fz fa fw2 (two900 (za1.trans (by norm_num)))
    (two900 (w2b.trans (by norm_num)))
  have r1 : (qCell nf ws z).1 = s.1 := rfl
  have r2 : (qCell nf ws z).2 = pdMA nf z a w2 := rfl
  rw [r1, r2]
  set l := pdMA nf z a w2 with hld
  have s2 := abs_add_le (val z * val a) (val w2)
  refine ⟨g1, fl, ?_, ?_, ?_⟩
  · have e : val s.1 + val l - qPv ws (val z) =
        (val l - (val z * val a + val w2)) + (val w2 - (val w1 + val c1)) +
          (val w1 - (val s.2 + val pe)) + (val pe - (val z * val c2 - val p)) +
          val z * (val a - (val z * val q + val c3)) + val z * (val z * (val q - Q)) := by
      unfold qPv
      linear_combination gs
    rw [e]
    have t1 := abs_add_le ((val l - (val z * val a + val w2)) + (val w2 - (val w1 + val c1)) +
          (val w1 - (val s.2 + val pe)) + (val pe - (val z * val c2 - val p)) +
          val z * (val a - (val z * val q + val c3))) (val z * (val z * (val q - Q)))
    have t2 := abs_add_le ((val l - (val z * val a + val w2)) + (val w2 - (val w1 + val c1)) +
          (val w1 - (val s.2 + val pe)) + (val pe - (val z * val c2 - val p)))
          (val z * (val a - (val z * val q + val c3)))
    have t3 := abs_add_le ((val l - (val z * val a + val w2)) + (val w2 - (val w1 + val c1)) +
          (val w1 - (val s.2 + val pe))) (val pe - (val z * val c2 - val p))
    have t4 := abs_add_le ((val l - (val z * val a + val w2)) + (val w2 - (val w1 + val c1)))
          (val w1 - (val s.2 + val pe))
    have t5 := abs_add_le (val l - (val z * val a + val w2)) (val w2 - (val w1 + val c1))
    have q1 := mulz hz (mulz hz eq)
    have q2 := mulz hz ea
    have n1 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 700 := by norm_num
    have n2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 700 := by norm_num
    have n3 : (1 : ℝ) / 2 ^ 800 ≤ 1 / 2 ^ 700 := by norm_num
    have n4 : (1 : ℝ) / 2 ^ 790 ≤ 1 / 2 ^ 700 := by norm_num
    have n5 : (1 : ℝ) / 2 ^ 700 * 100 ≤ 1 / 2 ^ 290 := by norm_num
    have n6 : (1 : ℝ) / 2 ^ 290 * 3 + 1 / 2 ^ 53 * (1 / 2 ^ 286) * 3 +
      1 / 2 ^ 53 * (1 / 2 ^ 288) + 1 / 2 ^ 53 * (1 / 2 ^ 287) ≤ 1 / 2 ^ 280 := by norm_num
    linarith only [t1, t2, t3, t4, t5, q1, q2, el, ew2, ew1, epe, s1, s2, zq, h3, za, hw2b, hl2,
      hl1, S0, A00, A10, n1, n2, n3, n4, n5, n6]
  · have h := abs_le_of_sub el
    have n1 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 700 := by norm_num
    have n4 : (1 : ℝ) / 2 ^ 790 ≤ 1 / 2 ^ 700 := by norm_num
    have n5 : (1 : ℝ) / 2 ^ 700 * 100 + 2 * (1 / 2 ^ 286) ≤ 1 / 2 ^ 270 := by norm_num
    linarith only [h, s2, za, hw2b, S0, A00, A10, n1, n4, n5]
  · have e : val s.1 - val c0 = (val s.1 - (val c0 + val p)) + val p := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    have n : (1 : ℝ) / 2 ^ 1000 * 3 ≤ 1 / 2 ^ 270 := by norm_num
    linarith only [er, hsum, hp, A00, A10, n]

end Mathri.Lgamma
