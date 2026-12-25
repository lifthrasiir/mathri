/-
The logarithm of `1 + x` for `|x| < 2^-7`, in binary64 and in any rounding mode, relative to the result:
the other arm of `Mathri.Log1p.F32.CR.LK.Arms`, where the bracket of the kernel `LK` is too wide. With
`λ = 1/log b`,

    y = X·λ + X²·q(X),   q(X) = λ·(-1/2 + X/3 - X²/4 + X³/5 - X⁴/6)

with FMA or without (`Mathri.Log.LK.lpMaM`), is within `0.6·2^-41·λ|X|` of `λ·log(1 + X)` (`smKerM_spec`): the Taylor polynomial leaves
`|X|^7/(1 - |X|)` (`taylor6`).
-/
module

public import Mathri.Log.F32.CR.LK.Fn
public import Mathri.Log1p.F32.CR.LK.Ma
import Mathri.Log.F32.CR.LK.Err
import Mathri.F64.Err
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

@[expose] public section

namespace Mathri.Log.LK

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- The words of the small arm: `λ` and `±λ/k`. -/
structure SmWords where
  lam : Nat
  c2 : Nat
  c3 : Nat
  c4 : Nat
  c5 : Nat
  c6 : Nat

/-- The polynomial `y`. -/
def smKerM (nf : Bool) (m : Mode) (S : SmWords) (X : Binary64) : Binary64 :=
  lpMaM nf m (mul64M m X X)
    (lpMaM nf m (mul64M m X X)
      (lpMaM nf m (mul64M m X X) (f64w S.c6) (lpMaM nf m X (f64w S.c5) (f64w S.c4)))
      (lpMaM nf m X (f64w S.c3) (f64w S.c2)))
    (mul64M m X (f64w S.lam))

/-- The polynomial at `X`, variable 0. -/
def smKerIR (nf : Bool) (S : SmWords) {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .note (.rem "Taylor's polynomial of degree 6 of log(1 + X), in the base.") <|
  .let_ "X2" (.mul64 (v# 0) (v# 0))
  (lpMaIR nf (v# 0)
    (lpMaIR nf (v# 0) (lpMaIR nf (v# 0) (.f64 S.c6) (lpMaIR nf (v# 1) (.f64 S.c5) (.f64 S.c4)))
      (lpMaIR nf (v# 1) (.f64 S.c3) (.f64 S.c2))) (.mul64 (v# 1) (.f64 S.lam)))

theorem smKerIR_evalM (nf : Bool) (m : Mode) (S : SmWords) {Γ : List Ty} (X : Binary64) (ρ : Env Γ) :
    (smKerIR nf S).evalM m (fun w => ExecFloat.Binary.ofNatBits w) (.cons X ρ) = smKerM nf m S X := by
  simp only [smKerIR, Exp.evalM, lpMaIR_evalM, Env.get]
  rfl

/-- The words are those of `λ`. -/
structure SmOK (lam : ℝ) (S : SmWords) : Prop where
  lam0 : 2 / 5 ≤ lam
  lam1 : lam ≤ 3 / 2
  c1 : Fin64 (f64w S.lam) ∧ |val (f64w S.lam) - lam| ≤ 1 / 2 ^ 52
  c2 : Fin64 (f64w S.c2) ∧ |val (f64w S.c2) + lam / 2| ≤ 1 / 2 ^ 52
  c3 : Fin64 (f64w S.c3) ∧ |val (f64w S.c3) - lam / 3| ≤ 1 / 2 ^ 52
  c4 : Fin64 (f64w S.c4) ∧ |val (f64w S.c4) + lam / 4| ≤ 1 / 2 ^ 52
  c5 : Fin64 (f64w S.c5) ∧ |val (f64w S.c5) - lam / 5| ≤ 1 / 2 ^ 52
  c6 : Fin64 (f64w S.c6) ∧ |val (f64w S.c6) + lam / 6| ≤ 1 / 2 ^ 52

/-- The Taylor polynomial of degree 6. -/
theorem taylor6 {X : ℝ} (h : |X| ≤ 1 / 2 ^ 7) :
    |Real.log (1 + X) - (X + X * X * (-1 / 2 + X / 3 + X * X * (-1 / 4 + X / 5 + X * X * (-1 / 6))))| ≤
      101 / 100 / 2 ^ 42 * |X| := by
  have h1 : |-X| < 1 := by rw [abs_neg]; exact h.trans_lt (by norm_num)
  have k := Real.abs_log_sub_add_sum_range_le h1 6
  rw [abs_neg, sub_neg_eq_add] at k
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at k
  norm_num at k
  have hX := abs_nonneg X
  have e : |X| ^ 7 / (1 - |X|) ≤ 101 / 100 / 2 ^ 42 * |X| := by
    rw [div_le_iff₀ (by linarith only [h])]
    have p := pow_le_pow_left₀ hX h 6
    have q := mul_le_mul_of_nonneg_right p hX
    have r := mul_le_mul_of_nonneg_left h hX
    linarith only [q, r, hX, show |X| ^ 6 * |X| = |X| ^ 7 by ring]
  refine le_trans (le_of_eq ?_) (k.trans e)
  congr 1; ring

/-- One rounding: `|z| ≤ B`, with `η` absorbed by an `a ≥ 2^-120`. -/
private theorem rnd_a {r z B a : ℝ} (h : |r - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B)
    (ha : 1 / 2 ^ 120 ≤ a) : |r - z| ≤ B / 2 ^ 52 + a / 2 ^ 70 := by
  have hη := η_le
  rw [u_val] at h
  linarith only [h, hz, hη, ha]

/-- The same for `rm_lpMa`, `|p| ≤ A` the product. -/
private theorem ma_a {r z p B A a : ℝ} (h : |r - z| ≤ (|z| + 101 / 100 * |p|) / 2 ^ 52 + 5 * η) (hz : |z| ≤ B)
    (hp : |p| ≤ A) (ha : 1 / 2 ^ 120 ≤ a) : |r - z| ≤ (B + 101 / 100 * A) / 2 ^ 52 + a / 2 ^ 70 := by
  have hη := η_le
  linarith only [h, hz, hp, hη, ha]

/-- `c·X + d` rounded, `c` and `d` near `C` and `D`. -/
private theorem lin_ok (nf : Bool) (m : Mode) {X c d : Binary64} {C D : ℝ} (fX : Fin64 X) (fc : Fin64 c)
    (fd : Fin64 d) (hX : |val X| ≤ 1 / 2 ^ 7) (ha : 1 / 2 ^ 120 ≤ |val X|) (hc : |val c - C| ≤ 1 / 2 ^ 52)
    (hd : |val d - D| ≤ 1 / 2 ^ 52) (hC : |C| ≤ 3 / 4) (hD : |D| ≤ 3 / 4) :
    Fin64 (lpMaM nf m X c d) ∧ |val (lpMaM nf m X c d) - (val X * C + D)| ≤ 1 / 2 ^ 51 ∧
      |val (lpMaM nf m X c d)| ≤ 1 := by
  have c0 := abs_le_of_sub hc
  have d0 := abs_le_of_sub hd
  have c1 : |val c| ≤ 1 := by linarith only [c0, hC]
  have d1 : |val d| ≤ 1 := by linarith only [d0, hD]
  obtain ⟨f, e⟩ := rm_lpMa nf m fX fc fd hX c1 d1 (by norm_num)
  have p1 := pm hX (show |val c| ≤ 76 / 100 by linarith only [c0, hC])
  have p2 := pm hX hc
  have t := abs_add_le (val X * val c) (val d)
  have e' := ma_a e (B := 78 / 100) (by linarith only [t, p1, d0, hD]) p1 ha
  have k : val X * val c + val d - (val X * C + D) = val X * (val c - C) + (val d - D) := by ring
  have t2 := abs_add_le (val X * (val c - C)) (val d - D)
  rw [← k] at t2
  have t3 := abs_add_le (val (lpMaM nf m X c d) - (val X * val c + val d))
    (val X * val c + val d - (val X * C + D))
  rw [sub_add_sub_cancel] at t3
  have b := abs_le_of_sub e'
  exact ⟨f, by linarith only [t3, t2, e', p2, hd, hX], by linarith only [b, t, p1, d0, hD, hX]⟩

/-- `X²·c + d` rounded. -/
private theorem sq_ok (nf : Bool) (m : Mode) {s X c d : Binary64} {C D : ℝ} (fs : Fin64 s) (fc : Fin64 c)
    (fd : Fin64 d) (hX : |val X| ≤ 1 / 2 ^ 7) (ha : 1 / 2 ^ 120 ≤ |val X|)
    (hs : |val s - val X * val X| ≤ 2 / 2 ^ 59 * |val X|) (hc : |val c - C| ≤ 4 / 2 ^ 51)
    (hd : |val d - D| ≤ 1 / 2 ^ 51) (hc1 : |val c| ≤ 1) (hd1 : |val d| ≤ 8 / 10) :
    Fin64 (lpMaM nf m s c d) ∧ |val (lpMaM nf m s c d) - (val X * val X * C + D)| ≤ 2 / 2 ^ 51 ∧
      |val (lpMaM nf m s c d)| ≤ 1 := by
  have hq := pm hX hX
  have s1 : |val s| ≤ 1 / 2 ^ 13 := by
    have := abs_le_of_sub hs; linarith only [this, hq, hX]
  obtain ⟨f, e⟩ := rm_lpMa nf m fs fc fd s1 hc1 (hd1.trans (by norm_num : (8 : ℝ) / 10 ≤ 1)) (by norm_num)
  have p1 := pm s1 hc1
  have t := abs_add_le (val s * val c) (val d)
  have e' := ma_a e (B := 9 / 10) (by linarith only [t, p1, hd1]) p1 ha
  have k : val s * val c + val d - (val X * val X * C + D) =
      (val s - val X * val X) * val c + val X * val X * (val c - C) + (val d - D) := by ring
  have t1 := abs_add_le ((val s - val X * val X) * val c + val X * val X * (val c - C)) (val d - D)
  have t2 := abs_add_le ((val s - val X * val X) * val c) (val X * val X * (val c - C))
  rw [← k] at t1
  have m1 := pm hs hc1
  have m2 := pm hq hc
  have t3 := abs_add_le (val (lpMaM nf m s c d) - (val s * val c + val d))
    (val s * val c + val d - (val X * val X * C + D))
  rw [sub_add_sub_cancel] at t3
  have b := abs_le_of_sub e'
  exact ⟨f, by linarith only [t3, t1, t2, e', m1, m2, hd, hX], by linarith only [b, t, p1, hd1, hX]⟩

/-- **The small arm**: `y` against `λ·log(1 + X)`, relative to `λ|X|`. -/
theorem smKerM_spec (nf : Bool) (m : Mode) {S : SmWords} {lam : ℝ} (h : SmOK lam S) {X : Binary64} (fX : Fin64 X)
    (ha : 1 / 2 ^ 120 ≤ |val X|) (hX : |val X| ≤ 1 / 2 ^ 7) :
    Fin64 (smKerM nf m S X) ∧
      |val (smKerM nf m S X) - lam * Real.log (1 + val X)| ≤ 6 / 10 / 2 ^ 41 * (lam * |val X|) ∧
      99 / 100 * (lam * |val X|) ≤ |val (smKerM nf m S X)| ∧
      |val (smKerM nf m S X)| ≤ 101 / 100 * (lam * |val X|) := by
  obtain ⟨l0, l1, ⟨f1, h1⟩, ⟨f2, h2⟩, ⟨f3, h3⟩, ⟨f4, h4⟩, ⟨f5, h5⟩, ⟨f6, h6⟩⟩ := h
  have hla : ∀ k : ℝ, 2 ≤ k → |lam / k| ≤ 3 / 4 := fun k hk => by
    rw [abs_of_nonneg (by positivity), div_le_iff₀ (by linarith only [hk])]; linarith only [hk, l1]
  have hln : ∀ k : ℝ, 2 ≤ k → |-(lam / k)| ≤ 3 / 4 := fun k hk => by rw [abs_neg]; exact hla k hk
  rw [← sub_neg_eq_add] at h2 h4 h6
  have hq := pm hX hX
  have a0 := abs_nonneg (val X)
  have hXX : |val X * val X| ≤ 1 / 2 ^ 7 * |val X| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right hX a0
  -- `X²`
  obtain ⟨fs, es, -⟩ := rm_mul m fX fX hX hX (by norm_num)
  have es' := rnd_a es hXX ha
  have hs : |val (mul64M m X X) - val X * val X| ≤ 2 / 2 ^ 59 * |val X| := by linarith only [es', a0]
  -- the Estrin tree
  obtain ⟨g1, e1, b1⟩ := lin_ok nf m fX f3 f2 hX ha h3 h2 (hla 3 (by norm_num)) (hln 2 (by norm_num))
  obtain ⟨g2, e2, b2⟩ := lin_ok nf m fX f5 f4 hX ha h5 h4 (hla 5 (by norm_num)) (hln 4 (by norm_num))
  have small : ∀ {r C D : ℝ}, |r - (val X * C + D)| ≤ 1 / 2 ^ 51 → |C| ≤ 3 / 4 → |D| ≤ 3 / 4 →
      |r| ≤ 8 / 10 := by
    intro r C D hr hC hD
    have t := abs_add_le (val X * C) D
    have p := pm hX hC
    have := abs_le_of_sub hr
    linarith only [t, p, this, hD]
  obtain ⟨g3, e3, b3⟩ := sq_ok nf m fs f6 g2 hX ha hs (h6.trans (by norm_num)) e2
    ((abs_le_of_sub h6).trans (by linarith only [hln 6 (by norm_num)]))
    (small e2 (hla 5 (by norm_num)) (hln 4 (by norm_num)))
  obtain ⟨g4, e4, b4⟩ := sq_ok nf m fs g3 g1 hX ha hs (e3.trans (by norm_num)) e1 b3
    (small e1 (hla 3 (by norm_num)) (hln 2 (by norm_num)))
  -- `X·λ`
  have c1 : |val (f64w S.lam)| ≤ 2 := by
    have := abs_le_of_sub h1
    rw [abs_of_nonneg (by linarith only [l0] : 0 ≤ lam)] at this; linarith only [this, l1]
  obtain ⟨g5, e5, -⟩ := rm_mul m fX f1 hX c1 (by norm_num)
  have p5 : |val X * val (f64w S.lam)| ≤ 2 * |val X| := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left c1 a0; linarith only [this]
  have e5' := rnd_a e5 p5 ha
  have d5 : |val X * (val (f64w S.lam) - lam)| ≤ 1 / 2 ^ 52 * |val X| := by
    rw [abs_mul]; have := mul_le_mul_of_nonneg_left h1 a0; linarith only [this]
  have b5 := abs_le_of_sub e5'
  -- the last operation
  have s1 : |val (mul64M m X X)| ≤ 1 / 2 ^ 13 := by
    have := abs_le_of_sub hs; linarith only [this, hq, hX]
  obtain ⟨g6, e6⟩ := rm_lpMa nf m fs g4 g5 s1 b4
    (show |val (mul64M m X (f64w S.lam))| ≤ 1 by linarith only [b5, p5, e5', hX]) (by norm_num)
  set s := val (mul64M m X X)
  set P := val (lpMaM nf m (mul64M m X X)
      (lpMaM nf m (mul64M m X X) (f64w S.c6) (lpMaM nf m X (f64w S.c5) (f64w S.c4)))
      (lpMaM nf m X (f64w S.c3) (f64w S.c2)))
  set L := val (mul64M m X (f64w S.lam))
  have ps : |s * P| ≤ 1 / 2 ^ 6 * |val X| := by
    have h0 : |s| ≤ 1 / 2 ^ 6 * |val X| := by
      have := abs_le_of_sub hs; linarith only [this, hXX, a0]
    exact (pm h0 b4).trans (by linarith only)
  have t6 := abs_add_le (s * P) L
  have e6' := ma_a e6 (B := 3 * |val X|) (by linarith only [t6, ps, b5, p5, e5', a0]) ps ha
  have ey : smKerM nf m S X = lpMaM nf m (mul64M m X X) (lpMaM nf m (mul64M m X X)
      (lpMaM nf m (mul64M m X X) (f64w S.c6) (lpMaM nf m X (f64w S.c5) (f64w S.c4)))
      (lpMaM nf m X (f64w S.c3) (f64w S.c2))) (mul64M m X (f64w S.lam)) := rfl
  rw [ey]
  set y := val (lpMaM nf m (mul64M m X X) (lpMaM nf m (mul64M m X X)
      (lpMaM nf m (mul64M m X X) (f64w S.c6) (lpMaM nf m X (f64w S.c5) (f64w S.c4)))
      (lpMaM nf m X (f64w S.c3) (f64w S.c2))) (mul64M m X (f64w S.lam)))
  set Q := val X * val X * (val X * val X * -(lam / 6) + (val X * (lam / 5) + -(lam / 4))) +
    (val X * (lam / 3) + -(lam / 2))
  have m1 : |(s - val X * val X) * P| ≤ 2 / 2 ^ 59 * |val X| := (pm hs b4).trans (by linarith only)
  have m2 : |val X * val X * (P - Q)| ≤ 1 / 2 ^ 57 * |val X| :=
    (pm hXX e4).trans (by linarith only [a0])
  have k : y - lam * Real.log (1 + val X) = (y - (s * P + L)) + (L - val X * val (f64w S.lam)) +
      val X * (val (f64w S.lam) - lam) + (s - val X * val X) * P + val X * val X * (P - Q) +
      -(lam * (Real.log (1 + val X) - (val X + val X * val X * (-1 / 2 + val X / 3 +
        val X * val X * (-1 / 4 + val X / 5 + val X * val X * (-1 / 6)))))) := by
    simp only [Q]; ring
  have hB : 2 / 5 * |val X| ≤ lam * |val X| := mul_le_mul_of_nonneg_right l0 a0
  have hT' : |lam * (Real.log (1 + val X) - (val X + val X * val X * (-1 / 2 + val X / 3 +
      val X * val X * (-1 / 4 + val X / 5 + val X * val X * (-1 / 6)))))| ≤
        101 / 100 / 2 ^ 42 * (lam * |val X|) := by
    rw [abs_mul, abs_of_nonneg (by linarith only [l0] : 0 ≤ lam)]
    have := mul_le_mul_of_nonneg_left (taylor6 hX) (by linarith only [l0] : 0 ≤ lam)
    linarith only [this]
  have E : |y - lam * Real.log (1 + val X)| ≤ 6 / 10 / 2 ^ 41 * (lam * |val X|) := by
    rw [k]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    have a1 := abs_add_le ((y - (s * P + L)) + (L - val X * val (f64w S.lam)) +
      val X * (val (f64w S.lam) - lam) + (s - val X * val X) * P) (val X * val X * (P - Q))
    have a2 := abs_add_le ((y - (s * P + L)) + (L - val X * val (f64w S.lam)) +
      val X * (val (f64w S.lam) - lam)) ((s - val X * val X) * P)
    have a3 := abs_add_le ((y - (s * P + L)) + (L - val X * val (f64w S.lam)))
      (val X * (val (f64w S.lam) - lam))
    have a4 := abs_add_le (y - (s * P + L)) (L - val X * val (f64w S.lam))
    linarith only [a1, a2, a3, a4, e6', e5', d5, m1, m2, hT', hB, a0]
  -- the size
  have ly := abs_le_of_sub e6'
  have hz : |s * P + L - lam * val X| ≤ 9 / 1000 * (lam * |val X|) := by
    have r1 : |s * P| ≤ 77 / 100 / 2 ^ 7 * (lam * |val X|) + 1 / 2 ^ 40 * |val X| := by
      have hQ : |Q| ≤ 51 / 100 * lam := by
        have q1 : |val X * val X * -(lam / 6)| ≤ 1 / 1000 * lam := by
          rw [mul_neg, abs_neg]
          have := pm hq (le_of_eq (abs_of_nonneg (by positivity : 0 ≤ lam / 6)))
          linarith only [this, l0]
        have q2 : ∀ n : ℝ, 3 ≤ n → |val X * (lam / n)| ≤ 1 / 384 * lam := fun n hn => by
          have p : 0 ≤ lam / n := by positivity
          have := pm hX (le_of_eq (abs_of_nonneg p))
          have p2 : lam / n ≤ lam / 3 := div_le_div_of_nonneg_left (by linarith only [l0]) (by norm_num) hn
          linarith only [this, p2]
        have q3 : |val X * val X * -(lam / 6) + (val X * (lam / 5) + -(lam / 4))| ≤ lam := by
          have i1 := abs_add_le (val X * val X * -(lam / 6)) (val X * (lam / 5) + -(lam / 4))
          have i2 := abs_add_le (val X * (lam / 5)) (-(lam / 4))
          rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ lam / 4)] at i2
          linarith only [i1, i2, q1, q2 5 (by norm_num), l0]
        have q4 := pm hq q3
        have i1 := abs_add_le (val X * val X * (val X * val X * -(lam / 6) +
          (val X * (lam / 5) + -(lam / 4)))) (val X * (lam / 3) + -(lam / 2))
        have i2 := abs_add_le (val X * (lam / 3)) (-(lam / 2))
        rw [abs_neg, abs_of_nonneg (by positivity : 0 ≤ lam / 2)] at i2
        linarith only [i1, i2, q4, q2 3 le_rfl, l0]
      have e : s * P = (s - val X * val X) * P + val X * val X * (P - Q) + val X * val X * Q := by ring
      rw [e]
      have i1 := abs_add_le ((s - val X * val X) * P + val X * val X * (P - Q)) (val X * val X * Q)
      have i2 := abs_add_le ((s - val X * val X) * P) (val X * val X * (P - Q))
      have i3 := pm hXX hQ
      have : 0 ≤ lam * |val X| := by positivity
      linarith only [i1, i2, i3, m1, m2, this, a0]
    have e : s * P + L - lam * val X = s * P + (L - val X * val (f64w S.lam)) +
        val X * (val (f64w S.lam) - lam) := by ring
    rw [e]
    have i1 := abs_add_le (s * P + (L - val X * val (f64w S.lam))) (val X * (val (f64w S.lam) - lam))
    have i2 := abs_add_le (s * P) (L - val X * val (f64w S.lam))
    linarith only [i1, i2, r1, e5', d5, hB, a0]
  have hyz : |y - lam * val X| ≤ 95 / 10000 * (lam * |val X|) := by
    have := abs_add_le (y - (s * P + L)) (s * P + L - lam * val X)
    rw [sub_add_sub_cancel] at this
    linarith only [this, hz, e6', hB, a0]
  have eM : |lam * val X| = lam * |val X| := by
    rw [abs_mul, abs_of_nonneg (by linarith only [l0] : 0 ≤ lam)]
  have u1 := abs_sub_abs_le_abs_sub y (lam * val X)
  have u2 := abs_sub_abs_le_abs_sub (lam * val X) y
  rw [abs_sub_comm] at u2
  rw [eM] at u1 u2
  exact ⟨g6, E, by linarith only [u2, hyz, hB, a0], by linarith only [u1, hyz, hB, a0]⟩

end Mathri.Log.LK
