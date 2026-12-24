/-
The polynomial of a cell of `asinhf` and `acoshf` (`Mathri.Asinh.F32.CR.Tab.Row`) evaluated in
binary64 by Estrin's scheme with FMA, in any rounding mode: with `d = h·s` exact, `|s| ≤ 1`, and the
coefficients past the first small on the cell, the result is within `c₀/2^50` of the polynomial's
value (`evalA_spec`, `evalC_spec`).
-/
module

public import Mathri.Asinh.F32.CR.Tab.Row
public import Mathri.F64.Mode
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Asinh.Tab

open Mathri.IR Mathri.F64 FloatLib.Floats

/-- `c0 + … + c5·d^5`. -/
def evalA (m : Mode) (c0 c1 c2 c3 c4 c5 d : Binary64) : Binary64 :=
  fma64M m (mul64M m d d) (fma64M m (mul64M m d d) (fma64M m d c5 c4) (fma64M m d c3 c2))
    (fma64M m d c1 c0)

/-- `c0 + … + c3·d^3`. -/
def evalC (m : Mode) (c0 c1 c2 c3 d : Binary64) : Binary64 :=
  fma64M m (mul64M m d d) (fma64M m d c3 c2) (fma64M m d c1 c0)

/-- One rounding in any mode. -/
private theorem rnd_le {r z B : ℝ} (h : |r - z| ≤ 2 * u * |z| + 2 * η) (hz : |z| ≤ B) :
    |r - z| ≤ B / 2 ^ 52 + 1 / 2 ^ 190 := by
  have hη := η_le
  have e : 2 * u * |z| = |z| / 2 ^ 52 := by rw [u_val]; ring
  have h1 : |z| / 2 ^ 52 ≤ B / 2 ^ 52 := div_le_div_of_nonneg_right hz (by norm_num)
  rw [e] at h
  linarith only [h, h1, hη, show 2 * ((1 : ℝ) / 2 ^ 200) ≤ 1 / 2 ^ 190 by norm_num]

/-- A coefficient from its size on the cell. -/
private theorem coef_le {p h c B : ℝ} {k n : ℕ} (h0 : 1 / 2 ^ n ≤ h) (hc : c ≤ 3)
    (hb : |p * h ^ k| ≤ c / B) (hB : 3 ≤ B) : |p| ≤ 2 ^ (n * k) := by
  have hp : (0 : ℝ) < 1 / 2 ^ n := by positivity
  have h1 : (1 / 2 ^ n) ^ k ≤ h ^ k := pow_le_pow_left₀ hp.le h0 k
  have h2 : |p| * h ^ k ≤ 1 := by
    rw [abs_mul, abs_of_pos (pow_pos (hp.trans_le h0) k)] at hb
    refine hb.trans ?_
    rw [div_le_iff₀ (by linarith only [hB])]; linarith only [hc, hB]
  have h3 : |p| * (1 / 2 ^ n) ^ k ≤ 1 := (mul_le_mul_of_nonneg_left h1 (abs_nonneg p)).trans h2
  rw [div_pow, one_pow, ← pow_mul, mul_one_div, div_le_iff₀ (by positivity), one_mul] at h3
  exact h3

/-- `fma d b a` for two coefficients, `b·h^(k+1)` and `a·h^k` small: small and near, times `h^k`. -/
private theorem pair (m : Mode) {D a b : Binary64} {h s c : ℝ} {k : ℕ} (h0 : 1 / 2 ^ 9 ≤ h)
    (h1 : h ≤ 1) (hc : c ≤ 3) (hk : k + 1 ≤ 5) (fD : Fin64 D) (vD : val D = h * s)
    (hs : |s| ≤ 1) (fa : Fin64 a) (fb : Fin64 b) (ha : |val a * h ^ k| ≤ c / 256)
    (hb : |val b * h ^ (k + 1)| ≤ c / 256) :
    Fin64 (fma64M m D b a) ∧ |val (fma64M m D b a)| ≤ 2 ^ 48 ∧
      |h * s * val b + val a| * h ^ k ≤ c / 128 ∧
      |val (fma64M m D b a) - (h * s * val b + val a)| * h ^ k ≤ c / 128 / 2 ^ 52 + 1 / 2 ^ 190 := by
  have hp : 0 < h := lt_of_lt_of_le (by norm_num) h0
  have hkp : 0 < h ^ k := pow_pos hp k
  have hk1 : h ^ k ≤ 1 := pow_le_one₀ hp.le h1
  have A := (coef_le h0 hc ha (by norm_num)).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 9 * k ≤ 45 by omega))
  have B := (coef_le h0 hc hb (by norm_num)).trans
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 9 * (k + 1) ≤ 45 by omega))
  have aD : |val D| ≤ 1 := by
    rw [vD]
    exact (pm (abs_le.2 ⟨by linarith only [hp], h1⟩) hs).trans (by norm_num)
  obtain ⟨f, e, b2⟩ := rm_fma m fD fb fa aD B A (by norm_num)
  have hz : |h * s * val b + val a| * h ^ k ≤ c / 128 := by
    rw [show |h * s * val b + val a| * h ^ k = |(h * s * val b + val a) * h ^ k| by
      rw [abs_mul, abs_of_pos hkp]]
    have e1 : (h * s * val b + val a) * h ^ k = s * (val b * h ^ (k + 1)) + val a * h ^ k := by
      rw [pow_succ]; ring
    rw [e1]
    have := pm hs hb
    refine (abs_add_le _ _).trans ?_
    linarith only [this, ha]
  refine ⟨f, b2.trans (by norm_num), hz, ?_⟩
  rw [vD] at e
  have e2 := mul_le_mul_of_nonneg_right (rnd_le e le_rfl) hkp.le
  refine e2.trans ?_
  have : (1 : ℝ) / 2 ^ 190 * h ^ k ≤ 1 / 2 ^ 190 := mul_le_of_le_one_right (by norm_num) hk1
  have e3 : (|h * s * val b + val a| / 2 ^ 52 + 1 / 2 ^ 190) * h ^ k =
      |h * s * val b + val a| * h ^ k / 2 ^ 52 + 1 / 2 ^ 190 * h ^ k := by ring
  rw [e3]
  linarith only [this, div_le_div_of_nonneg_right hz (show (0 : ℝ) ≤ 2 ^ 52 by norm_num)]

/-- `fma d c1 c0`, whose first coefficient leads. -/
private theorem last (m : Mode) {D a b : Binary64} {h s : ℝ} (h0 : 1 / 2 ^ 9 ≤ h) (h1 : h ≤ 1)
    (lo : 1 / 32 ≤ val a) (hi : val a ≤ 3) (fD : Fin64 D) (vD : val D = h * s) (hs : |s| ≤ 1)
    (fa : Fin64 a) (fb : Fin64 b) (hb : |val b * h| ≤ val a / 16) :
    Fin64 (fma64M m D b a) ∧ |val (fma64M m D b a)| ≤ 2 ^ 48 ∧
      |h * s * val b + val a| ≤ 17 / 16 * val a ∧
      |val (fma64M m D b a) - (h * s * val b + val a)| ≤ 17 / 16 * val a / 2 ^ 52 + 1 / 2 ^ 190 := by
  have hp : 0 < h := lt_of_lt_of_le (by norm_num) h0
  have B := coef_le (k := 1) h0 hi (by rw [pow_one]; exact hb) (by norm_num)
  have a0 : 0 ≤ val a := by linarith only [lo]
  have A : |val a| ≤ 2 ^ 9 := by rw [abs_of_nonneg a0]; exact hi.trans (by norm_num)
  have aD : |val D| ≤ 1 := by
    rw [vD]
    exact (pm (abs_le.2 ⟨by linarith only [hp], h1⟩) hs).trans (by norm_num)
  obtain ⟨f, e, b2⟩ := rm_fma m fD fb fa aD B A (by norm_num)
  have hz : |h * s * val b + val a| ≤ 17 / 16 * val a := by
    rw [show h * s * val b + val a = s * (val b * h) + val a by ring]
    have := pm hs hb
    refine (abs_add_le _ _).trans ?_
    rw [abs_of_nonneg a0]
    linarith only [this]
  rw [vD] at e
  exact ⟨f, b2.trans (by norm_num), hz, rnd_le e hz⟩

/-- `d²·c + b` around a `C` near `c`: the error times `h^j` from that of `C` times `h^(j+2)`. -/
private theorem step (m : Mode) {D C B : Binary64} {h s Cs Bs BB E1 E2 bC K : ℝ} {j : ℕ}
    (h0 : 1 / 2 ^ 9 ≤ h) (h1 : h ≤ 1) (fD : Fin64 D) (vD : val D = h * s) (hs : |s| ≤ 1)
    (fC : Fin64 C) (aC : |val C| ≤ K) (hK : K ≤ 2 ^ 54) (hC : |Cs| * h ^ (j + 2) ≤ bC)
    (eC : |val C - Cs| * h ^ (j + 2) ≤ E1) (fB : Fin64 B) (aB : |val B| ≤ 2 ^ 50)
    (hB : |Bs| * h ^ j ≤ BB) (eB : |val B - Bs| * h ^ j ≤ E2) :
    Fin64 (fma64M m (mul64M m D D) C B) ∧ |val (fma64M m (mul64M m D D) C B)| ≤ 4 * K + 2 ^ 52 ∧
      |(h * s) ^ 2 * Cs + Bs| * h ^ j ≤ bC + BB ∧
      |val (fma64M m (mul64M m D D) C B) - ((h * s) ^ 2 * Cs + Bs)| * h ^ j ≤
        (bC + E1) / 2 ^ 52 + E1 + E2 + (2 * bC + BB + 2 * E1 + E2) / 2 ^ 52 + 1 / 2 ^ 130 := by
  have hp : 0 < h := lt_of_lt_of_le (by norm_num) h0
  have hjp : 0 < h ^ j := pow_pos hp j
  have hj1 : h ^ j ≤ 1 := pow_le_one₀ hp.le h1
  have aD : |val D| ≤ 1 := by
    rw [vD]
    exact (pm (abs_le.2 ⟨by linarith only [hp], h1⟩) hs).trans (by norm_num)
  obtain ⟨f2, e2, -⟩ := rm_mul m fD fD aD aD (by norm_num)
  set Q := val (mul64M m D D) with hQ
  set d2 := (h * s) ^ 2 with hd2
  have hs2 : s ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg s) hs
  have d0 : 0 ≤ d2 := sq_nonneg _
  have d1 : d2 ≤ h ^ 2 := by
    rw [hd2, mul_pow]; exact mul_le_of_le_one_right (sq_nonneg h) hs2
  have eQ : |Q - d2| ≤ h ^ 2 / 2 ^ 52 + 1 / 2 ^ 190 := by
    rw [vD, show h * s * (h * s) = d2 by rw [hd2]; ring] at e2
    exact rnd_le e2 (by rw [abs_of_nonneg d0]; exact d1)
  have h21 : h ^ 2 ≤ 1 := pow_le_one₀ hp.le h1
  have aQ : |Q| ≤ 2 := (abs_le_of_sub eQ).trans (by
    rw [abs_of_nonneg d0]
    linarith only [d1, h21, show (1 : ℝ) + (1 / 2 ^ 52 + 1 / 2 ^ 190) ≤ 2 by norm_num])
  obtain ⟨f, e, b⟩ := rm_fma m f2 fC fB aQ aC aB (by
    linarith only [hK, show (2 : ℝ) * 2 ^ 54 + 2 ^ 50 ≤ 2 ^ 64 by norm_num])
  refine ⟨f, b.trans (by linarith only [show (2 : ℝ) * 2 ^ 50 + 1 ≤ 2 ^ 52 by norm_num]), ?_⟩
  -- the exact value
  have x1 : d2 * |Cs| * h ^ j ≤ bC := by
    refine le_trans ?_ hC
    have := mul_le_mul_of_nonneg_right d1 (mul_nonneg (abs_nonneg Cs) hjp.le)
    calc d2 * |Cs| * h ^ j = d2 * (|Cs| * h ^ j) := by ring
      _ ≤ h ^ 2 * (|Cs| * h ^ j) := this
      _ = |Cs| * h ^ (j + 2) := by rw [pow_add]; ring
  have x2 : |d2 * Cs + Bs| * h ^ j ≤ bC + BB := by
    have t := abs_add_le (d2 * Cs) Bs
    rw [abs_mul, abs_of_nonneg d0] at t
    have := mul_le_mul_of_nonneg_right t hjp.le
    linarith only [this, x1, hB]
  refine ⟨x2, ?_⟩
  -- the operand of the last rounding
  have y1 : |Q * val C + val B - (d2 * Cs + Bs)| * h ^ j ≤
      (bC + E1) / 2 ^ 52 + E1 + E2 + 1 / 2 ^ 135 := by
    have e0 : Q * val C + val B - (d2 * Cs + Bs) =
        (Q - d2) * val C + d2 * (val C - Cs) + (val B - Bs) := by ring
    have t1 := abs_add_le ((Q - d2) * val C + d2 * (val C - Cs)) (val B - Bs)
    have t2 := abs_add_le ((Q - d2) * val C) (d2 * (val C - Cs))
    rw [abs_mul, abs_mul, abs_of_nonneg d0] at t2
    have w1 : d2 * |val C - Cs| * h ^ j ≤ E1 := by
      refine le_trans ?_ eC
      calc d2 * |val C - Cs| * h ^ j = d2 * (|val C - Cs| * h ^ j) := by ring
        _ ≤ h ^ 2 * (|val C - Cs| * h ^ j) :=
          mul_le_mul_of_nonneg_right d1 (mul_nonneg (abs_nonneg _) hjp.le)
        _ = |val C - Cs| * h ^ (j + 2) := by rw [pow_add]; ring
    have w2 : |val C| * h ^ (j + 2) ≤ bC + E1 := by
      have t := abs_sub_abs_le_abs_sub (val C) Cs
      have := mul_le_mul_of_nonneg_right t (pow_pos hp (j + 2)).le
      linarith only [this, hC, eC]
    have w3 : |Q - d2| * |val C| * h ^ j ≤ (bC + E1) / 2 ^ 52 + 1 / 2 ^ 136 := by
      have z1 : |Q - d2| * |val C| * h ^ j ≤
          (h ^ 2 / 2 ^ 52 + 1 / 2 ^ 190) * (|val C| * h ^ j) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right eQ (mul_nonneg (abs_nonneg _) hjp.le)
      have z2 : |val C| * h ^ j ≤ 2 ^ 54 := by
        have := mul_le_mul (aC.trans hK) hj1 hjp.le (by norm_num); rwa [mul_one] at this
      have z3 : (h ^ 2 / 2 ^ 52 + 1 / 2 ^ 190) * (|val C| * h ^ j) =
          |val C| * h ^ (j + 2) / 2 ^ 52 + 1 / 2 ^ 190 * (|val C| * h ^ j) := by
        rw [pow_add]; ring
      rw [z3] at z1
      linarith only [z1, z2, div_le_div_of_nonneg_right w2 (show (0 : ℝ) ≤ 2 ^ 52 by norm_num),
        show (1 : ℝ) / 2 ^ 190 * 2 ^ 54 = 1 / 2 ^ 136 by norm_num]
    rw [e0]
    have := mul_le_mul_of_nonneg_right (t1.trans (add_le_add_left t2 _)) hjp.le
    linarith only [this, w1, w3, eB, show (1 : ℝ) / 2 ^ 136 ≤ 1 / 2 ^ 135 by norm_num]
  have y2 := mul_le_mul_of_nonneg_right (rnd_le e le_rfl) hjp.le
  set z := Q * val C + val B
  set r := val (fma64M m (mul64M m D D) C B)
  have y3 : |z| * h ^ j ≤ bC + BB + ((bC + E1) / 2 ^ 52 + E1 + E2 + 1 / 2 ^ 135) := by
    have t := abs_sub_abs_le_abs_sub z (d2 * Cs + Bs)
    have := mul_le_mul_of_nonneg_right t hjp.le
    linarith only [this, y1, x2]
  have y4 := mul_le_mul_of_nonneg_right (abs_sub_le r z (d2 * Cs + Bs)) hjp.le
  have y5 : (1 : ℝ) / 2 ^ 190 * h ^ j ≤ 1 / 2 ^ 190 := mul_le_of_le_one_right (by norm_num) hj1
  have E10 : 0 ≤ E1 := le_trans (mul_nonneg (abs_nonneg _) (pow_pos hp _).le) eC
  have bC0 : 0 ≤ bC := le_trans (mul_nonneg (abs_nonneg _) (pow_pos hp _).le) hC
  have y6 : (|z| / 2 ^ 52 + 1 / 2 ^ 190) * h ^ j ≤
      (bC + BB + ((bC + E1) / 2 ^ 52 + E1 + E2 + 1 / 2 ^ 135)) / 2 ^ 52 + 1 / 2 ^ 190 := by
    have : (|z| / 2 ^ 52 + 1 / 2 ^ 190) * h ^ j =
        |z| * h ^ j / 2 ^ 52 + 1 / 2 ^ 190 * h ^ j := by ring
    rw [this]
    linarith only [div_le_div_of_nonneg_right y3 (show (0 : ℝ) ≤ 2 ^ 52 by norm_num), y5]
  linarith only [y1, y2, y4, y6, E10, bC0]

/-- `RowA.near` and the rounding errors together: from the size of the coefficients. -/
theorem evalA_spec (m : Mode) {D p0 p1 p2 p3 p4 p5 : Binary64} {c h s : ℝ}
    (R : RowA c h p0 p1 p2 p3 p4 p5) (h0 : 1 / 2 ^ 9 ≤ h) (h1 : h ≤ 1) (hs : |s| ≤ 1)
    (fD : Fin64 D) (vD : val D = h * s) :
    Fin64 (evalA m p0 p1 p2 p3 p4 p5 D) ∧
      |val (evalA m p0 p1 p2 p3 p4 p5 D) - (val p0 + val p1 * (h * s) + val p2 * (h * s) ^ 2 +
        val p3 * (h * s) ^ 3 + val p4 * (h * s) ^ 4 + val p5 * (h * s) ^ 5)| ≤ val p0 / 2 ^ 49 := by
  obtain ⟨fa, aa, za, ea⟩ := pair m (k := 4) h0 h1 R.hi (by norm_num) fD vD hs R.f4 R.f5 R.b4 R.b5
  obtain ⟨fb, ab, zb, eb⟩ := pair m (k := 2) h0 h1 R.hi (by norm_num) fD vD hs R.f2 R.f3 R.b2 R.b3
  obtain ⟨ff, af, zf, ef⟩ := last m h0 h1 R.lo R.hi fD vD hs R.f0 R.f1 R.b1
  have hi := R.hi
  have lo := R.lo
  set c0 := val p0
  obtain ⟨fc, ac, zc, ec⟩ := step m (j := 2) h0 h1 fD vD hs fa aa (by norm_num) za ea fb
    (ab.trans (by norm_num)) zb eb
  obtain ⟨fr, -, -, er⟩ := step m (j := 0) h0 h1 fD vD hs fc ac (by norm_num) zc ec ff
    (af.trans (by norm_num)) (le_of_eq_of_le (by rw [pow_zero, mul_one]) zf)
    (le_of_eq_of_le (by rw [pow_zero, mul_one]) ef)
  refine ⟨fr, ?_⟩
  rw [pow_zero, mul_one] at er
  have e : (h * s) ^ 2 * ((h * s) ^ 2 * (h * s * val p5 + val p4) + (h * s * val p3 + val p2)) +
      (h * s * val p1 + c0) = c0 + val p1 * (h * s) + val p2 * (h * s) ^ 2 + val p3 * (h * s) ^ 3 +
        val p4 * (h * s) ^ 4 + val p5 * (h * s) ^ 5 := by ring
  rw [e] at er
  refine er.trans ?_
  linarith only [lo, hi]

theorem evalC_spec (m : Mode) {D p0 p1 p2 p3 : Binary64} {c h s : ℝ}
    (R : RowC c h p0 p1 p2 p3) (h0 : 1 / 2 ^ 9 ≤ h) (h1 : h ≤ 1) (hs : |s| ≤ 1)
    (fD : Fin64 D) (vD : val D = h * s) :
    Fin64 (evalC m p0 p1 p2 p3 D) ∧
      |val (evalC m p0 p1 p2 p3 D) - (val p0 + val p1 * (h * s) + val p2 * (h * s) ^ 2 +
        val p3 * (h * s) ^ 3)| ≤ val p0 / 2 ^ 49 := by
  have hi := R.hi
  have lo := R.lo
  obtain ⟨fb, ab, zb, eb⟩ := pair m (k := 2) h0 h1 (by linarith only [hi]) (by norm_num) fD vD hs
    R.f2 R.f3 R.b2 R.b3
  obtain ⟨ff, af, zf, ef⟩ := last m h0 h1 (by linarith only [lo]) (by linarith only [hi]) fD vD hs
    R.f0 R.f1 R.b1
  set c0 := val p0
  obtain ⟨fr, -, -, er⟩ := step m (j := 0) h0 h1 fD vD hs fb ab (by norm_num) zb eb ff
    (af.trans (by norm_num)) (le_of_eq_of_le (by rw [pow_zero, mul_one]) zf)
    (le_of_eq_of_le (by rw [pow_zero, mul_one]) ef)
  refine ⟨fr, ?_⟩
  rw [pow_zero, mul_one] at er
  have e : (h * s) ^ 2 * (h * s * val p3 + val p2) + (h * s * val p1 + c0) =
      c0 + val p1 * (h * s) + val p2 * (h * s) ^ 2 + val p3 * (h * s) ^ 3 := by ring
  rw [e] at er
  refine er.trans ?_
  linarith only [lo, hi]

end Mathri.Asinh.Tab
