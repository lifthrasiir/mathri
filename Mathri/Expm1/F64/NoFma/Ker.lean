/-
What the kernels without FMA of the fast paths of the binary64 `expm1`, `exp2m1` and `exp10m1` share
(`Mathri.Expm1.M1Ker`). Each reduces `x` to `y`, an approximation of `z = x·log b - k·log 2/512`, and

    t, lam                                  2^(k/512) = t·(1 + lam), t with 42 bits
    q = y + (y²·(1/2 + y·(C3 + y·C4)) + (lam + lam·y))

one polynomial, of `e^z - 1`, for every `b`: only the first addition rounds at the scale of the error,
so FMA would gain nothing in it.

* `kerNQ`: `q` against `e^z - 1 + lam·e^z`, within `(δ + 2.44)·2^-63` for `y` within `δ·2^-63` of `z`;
* `kerN_ok`: then `t + t·q` is within `(δ + 2.445)·2^-63·t` of `b^x`, and `t - 1` exact (`M1W`);
* `kerNE`, `kerNE_ok`: the kernel of `expm1`, for `|x| < 620`.
-/
module

public import Mathri.Exp.F64.CR.QuickFn
public import Mathri.Exp.F64.PnErr
public import Mathri.Exp2.F64.CR.QuickTable
public import Mathri.Expm1.F64.M1WideEnd
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickH
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickData
import Mathri.Expm1.F64.Ker
import Mathri.Expm1.F64.KerB
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Expm1

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `q ≈ e^y - 1 + lam·e^y`. -/
def kerNQF (y lam : Binary64) : Binary64 :=
  y + (y * y * (d64 wQC2 + y * (d64 wQC3 + y * d64 wQC4)) + (lam + lam * y))

/-- The table and `q`, on `[v, y, …]`, `v` the word of the shifted argument; `c` on
`[q, w, lam, t, i, v, y, …]`. -/
def kerNIR (T : List (BitVec 64)) {Γ : List Ty} {τ : Ty}
    (c : Exp (.f64 :: .f64 :: .f64 :: .f64 :: .u64 :: .u64 :: .f64 :: Γ) τ) :
    Exp (.u64 :: .f64 :: Γ) τ :=
  quickTabIR T
    -- w: [w, lam, t, i, v, y, …]
    (.note (.rem "\nq = e^y - 1 + tr*e^y, so that b^x - 1 = (t - 1) + t*q.") <|
      .let_ "w" (.mul64 (v# 4) (v# 4))
    -- q: [q, w, lam, t, i, v, y, …]
    (.let_ "q" (.add64 (v# 5) (.add64
        (.mul64 (v# 0) (.add64 (.f64 wQC2) (.mul64 (v# 5) (.add64 (.f64 wQC3) (.mul64 (v# 5) (.f64 wQC4))))))
        (.add64 (v# 1) (.mul64 (v# 1) (v# 5))))) c))

/-- `q` over the reals. -/
private theorem kerNQ_real {y z lam w p l i q δ : ℝ} (hz : |z| ≤ 67691 / 10 ^ 8)
    (hyz : |y - z| ≤ δ / 2 ^ 63) (hδ : δ ≤ 2) (hlam : |lam| ≤ 1 / 2 ^ 42)
    (ew : |w - y * y| ≤ 1 / 2 ^ 74) (ep : |p - (1 / 2 + y * (rC3 + y * rC4))| ≤ 1 / 2 ^ 50)
    (hp : |p| ≤ 503 / 1000) (el : |l - lam * (1 + y)| ≤ 1 / 2 ^ 90)
    (ei : |i - (w * p + l)| ≤ 1 / 2 ^ 71) (eq : |q - (y + i)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 200) :
    |q - (Real.exp z - 1 + lam * (1 + (Real.exp z - 1)))| ≤ (δ + 244 / 100) / 2 ^ 63 := by
  have hE := quickE_poly hz
  change |z + z ^ 2 * (1 / 2 + z * (rC3 + z * rC4)) - (Real.exp z - 1)| ≤ _ at hE
  have hy : |y| ≤ 67692 / 10 ^ 8 := by
    have := abs_le_of_sub hyz; norm_num at this hz ⊢; linarith only [this, hz, hδ]
  have c3 : |rC3| ≤ 1 / 5 := by unfold rC3; norm_num [abs_le]
  have c4 : |rC4| ≤ 1 / 20 := by unfold rC4; norm_num [abs_le]
  have hyy : |y * y| ≤ 67692 / 10 ^ 8 * (67692 / 10 ^ 8) := pm hy hy
  -- the polynomial's difference quotient
  have hdq : |(y + z) / 2 + rC3 * (y * y + y * z + z * z) +
      rC4 * (y * y * y + y * y * z + y * z * z + z * z * z)| ≤ 7 / 10 ^ 4 := by
    have hyz' : |y * z| ≤ 1 / 10 ^ 6 := (pm hy hz).trans (by norm_num)
    have hzz : |z * z| ≤ 1 / 10 ^ 6 := (pm hz hz).trans (by norm_num)
    have hyy' : |y * y| ≤ 1 / 10 ^ 6 := hyy.trans (by norm_num)
    have a1 : |(y + z) / 2| ≤ 67692 / 10 ^ 8 := by
      have := abs_add_le y z; rw [abs_div, abs_two]; linarith only [this, hy, hz]
    have a2 : |y * y + y * z + z * z| ≤ 3 / 10 ^ 6 := by
      have h1 := abs_add_le (y * y + y * z) (z * z)
      have h2 := abs_add_le (y * y) (y * z)
      linarith only [h1, h2, hyz', hzz, hyy']
    have a3 : |y * y * y + y * y * z + y * z * z + z * z * z| ≤ 4 / 10 ^ 9 := by
      have hz1 : |z| ≤ 1 / 10 ^ 3 := hz.trans (by norm_num)
      have hy1 : |y| ≤ 1 / 10 ^ 3 := hy.trans (by norm_num)
      refine (abs_add4 _ _ _ _).trans ?_
      have b1 := pm hyy' hy1
      have b2 := pm hyy' hz1
      have b3 := pm hyz' hz1
      have b4 := pm hzz hz1
      norm_num at b1 b2 b3 b4 ⊢; linarith only [b1, b2, b3, b4]
    have m2 := pm c3 a2
    have m3 := pm c4 a3
    have h1 := abs_add_le ((y + z) / 2 + rC3 * (y * y + y * z + z * z))
      (rC4 * (y * y * y + y * y * z + y * z * z + z * z * z))
    have h2 := abs_add_le ((y + z) / 2) (rC3 * (y * y + y * z + z * z))
    linarith only [h1, h2, m2, m3, a1]
  have mdq := pm hyz hdq
  have ml := pm hlam hyz
  have mlz : |lam * (Real.exp z - 1 - z)| ≤ 49 / 100 / 2 ^ 63 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := z) (hz.trans (by norm_num))
    have h3 : |Real.exp z - 1 - z| ≤ 2293 / 10 ^ 10 := by
      have hP : |z ^ 2 * (z * (rC3 + z * rC4))| ≤ 1 / 10 ^ 10 := by
        have b1 : |z ^ 2| ≤ 46 / 10 ^ 8 := by rw [sq]; exact (pm hz hz).trans (by norm_num)
        have b2 : |rC3 + z * rC4| ≤ 201 / 1000 :=
          (abs_add_le _ _).trans ((add_le_add c3 (pm hz c4)).trans (by norm_num))
        exact (pm b1 (pm hz b2)).trans (by norm_num)
      have b1 : |z ^ 2| ≤ 67691 / 10 ^ 8 * (67691 / 10 ^ 8) := by rw [sq]; exact pm hz hz
      rw [show Real.exp z - 1 - z = z ^ 2 / 2 + z ^ 2 * (z * (rC3 + z * rC4)) -
        (z + z ^ 2 * (1 / 2 + z * (rC3 + z * rC4)) - (Real.exp z - 1)) by ring]
      have h1 := abs_sub (z ^ 2 / 2 + z ^ 2 * (z * (rC3 + z * rC4)))
        (z + z ^ 2 * (1 / 2 + z * (rC3 + z * rC4)) - (Real.exp z - 1))
      have h2 := abs_add_le (z ^ 2 / 2) (z ^ 2 * (z * (rC3 + z * rC4)))
      rw [abs_div, abs_two] at h2
      norm_num at b1 h1 h2 hP hE ⊢; linarith only [b1, h1, h2, hP, hE]
    exact (pm hlam h3).trans (by norm_num)
  have mp := pm hyy ep
  have mw := pm ew hp
  have e : q - (Real.exp z - 1 + lam * (1 + (Real.exp z - 1))) =
      (q - (y + i)) + (i - (w * p + l)) + (w - y * y) * p +
      y * y * (p - (1 / 2 + y * (rC3 + y * rC4))) + (l - lam * (1 + y)) + (y - z) +
      (y - z) * ((y + z) / 2 + rC3 * (y * y + y * z + z * z) +
        rC4 * (y * y * y + y * y * z + y * z * z + z * z * z)) +
      (z + z ^ 2 * (1 / 2 + z * (rC3 + z * rC4)) - (Real.exp z - 1)) + lam * (y - z) -
      lam * (Real.exp z - 1 - z) := by ring
  rw [e]
  obtain ⟨q1, q2⟩ := abs_le.1 eq
  obtain ⟨i1, i2⟩ := abs_le.1 ei
  obtain ⟨w1, w2⟩ := abs_le.1 mw
  obtain ⟨p1, p2⟩ := abs_le.1 mp
  obtain ⟨l1, l2⟩ := abs_le.1 el
  obtain ⟨y1, y2⟩ := abs_le.1 hyz
  obtain ⟨d1, d2⟩ := abs_le.1 mdq
  obtain ⟨E1, E2⟩ := abs_le.1 hE
  obtain ⟨m1, m2⟩ := abs_le.1 ml
  obtain ⟨n1, n2⟩ := abs_le.1 mlz
  rw [abs_le]
  constructor <;> norm_num at * <;>
    linarith only [q1, q2, i1, i2, w1, w2, p1, p2, l1, l2, y1, y2, d1, d2, E1, E2, m1, m2, n1, n2, hδ]

/-- **`q`** with its roundings. -/
theorem kerNQ {y lam : Binary64} {z δ : ℝ} (fy : Fin64 y) (fl : Fin64 lam)
    (hz : |z| ≤ 67691 / 10 ^ 8) (hyz : |val y - z| ≤ δ / 2 ^ 63) (hδ : δ ≤ 2)
    (hlam : |val lam| ≤ 1 / 2 ^ 42) :
    Fin64 (kerNQF y lam) ∧ |val (kerNQF y lam) -
      (Real.exp z - 1 + val lam * (1 + (Real.exp z - 1)))| ≤ (δ + 244 / 100) / 2 ^ 63 := by
  obtain ⟨f2, v2, f3, v3, f4, v4⟩ := wQC_spec
  have hy : |val y| ≤ 6770 / 10 ^ 7 := by
    have := abs_le_of_sub hyz; norm_num at this hz ⊢; linarith only [this, hz, hδ]
  have b2 : |val (d64 wQC2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have b3 : |val (d64 wQC3)| ≤ 1 / 5 := by rw [v3]; norm_num [abs_le]
  have b4 : |val (d64 wQC4)| ≤ 1 / 20 := by rw [v4]; norm_num [abs_le]
  -- each operation: its bound, then its error
  have step : ∀ {a b : ℝ} {m : ℕ}, |a| ≤ 1 / 2 ^ m → |b - a| ≤ 1 / 2 ^ (m + 54) + 1 / 2 ^ 200 →
      |b| ≤ 1 / 2 ^ m + 1 / 2 ^ (m + 54) + 1 / 2 ^ 200 := by
    intro a b m h1 h2; have := abs_le_of_sub h2; linarith only [this, h1]
  unfold kerNQF
  obtain ⟨gw, -, -⟩ := rn_mul fy fy hy hy (by norm_num)
  have ew := rnd_lt (v := val y * val y) 21 (by norm_num) ((pm hy hy).trans (by norm_num))
  rw [← mul_val gw] at ew
  have hw : |val (y * y)| ≤ 1 / 2 ^ 20 := by
    have := step ((pm hy hy).trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 21)) ew
    exact this.trans (by norm_num)
  obtain ⟨g4, -, -⟩ := rn_mul fy f4 hy b4 (by norm_num)
  have e4 := rnd_lt (v := val y * val (d64 wQC4)) 14 (by norm_num) ((pm hy b4).trans (by norm_num))
  rw [← mul_val g4] at e4
  have h4 : |val (y * d64 wQC4)| ≤ 1 / 2 ^ 13 :=
    (step ((pm hy b4).trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 14)) e4).trans (by norm_num)
  set a4 := y * d64 wQC4
  obtain ⟨g3, -, -⟩ := rn_add f3 g4 b3 h4 (by norm_num)
  have s3 : |val (d64 wQC3) + val a4| ≤ 1 / 2 ^ 2 :=
    (abs_add_le _ _).trans ((add_le_add b3 h4).trans (by norm_num))
  have e3 := rnd_lt 2 (by norm_num) s3
  rw [← add_val g3] at e3
  have h3 : |val (d64 wQC3 + a4)| ≤ 1 / 2 := (step s3 e3).trans (by norm_num)
  set a3 := d64 wQC3 + a4
  obtain ⟨g2, -, -⟩ := rn_mul fy g3 hy h3 (by norm_num)
  have e2 := rnd_lt (v := val y * val a3) 11 (by norm_num) ((pm hy h3).trans (by norm_num))
  rw [← mul_val g2] at e2
  have h2 : |val (y * a3)| ≤ 1 / 2 ^ 10 :=
    (step ((pm hy h3).trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 11)) e2).trans (by norm_num)
  set a2 := y * a3
  obtain ⟨gp, -, -⟩ := rn_add f2 g2 b2 h2 (by norm_num)
  have sp : |val (d64 wQC2) + val a2| ≤ 502 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add b2 h2).trans (by norm_num))
  have ep := rnd_lt 0 (by norm_num) (sp.trans (by norm_num))
  rw [← add_val gp] at ep
  have hp : |val (d64 wQC2 + a2)| ≤ 503 / 1000 := by
    have := abs_le_of_sub ep; norm_num at this sp ⊢; linarith only [this, sp]
  set p := d64 wQC2 + a2
  obtain ⟨gl, -, -⟩ := rn_mul fl fy hlam hy (by norm_num)
  have sl : |val lam * val y| ≤ 1 / 2 ^ 52 := (pm hlam hy).trans (by norm_num)
  have el := rnd_lt 52 (by norm_num) sl
  rw [← mul_val gl] at el
  have hl : |val (lam * y)| ≤ 1 / 2 ^ 51 := (step sl el).trans (by norm_num)
  set l1 := lam * y
  obtain ⟨gL, -, -⟩ := rn_add fl gl hlam hl (by norm_num)
  have sL : |val lam + val l1| ≤ 1 / 2 ^ 41 :=
    (abs_add_le _ _).trans ((add_le_add hlam hl).trans (by norm_num))
  have eL := rnd_lt 41 (by norm_num) sL
  rw [← add_val gL] at eL
  have hL : |val (lam + l1)| ≤ 1 / 2 ^ 40 := (step sL eL).trans (by norm_num)
  set l := lam + l1
  obtain ⟨gm, -, -⟩ := rn_mul gw gp hw hp (by norm_num)
  have sm : |val (y * y) * val p| ≤ 1 / 2 ^ 20 := (pm hw hp).trans (by norm_num)
  have em := rnd_lt 20 (by norm_num) sm
  rw [← mul_val gm] at em
  have hm : |val (y * y * p)| ≤ 1 / 2 ^ 19 := (step sm em).trans (by norm_num)
  set m := y * y * p
  obtain ⟨gi, -, -⟩ := rn_add gm gL hm hL (by norm_num)
  have si : |val m + val l| ≤ 1 / 2 ^ 18 :=
    (abs_add_le _ _).trans ((add_le_add hm hL).trans (by norm_num))
  have ei := rnd_lt 18 (by norm_num) si
  rw [← add_val gi] at ei
  have hi : |val (m + l)| ≤ 1 / 2 ^ 17 := (step si ei).trans (by norm_num)
  set i := m + l
  obtain ⟨gq, -, -⟩ := rn_add fy gi hy hi (by norm_num)
  have eq := rnd_lt 10 (by norm_num) ((abs_add_le (val y) (val i)).trans
    ((add_le_add hy hi).trans (by norm_num : _ ≤ (1 : ℝ) / 2 ^ 10)))
  rw [← add_val gq] at eq
  refine ⟨gq, kerNQ_real (w := val (y * y)) (p := val p) (l := val l) (i := val i) hz hyz hδ hlam
    (ew.trans (by norm_num)) ?_ hp ?_ ?_ eq⟩
  · rw [v4] at e4; rw [v3] at e3; rw [v2] at ep
    change |val a4 - val y * rC4| ≤ _ at e4
    change |val a3 - (rC3 + val a4)| ≤ _ at e3
    have n3 : |val y * (val a3 - (rC3 + val y * rC4))| ≤
        6770 / 10 ^ 7 * (1 / 2 ^ (2 + 54) + 1 / 2 ^ 200 + (1 / 2 ^ (14 + 54) + 1 / 2 ^ 200)) := by
      refine pm hy ?_
      rw [show val a3 - (rC3 + val y * rC4) = (val a3 - (rC3 + val a4)) + (val a4 - val y * rC4) by ring]
      exact (abs_add_le _ _).trans (add_le_add e3 e4)
    rw [show val p - (1 / 2 + val y * (rC3 + val y * rC4)) = (val p - (1 / 2 + val a2)) +
      (val a2 - val y * val a3) + val y * (val a3 - (rC3 + val y * rC4)) by ring]
    have h1 := abs_add_le ((val p - (1 / 2 + val a2)) + (val a2 - val y * val a3))
      (val y * (val a3 - (rC3 + val y * rC4)))
    have h2' := abs_add_le (val p - (1 / 2 + val a2)) (val a2 - val y * val a3)
    refine (h1.trans (add_le_add (h2'.trans (add_le_add ep e2)) n3)).trans (by norm_num)
  · rw [show val l - val lam * (1 + val y) = (val l - (val lam + val l1)) + (val l1 - val lam * val y) by
      ring]
    refine (abs_add_le _ _).trans ((add_le_add eL el).trans (by norm_num))
  · rw [show val i - (val (y * y) * val p + val l) = (val i - (val m + val l)) +
      (val m - val (y * y) * val p) by ring]
    exact (abs_add_le _ _).trans ((add_le_add ei em).trans (by norm_num))

/-- **A kernel on this `q` keeps `M1W`**: `v` ends in `n`, and `Y = b^x`. -/
theorem kerN_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {w : ℕ} {n : ℤ} (hn1 : -512000 ≤ n) (hn2 : n < 512000)
    (hmod : (w : ℤ) % 4503599627370496 = 2251799813685248 + n) {y : Binary64} {z δ Y : ℝ} {ε : ℚ}
    (fy : Fin64 y) (hz : |z| ≤ 67691 / 10 ^ 8) (hyz : |val y - z| ≤ δ / 2 ^ 63) (hδ : δ ≤ 2)
    (hY : ∀ (k : ℤ) (j : ℕ), n = 512 * k + j → Y = 2 ^ k * 2 ^ ((j : ℝ) / 512) * Real.exp z)
    (hε : (δ + 2445 / 1000) / 2 ^ 63 ≤ ε) :
    M1W (quickTF T (BitVec.ofNat 64 w)) (kerNQF y (quickTrF T (BitVec.ofNat 64 w))) (Y - 1) ε := by
  obtain ⟨k, j, h, lam, m, hj, hnk, hm, ft, ftr, vt, vtr, h1, h2, hlam, hTj⟩ :=
    quickTH_spec hT hs w n (by omega) (by omega) hmod
  have hk2 : k ≤ 999 := by omega
  set v := BitVec.ofNat 64 w
  obtain ⟨fq, hq⟩ := kerNQ fy ftr hz hyz hδ (by rw [vtr]; exact hlam)
  rw [vtr] at hq
  have hk := two_zpow_pos k
  obtain ⟨hqa, hV⟩ := kerB_V hk h1 hlam hTj hz (by linarith only [hδ]) hq
  have vt' : val (quickTF T v) = 2 ^ k * h := by rw [vt, mul_comm]
  refine ⟨ft, fq, ?_, ?_, hqa, ?_⟩
  · rw [vt']; exact mul_pos hk (by linarith only [h1])
  · rw [vt']
    have : (2 : ℝ) ^ k ≤ 2 ^ (999 : ℤ) := zpow_le_zpow_right₀ (by norm_num) hk2
    rw [show (2 : ℝ) ^ 1000 = 2 * 2 ^ (999 : ℤ) by norm_num]
    nlinarith only [this, h2, hk]
  · rw [vt', sub_add_cancel, hY k j hnk]
    refine hV.trans (mul_le_mul_of_nonneg_right (le_trans (le_of_eq ?_) hε)
      (mul_nonneg hk.le (by linarith only [h1])))
    ring

/-! ## The kernel of `expm1` -/

/-- The reduction by `log 2/512`, `H` of 30 bits (`Mathri.Exp.pnEn_lin`), and the kernel. -/
def kerNE (T : List (BitVec 64)) : M1Ker where
  -- [q, w, lam, t, i, v, y, k, s, x]
  Γ := [.f64, .f64, .f64, .f64, .u64, .u64, .f64, .f64, .f64, .f64]
  t := .succ (.succ (.succ .zero))
  q := .zero
  x := .succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ (.succ .zero))))))))
  ir := fun c =>
    -- s: [s, x]
    .note (.rem "Reduction: x = k*log(2)/512 + y, k an integer (log(2)/512 in two parts).") <|
    .note (.rem "k is in the low bits of s = x*512/log 2 + 1.5*2^52.") <|
    .let_ "s" (.add64 (.mul64 (v# 0) (.f64 wQInv)) (.f64 wSH52))
    -- k: [k, s, x]
    (.let_ "k" (.sub64 (v# 0) (.f64 wSH52))
    -- y: [y, k, s, x]
    (.let_ "y" (.sub64 (.sub64 (v# 2) (.mul64 (v# 0) (.f64 wPnL2H))) (.mul64 (v# 0) (.f64 wPnL2L)))
    -- v: [v, y, k, s, x]
    (.let_ "v" (.bits64 (v# 2)) (kerNIR T c))))
  env := fun x =>
    let s := x * d64 wQInv + d64 wSH52
    let k := s - d64 wSH52
    let y := (x - k * d64 wPnL2H) - k * d64 wPnL2L
    let v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
    .cons (kerNQF y (quickTrF T v)) (.cons (y * y) (.cons (quickTrF T v) (.cons (quickTF T v)
      (.cons ((v &&& 511#64) <<< 1) (.cons v (.cons y (.cons k (.cons s (.cons x .nil)))))))))
  ir_eval := fun _ _ => rfl
  x_get := fun _ => rfl

/-- **The kernel keeps `M1W`** on `|x| < 620`. -/
theorem kerNE_ok {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 42) T = true)
    (hs : quickShortOK T = true) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 620) :
    M1W ((kerNE T).T x) ((kerNE T).Q x) (Real.exp (val x) - 1) (296 / 100 / 2 ^ 63 : ℚ) := by
  obtain ⟨-, -, n, -, hz, fy, hyz, -, -, hmod⟩ := pnEn_lin false (W := Mathri.Exp2.F64.CR.QuickData.C)
    Mathri.Exp2.F64.CR.QuickData.tabOK hx (hxa.trans (by norm_num))
  have hz : |val x - n * (Real.log 2 / 512)| ≤ 67691 / 10 ^ 8 := by
    unfold ρpE at hz; push_cast at hz; exact hz
  obtain ⟨n1, n2⟩ := abs_le.1 (quickN (N := 457970) hxa.le hz (by norm_num))
  exact kerN_ok (δ := 502 / 1000) hT hs (by omega) (by omega) hmod fy hz
    (hyz.trans (by norm_num)) (by norm_num) (fun k j h => quickExp rfl h) (by push_cast; norm_num)

end Mathri.Expm1
