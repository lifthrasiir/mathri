/-
`log (a + b)` of a double-double for the quick binary64 `lgamma`, `a < 2^1023` normal, `|b| ≤ a/2^52`:
the reduction and the tables of `Mathri.Lgamma.lnDD`, with

    W = m·R - 1 exactly,   Wl = its low part      log (1 + W + Wl) = W + Wl + W·(W·Q(W) - Wl)
    (h, l) = ((e·ln2ₕ + Tₕ) + W, the errors of the two sums + (e·ln2ₗ + Tₗ) + the rest of the series)

`Q` to `W^8` by the Estrin scheme of the cells (`tailD`). Within `2^-66`, absolutely (`qLn_spec`),
where `lnDD` has `2^-78` for half as many operations again.
-/
module

public import Mathri.Lgamma.F64.CR.FastKer
public import Mathri.Lgamma.F64.CR.FastData
public import Mathri.Lgamma.F64.CR.FastHornD
import all Mathri.Lgamma.F64.CR.FastLn
import Mathri.Lgamma.F64.CR.FastLnTab
import Mathri.Lgamma.F64.CR.FastTail
import Mathri.F64.TwoSum
import Mathri.F64.Exact
import Mathri.F64.Abs

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma.F64.CR.FastData

set_option exponentiation.threshold 2000

/-- `Q`'s coefficients, `(-1)^(k+1)/(k + 2)`. -/
def qLnC : List Nat := 0xbfe0000000000000 :: (List.range 8).map fun k => fc.getD (26 + k) 0

/-- `log (a + b)`. -/
def qLn (nf : Bool) (a b : Binary64) : Binary64 × Binary64 :=
  let w := ExecFloat.Binary.toNatBits a
  let i := w / 2 ^ 44 % 256
  let m := fw (w % 2 ^ 52 + 0x3ff0000000000000)
  let ml := b * fw ((2 ^ 64 - w / 2 ^ 52 % 2048 * 2 ^ 52 + 0x7fe0000000000000) % 2 ^ 64)
  let R := fw (lnR.getD i 0)
  let p := m * R
  let W := p - fw 0x3ff0000000000000
  let Wl := pdMA nf ml R (pdTP nf m R p)
  let ef : Binary64 := (fw (0x4330000000000000 + w / 2 ^ 52 % 2048) - fw 0x4330000000000000) -
    fw 0x408ff80000000000
  let t0 := t2s (ef * fcw 0) (fw (lnTh.getD i 0))
  let t1 := t2s t0.1 W
  let q := tailD nf W (qLnC.map fw)
  (t1.1, pdMA nf W (pdMA nf W q (-Wl)) Wl +
    ((t0.2 + t1.2) + pdMA nf ef (fcw 1) (fw (lnTl.getD i 0))))

private theorem small_le {x : ℝ} (h : x ≤ 2 ^ 60) : x ≤ 2 ^ 900 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem small_le' {x : ℝ} (h : x ≤ 2 ^ 60) : x ≤ 2 ^ 1000 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-! ## The reduction -/

private theorem red (nf : Bool) {m R ml : Binary64} {a2 : ℝ} (fm : Fin64 m) (fR : Fin64 R)
    (fml : Fin64 ml) (m1 : 1 ≤ val m) (m2 : val m ≤ 2) (hR1 : 1 / 2 ≤ val R) (hR2 : val R ≤ 1)
    (mR1 : 511 / 512 ≤ val m * val R) (mR2 : val m * val R ≤ 513 / 512)
    (ha2 : |a2| ≤ 1 / 2 ^ 51) (hml : |val ml - a2| ≤ 1 / 2 ^ 100) :
    Fin64 (m * R - fw 0x3ff0000000000000) ∧ Fin64 (pdMA nf ml R (pdTP nf m R (m * R))) ∧
      |val (m * R - fw 0x3ff0000000000000)| ≤ 1 / 511 ∧
      |val (pdMA nf ml R (pdTP nf m R (m * R)))| ≤ 1 / 2 ^ 50 ∧
      |val (m * R - fw 0x3ff0000000000000) + val (pdMA nf ml R (pdTP nf m R (m * R))) -
        ((val m + a2) * val R - 1)| ≤ 1 / 2 ^ 98 := by
  obtain ⟨f1, v1⟩ := val_one
  have m0 : |val m| = val m := abs_of_nonneg (by linarith only [m1])
  have R0 : |val R| = val R := abs_of_nonneg (by linarith only [hR1])
  have mR0 : |val m * val R| = val m * val R := abs_of_nonneg (by linarith only [mR1])
  obtain ⟨fp, fe, he⟩ := op_tp nf fm fR (by rw [m0]; exact m2.trans (by norm_num))
    (by rw [R0]; exact hR2.trans (by norm_num))
  have hpe := rerr (val m * val R)
  rw [← mul_val fp, mR0] at hpe
  set p := m * R
  set e := pdTP nf m R p
  have hpe' : |val p - val m * val R| ≤ 1 / 2 ^ 52 := by
    have h1 := mul_le_mul_of_nonneg_left mR2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : (1 : ℝ) / 2 ^ 53 * (513 / 512) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 52 := by norm_num
    linarith only [hpe, h1, n]
  obtain ⟨q1, q2⟩ := abs_le.1 hpe'
  have c52 : (1 : ℝ) / 2 ^ 52 ≤ 1 / 2 ^ 20 := by norm_num
  have p1 : 511 / 512 - 1 / 2 ^ 20 ≤ val p := by linarith only [q1, mR1, c52]
  have p2 : val p ≤ 513 / 512 + 1 / 2 ^ 20 := by linarith only [q2, mR2, c52]
  have hst := sterbenz (onGrid_val fp) (onGrid_val f1) (by rw [v1]; linarith only [p2])
    (by rw [v1]; linarith only [p1])
  rw [v1] at hst
  have hW : |val p - 1| ≤ 1 / 511 := by
    rw [abs_le]; constructor <;> linarith only [p1, p2]
  obtain ⟨fd, vd, -⟩ := op_sub fp f1 (by rw [v1]; exact small_le' (hW.trans (by norm_num)))
  rw [v1, hst] at vd
  have hmlb : |val ml| ≤ 1 / 2 ^ 51 * (1 + 1 / 2 ^ 40) := by
    have h1 := abs_le_of_sub hml
    have n : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 51 ≤ 1 / 2 ^ 51 * (1 + 1 / 2 ^ 40) := by norm_num
    linarith only [h1, n, ha2]
  have hmlR : |val ml * val R| ≤ 1 / 2 ^ 51 * (1 + 1 / 2 ^ 40) := by
    rw [abs_mul, R0]
    exact (mul_le_mul hmlb hR2 (by linarith only [hR1]) (by positivity)).trans (by rw [mul_one])
  have heb : |val e| ≤ 1 / 2 ^ 52 * (1 + 1 / 2 ^ 5) := by
    have h1 := abs_le_of_sub he
    rw [abs_sub_comm] at hpe'
    have n : (1 : ℝ) / 2 ^ 290 + 1 / 2 ^ 52 ≤ 1 / 2 ^ 52 * (1 + 1 / 2 ^ 5) := by norm_num
    linarith only [h1, n, hpe']
  obtain ⟨fy, hy⟩ := op_ma nf fml fR fe (small_le (hmlR.trans (by norm_num)))
    (small_le (heb.trans (by norm_num)))
  set y := pdMA nf ml R e
  have h4 := mul_le_mul_of_nonneg_left (add_le_add hmlR heb)
    (show (0 : ℝ) ≤ 3 / 2 ^ 53 by norm_num)
  refine ⟨fd, fy, by rw [vd]; exact hW, ?_, ?_⟩
  · have h1 := abs_le_of_sub hy
    have h2 := abs_add_le (val ml * val R) (val e)
    have n : (1 : ℝ) / 2 ^ 51 * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 52 * (1 + 1 / 2 ^ 5) +
        3 / 2 ^ 53 * (1 / 2 ^ 51 * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 52 * (1 + 1 / 2 ^ 5)) +
        1 / 2 ^ 998 ≤ 1 / 2 ^ 50 := by norm_num
    linarith only [h1, h2, h4, n, hmlR, heb]
  · rw [vd]
    have e1 : val p - 1 + val y - ((val m + a2) * val R - 1) =
        (val y - (val ml * val R + val e)) + (val e - (val m * val R - val p)) +
          (val ml - a2) * val R := by ring
    have h1 : |(val ml - a2) * val R| ≤ 1 / 2 ^ 100 * 1 := by
      rw [abs_mul, R0]; exact mul_le_mul hml hR2 (by linarith only [hR1]) (by positivity)
    have h2 := abs_add_le ((val y - (val ml * val R + val e)) +
      (val e - (val m * val R - val p))) ((val ml - a2) * val R)
    have h3 := abs_add_le (val y - (val ml * val R + val e)) (val e - (val m * val R - val p))
    have n : 3 / 2 ^ 53 * (1 / 2 ^ 51 * (1 + 1 / 2 ^ 40) + 1 / 2 ^ 52 * (1 + 1 / 2 ^ 5)) +
        1 / 2 ^ 998 + 1 / 2 ^ 290 + 1 / 2 ^ 100 * 1 ≤ (1 : ℝ) / 2 ^ 98 := by norm_num
    rw [e1]
    linarith only [h1, h2, h3, hy, he, h4, n]

/-! ## The series -/

/-- `Q` in reals. -/
noncomputable def qLnQ (W : ℝ) : ℝ := rv W (qLnC.map fun w => val (fw w))

private theorem coef : WordsLe qLnC [1 / 2, 334 / 1000, 334 / 1000, 334 / 1000, 334 / 1000,
    334 / 1000, 334 / 1000, 334 / 1000, 334 / 1000] := by
  obtain ⟨-, -, -, -, -, -, -, h⟩ := lnConsts_spec
  obtain ⟨fh, vh⟩ : Fin64 (fw 0xbfe0000000000000) ∧ val (fw 0xbfe0000000000000) = -(1 / 2) := by
    obtain ⟨f, v⟩ := of_decodes (w := 0xbfe0000000000000) (q := -(1 / 2)) (by decide +kernel)
    exact ⟨f, by unfold fw; rw [v]; push_cast; ring⟩
  have k : ∀ j < 8, Fin64 (fw (fc.getD (26 + j) 0)) ∧ |val (fw (fc.getD (26 + j) 0))| ≤ 334 / 1000 :=
    fun j hj => ⟨(h j (by omega)).1, (h j (by omega)).2.2⟩
  unfold WordsLe qLnC
  refine .cons ⟨fh, by rw [vh, abs_neg]; norm_num⟩ ?_
  exact .cons (k 0 (by norm_num)) (.cons (k 1 (by norm_num)) (.cons (k 2 (by norm_num))
    (.cons (k 3 (by norm_num)) (.cons (k 4 (by norm_num)) (.cons (k 5 (by norm_num))
      (.cons (k 6 (by norm_num)) (.cons (k 7 (by norm_num)) .nil)))))))

/-- `log (1 + W)` by `Q`. -/
private theorem ser {W : ℝ} (hW : |W| ≤ 1 / 511) :
    |Real.log (1 + W) - (W + W * (W * qLnQ W))| ≤ 1 / 2 ^ 75 := by
  have h1 := log_ser hW
  obtain ⟨-, -, -, -, -, -, -, h⟩ := lnConsts_spec
  have vh : val (fw 0xbfe0000000000000) = -(1 / 2) := by
    obtain ⟨f, v⟩ := of_decodes (w := 0xbfe0000000000000) (q := -(1 / 2)) (by decide +kernel)
    unfold fw; rw [v]; push_cast; ring
  have pw : ∀ n : ℕ, |W| ^ n ≤ 1 := fun n => pow_le_one₀ (abs_nonneg _) (hW.trans (by norm_num))
  have W3 : |W| ^ 3 ≤ (1 / 511) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hW 3
  have W8 : |W| ^ 8 ≤ (1 / 511) ^ 8 := pow_le_pow_left₀ (abs_nonneg _) hW 8
  -- the coefficients
  set c : ℕ → ℝ := fun k => val (fw (fc.getD (26 + k) 0))
  have d : ∀ k < 8, |(c k - (-1) ^ k / (k + 3)) * W ^ k| ≤ 1 / 2 ^ 55 := fun k hk => by
    rw [abs_mul, abs_pow]
    exact (mul_le_mul (h k (by omega)).2.1 (pw k) (by positivity) (by positivity)).trans
      (by rw [mul_one])
  have e : W + W * (W * qLnQ W) - (W - W ^ 2 / 2 + W ^ 3 * (1 / 3 - W / 4 + W ^ 2 / 5 - W ^ 3 / 6 +
      W ^ 4 / 7 - W ^ 5 / 8 + W ^ 6 / 9 - W ^ 7 / 10 + W ^ 8 / 11)) =
      W ^ 3 * (((c 0 - (-1) ^ 0 / ((0 : ℕ) + 3)) * W ^ 0 + (c 1 - (-1) ^ 1 / ((1 : ℕ) + 3)) * W ^ 1 +
        (c 2 - (-1) ^ 2 / ((2 : ℕ) + 3)) * W ^ 2 + (c 3 - (-1) ^ 3 / ((3 : ℕ) + 3)) * W ^ 3 +
        (c 4 - (-1) ^ 4 / ((4 : ℕ) + 3)) * W ^ 4 + (c 5 - (-1) ^ 5 / ((5 : ℕ) + 3)) * W ^ 5 +
        (c 6 - (-1) ^ 6 / ((6 : ℕ) + 3)) * W ^ 6 + (c 7 - (-1) ^ 7 / ((7 : ℕ) + 3)) * W ^ 7) -
        W ^ 8 / 11) := by
    have q : qLnQ W = -(1 / 2) + W * (c 0 + W * (c 1 + W * (c 2 + W * (c 3 + W * (c 4 +
        W * (c 5 + W * (c 6 + W * (c 7 + W * 0)))))))) := by
      rw [← vh]; rfl
    rw [q]; push_cast; ring
  have b : |W + W * (W * qLnQ W) - (W - W ^ 2 / 2 + W ^ 3 * (1 / 3 - W / 4 + W ^ 2 / 5 -
      W ^ 3 / 6 + W ^ 4 / 7 - W ^ 5 / 8 + W ^ 6 / 9 - W ^ 7 / 10 + W ^ 8 / 11))| ≤
      (1 / 511) ^ 3 * (8 * (1 / 2 ^ 55) + (1 / 511) ^ 8) := by
    rw [e, abs_mul, abs_pow]
    refine mul_le_mul W3 ?_ (abs_nonneg _) (by positivity)
    have d0 := d 0 (by norm_num)
    have d1 := d 1 (by norm_num)
    have d2 := d 2 (by norm_num)
    have d3 := d 3 (by norm_num)
    have d4 := d 4 (by norm_num)
    have d5 := d 5 (by norm_num)
    have d6 := d 6 (by norm_num)
    have d7 := d 7 (by norm_num)
    have t : |W ^ 8 / 11| ≤ (1 / 511) ^ 8 := by
      rw [abs_div, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 11)]
      exact (div_le_self (by positivity) (by norm_num)).trans W8
    rw [abs_le] at d0 d1 d2 d3 d4 d5 d6 d7 t ⊢
    constructor <;> linarith only [d0.1, d0.2, d1.1, d1.2, d2.1, d2.2, d3.1, d3.2, d4.1, d4.2, d5.1,
      d5.2, d6.1, d6.2, d7.1, d7.2, t.1, t.2]
  have h2 := abs_sub_le (Real.log (1 + W)) (W - W ^ 2 / 2 + W ^ 3 * (1 / 3 - W / 4 + W ^ 2 / 5 -
      W ^ 3 / 6 + W ^ 4 / 7 - W ^ 5 / 8 + W ^ 6 / 9 - W ^ 7 / 10 + W ^ 8 / 11))
      (W + W * (W * qLnQ W))
  rw [abs_sub_comm (W - _ + _)] at h2
  have n : (1 : ℝ) / 2 ^ 107 + (1 / 511) ^ 3 * (8 * (1 / 2 ^ 55) + (1 / 511) ^ 8) ≤ 1 / 2 ^ 75 := by
    norm_num
  exact h2.trans ((add_le_add h1 b).trans n)

/-- `log (1 + (W + Wl))`. -/
private theorem ser_low {W Wl : ℝ} (hW : |W| ≤ 1 / 511) (hl : |Wl| ≤ 1 / 2 ^ 50) :
    |Real.log (1 + (W + Wl)) - (W + (W * (W * qLnQ W - Wl) + Wl))| ≤ 102 / 100 / 2 ^ 67 := by
  obtain ⟨w1, w2⟩ := abs_le.1 hW
  have p : (510 : ℝ) / 511 ≤ 1 + W := by linarith only [w1]
  have p0 : 0 < 1 + W := by linarith only [p]
  set t := Wl / (1 + W) with ht
  have tb : |t| ≤ 2 / 2 ^ 50 := by
    rw [ht, abs_div, abs_of_pos p0, div_le_iff₀ p0]
    have : (2 : ℝ) / 2 ^ 50 * (510 / 511) ≤ 2 / 2 ^ 50 * (1 + W) :=
      mul_le_mul_of_nonneg_left p (by positivity)
    exact hl.trans (le_trans (by norm_num) this)
  obtain ⟨t1, t2⟩ := abs_le.1 tb
  have c50 : (2 : ℝ) / 2 ^ 50 ≤ 1 / 4 := by norm_num
  have q0 : 0 < 1 + t := by linarith only [t1, c50]
  have e1 : Real.log (1 + (W + Wl)) = Real.log (1 + W) + Real.log (1 + t) := by
    rw [← Real.log_mul p0.ne' q0.ne']
    congr 1
    rw [ht]; field_simp; ring
  -- `log (1 + t)` is within `2·t²` of `t`
  have h1 : |Real.log (1 + t) - t| ≤ 2 * (2 / 2 ^ 50) ^ 2 := by
    have u1 := Real.log_le_sub_one_of_pos q0
    have u2 := Real.one_sub_inv_le_log_of_pos q0
    have u3 : t - 2 * t ^ 2 ≤ 1 - (1 + t)⁻¹ := by
      have : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp; ring
      rw [this, le_div_iff₀ q0]
      have s0 := sq_nonneg t
      have : t ^ 2 * t ≥ -(t ^ 2 * (1 / 4)) := by
        have := mul_le_mul_of_nonneg_left (show -(1 / 4 : ℝ) ≤ t by linarith only [t1, c50]) s0
        linarith only [this]
      nlinarith only [this, s0]
    have u4 : t ^ 2 ≤ (2 / 2 ^ 50) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) tb 2
    rw [abs_le]
    constructor
    · linarith only [u2, u3, u4]
    · have : (0 : ℝ) ≤ 2 * (2 / 2 ^ 50) ^ 2 := by positivity
      linarith only [u1, this]
  have h2 : |t - (Wl - W * Wl)| ≤ 1 / 2 ^ 50 * (1 / 511) ^ 2 * 2 := by
    have : t - (Wl - W * Wl) = Wl * W ^ 2 / (1 + W) := by rw [ht]; field_simp; ring
    rw [this, abs_div, abs_of_pos p0, div_le_iff₀ p0, abs_mul, abs_pow]
    have a1 := mul_le_mul hl (pow_le_pow_left₀ (abs_nonneg _) hW 2) (by positivity) (by positivity)
    have a2 : (1 : ℝ) / 2 ^ 50 * (1 / 511) ^ 2 * 2 * (510 / 511) ≤
        1 / 2 ^ 50 * (1 / 511) ^ 2 * 2 * (1 + W) := mul_le_mul_of_nonneg_left p (by positivity)
    exact a1.trans (le_trans (by norm_num) a2)
  have h3 := ser hW
  have e : Real.log (1 + (W + Wl)) - (W + (W * (W * qLnQ W - Wl) + Wl)) =
      (Real.log (1 + W) - (W + W * (W * qLnQ W))) + (Real.log (1 + t) - t) +
        (t - (Wl - W * Wl)) := by rw [e1]; ring
  rw [e]
  have h4 := abs_add_le ((Real.log (1 + W) - (W + W * (W * qLnQ W))) + (Real.log (1 + t) - t))
    (t - (Wl - W * Wl))
  have h5 := abs_add_le (Real.log (1 + W) - (W + W * (W * qLnQ W))) (Real.log (1 + t) - t)
  have n : (1 : ℝ) / 2 ^ 75 + 2 * (2 / 2 ^ 50) ^ 2 + 1 / 2 ^ 50 * (1 / 511) ^ 2 * 2 ≤
      102 / 100 / 2 ^ 67 := by
    norm_num
  linarith only [h1, h2, h3, h4, h5, n]

/-- The series as computed. -/
private theorem ser_ev (nf : Bool) {W Wl : Binary64} (fW : Fin64 W) (fl : Fin64 Wl)
    (hW : |val W| ≤ 1 / 511) (hl : |val Wl| ≤ 1 / 2 ^ 50) :
    let r := pdMA nf W (pdMA nf W (tailD nf W (qLnC.map fw)) (-Wl)) Wl
    Fin64 r ∧ |val r| ≤ 1 / 2 ^ 18 * (51 / 100) ∧
      |val r - (val W * (val W * qLnQ (val W) - val Wl) + val Wl)| ≤ 102 / 100 / 2 ^ 68 := by
  intro r
  have H : hornW (1 / 511) [1 / 2, 334 / 1000, 334 / 1000, 334 / 1000, 334 / 1000,
      334 / 1000, 334 / 1000, 334 / 1000, 334 / 1000] ≤ 502 / 1000 := by
    simp only [hornW, hornSum]; norm_num
  have H' : hornSum (1 / 511) [1 / 2, 334 / 1000, 334 / 1000, 334 / 1000, 334 / 1000,
      334 / 1000, 334 / 1000, 334 / 1000, 334 / 1000] ≤ 501 / 1000 := by
    simp only [hornSum]; norm_num
  obtain ⟨fq, eq⟩ := tailD_spec nf fW hW (by norm_num) coef
    (by simp only [List.sum_cons, List.sum_nil]; norm_num) (by decide)
  set q := tailD nf W (qLnC.map fw)
  change |val q - qLnQ (val W)| ≤ _ at eq
  have Qb : |qLnQ (val W)| ≤ 501 / 1000 := (rv_le hW coef).trans H'
  have eq' : |val q - qLnQ (val W)| ≤ 1 / 2 ^ 51 := by
    have := mul_le_mul_of_nonneg_left H (show (0 : ℝ) ≤ 1 / 2 ^ 51 by positivity)
    have n : (1 : ℝ) / 2 ^ 51 * (502 / 1000) + 1 / 2 ^ 800 ≤ 1 / 2 ^ 51 := by norm_num
    linarith only [eq, this, n]
  have qb : |val q| ≤ 502 / 1000 := by
    have := abs_le_of_sub eq'
    have n : (1 : ℝ) / 2 ^ 51 + 501 / 1000 ≤ 502 / 1000 := by norm_num
    linarith only [this, Qb, n]
  have Wq : |val W * val q| ≤ 1 / 511 * (502 / 1000) := by
    rw [abs_mul]; exact mul_le_mul hW qb (abs_nonneg _) (by norm_num)
  have hn : |val (-Wl)| ≤ 1 / 2 ^ 50 := by rw [val_neg fl, abs_neg]; exact hl
  obtain ⟨fx, hx⟩ := op_ma nf fW fq (neg_fin fl) (small_le (Wq.trans (by norm_num)))
    (small_le (hn.trans (by norm_num)))
  set x := pdMA nf W q (-Wl)
  have hx' : |val x - (val W * val q - val Wl)| ≤ 1 / 2 ^ 61 := by
    have := mul_le_mul_of_nonneg_left (add_le_add Wq hn) (show (0 : ℝ) ≤ 3 / 2 ^ 53 by norm_num)
    have n : (3 : ℝ) / 2 ^ 53 * (1 / 511 * (502 / 1000) + 1 / 2 ^ 50) + 1 / 2 ^ 998 ≤
        1 / 2 ^ 61 := by norm_num
    rw [val_neg fl, ← sub_eq_add_neg] at hx
    rw [val_neg fl] at this
    linarith only [hx, this, n]
  have xb : |val x| ≤ 1 / 511 * (503 / 1000) := by
    have h1 := abs_le_of_sub hx'
    have h2 := abs_sub (val W * val q) (val Wl)
    have n : (1 : ℝ) / 2 ^ 61 + (1 / 511 * (502 / 1000) + 1 / 2 ^ 50) ≤ 1 / 511 * (503 / 1000) := by
      norm_num
    linarith only [h1, h2, n, Wq, hl]
  have Wx : |val W * val x| ≤ 1 / 511 * (1 / 511 * (503 / 1000)) := by
    rw [abs_mul]; exact mul_le_mul hW xb (abs_nonneg _) (by norm_num)
  obtain ⟨fr, hr⟩ := op_ma nf fW fx fl (small_le (Wx.trans (by norm_num)))
    (small_le (hl.trans (by norm_num)))
  change Fin64 r at fr
  change |val r - (val W * val x + val Wl)| ≤ _ at hr
  have hr' : |val r - (val W * val x + val Wl)| ≤ 1 / 2 ^ 70 := by
    have := mul_le_mul_of_nonneg_left (add_le_add Wx hl) (show (0 : ℝ) ≤ 3 / 2 ^ 53 by norm_num)
    have n : (3 : ℝ) / 2 ^ 53 * (1 / 511 * (1 / 511 * (503 / 1000)) + 1 / 2 ^ 50) + 1 / 2 ^ 998 ≤
        1 / 2 ^ 70 := by norm_num
    linarith only [hr, this, n]
  refine ⟨fr, ?_, ?_⟩
  · have h1 := abs_le_of_sub hr'
    have h2 := abs_add_le (val W * val x) (val Wl)
    have n : (1 : ℝ) / 2 ^ 70 + (1 / 511 * (1 / 511 * (503 / 1000)) + 1 / 2 ^ 50) ≤
        1 / 2 ^ 18 * (51 / 100) := by norm_num
    linarith only [h1, h2, n, Wx, hl]
  · have e : val r - (val W * (val W * qLnQ (val W) - val Wl) + val Wl) =
        (val r - (val W * val x + val Wl)) + val W * (val x - (val W * val q - val Wl)) +
          val W * val W * (val q - qLnQ (val W)) := by ring
    have h1 : |val W * (val x - (val W * val q - val Wl))| ≤ 1 / 511 * (1 / 2 ^ 61) := by
      rw [abs_mul]; exact mul_le_mul hW hx' (abs_nonneg _) (by norm_num)
    have h2 : |val W * val W * (val q - qLnQ (val W))| ≤ 1 / 511 * (1 / 511) * (1 / 2 ^ 51) := by
      rw [abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul hW hW (abs_nonneg _) (by norm_num)) eq' (abs_nonneg _)
        (by norm_num)
    rw [e]
    have h3 := abs_add_le ((val r - (val W * val x + val Wl)) +
      val W * (val x - (val W * val q - val Wl))) (val W * val W * (val q - qLnQ (val W)))
    have h4 := abs_add_le (val r - (val W * val x + val Wl))
      (val W * (val x - (val W * val q - val Wl)))
    have n : (1 : ℝ) / 2 ^ 70 + 1 / 511 * (1 / 2 ^ 61) + 1 / 511 * (1 / 511) * (1 / 2 ^ 51) ≤
        102 / 100 / 2 ^ 68 := by norm_num
    linarith only [h1, h2, h3, h4, hr', n]

/-! ## The sum -/

/-- `x + y` of small terms. -/
private theorem add_small {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) {A B : ℝ} (ha : |val a| ≤ A)
    (hb : |val b| ≤ B) (hAB : A + B ≤ 1) :
    Fin64 (a + b) ∧ |val (a + b) - (val a + val b)| ≤ 1 / 2 ^ 53 * (A + B) + 1 / 2 ^ 1000 := by
  have h := (abs_add_le _ _).trans (add_le_add ha hb)
  obtain ⟨f, -, e⟩ := op_add fa fb (small_le' (h.trans (hAB.trans (by norm_num))))
  exact ⟨f, e.trans (add_le_add (mul_le_mul_of_nonneg_left h (by norm_num)) le_rfl)⟩

private theorem sum_ev (nf : Bool) {W r ef Th Tl : Binary64} {k : ℤ} (fW : Fin64 W) (fr : Fin64 r)
    (fe : Fin64 ef) (fTh : Fin64 Th) (fTl : Fin64 Tl) (ve : val ef = k) (hk : |k| ≤ 1023)
    (hW : |val W| ≤ 1 / 511) (hr : |val r| ≤ 1 / 2 ^ 18 * (51 / 100)) (hTh : |val Th| ≤ 1)
    (hTl : |val Tl| ≤ 1 / 2 ^ 53) :
    let t0 := t2s (ef * fcw 0) Th
    let t1 := t2s t0.1 W
    let l := r + ((t0.2 + t1.2) + pdMA nf ef (fcw 1) Tl)
    Fin64 t1.1 ∧ Fin64 l ∧ |val t1.1| ≤ |(k : ℝ)| * (7 / 10) + 2 ∧ |val l| ≤ 1 / 2 ^ 18 ∧
      |val t1.1 + val l - (k * Real.log 2 + (val Th + val Tl) + val W + val r)| ≤ 1 / 2 ^ 69 := by
  intro t0 t1 l
  obtain ⟨fh, fl, ⟨n, hn⟩, h0, h7, hl, herr, -⟩ := lnConsts_spec
  change Fin64 (fcw 0) at fh
  change Fin64 (fcw 1) at fl
  change val (fcw 0) = _ at hn
  change 0 ≤ val (fcw 0) at h0
  change val (fcw 0) ≤ _ at h7
  change |val (fcw 1)| ≤ _ at hl
  change |val (fcw 0) + val (fcw 1) - Real.log 2| ≤ _ at herr
  have kR : |(k : ℝ)| ≤ 1023 := by rw [← Int.cast_abs]; exact_mod_cast hk
  have pk : |val ef * val (fcw 0)| ≤ |(k : ℝ)| * (7 / 10) := by
    rw [ve, abs_mul, abs_of_nonneg h0]; exact mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
  have pb : |val ef * val (fcw 0)| ≤ 1023 * (7 / 10) := by
    rw [ve, abs_mul, abs_of_nonneg h0]; exact mul_le_mul kR h7 h0 (by norm_num)
  obtain ⟨fp, vp, -⟩ := op_mul fe fh (small_le' (pb.trans (by norm_num)))
  have g : OnGrid (val ef * val (fcw 0)) := by
    have hnb : |n| < 2 ^ 42 := by
      have : |(n : ℝ)| < 2 ^ 42 := by
        have e : (n : ℝ) = val (fcw 0) * 2 ^ 42 := by
          rw [hn, mul_assoc, show (2 : ℝ) ^ (-42 : ℤ) * 2 ^ 42 = 1 by norm_num, mul_one]
        rw [e, abs_of_nonneg (by positivity)]
        have := mul_le_mul_of_nonneg_right h7 (show (0 : ℝ) ≤ 2 ^ 42 by positivity)
        have m : (7 : ℝ) / 10 * 2 ^ 42 < 2 ^ 42 := by norm_num
        linarith only [this, m]
      rw [← Int.cast_abs] at this; exact_mod_cast this
    have := onGrid_of_int (k * n) (-42) (by
      rw [abs_mul]
      exact (mul_le_mul hk hnb.le (abs_nonneg _) (by norm_num)).trans_lt (by norm_num)) (by norm_num)
    rw [ve, hn]; push_cast at this; rwa [← mul_assoc]
  rw [roundAt_of_onGrid g] at vp
  obtain ⟨g1, g2, w1, x1⟩ := t2s_spec fp fTh (small_le (by rw [vp]; exact pb.trans (by norm_num)))
    (small_le (hTh.trans (by norm_num)))
  change Fin64 t0.1 at g1
  change Fin64 t0.2 at g2
  change val t0.1 + val t0.2 = _ at x1
  change val t0.1 = _ at w1
  have s0 : |val (ef * fcw 0) + val Th| ≤ 1023 * (7 / 10) + 1 := by
    rw [vp]; exact (abs_add_le _ _).trans (add_le_add pb hTh)
  have r0 := rerr (val (ef * fcw 0) + val Th)
  rw [← w1] at r0
  have t02 : |val t0.2| ≤ 1 / 2 ^ 43 := by
    have e : val t0.2 = -(val t0.1 - (val (ef * fcw 0) + val Th)) := by linarith only [x1]
    rw [e, abs_neg]
    have := mul_le_mul_of_nonneg_left s0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : (1 : ℝ) / 2 ^ 53 * (1023 * (7 / 10) + 1) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 43 := by norm_num
    linarith only [r0, this, n]
  have t01 : |val t0.1| ≤ 718 := by
    have := abs_le_of_sub r0
    have := mul_le_mul_of_nonneg_left s0 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : (1 : ℝ) / 2 ^ 53 * (1023 * (7 / 10) + 1) + 1 / 2 ^ 1000 + (1023 * (7 / 10) + 1) ≤ 718 := by
      norm_num
    linarith only [abs_le_of_sub r0, this, n, s0]
  obtain ⟨g3, g4, w2, x2⟩ := t2s_spec g1 fW (small_le (t01.trans (by norm_num)))
    (small_le (hW.trans (by norm_num)))
  change Fin64 t1.1 at g3
  change Fin64 t1.2 at g4
  change val t1.1 + val t1.2 = _ at x2
  change val t1.1 = _ at w2
  have s1 : |val t0.1 + val W| ≤ 718 + 1 / 511 := (abs_add_le _ _).trans (add_le_add t01 hW)
  have r1 := rerr (val t0.1 + val W)
  rw [← w2] at r1
  have m1 := mul_le_mul_of_nonneg_left s1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
  have t12 : |val t1.2| ≤ 1 / 2 ^ 43 := by
    have e : val t1.2 = -(val t1.1 - (val t0.1 + val W)) := by linarith only [x2]
    rw [e, abs_neg]
    have n : (1 : ℝ) / 2 ^ 53 * (718 + 1 / 511) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 43 := by norm_num
    linarith only [r1, m1, n]
  have t11 : |val t1.1| ≤ |(k : ℝ)| * (7 / 10) + 2 := by
    have n : (1 : ℝ) / 2 ^ 53 * (718 + 1 / 511) + 1 / 2 ^ 1000 + (1 / 2 ^ 43 + 1 + 1 / 511) ≤ 2 := by
      norm_num
    have e : val t0.1 = val (ef * fcw 0) + val Th + -val t0.2 := by linarith only [x1]
    have a1 := abs_add_le (val (ef * fcw 0) + val Th) (-val t0.2)
    rw [← e, abs_neg] at a1
    have a2 := abs_add_le (val (ef * fcw 0)) (val Th)
    rw [vp] at a1 a2
    linarith only [abs_le_of_sub r1, m1, n, abs_add_le (val t0.1) (val W), hW, a1, a2, pk, hTh, t02]
  -- the low parts
  obtain ⟨fa, ea⟩ := add_small g2 g4 t02 t12 (by norm_num)
  have ab : |val (t0.2 + t1.2)| ≤ 1 / 2 ^ 41 := by
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 43 + 1 / 2 ^ 43) + 1 / 2 ^ 1000 + (1 / 2 ^ 43 + 1 / 2 ^ 43) ≤
      1 / 2 ^ 41 := by norm_num
    linarith only [abs_le_of_sub ea, abs_add_le (val t0.2) (val t1.2), t02, t12, n]
  have kl : |val ef * val (fcw 1)| ≤ 1023 * (1 / 2 ^ 43) := by
    rw [ve, abs_mul]; exact mul_le_mul kR hl (abs_nonneg _) (by norm_num)
  obtain ⟨fy, ey⟩ := op_ma nf fe fl fTl (small_le (kl.trans (by norm_num)))
    (small_le (hTl.trans (by norm_num)))
  set y := pdMA nf ef (fcw 1) Tl
  have m2 := mul_le_mul_of_nonneg_left (add_le_add kl hTl) (show (0 : ℝ) ≤ 3 / 2 ^ 53 by norm_num)
  have yb : |val y| ≤ 1 / 2 ^ 32 := by
    have n : (3 : ℝ) / 2 ^ 53 * (1023 * (1 / 2 ^ 43) + 1 / 2 ^ 53) + 1 / 2 ^ 998 +
        (1023 * (1 / 2 ^ 43) + 1 / 2 ^ 53) ≤ 1 / 2 ^ 32 := by norm_num
    linarith only [abs_le_of_sub ey, abs_add_le (val ef * val (fcw 1)) (val Tl), m2, kl, hTl, n]
  obtain ⟨fb, eb⟩ := add_small fa fy ab yb (by norm_num)
  have bb : |val (t0.2 + t1.2 + y)| ≤ 1 / 2 ^ 31 := by
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 41 + 1 / 2 ^ 32) + 1 / 2 ^ 1000 + (1 / 2 ^ 41 + 1 / 2 ^ 32) ≤
      1 / 2 ^ 31 := by norm_num
    linarith only [abs_le_of_sub eb, abs_add_le (val (t0.2 + t1.2)) (val y), ab, yb, n]
  obtain ⟨fL, eL⟩ := add_small fr fb hr bb (by norm_num)
  change Fin64 l at fL
  change |val l - _| ≤ _ at eL
  refine ⟨g3, fL, t11, ?_, ?_⟩
  · have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 18 * (51 / 100) + 1 / 2 ^ 31) + 1 / 2 ^ 1000 +
        (1 / 2 ^ 18 * (51 / 100) + 1 / 2 ^ 31) ≤ 1 / 2 ^ 18 := by norm_num
    linarith only [abs_le_of_sub eL, abs_add_le (val r) (val (t0.2 + t1.2 + y)), hr, bb, n]
  · have e : val t1.1 + val l - (k * Real.log 2 + (val Th + val Tl) + val W + val r) =
        (val l - (val r + val (t0.2 + t1.2 + y))) +
        (val (t0.2 + t1.2 + y) - (val (t0.2 + t1.2) + val y)) +
        (val (t0.2 + t1.2) - (val t0.2 + val t1.2)) +
        (val y - (val ef * val (fcw 1) + val Tl)) +
        k * (val (fcw 0) + val (fcw 1) - Real.log 2) := by
      rw [vp] at x1
      rw [ve] at x1 ⊢
      linarith only [x1, x2]
    have hc : |(k : ℝ) * (val (fcw 0) + val (fcw 1) - Real.log 2)| ≤ 1023 * (1 / 2 ^ 96) := by
      rw [abs_mul]; exact mul_le_mul kR herr (abs_nonneg _) (by norm_num)
    rw [e]
    have z1 := abs_add_le ((val l - (val r + val (t0.2 + t1.2 + y))) +
        (val (t0.2 + t1.2 + y) - (val (t0.2 + t1.2) + val y)) +
        (val (t0.2 + t1.2) - (val t0.2 + val t1.2)) +
        (val y - (val ef * val (fcw 1) + val Tl))) (k * (val (fcw 0) + val (fcw 1) - Real.log 2))
    have z2 := abs_add_le ((val l - (val r + val (t0.2 + t1.2 + y))) +
        (val (t0.2 + t1.2 + y) - (val (t0.2 + t1.2) + val y)) +
        (val (t0.2 + t1.2) - (val t0.2 + val t1.2))) (val y - (val ef * val (fcw 1) + val Tl))
    have z3 := abs_add_le ((val l - (val r + val (t0.2 + t1.2 + y))) +
        (val (t0.2 + t1.2 + y) - (val (t0.2 + t1.2) + val y)))
        (val (t0.2 + t1.2) - (val t0.2 + val t1.2))
    have z4 := abs_add_le (val l - (val r + val (t0.2 + t1.2 + y)))
        (val (t0.2 + t1.2 + y) - (val (t0.2 + t1.2) + val y))
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 18 * (51 / 100) + 1 / 2 ^ 31) + 1 / 2 ^ 1000 +
        (1 / 2 ^ 53 * (1 / 2 ^ 41 + 1 / 2 ^ 32) + 1 / 2 ^ 1000) +
        (1 / 2 ^ 53 * (1 / 2 ^ 43 + 1 / 2 ^ 43) + 1 / 2 ^ 1000) +
        (3 / 2 ^ 53 * (1023 * (1 / 2 ^ 43) + 1 / 2 ^ 53) + 1 / 2 ^ 998) + 1023 * (1 / 2 ^ 96) ≤
        1 / 2 ^ 69 := by norm_num
    linarith only [z1, z2, z3, z4, eL, eb, ea, ey, m2, hc, n]

/-! ## The logarithm -/

/-- **The logarithm** within `2^-66`, for every normal `a < 2^1023`; `2^k ≤ a < 2^(k + 1)`. -/
theorem qLn_normal (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (hpos : (2 : ℝ) ^ (-1022 : ℤ) ≤ val a) (htop : val a < 2 ^ (1023 : ℤ))
    (hb : |val b| ≤ val a / 2 ^ 52) :
    ∃ k : ℤ, |k| ≤ 1023 ∧ 2 ^ k ≤ val a ∧ val a < 2 * 2 ^ k ∧
    Fin64 (qLn nf a b).1 ∧ Fin64 (qLn nf a b).2 ∧
      |val (qLn nf a b).1| ≤ |(k : ℝ)| * (7 / 10) + 2 ∧
      |val (qLn nf a b).2| ≤ 1 / 2 ^ 18 ∧
      |val (qLn nf a b).1 + val (qLn nf a b).2 - Real.log (val a + val b)| ≤ 1 / 2 ^ 66 := by
  obtain ⟨e, f, e1, e2, hf, hw, va⟩ := pos_word fa hpos
  set i := f / 2 ^ 44 with hi_def
  have hi : i < 256 := by omega
  have q1 : (e * 2 ^ 52 + f) / 2 ^ 44 % 256 = i := by omega
  have q2 : (e * 2 ^ 52 + f) % 2 ^ 52 = f := by omega
  have q3 : (e * 2 ^ 52 + f) / 2 ^ 52 % 2048 = e := by omega
  -- the mantissa
  have hm := val_fw_norm (e := 1023) (f := f) (by norm_num) (by norm_num) hf
  rw [show 1023 * 2 ^ 52 + f = f + 0x3ff0000000000000 by omega] at hm
  obtain ⟨fm, vm⟩ := hm
  set m := fw (f + 0x3ff0000000000000) with hmd
  have vm' : val m = 1 + f / 2 ^ 52 := by
    rw [vm, show ((1023 : ℕ) : ℤ) - 1075 = -(52 : ℕ) by norm_num, zpow_neg, zpow_natCast]
    push_cast; field_simp; norm_num
  have fR52 : (f : ℝ) ≤ 2 ^ 52 := by exact_mod_cast hf.le
  have hm1 : 1 + (i : ℝ) / 256 ≤ val m := by
    have h : (i : ℝ) * 2 ^ 44 ≤ f := by exact_mod_cast (show i * 2 ^ 44 ≤ f by omega)
    have e : (i : ℝ) / 256 = i * 2 ^ 44 / 2 ^ 52 := by ring
    rw [vm', e]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity))
  have hm2 : val m ≤ 1 + ((i : ℝ) + 1) / 256 := by
    have h : (f : ℝ) ≤ (i + 1) * 2 ^ 44 := by
      exact_mod_cast (show f ≤ (i + 1) * 2 ^ 44 by omega)
    have e : ((i : ℝ) + 1) / 256 = (i + 1) * 2 ^ 44 / 2 ^ 52 := by ring
    rw [vm', e]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right h (by positivity))
  set k : ℤ := (e : ℤ) - 1023 with hkd
  have ak : val a = val m * 2 ^ k := by
    rw [va, vm, mul_assoc, ← zpow_add₀ (two_ne_zero' ℝ)]
    congr 2
    push_cast; omega
  have m1 : 1 ≤ val m := by
    have : (0 : ℝ) ≤ (f : ℝ) / 2 ^ 52 := by positivity
    linarith only [vm', this]
  have m2 : val m < 2 := by
    have : (f : ℝ) < 2 ^ 52 := by exact_mod_cast hf
    have : (f : ℝ) / 2 ^ 52 < 1 := (div_lt_one (by positivity)).2 this
    linarith only [vm', this]
  have m0 : 0 < val m := lt_of_lt_of_le one_pos m1
  have P0 := two_zpow_pos k
  have P1 := two_zpow_pos (-k)
  have PP : (2 : ℝ) ^ k * 2 ^ (-k) = 1 := by
    rw [← zpow_add₀ (two_ne_zero' ℝ), add_neg_cancel, zpow_zero]
  -- the exponent
  have k3 : k < 1023 := by
    have h := mul_le_mul_of_nonneg_right m1 P0.le
    rw [one_mul, ← ak] at h
    exact (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h.trans_lt htop)
  have hk : |k| ≤ 1023 := by rw [abs_le]; omega
  -- the low part, scaled
  have hsc := val_fw_norm (e := 2046 - e) (f := 0) (by omega) (by omega) (by norm_num)
  rw [show (2046 - e) * 2 ^ 52 + 0 =
    (2 ^ 64 - e * 2 ^ 52 + 0x7fe0000000000000) % 2 ^ 64 by omega] at hsc
  obtain ⟨fsc, vsc⟩ := hsc
  set sc := fw ((2 ^ 64 - e * 2 ^ 52 + 0x7fe0000000000000) % 2 ^ 64) with hscd
  have vsc' : val sc = 2 ^ (-k) := by
    rw [vsc, show ((2046 - e : ℕ) : ℤ) - 1075 = -k - (52 : ℕ) by omega, zpow_sub₀
      (two_ne_zero' ℝ), zpow_natCast]
    push_cast; ring
  set a2 := val b * 2 ^ (-k) with ha2d
  have ha2 : |a2| ≤ 1 / 2 ^ 51 := by
    rw [ha2d, abs_mul, abs_of_pos P1]
    have h3 := mul_le_mul_of_nonneg_right hb P1.le
    have h4 : val a / 2 ^ 52 * 2 ^ (-k) = val m / 2 ^ 52 := by
      rw [ak]; linear_combination val m / 2 ^ 52 * PP
    rw [h4] at h3
    refine h3.trans ?_
    rw [show (1 : ℝ) / 2 ^ 51 = 2 / 2 ^ 52 by norm_num]
    exact div_le_div_of_nonneg_right m2.le (by positivity)
  obtain ⟨fml, -, eml⟩ := op_mul fb fsc (by
    rw [vsc', ← ha2d]; exact small_le' (ha2.trans (by norm_num)))
  rw [vsc', ← ha2d] at eml
  have eml' : |val (b * sc) - a2| ≤ 1 / 2 ^ 100 := by
    have := mul_le_mul_of_nonneg_left ha2 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 51) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 100 := by norm_num
    linarith only [eml, this, n]
  -- the pieces
  obtain ⟨fR, fh, flo, hR1, hR2, hR3, hR4, hhb, hlb, htab⟩ := lnTab_spec hi
  set R := fw (lnR.getD i 0) with hRd
  have R0 : 0 < val R := lt_of_lt_of_le (by norm_num) hR1
  have mR1 : 511 / 512 ≤ val m * val R := by
    have := mul_le_mul_of_nonneg_left hm1 R0.le
    linarith only [this, hR3, mul_comm (val m) (val R)]
  have mR2 : val m * val R ≤ 513 / 512 := by
    have := mul_le_mul_of_nonneg_left hm2 R0.le
    linarith only [this, hR4, mul_comm (val m) (val R)]
  obtain ⟨fW, fWl, hW, hWl, hsum⟩ := red nf fm fR fml m1 m2.le hR1 hR2 mR1 mR2 ha2 eml'
  set W := m * R - fw 0x3ff0000000000000 with hWd
  set Wl := pdMA nf (b * sc) R (pdTP nf m R (m * R)) with hWld
  obtain ⟨fr, rb, re⟩ := ser_ev nf fW fWl hW hWl
  obtain ⟨fe, ve⟩ := ln_exp (e := e) e2
  rw [← hkd] at ve
  obtain ⟨o1, o2, o3, o4, o5⟩ := sum_ev nf fW fr fe fh flo ve hk hW rb hhb hlb
  set r := pdMA nf W (pdMA nf W (tailD nf W (qLnC.map fw)) (-Wl)) Wl with hrd
  unfold qLn
  simp only [hw, q1, q2, q3, ← hmd, ← hscd, ← hRd, ← hWd, ← hWld, ← hrd]
  refine ⟨k, hk, ?_, ?_, o1, o2, o3, o4, ?_⟩
  · have h := mul_le_mul_of_nonneg_right m1 P0.le
    rwa [one_mul, ← ak] at h
  · have h := mul_lt_mul_of_pos_right m2 P0
    rwa [← ak] at h
  -- the logarithm
  have hs : val a + val b = 2 ^ k * (val m + a2) := by
    rw [ak, ha2d]; linear_combination -(val b) * PP
  have c : (1 : ℝ) / 2 ^ 51 ≤ 1 / 1024 := by norm_num
  obtain ⟨c1, c2⟩ := abs_le.1 (ha2.trans c)
  have ma0 : 0 < val m + a2 := by linarith only [c1, m1]
  have hlog : Real.log (val a + val b) = k * Real.log 2 + (-Real.log (val R) +
      Real.log (1 + ((val m + a2) * val R - 1))) := by
    rw [hs, Real.log_mul P0.ne' ma0.ne', Real.log_zpow, add_sub_cancel,
      Real.log_mul ma0.ne' R0.ne']
    ring
  set v' := (val m + a2) * val R - 1 with hv'
  have wb := abs_le.1 (hsum.trans (show (1 : ℝ) / 2 ^ 98 ≤ 1 / 1024 by norm_num))
  have wW := abs_le.1 hW
  have wl := abs_le.1 (hWl.trans (show (1 : ℝ) / 2 ^ 50 ≤ 1 / 1024 by norm_num))
  have hln : |Real.log (1 + (val W + val Wl)) - Real.log (1 + v')| ≤ 1 / 2 ^ 97 := by
    refine (log_near (by linarith only [wW.1, wl.1]) (by linarith only [wW.1, wl.1, wb.2])).trans ?_
    rw [show 1 + (val W + val Wl) - (1 + v') = val W + val Wl - v' by ring]
    exact (mul_le_mul_of_nonneg_left hsum (by norm_num)).trans (by norm_num)
  have hser := ser_low hW hWl
  rw [hlog]
  rw [abs_le] at o5 re hln hser htab ⊢
  have n : (1 : ℝ) / 2 ^ 69 + 1 / 2 ^ 68 + 1 / 2 ^ 97 + 1 / 2 ^ 67 + 1 / 2 ^ 100 ≤ 1 / 2 ^ 66 := by
    norm_num
  constructor
  · linarith only [o5.1, re.1, hln.1, hln.2, hser.1, hser.2, htab.1, n]
  · linarith only [o5.2, re.2, hln.1, hln.2, hser.1, hser.2, htab.2, n]

/-- On `2^-60 ≤ a ≤ 4`. -/
theorem qLn_spec (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h1 : 1 / 2 ^ 60 ≤ val a) (h2 : val a ≤ 4) (hb : |val b| ≤ val a / 2 ^ 52) :
    Fin64 (qLn nf a b).1 ∧ Fin64 (qLn nf a b).2 ∧ |val (qLn nf a b).1| ≤ 45 ∧
      |val (qLn nf a b).2| ≤ 1 / 2 ^ 18 ∧
      |val (qLn nf a b).1 + val (qLn nf a b).2 - Real.log (val a + val b)| ≤ 1 / 2 ^ 66 := by
  obtain ⟨k, -, k1, k2, o1, o2, o3, o4, o5⟩ := qLn_normal nf fa fb (by
    refine le_trans ?_ h1
    rw [show (1 : ℝ) / 2 ^ 60 = 2 ^ (-60 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num))
    (h2.trans_lt (by
      rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num]
      exact zpow_lt_zpow_right₀ (by norm_num) (by norm_num))) hb
  refine ⟨o1, o2, o3.trans ?_, o4, o5⟩
  have l : -61 < k := by
    have : (2 : ℝ) ^ (-61 : ℤ) < 2 ^ k := by
      rw [show (2 : ℝ) ^ (-61 : ℤ) = 1 / 2 ^ 60 / 2 by norm_num]
      linarith only [k2, h1]
    exact (zpow_lt_zpow_iff_right₀ (by norm_num)).1 this
  have u : k ≤ 2 := by
    have : (2 : ℝ) ^ k ≤ 2 ^ (2 : ℤ) := by
      rw [show (2 : ℝ) ^ (2 : ℤ) = 4 by norm_num]
      exact k1.trans h2
    exact (zpow_le_zpow_iff_right₀ (by norm_num)).1 this
  have hk : |(k : ℝ)| ≤ 61 := by
    rw [← Int.cast_abs]; exact_mod_cast (show |k| ≤ 61 by rw [abs_le]; omega)
  linarith only [hk]

end Mathri.Lgamma
