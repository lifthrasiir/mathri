/-
Double-double arithmetic of the fast paths of the correctly rounded binary64 `tgamma` and
`lgamma`, in round-to-nearest (`nf`: no FMA, products by Dekker's algorithm). A double-double is a
pair `(h, l)` standing for `h + l`.

* 2Sum is `Mathri.F64.t2s` (`Mathri.F64.TwoSum`);
* `ddMulD`, `ddMul`, `ddAdd`, `ddAddD`: products and sums, renormalised by Fast2Sum. Their specs
  take bounds on the magnitudes of the high and low parts, and give the error, a bound on the low
  part of the result and the distance of its high part to the product (sum) of the high parts.
-/
module

public import Mathri.F64.TwoSum
public import Mathri.Pow.F64.Ops
public import Mathri.Tgamma.F64.DD
import Mathri.F64.EFT
import Mathri.F64.ModeDD
import Mathri.F64.FastSum
import Mathri.F64.TwoProd

@[expose] public section

namespace Mathri.Lgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The binary64 of a word. -/
def fw (w : Nat) : Binary64 := ExecFloat.Binary.ofNatBits w

/-- Fast2Sum (`|a| ≥ |b|` or `a = 0`). -/
def f2s (a b : Binary64) : Binary64 × Binary64 := let s := a + b; (s, b - (s - a))

/-- A double-double times a binary64. -/
def ddMulD (nf : Bool) (a : Binary64 × Binary64) (b : Binary64) : Binary64 × Binary64 :=
  let p := a.1 * b
  f2s p (pdMA nf a.2 b (pdTP nf a.1 b p))

/-- A double-double times a double-double. -/
def ddMul (nf : Bool) (a b : Binary64 × Binary64) : Binary64 × Binary64 :=
  let p := a.1 * b.1
  f2s p (pdTP nf a.1 b.1 p + pdMA nf a.1 b.2 (a.2 * b.1))

/-- The sum of two double-doubles. -/
def ddAdd (a b : Binary64 × Binary64) : Binary64 × Binary64 :=
  let s := t2s a.1 b.1
  f2s s.1 (s.2 + (a.2 + b.2))

/-- A double-double plus a binary64. -/
def ddAddD (a : Binary64 × Binary64) (b : Binary64) : Binary64 × Binary64 :=
  let s := t2s a.1 b
  f2s s.1 (s.2 + a.2)

/-- The negation of a double-double. -/
def ddNeg (a : Binary64 × Binary64) : Binary64 × Binary64 := (-a.1, -a.2)

/-- Horner's scheme in binary64: `c₀ + z·(c₁ + z·(…))`, every step one `pdMA`. -/
def hornD (nf : Bool) (z : Binary64) : List Binary64 → Binary64
  | [] => fw 0
  | [c] => c
  | c :: cs => pdMA nf (hornD nf z cs) z c

/-! ## Single operations -/

/-- A product plus a term, FMA or not: within `3·2^-53·(|ab| + |c|) + 2^-998`. -/
theorem op_ma (nf : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hab : |val a * val b| ≤ 2 ^ 900) (hc : |val c| ≤ 2 ^ 900) :
    Fin64 (pdMA nf a b c) ∧ |val (pdMA nf a b c) - (val a * val b + val c)| ≤
      3 / 2 ^ 53 * (|val a * val b| + |val c|) + 1 / 2 ^ 998 := by
  have h9 : (2 : ℝ) ^ 902 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  have hs : |val a * val b + val c| ≤ 2 ^ 902 := by
    have h1 := abs_add_le (val a * val b) (val c)
    have h2 : (2 : ℝ) ^ 900 + 2 ^ 900 ≤ 2 ^ 902 := by norm_num
    linarith only [h1, h2, hab, hc]
  have hab0 := abs_nonneg (val a * val b)
  have hc0 := abs_nonneg (val c)
  cases nf
  · have fm : Fin64 (ExecFloat.Binary.fma a b c) :=
      fma_fin fa fb fc (hs.trans (h9.trans big900))
    refine ⟨fm, ?_⟩
    show |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    rw [fma_val fm]
    have h1 := rerr (val a * val b + val c)
    have h2 := abs_add_le (val a * val b) (val c)
    linarith only [h1, h2, hab0, hc0]
  · obtain ⟨fp, vp, ep⟩ := op_mul fa fb (hab.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have hp : |val (a * b)| ≤ 2 ^ 901 := by
      have := abs_le_of_sub ep
      have h2 : (2 : ℝ) ^ 900 + 2 ^ 900 = 2 ^ 901 := by norm_num
      have h3 : 1 / 2 ^ 53 * |val a * val b| ≤ 1 / 2 ^ 53 * 2 ^ 900 :=
        mul_le_mul_of_nonneg_left hab (by norm_num)
      have h4 : (1 : ℝ) / 2 ^ 53 * 2 ^ 900 + 1 / 2 ^ 1000 ≤ 2 ^ 900 := by norm_num
      linarith only [this, hab, h2, h3, h4]
    have hsum : |val (a * b) + val c| ≤ 2 ^ 1000 := by
      have h1 := abs_add_le (val (a * b)) (val c)
      have h2 : (2 : ℝ) ^ 901 + 2 ^ 900 ≤ 2 ^ 902 := by norm_num
      linarith only [h1, h2, hp, hc, h9]
    obtain ⟨fs, -, es⟩ := op_add fp fc hsum
    refine ⟨fs, ?_⟩
    show |val (a * b + c) - _| ≤ _
    have e1 : val (a * b + c) - (val a * val b + val c) =
        (val (a * b + c) - (val (a * b) + val c)) + (val (a * b) - val a * val b) := by ring
    have h1 := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
    rw [← e1] at h1
    have h2 := abs_add_le (val (a * b)) (val c)
    have h3 := abs_le_of_sub ep
    linarith only [h1, h2, h3, es, ep, hab0, hc0]

/-- A product plus a term, FMA or not, sharply. -/
theorem op_ma' (nf : Bool) {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c)
    (hab : |val a * val b| ≤ 2 ^ 900) (hc : |val c| ≤ 2 ^ 900) :
    Fin64 (pdMA nf a b c) ∧ |val (pdMA nf a b c) - (val a * val b + val c)| ≤
      1 / 2 ^ 53 * |val a * val b + val c| +
        1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) * |val a * val b| + 1 / 2 ^ 998 := by
  obtain ⟨f, -⟩ := op_ma nf fa fb fc hab hc
  refine ⟨f, ?_⟩
  have h1 := abs_nonneg (val a * val b)
  have h2 := abs_nonneg (val a * val b + val c)
  cases nf
  · have f' : Fin64 (ExecFloat.Binary.fma a b c) := f
    show |val (ExecFloat.Binary.fma a b c) - _| ≤ _
    rw [fma_val f']
    have h3 := rerr (val a * val b + val c)
    have h4 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 998 := by norm_num
    linarith only [h3, h4, h1]
  · obtain ⟨fp, -, ep⟩ := op_mul fa fb (hab.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    have fs : Fin64 (a * b + c) := f
    show |val (a * b + c) - _| ≤ _
    have es := rerr (val (a * b) + val c)
    rw [← add_val fs] at es
    have e1 : val (a * b + c) - (val a * val b + val c) =
        (val (a * b + c) - (val (a * b) + val c)) + (val (a * b) - val a * val b) := by ring
    have h3 := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
    rw [← e1] at h3
    have h5 : |val (a * b) + val c| ≤ |val a * val b + val c| + |val (a * b) - val a * val b| := by
      have := abs_add_le (val a * val b + val c) (val (a * b) - val a * val b)
      rwa [show val a * val b + val c + (val (a * b) - val a * val b) = val (a * b) + val c by ring]
        at this
    have h4 : (1 : ℝ) / 2 ^ 1000 * (1 / 2 ^ 53) + 1 / 2 ^ 1000 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 998 := by
      norm_num
    linarith only [h3, h5, h4, es, ep, h1, h2]

/-- `TwoProduct` for factors up to `2^64`, whatever their sizes: within `2^-290`. -/
theorem op_tp (nf : Bool) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 64)
    (hb : |val b| ≤ 2 ^ 64) :
    Fin64 (a * b) ∧ Fin64 (pdTP nf a b (a * b)) ∧
      |val (pdTP nf a b (a * b)) - (val a * val b - val (a * b))| ≤ 1 / 2 ^ 290 := by
  by_cases hbig : 1 / 2 ^ 400 ≤ |val a| ∧ 1 / 2 ^ 400 ≤ |val b|
  · obtain ⟨f1, f2, v⟩ := Mathri.Tgamma.tg_tp nf fa fb hbig.1 ha hbig.2 hb
    refine ⟨f1, f2, ?_⟩
    rw [v, sub_self, abs_zero]; positivity
  have hsmall : |val a * val b| ≤ 1 / 2 ^ 336 := by
    rw [abs_mul]
    rcases not_and_or.1 hbig with h | h
    · have := mul_le_mul (le_of_lt (not_le.1 h)) hb (abs_nonneg _) (by positivity)
      exact this.trans (by norm_num)
    · have := mul_le_mul ha (le_of_lt (not_le.1 h)) (abs_nonneg _) (by positivity)
      exact this.trans (by norm_num)
  cases nf
  · have h336 : (1 : ℝ) / 2 ^ 336 ≤ 2 ^ 1000 := by norm_num
    obtain ⟨fp, vp, ep⟩ := op_mul fa fb (hsmall.trans h336)
    have hd : |val a * val b - val (a * b)| ≤ 1 / 2 ^ 336 := by
      rw [abs_sub_comm]
      have h1 : 1 / 2 ^ 53 * |val a * val b| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 336) :=
        mul_le_mul_of_nonneg_left hsmall (by norm_num)
      have h2 : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 336) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 336 := by norm_num
      linarith only [ep, h1, h2]
    have hz : val a * val b + val (-(a * b)) = val a * val b - val (a * b) := by
      rw [val_neg fp]; ring
    have ff : Fin64 (ExecFloat.Binary.fma a b (-(a * b))) := fma_fin fa fb (neg_fin fp) (by
      rw [hz]; exact (hd.trans h336).trans big900)
    refine ⟨fp, ff, ?_⟩
    show |val (ExecFloat.Binary.fma a b (-(a * b))) - _| ≤ _
    rw [fma_val ff, hz]
    have h1 := rerr (val a * val b - val (a * b))
    have h2 : 1 / 2 ^ 53 * |val a * val b - val (a * b)| ≤ 1 / 2 ^ 53 * (1 / 2 ^ 336) :=
      mul_le_mul_of_nonneg_left hd (by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 336) + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 290 := by norm_num
    linarith only [h1, h2, h3]
  · have e : (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) := by norm_num
    have e11 : (1 : ℝ) / 2 ^ 336 ≤ 2 ^ (11 : ℤ) := by norm_num
    obtain ⟨f1, f2, h⟩ := dkP_near fa fb (e ▸ ha) (e ▸ hb) (hsmall.trans e11)
    exact ⟨f1, f2, h.trans (by norm_num)⟩

/-! ## Fast2Sum (approximate) and 2Sum (exact) -/

/-- **Fast2Sum** without any ordering: the error is at most `u` times the second term. -/
theorem f2s_err {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y) (hx : |val x| ≤ 2 ^ 900)
    (hy : |val y| ≤ 2 ^ 900) :
    Fin64 (f2s x y).1 ∧ Fin64 (f2s x y).2 ∧
      val (f2s x y).1 = Model.roundAt fmt (val x + val y) ∧
      |val (f2s x y).1 + val (f2s x y).2 - (val x + val y)| ≤
        1 / 2 ^ 52 * |val y| + 1 / 2 ^ 104 * |val x + val y| + 1 / 2 ^ 990 ∧
      |val (f2s x y).2| ≤ 1 / 2 ^ 52 * |val x + val y| + 1 / 2 ^ 51 * |val y| + 1 / 2 ^ 990 := by
  have h9 : (2 : ℝ) ^ 900 * 8 ≤ 2 ^ 1000 := by norm_num
  have h900 : (0 : ℝ) ≤ 2 ^ 900 := by positivity
  have hxy : |val x + val y| ≤ 2 ^ 900 * 2 := by
    have := abs_add_le (val x) (val y)
    linarith only [this, hx, hy]
  obtain ⟨fs, vs, es⟩ := op_add fx fy (hxy.trans (by linarith only [h9, h900]))
  set S := val (x + y)
  set V := val x + val y
  have hS : |S| ≤ 2 ^ 900 * 3 := by
    have := abs_le_of_sub es
    have h1 : (1 : ℝ) / 2 ^ 53 * |V| + 1 / 2 ^ 1000 ≤ 2 ^ 900 := by
      have h2 : 1 / 2 ^ 53 * |V| ≤ 1 / 2 ^ 53 * (2 ^ 900 * 2) :=
        mul_le_mul_of_nonneg_left hxy (by norm_num)
      have h3 : (1 : ℝ) / 2 ^ 53 * (2 ^ 900 * 2) + 1 / 2 ^ 1000 ≤ 2 ^ 900 := by norm_num
      linarith only [h2, h3]
    linarith only [this, hxy, h1]
  have hSx : |S - val x| ≤ 2 ^ 900 * 4 := by
    have := abs_sub S (val x)
    linarith only [this, hS, hx]
  obtain ⟨fz, vz, ez⟩ := op_sub fs fx (hSx.trans (by linarith only [h9, h900]))
  set Z := val (x + y - x)
  have hZ : |Z| ≤ 2 ^ 900 * 5 := by
    have := abs_le_of_sub ez
    have h1 : (1 : ℝ) / 2 ^ 53 * |S - val x| + 1 / 2 ^ 1000 ≤ 2 ^ 900 := by
      have h2 : 1 / 2 ^ 53 * |S - val x| ≤ 1 / 2 ^ 53 * (2 ^ 900 * 4) :=
        mul_le_mul_of_nonneg_left hSx (by norm_num)
      have h3 : (1 : ℝ) / 2 ^ 53 * (2 ^ 900 * 4) + 1 / 2 ^ 1000 ≤ 2 ^ 900 := by norm_num
      linarith only [h2, h3]
    linarith only [this, hSx, h1]
  have hyZ : |val y - Z| ≤ 2 ^ 900 * 6 := by
    have := abs_sub (val y) Z
    linarith only [this, hZ, hy]
  obtain ⟨fe, ve, ee⟩ := op_sub fy fz (hyZ.trans (by linarith only [h9, h900]))
  refine ⟨fs, fe, vs, ?_⟩
  show |S + val (y - (x + y - x)) - V| ≤ _ ∧ |val (y - (x + y - x))| ≤ _
  set E := val (y - (x + y - x))
  -- `δ1 = S - V`, `δ2 = Z - (S - x)`, `δ3 = E - (y - Z)`
  have d2 : |Z - (S - val x)| ≤ 1 / 2 ^ 53 * (|val y| + |S - V|) + 1 / 2 ^ 1000 := by
    have h1 : |S - val x| ≤ |val y| + |S - V| := by
      have e : S - val x = val y + (S - V) := by simp only [V]; ring
      rw [e]; exact abs_add_le _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [ez, h2]
  have d3 : |E - (val y - Z)| ≤ 1 / 2 ^ 53 * (|S - V| + |Z - (S - val x)|) + 1 / 2 ^ 1000 := by
    have h1 : |val y - Z| ≤ |S - V| + |Z - (S - val x)| := by
      have e : val y - Z = -((S - V) + (Z - (S - val x))) := by simp only [V]; ring
      rw [e, abs_neg]; exact abs_add_le _ _
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [ee, h2]
  have hy0 := abs_nonneg (val y)
  have hV0 := abs_nonneg V
  have h10 := abs_nonneg (S - V)
  have h20 := abs_nonneg (Z - (S - val x))
  constructor
  · have e : S + E - V = -(Z - (S - val x)) + (E - (val y - Z)) := by simp only [V]; ring
    rw [e]
    have h := abs_add_le (-(Z - (S - val x))) (E - (val y - Z))
    rw [abs_neg] at h
    linarith only [h, d2, d3, es, hy0, hV0, h10, h20]
  · have e : E = (E - (val y - Z)) - (S - V) - (Z - (S - val x)) := by simp only [V]; ring
    have h1 := abs_sub ((E - (val y - Z)) - (S - V)) (Z - (S - val x))
    have h2 := abs_sub (E - (val y - Z)) (S - V)
    rw [← e] at h1
    linarith only [h1, h2, d2, d3, es, hy0, hV0, h10, h20]

/-! ## Double-double products and sums

The specs take bounds `A`, `α` (`B`, `β`) on the magnitudes of the high and low parts. -/

private theorem le_of_mag {x X : ℝ} (h : |x| ≤ X) : 0 ≤ X := (abs_nonneg x).trans h

private theorem tiny_le (x : ℝ) (h : x ≤ 2 ^ 130) : x ≤ 2 ^ 900 :=
  h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))

/-- **A double-double times a binary64.** -/
theorem ddMulD_spec (nf : Bool) {a : Binary64 × Binary64} {b : Binary64} {A α B : ℝ}
    (fh : Fin64 a.1) (fl : Fin64 a.2) (fb : Fin64 b) (hA : |val a.1| ≤ A) (hα : |val a.2| ≤ α)
    (hB : |val b| ≤ B) (hA1 : A ≤ 2 ^ 64) (hα1 : α ≤ 2 ^ 64) (hB1 : B ≤ 2 ^ 64) :
    Fin64 (ddMulD nf a b).1 ∧ Fin64 (ddMulD nf a b).2 ∧
      |val (ddMulD nf a b).1 + val (ddMulD nf a b).2 - (val a.1 + val a.2) * val b| ≤
        (1 / 2 ^ 101 * A + 1 / 2 ^ 50 * α) * B + 1 / 2 ^ 280 ∧
      |val (ddMulD nf a b).2| ≤ (1 / 2 ^ 51 * A + 1 / 2 ^ 49 * α) * B + 1 / 2 ^ 280 ∧
      |val (ddMulD nf a b).1 - val a.1 * val b| ≤
        (1 / 2 ^ 50 * A + 2 * α) * B + 1 / 2 ^ 280 := by
  have A0 := le_of_mag hA
  have α0 := le_of_mag hα
  have B0 := le_of_mag hB
  have hab : |val a.1 * val b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) A0
  have hlb : |val a.2 * val b| ≤ α * B := by
    rw [abs_mul]; exact mul_le_mul hα hB (abs_nonneg _) α0
  have hAB : A * B ≤ 2 ^ 128 :=
    (mul_le_mul hA1 hB1 B0 (by positivity)).trans (by norm_num)
  have hαB : α * B ≤ 2 ^ 128 :=
    (mul_le_mul hα1 hB1 B0 (by positivity)).trans (by norm_num)
  have AB0 : 0 ≤ A * B := mul_nonneg A0 B0
  have αB0 : 0 ≤ α * B := mul_nonneg α0 B0
  obtain ⟨fp, fe, he⟩ := op_tp nf fh fb (hA.trans hA1) (hB.trans hB1)
  obtain ⟨-, vp, ep⟩ := op_mul fh fb
    (hab.trans (hAB.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  set p := a.1 * b
  set e := pdTP nf a.1 b p
  set P := val p
  have hev : |val e| ≤ 1 / 2 ^ 53 * (A * B) + 1 / 2 ^ 289 := by
    have h1 := abs_le_of_sub he
    have h2 : |val a.1 * val b - P| ≤ 1 / 2 ^ 53 * |val a.1 * val b| + 1 / 2 ^ 1000 := by
      rw [abs_sub_comm]; exact ep
    have h3 : (1 : ℝ) / 2 ^ 290 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 289 := by norm_num
    linarith only [h1, h2, h3, hab]
  have heb : |val e| ≤ 2 ^ 900 := by
    refine tiny_le _ (hev.trans ?_)
    have : (1 : ℝ) / 2 ^ 53 * 2 ^ 128 + 1 / 2 ^ 289 ≤ 2 ^ 130 := by norm_num
    linarith only [this, hAB]
  have hlb' : |val a.2 * val b| ≤ 2 ^ 900 := hlb.trans (tiny_le _ (hαB.trans (by norm_num)))
  obtain ⟨fq, hq⟩ := op_ma nf fl fb fe hlb' heb
  set q := pdMA nf a.2 b e
  have hqv : |val q| ≤ 101 / 100 * (α * B) + 1 / 2 ^ 52 * (A * B) + 1 / 2 ^ 287 := by
    have h1 := abs_le_of_sub hq
    have h2 := abs_add_le (val a.2 * val b) (val e)
    have h3 : (1 : ℝ) / 2 ^ 998 ≤ 1 / 2 ^ 300 := by norm_num
    linarith only [h1, h2, h3, hlb, hev, AB0, αB0, abs_nonneg (val a.2 * val b), abs_nonneg (val e)]
  have hPb : |P| ≤ 101 / 100 * (A * B) + 1 / 2 ^ 1000 := by
    have h1 := abs_le_of_sub ep
    linarith only [h1, hab, AB0]
  have big : ∀ x : ℝ, x ≤ 4 * 2 ^ 128 → x ≤ 2 ^ 900 := by
    intro x h; exact tiny_le _ (h.trans (by norm_num))
  have hPm : |P| ≤ 2 ^ 900 := by
    refine big _ (hPb.trans ?_)
    have : (1 : ℝ) / 2 ^ 1000 ≤ 2 ^ 128 := by norm_num
    linarith only [this, hAB]
  have hqm : |val q| ≤ 2 ^ 900 := by
    refine big _ (hqv.trans ?_)
    have : (1 : ℝ) / 2 ^ 287 ≤ 2 ^ 128 := by norm_num
    linarith only [this, hAB, hαB, AB0, αB0]
  obtain ⟨f1, f2, v1, herr, hlo⟩ := f2s_err fp fq hPm hqm
  have hPq : |P + val q| ≤ 102 / 100 * (A * B) + 102 / 100 * (α * B) + 1 / 2 ^ 286 := by
    have h1 := abs_add_le P (val q)
    have h2 : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 287 ≤ 1 / 2 ^ 286 := by norm_num
    linarith only [h1, hPb, hqv, h2, AB0, αB0]
  show Fin64 (f2s p q).1 ∧ Fin64 (f2s p q).2 ∧
    |val (f2s p q).1 + val (f2s p q).2 - (val a.1 + val a.2) * val b| ≤ _ ∧
    |val (f2s p q).2| ≤ _ ∧ |val (f2s p q).1 - val a.1 * val b| ≤ _
  refine ⟨f1, f2, ?_, ?_, ?_⟩
  · have e1 : val (f2s p q).1 + val (f2s p q).2 - (val a.1 + val a.2) * val b =
        (val (f2s p q).1 + val (f2s p q).2 - (P + val q)) +
          ((val e - (val a.1 * val b - P)) + (val q - (val a.2 * val b + val e))) := by ring
    rw [e1]
    have h1 := abs_add_le (val (f2s p q).1 + val (f2s p q).2 - (P + val q))
      ((val e - (val a.1 * val b - P)) + (val q - (val a.2 * val b + val e)))
    have h2 := abs_add_le (val e - (val a.1 * val b - P)) (val q - (val a.2 * val b + val e))
    have h3 := abs_add_le (val a.2 * val b) (val e)
    have h4 : (1 : ℝ) / 2 ^ 990 + 1 / 2 ^ 290 + 1 / 2 ^ 998 ≤ 1 / 2 ^ 289 := by norm_num
    linarith only [h1, h2, h3, h4, herr, hq, he, hqv, hPq, hlb, hev, AB0, αB0]
  · have h4 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 289 := by norm_num
    linarith only [hlo, hPq, hqv, h4, AB0, αB0]
  · have h1 := rerr (P + val q)
    rw [← v1] at h1
    have h2 := abs_sub_le (val (f2s p q).1) (P + val q) (val a.1 * val b)
    have h3 : |P + val q - val a.1 * val b| ≤ |val q| + |P - val a.1 * val b| := by
      have := abs_add_le (val q) (P - val a.1 * val b)
      rwa [show val q + (P - val a.1 * val b) = P + val q - val a.1 * val b by ring] at this
    have h4 : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 1000 + 1 / 2 ^ 286 ≤ 1 / 2 ^ 285 := by norm_num
    linarith only [h1, h2, h3, h4, ep, hab, hqv, hPq, AB0, αB0]

/-- **A double-double times a double-double.** -/
theorem ddMul_spec (nf : Bool) {a b : Binary64 × Binary64} {A α B β : ℝ}
    (fa : Fin64 a.1) (fal : Fin64 a.2) (fb : Fin64 b.1) (fbl : Fin64 b.2)
    (hA : |val a.1| ≤ A) (hα : |val a.2| ≤ α) (hB : |val b.1| ≤ B) (hβ : |val b.2| ≤ β)
    (hA1 : A ≤ 2 ^ 64) (hα1 : α ≤ 2 ^ 64) (hB1 : B ≤ 2 ^ 64) (hβ1 : β ≤ 2 ^ 64) :
    Fin64 (ddMul nf a b).1 ∧ Fin64 (ddMul nf a b).2 ∧
      |val (ddMul nf a b).1 + val (ddMul nf a b).2 -
          (val a.1 + val a.2) * (val b.1 + val b.2)| ≤
        1 / 2 ^ 101 * (A * B) + 1 / 2 ^ 50 * (A * β + α * B) + α * β + 1 / 2 ^ 280 ∧
      |val (ddMul nf a b).2| ≤
        1 / 2 ^ 51 * (A * B) + 1 / 2 ^ 49 * (A * β + α * B) + 1 / 2 ^ 280 ∧
      |val (ddMul nf a b).1 - val a.1 * val b.1| ≤
        1 / 2 ^ 50 * (A * B) + 2 * (A * β + α * B) + 1 / 2 ^ 280 := by
  have A0 := le_of_mag hA
  have α0 := le_of_mag hα
  have B0 := le_of_mag hB
  have β0 := le_of_mag hβ
  have prod : ∀ {x y X Y : ℝ}, |x| ≤ X → |y| ≤ Y → X ≤ 2 ^ 64 → Y ≤ 2 ^ 64 →
      |x * y| ≤ X * Y ∧ X * Y ≤ 2 ^ 128 ∧ 0 ≤ X * Y := by
    intro x y X Y hx hy hX hY
    have X0 := le_of_mag hx
    have Y0 := le_of_mag hy
    refine ⟨?_, (mul_le_mul hX hY Y0 (by positivity)).trans (by norm_num), mul_nonneg X0 Y0⟩
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) X0
  obtain ⟨hab, hAB, AB0⟩ := prod hA hB hA1 hB1
  obtain ⟨hlb, hαB, αB0⟩ := prod hα hB hα1 hB1
  obtain ⟨hal, hAβ, Aβ0⟩ := prod hA hβ hA1 hβ1
  obtain ⟨hll, hαβ, αβ0⟩ := prod hα hβ hα1 hβ1
  have big : ∀ x : ℝ, x ≤ 2 ^ 130 → x ≤ 2 ^ 900 := tiny_le
  have b128 : (2 : ℝ) ^ 128 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fp, fe, he⟩ := op_tp nf fa fb (hA.trans hA1) (hB.trans hB1)
  obtain ⟨-, vp, ep⟩ := op_mul fa fb
    (hab.trans (hAB.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  obtain ⟨ft, vt, et⟩ := op_mul fal fb
    (hlb.trans (hαB.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))))
  set p := a.1 * b.1
  set e := pdTP nf a.1 b.1 p
  set t := a.2 * b.1
  set P := val p
  have htv : |val t| ≤ 101 / 100 * (α * B) + 1 / 2 ^ 1000 := by
    have h1 := abs_le_of_sub et
    linarith only [h1, hlb, αB0]
  have htm : |val t| ≤ 2 ^ 900 := by
    refine big _ (htv.trans ?_)
    have : (101 : ℝ) / 100 * 2 ^ 128 + 1 / 2 ^ 1000 ≤ 2 ^ 130 := by norm_num
    linarith only [this, hαB]
  obtain ⟨fs, hs⟩ := op_ma nf fa fbl ft (hal.trans (hAβ.trans b128)) htm
  set sm := pdMA nf a.1 b.2 t
  have hev : |val e| ≤ 1 / 2 ^ 53 * (A * B) + 1 / 2 ^ 289 := by
    have h1 := abs_le_of_sub he
    have h2 : |val a.1 * val b.1 - P| ≤ 1 / 2 ^ 53 * |val a.1 * val b.1| + 1 / 2 ^ 1000 := by
      rw [abs_sub_comm]; exact ep
    have h3 : (1 : ℝ) / 2 ^ 290 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 289 := by norm_num
    linarith only [h1, h2, h3, hab]
  have hsv : |val sm| ≤ 102 / 100 * (A * β) + 102 / 100 * (α * B) + 1 / 2 ^ 900 := by
    have h1 := abs_le_of_sub hs
    have h2 := abs_add_le (val a.1 * val b.2) (val t)
    have h3 : (1 : ℝ) / 2 ^ 998 + 1 / 2 ^ 1000 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 900 := by norm_num
    linarith only [h1, h2, h3, hal, htv, Aβ0, αB0, abs_nonneg (val a.1 * val b.2),
      abs_nonneg (val t)]
  have hes : |val e + val sm| ≤
      1 / 2 ^ 53 * (A * B) + 103 / 100 * (A * β + α * B) + 1 / 2 ^ 288 := by
    have h1 := abs_add_le (val e) (val sm)
    have h2 : (1 : ℝ) / 2 ^ 289 + 1 / 2 ^ 900 ≤ 1 / 2 ^ 288 := by norm_num
    linarith only [h1, hev, hsv, h2, Aβ0, αB0]
  have hesm : |val e + val sm| ≤ 2 ^ 1000 := by
    refine hes.trans ?_
    have : (1 : ℝ) / 2 ^ 53 * 2 ^ 128 + 103 / 100 * (2 ^ 128 + 2 ^ 128) + 1 / 2 ^ 288 ≤
        2 ^ 130 := by norm_num
    have h2 : (2 : ℝ) ^ 130 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    linarith only [this, h2, hAB, hAβ, hαB]
  obtain ⟨fq, vq, eq⟩ := op_add fe fs hesm
  set q := e + sm
  have hqv : |val q| ≤ 1 / 2 ^ 52 * (A * B) + 104 / 100 * (A * β + α * B) + 1 / 2 ^ 286 := by
    have h1 := abs_le_of_sub eq
    have h2 : (1 : ℝ) / 2 ^ 288 + 1 / 2 ^ 288 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 286 := by norm_num
    linarith only [h1, hes, h2, AB0, Aβ0, αB0]
  have hPb : |P| ≤ 101 / 100 * (A * B) + 1 / 2 ^ 1000 := by
    have h1 := abs_le_of_sub ep
    linarith only [h1, hab, AB0]
  have hPm : |P| ≤ 2 ^ 900 := by
    refine big _ (hPb.trans ?_)
    have : (101 : ℝ) / 100 * 2 ^ 128 + 1 / 2 ^ 1000 ≤ 2 ^ 130 := by norm_num
    linarith only [this, hAB]
  have hqm : |val q| ≤ 2 ^ 900 := by
    refine big _ (hqv.trans ?_)
    have : (1 : ℝ) / 2 ^ 52 * 2 ^ 128 + 104 / 100 * (2 ^ 128 + 2 ^ 128) + 1 / 2 ^ 286 ≤
        2 ^ 130 := by norm_num
    linarith only [this, hAB, hAβ, hαB]
  obtain ⟨f1, f2, v1, herr, hlo⟩ := f2s_err fp fq hPm hqm
  have hPq : |P + val q| ≤
      102 / 100 * (A * B) + 104 / 100 * (A * β + α * B) + 1 / 2 ^ 285 := by
    have h1 := abs_add_le P (val q)
    have h2 : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 286 ≤ 1 / 2 ^ 285 := by norm_num
    linarith only [h1, hPb, hqv, h2, AB0, Aβ0, αB0]
  show Fin64 (f2s p q).1 ∧ Fin64 (f2s p q).2 ∧
    |val (f2s p q).1 + val (f2s p q).2 - (val a.1 + val a.2) * (val b.1 + val b.2)| ≤ _ ∧
    |val (f2s p q).2| ≤ _ ∧ |val (f2s p q).1 - val a.1 * val b.1| ≤ _
  refine ⟨f1, f2, ?_, ?_, ?_⟩
  · have e1 : val (f2s p q).1 + val (f2s p q).2 - (val a.1 + val a.2) * (val b.1 + val b.2) =
        (val (f2s p q).1 + val (f2s p q).2 - (P + val q)) +
          ((val q - (val e + val sm)) + (val sm - (val a.1 * val b.2 + val t)) +
            (val t - val a.2 * val b.1) + (val e - (val a.1 * val b.1 - P)) -
            val a.2 * val b.2) := by ring
    rw [e1]
    have h1 := abs_add_le (val (f2s p q).1 + val (f2s p q).2 - (P + val q))
      ((val q - (val e + val sm)) + (val sm - (val a.1 * val b.2 + val t)) +
        (val t - val a.2 * val b.1) + (val e - (val a.1 * val b.1 - P)) - val a.2 * val b.2)
    have h2 := abs_sub ((val q - (val e + val sm)) + (val sm - (val a.1 * val b.2 + val t)) +
        (val t - val a.2 * val b.1) + (val e - (val a.1 * val b.1 - P))) (val a.2 * val b.2)
    have h3 := Mathri.F64.abs_add4 (val q - (val e + val sm))
      (val sm - (val a.1 * val b.2 + val t)) (val t - val a.2 * val b.1)
      (val e - (val a.1 * val b.1 - P))
    have h4 := abs_add_le (val a.1 * val b.2) (val t)
    have h5 : (1 : ℝ) / 2 ^ 990 + 1 / 2 ^ 290 + 1 / 2 ^ 1000 + 1 / 2 ^ 998 + 1 / 2 ^ 1000 +
        1 / 2 ^ 284 ≤ 1 / 2 ^ 281 := by norm_num
    linarith only [h1, h2, h3, h4, h5, herr, eq, hs, et, he, hll, hPq, hqv, hes, hal, htv, hlb,
      AB0, Aβ0, αB0, αβ0]
  · have h4 : (1 : ℝ) / 2 ^ 990 ≤ 1 / 2 ^ 284 := by norm_num
    linarith only [hlo, hPq, hqv, h4, AB0, Aβ0, αB0]
  · have h1 := rerr (P + val q)
    rw [← v1] at h1
    have h2 := abs_sub_le (val (f2s p q).1) (P + val q) (val a.1 * val b.1)
    have h3 : |P + val q - val a.1 * val b.1| ≤ |val q| + |P - val a.1 * val b.1| := by
      have := abs_add_le (val q) (P - val a.1 * val b.1)
      rwa [show val q + (P - val a.1 * val b.1) = P + val q - val a.1 * val b.1 by ring] at this
    have h4 : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 1000 + 1 / 2 ^ 285 ≤ 1 / 2 ^ 284 := by norm_num
    linarith only [h1, h2, h3, h4, ep, hab, hqv, hPq, AB0, Aβ0, αB0]

/-- The sum `s1 + w`, `w = fl(s2 + l)` with `l` near `a.2 + b.2`: the common part of the sums. -/
private theorem sum_core {s1 s2 l : Binary64} {A α B β X : ℝ} (f1 : Fin64 s1) (f2 : Fin64 s2)
    (fl : Fin64 l) (hX : val s1 = Model.roundAt fmt X) (hXs : val s1 + val s2 = X)
    (hXA : |X| ≤ A + B) (hA1 : A ≤ 2 ^ 400) (hB1 : B ≤ 2 ^ 400) (hα1 : α ≤ 2 ^ 400)
    (hβ1 : β ≤ 2 ^ 400) (α0 : 0 ≤ α) (β0 : 0 ≤ β) {L : ℝ} (hL : |L| ≤ α + β)
    (hl : |val l - L| ≤ 1 / 2 ^ 53 * (α + β) + 1 / 2 ^ 1000) :
    Fin64 (f2s s1 (s2 + l)).1 ∧ Fin64 (f2s s1 (s2 + l)).2 ∧
      |val (f2s s1 (s2 + l)).1 + val (f2s s1 (s2 + l)).2 - (X + L)| ≤
        1 / 2 ^ 102 * (A + B) + 1 / 2 ^ 50 * (α + β) + 1 / 2 ^ 280 ∧
      |val (f2s s1 (s2 + l)).2| ≤
        1 / 2 ^ 51 * (A + B) + 1 / 2 ^ 50 * (α + β) + 1 / 2 ^ 280 ∧
      |val (f2s s1 (s2 + l)).1 - X| ≤
        1 / 2 ^ 50 * (A + B) + 2 * (α + β) + 1 / 2 ^ 280 := by
  have AB0 : 0 ≤ A + B := le_of_mag hXA
  have big : ∀ x : ℝ, x ≤ 2 ^ 403 → x ≤ 2 ^ 900 := fun x h =>
    h.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))
  have hsz : (2 : ℝ) ^ 400 + 2 ^ 400 + 2 ^ 400 + 2 ^ 400 ≤ 2 ^ 402 := by norm_num
  have hs1 : |val s1| ≤ 101 / 100 * (A + B) + 1 / 2 ^ 1000 := by
    have h1 := rerr X
    rw [← hX] at h1
    have h2 := abs_le_of_sub h1
    linarith only [h2, hXA, AB0]
  have hs2 : |val s2| ≤ 1 / 2 ^ 53 * (A + B) + 1 / 2 ^ 1000 := by
    have h1 := rerr X
    rw [← hX, show val s1 - X = -val s2 by linarith only [hXs], abs_neg] at h1
    linarith only [h1, hXA]
  have hlv : |val l| ≤ 101 / 100 * (α + β) + 1 / 2 ^ 1000 := by
    have h1 := abs_le_of_sub hl
    linarith only [h1, hL, α0, β0]
  have h9 : (1 : ℝ) / 2 ^ 1000 ≤ 2 ^ 400 := by norm_num
  have hsl : |val s2 + val l| ≤
      1 / 2 ^ 53 * (A + B) + 101 / 100 * (α + β) + 1 / 2 ^ 999 := by
    have h1 := abs_add_le (val s2) (val l)
    have h2 : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 1000 = 1 / 2 ^ 999 := by norm_num
    linarith only [h1, h2, hs2, hlv]
  have hslm : |val s2 + val l| ≤ 2 ^ 1000 := by
    have h2 : (2 : ℝ) ^ 403 ≤ 2 ^ 1000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
    have h3 : (1 : ℝ) / 2 ^ 53 * (2 ^ 400 + 2 ^ 400) + 101 / 100 * (2 ^ 400 + 2 ^ 400) +
        1 / 2 ^ 999 ≤ 2 ^ 403 := by norm_num
    linarith only [hsl, h2, h3, hA1, hB1, hα1, hβ1]
  obtain ⟨fw', vw, ew⟩ := op_add f2 fl hslm
  set w := s2 + l
  have hwv : |val w| ≤ 1 / 2 ^ 52 * (A + B) + 102 / 100 * (α + β) + 1 / 2 ^ 997 := by
    have h1 := abs_le_of_sub ew
    have h2 : (1 : ℝ) / 2 ^ 999 + 1 / 2 ^ 999 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 997 := by norm_num
    linarith only [h1, h2, hsl, AB0, α0, β0]
  have hm1 : |val s1| ≤ 2 ^ 900 := by
    refine big _ (hs1.trans ?_)
    have h3 : (101 : ℝ) / 100 * (2 ^ 400 + 2 ^ 400) + 1 / 2 ^ 1000 ≤ 2 ^ 403 := by norm_num
    linarith only [h3, hA1, hB1]
  have hmw : |val w| ≤ 2 ^ 900 := by
    refine big _ (hwv.trans ?_)
    have h3 : (1 : ℝ) / 2 ^ 52 * (2 ^ 400 + 2 ^ 400) + 102 / 100 * (2 ^ 400 + 2 ^ 400) +
        1 / 2 ^ 997 ≤ 2 ^ 403 := by norm_num
    linarith only [h3, hA1, hB1, hα1, hβ1]
  obtain ⟨g1, g2, v1, herr, hlo⟩ := f2s_err f1 fw' hm1 hmw
  have hsw : |val s1 + val w| ≤
      102 / 100 * (A + B) + 102 / 100 * (α + β) + 1 / 2 ^ 996 := by
    have h1 := abs_add_le (val s1) (val w)
    have h2 : (1 : ℝ) / 2 ^ 997 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 996 := by norm_num
    linarith only [h1, h2, hs1, hwv, AB0, α0, β0]
  refine ⟨g1, g2, ?_, ?_, ?_⟩
  · have e1 : val (f2s s1 w).1 + val (f2s s1 w).2 - (X + L) =
        (val (f2s s1 w).1 + val (f2s s1 w).2 - (val s1 + val w)) +
          ((val w - (val s2 + val l)) + (val l - L)) := by rw [← hXs]; ring
    rw [e1]
    have h1 := abs_add_le (val (f2s s1 w).1 + val (f2s s1 w).2 - (val s1 + val w))
      ((val w - (val s2 + val l)) + (val l - L))
    have h2 := abs_add_le (val w - (val s2 + val l)) (val l - L)
    have h5 : (1 : ℝ) / 2 ^ 990 + 1 / 2 ^ 999 + 1 / 2 ^ 999 + 1 / 2 ^ 999 + 1 / 2 ^ 996 ≤
        1 / 2 ^ 280 := by norm_num
    linarith only [h1, h2, h5, herr, ew, hl, hsw, hwv, hsl, AB0, α0, β0]
  · have h4 : (1 : ℝ) / 2 ^ 990 + 1 / 2 ^ 997 + 1 / 2 ^ 998 ≤ 1 / 2 ^ 280 := by norm_num
    linarith only [hlo, hsw, hwv, h4, AB0, α0, β0]
  · have h1 := rerr (val s1 + val w)
    rw [← v1] at h1
    have h2 := abs_sub_le (val (f2s s1 w).1) (val s1 + val w) X
    have h3 : |val s1 + val w - X| ≤ |val w| + |val s2| := by
      have := abs_sub (val w) (val s2)
      rwa [show val w - val s2 = val s1 + val w - X by rw [← hXs]; ring] at this
    have h4 : (1 : ℝ) / 2 ^ 1000 + 1 / 2 ^ 997 + 1 / 2 ^ 998 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 280 := by
      norm_num
    linarith only [h1, h2, h3, h4, hsw, hwv, hs2, AB0, α0, β0]

/-- **The sum of two double-doubles.** -/
theorem ddAdd_spec {a b : Binary64 × Binary64} {A α B β : ℝ}
    (fa : Fin64 a.1) (fal : Fin64 a.2) (fb : Fin64 b.1) (fbl : Fin64 b.2)
    (hA : |val a.1| ≤ A) (hα : |val a.2| ≤ α) (hB : |val b.1| ≤ B) (hβ : |val b.2| ≤ β)
    (hA1 : A ≤ 2 ^ 400) (hα1 : α ≤ 2 ^ 400) (hB1 : B ≤ 2 ^ 400) (hβ1 : β ≤ 2 ^ 400) :
    Fin64 (ddAdd a b).1 ∧ Fin64 (ddAdd a b).2 ∧
      |val (ddAdd a b).1 + val (ddAdd a b).2 - ((val a.1 + val a.2) + (val b.1 + val b.2))| ≤
        1 / 2 ^ 102 * (A + B) + 1 / 2 ^ 50 * (α + β) + 1 / 2 ^ 280 ∧
      |val (ddAdd a b).2| ≤ 1 / 2 ^ 51 * (A + B) + 1 / 2 ^ 50 * (α + β) + 1 / 2 ^ 280 ∧
      |val (ddAdd a b).1 - (val a.1 + val b.1)| ≤
        1 / 2 ^ 50 * (A + B) + 2 * (α + β) + 1 / 2 ^ 280 := by
  have big : (2 : ℝ) ^ 400 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g1, g2, v1, hx⟩ := t2s_spec fa fb ((hA.trans hA1).trans big) ((hB.trans hB1).trans big)
  have α0 := le_of_mag hα
  have β0 := le_of_mag hβ
  have hl : |val a.2 + val b.2| ≤ α + β := (abs_add_le _ _).trans (add_le_add hα hβ)
  have h2 : (2 : ℝ) ^ 400 + 2 ^ 400 ≤ 2 ^ 1000 := by norm_num
  obtain ⟨fl, -, el⟩ := op_add fal fbl (hl.trans (by linarith only [h2, hα1, hβ1]))
  have el' : |val (a.2 + b.2) - (val a.2 + val b.2)| ≤
      1 / 2 ^ 53 * (α + β) + 1 / 2 ^ 1000 := by
    have := mul_le_mul_of_nonneg_left hl (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [this, el]
  have hX : |val a.1 + val b.1| ≤ A + B := (abs_add_le _ _).trans (add_le_add hA hB)
  rw [show val a.1 + val a.2 + (val b.1 + val b.2) =
    val a.1 + val b.1 + (val a.2 + val b.2) by ring]
  exact sum_core g1 g2 fl v1 hx hX hA1 hB1 hα1 hβ1 α0 β0 hl el'

/-- **A double-double plus a binary64.** -/
theorem ddAddD_spec {a : Binary64 × Binary64} {b : Binary64} {A α B : ℝ}
    (fa : Fin64 a.1) (fal : Fin64 a.2) (fb : Fin64 b) (hA : |val a.1| ≤ A) (hα : |val a.2| ≤ α)
    (hB : |val b| ≤ B) (hA1 : A ≤ 2 ^ 400) (hα1 : α ≤ 2 ^ 400) (hB1 : B ≤ 2 ^ 400) :
    Fin64 (ddAddD a b).1 ∧ Fin64 (ddAddD a b).2 ∧
      |val (ddAddD a b).1 + val (ddAddD a b).2 - ((val a.1 + val a.2) + val b)| ≤
        1 / 2 ^ 102 * (A + B) + 1 / 2 ^ 50 * α + 1 / 2 ^ 280 ∧
      |val (ddAddD a b).2| ≤ 1 / 2 ^ 51 * (A + B) + 1 / 2 ^ 50 * α + 1 / 2 ^ 280 ∧
      |val (ddAddD a b).1 - (val a.1 + val b)| ≤
        1 / 2 ^ 50 * (A + B) + 2 * α + 1 / 2 ^ 280 := by
  have big : (2 : ℝ) ^ 400 ≤ 2 ^ 900 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨g1, g2, v1, hx⟩ := t2s_spec fa fb ((hA.trans hA1).trans big) ((hB.trans hB1).trans big)
  have α0 := le_of_mag hα
  have hX : |val a.1 + val b| ≤ A + B := (abs_add_le _ _).trans (add_le_add hA hB)
  have el : |val a.2 - val a.2| ≤ 1 / 2 ^ 53 * (α + 0) + 1 / 2 ^ 1000 := by
    rw [sub_self, abs_zero]; positivity
  have h := sum_core (β := 0) g1 g2 fal v1 hx hX hA1 hB1 hα1 (by positivity) α0 le_rfl
    (L := val a.2) (by rwa [add_zero]) el
  rw [add_zero] at h
  rw [show val a.1 + val a.2 + val b = val a.1 + val b + val a.2 by ring]
  exact h

/-- Fast2Sum is exact when the first is the larger. -/
theorem f2s_exact {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2 ^ 60)
    (hab : |val b| ≤ |val a|) (ha0 : 1 / 2 ^ 1000 ≤ |val a|) :
    Fin64 (f2s a b).1 ∧ Fin64 (f2s a b).2 ∧
      val (f2s a b).1 = Model.roundAt fmt (val a + val b) ∧
      val (f2s a b).1 + val (f2s a b).2 = val a + val b := by
  obtain ⟨fs, vs, fe, ve⟩ := Mathri.Tgamma.tg_f2s fa fb ha hab ha0
  have big : (2 : ℝ) ^ 60 * 8 ≤ 2 ^ 1000 := by norm_num
  have hs : |val (a + b)| ≤ 2 ^ 62 := by
    have h1 := Mathri.F64.rerr (val a + val b)
    rw [← vs] at h1
    have h2 := abs_le_of_sub h1
    have h3 := abs_add_le (val a) (val b)
    have h4 : |val a + val b| ≤ 2 ^ 61 := by
      have : (2 : ℝ) ^ 61 = 2 ^ 60 + 2 ^ 60 := by norm_num
      linarith only [h3, hab, ha, this]
    have h5 : (1 : ℝ) / 2 ^ 53 * 2 ^ 61 + 1 / 2 ^ 1000 + 2 ^ 61 ≤ 2 ^ 62 := by norm_num
    have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    linarith only [h2, h4, h5, h6]
  have hg : OnGrid (val a - val (a + b)) := by
    rw [vs]
    exact f2s_first_onGrid .nearest (onGrid_val fa) (onGrid_val fb) hab
      (le_trans (by norm_num) ha0)
  have hg' : OnGrid (val (a + b) - val a) := by
    obtain ⟨m, e, h, hm, he⟩ := hg
    exact ⟨-m, e, by push_cast; linear_combination -h, by rwa [abs_neg], he⟩
  have hsa : |val (a + b) - val a| ≤ 2 ^ 1000 := by
    have h1 := abs_sub (val (a + b)) (val a)
    have h2 : (2 : ℝ) ^ 62 + 2 ^ 60 ≤ 2 ^ 1000 := by norm_num
    linarith only [h1, h2, hs, ha]
  obtain ⟨fd, vd, -⟩ := op_sub fs fa hsa
  rw [roundAt_of_onGrid hg'] at vd
  have hbd : |val b - val (a + b - a)| ≤ 2 ^ 1000 := by
    rw [vd]
    have h1 := abs_sub (val b) (val (a + b) - val a)
    have h2 := abs_sub (val (a + b)) (val a)
    have h3 : (2 : ℝ) ^ 62 + 2 ^ 60 + 2 ^ 60 ≤ 2 ^ 1000 := by norm_num
    linarith only [h1, h2, h3, hs, ha, hab]
  obtain ⟨ft, vt, -⟩ := op_sub fb fd hbd
  refine ⟨fs, ft, vs, ?_⟩
  change val (a + b) + val (b - (a + b - a)) = _
  have e : val (b - (a + b - a)) = val (a - (a + b) + b) := by
    rw [vt, vd, add_val fe]
    have fa' := sub_fin fa fs (by
      have h1 := abs_sub (val a) (val (a + b))
      have h2 : (2 : ℝ) ^ 62 + 2 ^ 60 ≤ 2 ^ (1023 : ℤ) := by norm_num
      linarith only [h1, h2, hs, ha])
    rw [sub_exact fa' hg]
    congr 1; ring
  rw [e, ve]; ring

end Mathri.Lgamma
