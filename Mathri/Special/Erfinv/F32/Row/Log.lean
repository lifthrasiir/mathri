/-
The binary32 `log2` of the programs of `erf⁻¹` on the table (`lg2`, the binary64 arithmetic of `powf`'s
logarithm) in any rounding mode `m`: within `(3·u + 2^-53)·|log2 x| + 16η` of `log2 x` away from `1`
(`lg2_spec`), from the promise of its tail (`Mathri.Log2.L2TailOKM`, `lgTail_ok`).
-/
module

public import Mathri.Special.Erfinv.F32.Row.Fn
public import Mathri.Log2.F32.AnyMode.Kernel
import Mathri.Log2.F32.Kernel
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Special.Erfinv.F32.Row

open Mathri.IR (Mode)
open Mathri.F64 FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem cast_le {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ c := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

/-- The unit roundoff as a literal (`linarith` does not see through `Mathri.F64.u`). -/
local notation "v53" => (1 / 9007199254740992 : ℝ)

/-- A product of two results at most `2`, within `9·v53`. -/
private theorem mul2 (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2)
    (hb : |val b| ≤ 2) : Fin64 (mul64M m a b) ∧ |val (mul64M m a b) - val a * val b| ≤ 9 * v53 := by
  obtain ⟨f, e, -⟩ := rm_mul m fa fb ha hb (by norm_num)
  rw [u_eq] at e
  change Fin64 (mul64M m a b) at f
  change |val (mul64M m a b) - val a * val b| ≤ _ at e
  have hp : |val a * val b| ≤ 4 := by
    rw [abs_mul]; exact (mul_le_mul ha hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 2 * v53 by norm_num)
  have hη : 2 * η ≤ v53 := by
    have := η_le; linarith only [this, (by norm_num : (2 : ℝ) * (1 / 2 ^ 200) ≤ 1 / 2 ^ 53)]
  exact ⟨f, by linarith only [e, this, hη]⟩

/-- A sum of two results, at most `2`, within `9·v53`. -/
private theorem add2 (m : Mode) {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b) (ha : |val a| ≤ 2)
    (hb : |val b| ≤ 2) : Fin64 (add64M m a b) ∧ |val (add64M m a b) - (val a + val b)| ≤ 9 * v53 := by
  obtain ⟨f, e, -⟩ := rm_add m fa fb ha hb (by norm_num)
  rw [u_eq] at e
  change Fin64 (add64M m a b) at f
  change |val (add64M m a b) - (val a + val b)| ≤ _ at e
  have hp : |val a + val b| ≤ 4 := (abs_add_le _ _).trans (by linarith only [ha, hb])
  have := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ 2 * v53 by norm_num)
  have hη : 2 * η ≤ v53 := by
    have := η_le; linarith only [this, (by norm_num : (2 : ℝ) * (1 / 2 ^ 200) ≤ 1 / 2 ^ 53)]
  exact ⟨f, by linarith only [e, this, hη]⟩

/-- `c + w·d` for a small `w`: within `19·v53` of the real, and at most `2`. -/
private theorem lin (m : Mode) {w c d : Binary64} {C D : ℝ} (fw : Fin64 w) (fc : Fin64 c) (fd : Fin64 d)
    (hw : |val w| ≤ 1 / 256) (hc : |val c - C| ≤ 40 * v53) (hd : |val d - D| ≤ 40 * v53) (hC : |C| ≤ 3 / 2)
    (hD : |D| ≤ 3 / 2) :
    Fin64 (add64M m c (mul64M m w d)) ∧ |val (add64M m c (mul64M m w d)) - (C + val w * D)| ≤ 60 * v53 := by
  have u1 : v53 ≤ 1 / 2 ^ 50 := by norm_num
  have hc2 : |val c| ≤ 8 / 5 := by
    have := abs_le_of_sub hc; linarith only [this, hC, u1]
  have hd2 : |val d| ≤ 8 / 5 := by
    have := abs_le_of_sub hd; linarith only [this, hD, u1]
  obtain ⟨fm, em⟩ := mul2 m fw fd (hw.trans (by norm_num)) (hd2.trans (by norm_num))
  have hwd : |val w * val d| ≤ 1 / 100 := by
    rw [abs_mul]; exact (mul_le_mul hw hd2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hm : |val (mul64M m w d)| ≤ 2 := by
    have := abs_le_of_sub em; linarith only [this, hwd, u1]
  obtain ⟨fa, ea⟩ := add2 m fc fm (hc2.trans (by norm_num)) hm
  refine ⟨fa, ?_⟩
  have hwD : |val w * val d - val w * D| ≤ 40 * v53 / 256 := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul hw hd (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  have h1 := abs_sub_le (val (add64M m c (mul64M m w d))) (val c + val (mul64M m w d)) (C + val w * D)
  have h2 : |val c + val (mul64M m w d) - (C + val w * D)| ≤ 40 * v53 + (9 * v53 + 40 * v53 / 256) := by
    rw [show val c + val (mul64M m w d) - (C + val w * D) = (val c - C) +
      ((val (mul64M m w d) - val w * val d) + (val w * val d - val w * D)) by ring]
    exact (abs_add_le _ _).trans (add_le_add hc ((abs_add_le _ _).trans (add_le_add em hwD)))
  have u0 : (0 : ℝ) ≤ v53 := by norm_num
  linarith only [h1, h2, ea, u0]

/-- `c + w·d` at the top of Horner's scheme: within `4·v53`, from `d` within `100·v53`. -/
private theorem top (m : Mode) {w c d : Binary64} {C D : ℝ} (fw : Fin64 w) (fc : Fin64 c) (fd : Fin64 d)
    (hw : |val w| ≤ 1 / 256) (hc : val c = C) (hd : |val d - D| ≤ 100 * v53) (hC : |C| ≤ 3 / 2)
    (hD : |D| ≤ 3 / 2) : Fin64 (add64M m c (mul64M m w d)) ∧
      |val (add64M m c (mul64M m w d)) - (C + val w * D)| ≤ 4 * v53 ∧
          |val (add64M m c (mul64M m w d))| ≤ 8 / 5 := by
  have u1 : v53 ≤ 1 / 2 ^ 50 := by norm_num
  have u0 : (0 : ℝ) ≤ v53 := by norm_num
  have hc2 : |val c| ≤ 3 / 2 := by rw [hc]; exact hC
  have hd2 : |val d| ≤ 8 / 5 := by
    have := abs_le_of_sub hd; linarith only [this, hD, u1]
  have hη : η ≤ v53 / 1000 := by
    have := η_le; linarith only [this, (by norm_num : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 53 / 1000)]
  have hwd : |val w * val d| ≤ 1 / 160 := by
    rw [abs_mul]; exact (mul_le_mul hw hd2 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨fm, em, -⟩ := rm_mul m fw fd hw hd2 (by norm_num)
  rw [u_eq] at em
  change Fin64 (mul64M m w d) at fm
  change |val (mul64M m w d) - val w * val d| ≤ _ at em
  have em' : |val (mul64M m w d) - val w * val d| ≤ v53 / 50 := by
    have := mul_le_mul_of_nonneg_left hwd (show (0 : ℝ) ≤ 2 * v53 by norm_num)
    linarith only [em, this, hη, u0]
  have hm : |val (mul64M m w d)| ≤ 1 / 150 := by
    have := abs_le_of_sub em'; linarith only [this, hwd, u1]
  obtain ⟨fa, ea, -⟩ := rm_add m fc fm hc2 hm (by norm_num)
  rw [u_eq] at ea
  change Fin64 (add64M m c (mul64M m w d)) at fa
  change |val (add64M m c (mul64M m w d)) - (val c + val (mul64M m w d))| ≤ _ at ea
  have hs : |val c + val (mul64M m w d)| ≤ 151 / 100 := (abs_add_le _ _).trans (by linarith only [hc2, hm])
  have ea' : |val (add64M m c (mul64M m w d)) - (val c + val (mul64M m w d))| ≤ 31 / 10 * v53 := by
    have := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 2 * v53 by norm_num)
    linarith only [ea, this, hη, u0]
  have hwD : |val w * val d - val w * D| ≤ 100 * v53 / 256 := by
    rw [← mul_sub, abs_mul]
    exact (mul_le_mul hw hd (abs_nonneg _) (by norm_num)).trans (le_of_eq (by ring))
  have e4 : |val (add64M m c (mul64M m w d)) - (C + val w * D)| ≤ 4 * v53 := by
    have h1 := abs_sub_le (val (add64M m c (mul64M m w d))) (val c + val (mul64M m w d)) (C + val w * D)
    have h2 : |val c + val (mul64M m w d) - (C + val w * D)| ≤ v53 / 50 + 100 * v53 / 256 := by
      rw [hc, show C + val (mul64M m w d) - (C + val w * D) =
        (val (mul64M m w d) - val w * val d) + (val w * val d - val w * D) by ring]
      exact (abs_add_le _ _).trans (add_le_add em' hwD)
    linarith only [h1, h2, ea', u0]
  refine ⟨fa, e4, ?_⟩
  have := abs_le_of_sub ea'
  linarith only [this, hs, u1]

/-- **The tail of the logarithm in any mode**: within `2^-50·|w| + 4η` of `log2 (1 + w)`, before the
last rounding. -/
theorem lgTail_ok (m : Mode) : Log2.L2TailOKM (lgTail m) (1 / 2 ^ 50) := by
  intro w ll hwf hw hlf hll
  have hL := Log2.F32.Inst.inst
  have hdec := hL.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  obtain ⟨f5, v5⟩ := of_decodes d5
  obtain ⟨f6, v6⟩ := of_decodes d6
  obtain ⟨f7, v7⟩ := of_decodes d7
  obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hL.bnd
  have r1 := cast_le hc1; have r2 := cast_le hc2; have r3 := cast_le hc3
  have r4 := cast_le hc4; have r5 := cast_le hc5; have r6 := cast_le hc6; have r7 := cast_le hc7
  push_cast at r1 r2 r3 r4 r5 r6 r7
  have happ := Log2.l2Approx (Log2.l2PolyOK_spec hL.poly) hw
  have u1 : v53 ≤ 1 / 2 ^ 50 := by norm_num
  have u0 : (0 : ℝ) ≤ v53 := by norm_num
  have z : ∀ {x : Binary64} {X : ℝ}, val x = X → |val x - X| ≤ 40 * v53 := fun h => by
    rw [h, sub_self, abs_zero]; positivity
  have s1 : |val (f64w Log2.F32.Inst.W.wC1)| ≤ 1443 / 1000 := by rw [v1]; push_cast; exact r1
  have s2 : |val (f64w Log2.F32.Inst.W.wC2)| ≤ 73 / 100 := by rw [v2]; push_cast; exact r2
  have s3 : |val (f64w Log2.F32.Inst.W.wC3)| ≤ 49 / 100 := by rw [v3]; push_cast; exact r3
  have s4 : |val (f64w Log2.F32.Inst.W.wC4)| ≤ 37 / 100 := by rw [v4]; push_cast; exact r4
  have s5 : |val (f64w Log2.F32.Inst.W.wC5)| ≤ 29 / 100 := by rw [v5]; push_cast; exact r5
  have s6 : |val (f64w Log2.F32.Inst.W.wC6)| ≤ 1 / 4 := by rw [v6]; push_cast; exact r6
  have s7 : |val (f64w Log2.F32.Inst.W.wC7)| ≤ 21 / 100 := by rw [v7]; push_cast; exact r7
  have b1 : |val (f64w Log2.F32.Inst.W.wC1)| ≤ 3 / 2 := s1.trans (by norm_num)
  have b2 : |val (f64w Log2.F32.Inst.W.wC2)| ≤ 3 / 2 := s2.trans (by norm_num)
  have b3 : |val (f64w Log2.F32.Inst.W.wC3)| ≤ 3 / 2 := s3.trans (by norm_num)
  have b4 : |val (f64w Log2.F32.Inst.W.wC4)| ≤ 3 / 2 := s4.trans (by norm_num)
  have b5 : |val (f64w Log2.F32.Inst.W.wC5)| ≤ 3 / 2 := s5.trans (by norm_num)
  have b6 : |val (f64w Log2.F32.Inst.W.wC6)| ≤ 3 / 2 := s6.trans (by norm_num)
  have b7 : |val (f64w Log2.F32.Inst.W.wC7)| ≤ 3 / 2 := s7.trans (by norm_num)
  have hR : |val w * Log2.l2InnerR (val (f64w Log2.F32.Inst.W.wC1)) (val (f64w Log2.F32.Inst.W.wC2))
      (val (f64w Log2.F32.Inst.W.wC3)) (val (f64w Log2.F32.Inst.W.wC4)) (val (f64w Log2.F32.Inst.W.wC5))
      (val (f64w Log2.F32.Inst.W.wC6)) (val (f64w Log2.F32.Inst.W.wC7)) (val w) - Real.logb 2 (1 + val w)| ≤
      |val w| / 2 ^ 54 := by
    rw [v1, v2, v3, v4, v5, v6, v7]; exact happ
  -- the three pairs
  have pair : ∀ {c d : Binary64}, Fin64 c → Fin64 d → |val c| ≤ 3 / 2 → |val d| ≤ 3 / 2 →
      Fin64 (add64M m c (mul64M m w d)) ∧
        |val (add64M m c (mul64M m w d)) - (val c + val w * val d)| ≤ 60 * v53 := fun fc fd hC hD =>
    lin m hwf fc fd hw (z rfl) (z rfl) hC hD
  obtain ⟨g23, e23⟩ := pair f2 f3 b2 b3
  obtain ⟨g45, e45⟩ := pair f4 f5 b4 b5
  obtain ⟨g67, e67⟩ := pair f6 f7 b6 b7
  unfold lgTail
  simp only []
  set c1 := f64w Log2.F32.Inst.W.wC1
  set c2 := f64w Log2.F32.Inst.W.wC2
  set c3 := f64w Log2.F32.Inst.W.wC3
  set c4 := f64w Log2.F32.Inst.W.wC4
  set c5 := f64w Log2.F32.Inst.W.wC5
  set c6 := f64w Log2.F32.Inst.W.wC6
  set c7 := f64w Log2.F32.Inst.W.wC7
  set p23 := add64M m c2 (mul64M m w c3)
  set p45 := add64M m c4 (mul64M m w c5)
  set p67 := add64M m c6 (mul64M m w c7)
  obtain ⟨R1, hR1⟩ : ∃ x : ℝ, x = (Log2.l2InnerR (val c1) (val c2) (val c3) (val c4) (val c5) (val c6)
    (val c7) (val w)) := ⟨_, rfl⟩
  rw [← hR1] at hR
  set W := val w with hW
  have hww : |W * W| ≤ 1 / 65536 := by
    rw [abs_mul]; exact (mul_le_mul hw hw (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hη : 2 * η ≤ v53 / 100 := by
    have := η_le; linarith only [this, (by norm_num : (2 : ℝ) * (1 / 2 ^ 200) ≤ 1 / 2 ^ 53 / 100)]
  obtain ⟨gw2, ew2, -⟩ := rm_mul m hwf hwf hw hw (by norm_num)
  rw [u_eq] at ew2
  change Fin64 (mul64M m w w) at gw2
  change |val (mul64M m w w) - val w * val w| ≤ _ at ew2
  rw [← hW] at ew2
  have ew2' : |val (mul64M m w w) - W * W| ≤ v53 := by
    have := mul_le_mul_of_nonneg_left hww (show (0 : ℝ) ≤ 2 * v53 by norm_num)
    linarith only [ew2, this, hη, u0]
  set w2 := mul64M m w w
  have aw2 : |val w2| ≤ 1 / 60000 := by
    have := abs_le_of_sub ew2'; linarith only [this, hww, u1]
  have abs3 : ∀ {a b c : ℝ}, |a| ≤ 3 / 2 → |b| ≤ 3 / 2 → |c| ≤ 1 / 256 → |a + c * b| ≤ 151 / 100 :=
    fun ha hb hc => (abs_add_le _ _).trans (by
      have := mul_le_mul hc hb (abs_nonneg _) (by norm_num)
      rw [abs_mul]; linarith only [ha, this])
  have a23 : |val c2 + W * val c3| ≤ 3 / 4 := (abs_add_le _ _).trans (by
    have := mul_le_mul hw s3 (abs_nonneg _) (by norm_num)
    rw [abs_mul]; linarith only [s2, this])
  have a45 : |val c4 + W * val c5| ≤ 2 / 5 := (abs_add_le _ _).trans (by
    have := mul_le_mul hw s5 (abs_nonneg _) (by norm_num)
    rw [abs_mul]; linarith only [s4, this])
  have a67 : |val c6 + W * val c7| ≤ 3 / 10 := (abs_add_le _ _).trans (by
    have := mul_le_mul hw s7 (abs_nonneg _) (by norm_num)
    rw [abs_mul]; linarith only [r6, s6, this])
  have v23 : |val p23| ≤ 4 / 5 := by
    have := abs_le_of_sub e23; linarith only [this, a23, u1]
  have v45 : |val p45| ≤ 1 / 2 := by
    have := abs_le_of_sub e45; linarith only [this, a45, u1]
  have v67 : |val p67| ≤ 2 / 5 := by
    have := abs_le_of_sub e67; linarith only [this, a67, u1]
  -- a step of Horner's scheme in `w²`
  have step : ∀ {a b : Binary64} {A B : ℝ} {k : ℝ}, Fin64 a → Fin64 b → |val a - A| ≤ 60 * v53 →
      |val b - B| ≤ k * v53 → 0 ≤ k → k ≤ 200 → |val a| ≤ 4 / 5 → |val b| ≤ 1 → |B| ≤ 1 →
      Fin64 (add64M m a (mul64M m w2 b)) ∧
        |val (add64M m a (mul64M m w2 b)) - (A + W * W * B)| ≤ 80 * v53 ∧
        |val (add64M m a (mul64M m w2 b))| ≤ 9 / 10 := by
    intro a b A B k fa fb ea eb k0 k1 ha hb hB
    obtain ⟨fm, em⟩ := mul2 m gw2 fb (aw2.trans (by norm_num)) (hb.trans (by norm_num))
    have hwb : |val w2 * val b| ≤ 1 / 60000 := by
      rw [abs_mul]; exact (mul_le_mul aw2 hb (abs_nonneg _) (by norm_num)).trans (by norm_num)
    have hm : |val (mul64M m w2 b)| ≤ 1 / 50000 := by
      have := abs_le_of_sub em; linarith only [this, hwb, u1]
    obtain ⟨fs, es⟩ := add2 m fa fm (ha.trans (by norm_num)) (hm.trans (by norm_num))
    have hd : |val w2 * val b - W * W * B| ≤ 2 * v53 := by
      have e : val w2 * val b - W * W * B = (val w2 - W * W) * val b + W * W * (val b - B) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul (W * W)]
      have h1 := mul_le_mul ew2' hb (abs_nonneg _) u0
      have h2 := mul_le_mul hww eb (abs_nonneg _) (by norm_num)
      have h3 := mul_le_mul_of_nonneg_right k1 u0
      linarith only [h1, h2, h3, u0]
    have e80 : |val (add64M m a (mul64M m w2 b)) - (A + W * W * B)| ≤ 80 * v53 := by
      have h1 := abs_sub_le (val (add64M m a (mul64M m w2 b))) (val a + val (mul64M m w2 b)) (A + W * W * B)
      have h2 : |val a + val (mul64M m w2 b) - (A + W * W * B)| ≤ 60 * v53 + (9 * v53 + 2 * v53) := by
        rw [show val a + val (mul64M m w2 b) - (A + W * W * B) = (val a - A) +
          ((val (mul64M m w2 b) - val w2 * val b) + (val w2 * val b - W * W * B)) by ring]
        exact (abs_add_le _ _).trans (add_le_add ea ((abs_add_le _ _).trans (add_le_add em hd)))
      linarith only [h1, h2, es]
    refine ⟨fs, e80, ?_⟩
    have := abs_le_of_sub es
    have := abs_add_le (val a) (val (mul64M m w2 b))
    linarith only [‹|val (add64M m a (mul64M m w2 b))| ≤ _›, this, ha, hm, u1]
  have b67 : |val c6 + W * val c7| ≤ 1 := a67.trans (by norm_num)
  obtain ⟨g47, e47, v47⟩ := step g45 g67 e45 e67 (by norm_num) (by norm_num) (v45.trans (by norm_num))
    (v67.trans (by norm_num)) b67
  have b47 : |val c4 + W * val c5 + W * W * (val c6 + W * val c7)| ≤ 1 / 2 := (abs_add_le _ _).trans (by
    have := mul_le_mul hww a67 (abs_nonneg _) (by norm_num)
    rw [abs_mul]; linarith only [a45, this])
  obtain ⟨g27, e27, v27⟩ := step g23 g47 e23 e47 (by norm_num) (by norm_num) v23
    (v47.trans (by norm_num)) (b47.trans (by norm_num))
  have b27 : |val c2 + W * val c3 + W * W * (val c4 + W * val c5 + W * W * (val c6 + W * val c7))| ≤ 3 / 2 :=
    (abs_add_le _ _).trans (by
      have := mul_le_mul hww b47 (abs_nonneg _) (by norm_num)
      rw [abs_mul]; linarith only [a23, this])
  set q47 := add64M m p45 (mul64M m w2 p67)
  set q27 := add64M m p23 (mul64M m w2 q47)
  -- the top
  obtain ⟨g1, e1, v1'⟩ := top (C := val c1) (D := val c2 + W * val c3 +
      W * W * (val c4 + W * val c5 + W * W * (val c6 + W * val c7))) m hwf f1 g27 hw rfl
    (e27.trans (by linarith only [u0])) b1 b27
  have eR : val c1 + val w * (val c2 + W * val c3 + W * W *
      (val c4 + W * val c5 + W * W * (val c6 + W * val c7))) =
      R1 := by
    rw [hR1, ← hW]; unfold Log2.l2InnerR; ring
  rw [eR] at e1
  set a1 := add64M m c1 (mul64M m w q27)
  obtain ⟨gp, ep, -⟩ := rm_mul m hwf g1 hw v1' (by norm_num)
  rw [u_eq] at ep
  change Fin64 (mul64M m w a1) at gp
  change |val (mul64M m w a1) - val w * val a1| ≤ _ at ep
  rw [← hW] at ep
  have W0 := abs_nonneg W
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hwa : |W * val a1| ≤ |W| * (8 / 5) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left v1' W0
  have ep' : |val (mul64M m w a1) - W * val a1| ≤ 16 / 5 * (v53 * |W|) + 2 * η := by
    have := mul_le_mul_of_nonneg_left hwa (show (0 : ℝ) ≤ 2 * v53 by norm_num)
    linarith only [ep, this]
  have hp : |val (mul64M m w a1) - Real.logb 2 (1 + W)| ≤ 1 / 2 ^ 50 * |W| + 4 * η := by
    have h1 := abs_sub_le (val (mul64M m w a1)) (W * val a1) (Real.logb 2 (1 + W))
    have h2 := abs_sub_le (W * val a1) (W * R1) (Real.logb 2 (1 + W))
    have h3 : |W * val a1 - W * R1| ≤ |W| * (4 * v53) := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left e1 W0
    have e54 : |W| / 2 ^ 54 = v53 * |W| / 2 := by ring
    have e50 : 1 / 2 ^ 50 * |W| = 8 * (v53 * |W|) := by ring
    have uw : 0 ≤ v53 * |W| := mul_nonneg u0 W0
    rw [e50]
    linarith only [h1, h2, h3, ep', hR, e54, uw, hη0]
  have hpa : |val (mul64M m w a1)| ≤ 1 / 100 := by
    have := abs_le_of_sub ep'
    have hw' : |W| * (8 / 5) ≤ 1 / 256 * (8 / 5) := mul_le_mul_of_nonneg_right hw (by norm_num)
    have := mul_le_mul u1 hw W0 (by norm_num)
    have := η_le
    linarith only [‹|val (mul64M m w a1)| ≤ _›, hwa, hw', ‹v53 * |W| ≤ _›, this]
  obtain ⟨gf, ef, -⟩ := rm_add m gp hlf hpa hll (by norm_num)
  change Fin64 (add64M m (mul64M m w a1) ll) at gf
  change |val (add64M m (mul64M m w a1) ll) - (val (mul64M m w a1) + val ll)| ≤ _ at ef
  refine ⟨gf, ?_, val (mul64M m w a1), hp, ef⟩
  rw [u_eq] at ef
  have hs : |val (mul64M m w a1) + val ll| ≤ 1 / 50 := (abs_add_le _ _).trans (by
    linarith only [hpa, hll, (by norm_num : (1 : ℝ) / 2 ^ 44 ≤ 1 / 100)])
  have := mul_le_mul u1 hs (abs_nonneg _) (by norm_num)
  have hηs := η_le
  have := abs_le_of_sub ef
  linarith only [this, hs, ‹v53 * |val (mul64M m w a1) + val ll| ≤ _›, hηs]

/-- **`log2` in any mode** below `2^-24`. -/
theorem lg2_spec (m : Mode) {v : Binary32} (fv : F32.Fin32 v) (h0 : 0 < F32.val v)
    (h1 : F32.val v < 1 / 2 ^ 24) :
    Fin64 (lg2 m v) ∧
      |val (lg2 m v) - Real.logb 2 (F32.val v)| ≤ (3 * u + 1 / 2 ^ 53) * |Real.logb 2 (F32.val v)| + 16 * η
          := by
  obtain ⟨f, e⟩ := Log2.l2KerGM_spec m Log2.F32.Inst.inst.tab (by norm_num) (by norm_num) (lgTail_ok m) fv h0
  refine ⟨f, ?_⟩
  have hn : ¬ |F32.val v - 1| < 1 / 32 := by
    rw [abs_of_neg (by linarith only [h1])]; linarith only [h1]
  rw [ite_eq_right hn] at e
  refine e.trans (le_of_eq ?_)
  rw [u_eq]; ring

end Mathri.Special.Erfinv.F32.Row
