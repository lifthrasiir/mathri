/-
The coarse binary64 `hypot` (`_p45` and up) without a scale or a select, in front of another program `e`, in any
rounding mode:

* `|x| + |y|` when their words differ by more than `27·2^52` and both are below `2^1022`;
* `√(x² + y²)` for the others with `|x|`, `|y|` in `[2^-256, 2^256)`;
* `e` for the rest.

The first two are within `2^28` ulp (`dirG_spec`): `|y| ≤ 2^-26·|x|` in the first, or the other way round.
-/
module

public import Mathri.Hypot.F64.Fn
public import Mathri.Hypot.Promise
public import Mathri.Promise.Try
public import Mathri.Hypot.F64.P45.Gen
public import Mathri.Hypot.F64.P49.Gen
public import Mathri.Hypot.F64.AnyMode.NoFma.Fn
public import Mathri.Hypot.F64.AnyMode.Inst
import Mathri.Hypot.F64.AnyMode.NoFma.Spec
import Mathri.F64.ModeRoot
import Mathri.F64.ModeSqrt
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Interval
import Mathri.F64.Bits
import Mathri.F64.Word
import Mathri.F64.Class
import Mathri.F64.Special

@[expose] public section

namespace Mathri.Hypot.F64.Direct

open Mathri.IR Mathri.Hypot Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-- Both below `2^1022`, and the words of `|x|`, `|y|` more than `27·2^52` apart: the sign bit of one word. -/
def farW (a b : BitVec 64) : BitVec 64 :=
  ((0x01b0000000000000#64 - (a - b)) ||| (0x01b0000000000000#64 + (a - b))) &&&
    ((a - 0x7fd0000000000000#64) &&& (b - 0x7fd0000000000000#64))

/-- The function, `z` the result of the program behind it. -/
noncomputable def dirG (m : Mode) (mid : Bool) (x y z : Binary64) : Binary64 :=
  if (0x7fffffffffffffff#64).toNat < (farW (wAbs x) (wAbs y)).toNat then
    ExecFloat.Binary.add (absW x) (absW y) m
  else if mid = true ∧ ((wAbs x - 0x2ff0000000000000#64) ||| (wAbs y - 0x2ff0000000000000#64)).toNat <
      (0x2000000000000000#64).toNat then
    ExecFloat.Binary.sqrt (ExecFloat.Binary.add (ExecFloat.Binary.mul x x m) (ExecFloat.Binary.mul y y m) m) m
  else z

private theorem farW_iff (a b : BitVec 64) (ha : a.toNat < 2 ^ 63) (hb : b.toNat < 2 ^ 63) :
    (0x7fffffffffffffff#64).toNat < (farW a b).toNat ↔
      a.toNat < 2045 * 2 ^ 52 ∧ b.toNat < 2045 * 2 ^ 52 ∧
        (a.toNat + 27 * 2 ^ 52 < b.toNat ∨ b.toNat + 27 * 2 ^ 52 < a.toNat) := by
  have msb : ∀ t : BitVec 64, t.msb = true ↔ 2 ^ 63 ≤ t.toNat := fun t => by
    rw [BitVec.msb_eq_decide, decide_eq_true_eq]
  have top : ∀ t : BitVec 64, (0x7fffffffffffffff#64).toNat < t.toNat ↔ t.msb = true := fun t => by
    rw [msb]; exact Nat.lt_iff_add_one_le
  have sub : ∀ a : BitVec 64, a.toNat < 2 ^ 63 → ((a - 0x7fd0000000000000#64).msb = true ↔ a.toNat < 2045 * 2 ^ 52) :=
    fun a ha => by
      rw [msb, BitVec.toNat_sub, show (0x7fd0000000000000#64).toNat = 2045 * 2 ^ 52 from rfl]; omega
  rw [top]
  unfold farW
  rw [BitVec.msb_and, BitVec.msb_and, Bool.and_eq_true, Bool.and_eq_true, sub a ha, sub b hb, BitVec.msb_or,
    Bool.or_eq_true, msb, msb, BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_sub,
    show (0x01b0000000000000#64).toNat = 27 * 2 ^ 52 from rfl]
  generalize a.toNat = p at ha ⊢
  generalize b.toNat = q at hb ⊢
  rcases le_total q p with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    have e : (2 ^ 64 - q + (q + k)) % 2 ^ 64 = k := by omega
    rw [e]; omega
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have e : (2 ^ 64 - (p + 0) + p) % 2 ^ 64 = 0 := by omega
      rw [e]; omega
    · have e : (2 ^ 64 - (p + k) + p) % 2 ^ 64 = 2 ^ 64 - k := by omega
      rw [e]; omega

private theorem wlt (x : Binary64) : (wAbs x).toNat < 2 ^ 63 := by
  rw [show (wAbs x).toNat = _ from word64_abs_toNat x]; exact Nat.mod_lt _ (by norm_num)

/-- The binades of a word. -/
private theorem word_binade {x : Binary64} (hx : Fin64 x) :
    |val x| < 2 ^ (((wAbs x).toNat / 2 ^ 52 : ℕ) - 1022 : ℤ) ∧
      (1 ≤ (wAbs x).toNat / 2 ^ 52 → (2 : ℝ) ^ (((wAbs x).toNat / 2 ^ 52 : ℕ) - 1023 : ℤ) ≤ |val x|) := by
  have e : (wAbs x).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 := word64_abs_toNat x
  have w := (fin_iff_wAbs x).1 hx
  constructor
  · have := abs_lt_of_word hx (T := (wAbs x).toNat / 2 ^ 52 + 1) (by omega) (by omega)
    refine this.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega))
  · intro h
    exact (le_abs_of_word hx (T := (wAbs x).toNat / 2 ^ 52) h (by omega)).1

/-- The sum of the magnitudes of two far apart. -/
private theorem far_sum (m : Mode) {a b : ℝ} (ga : OnGrid a) (gb : OnGrid b) (a0 : 0 < a) (b0 : 0 ≤ b)
    (h : b ≤ a / 2 ^ 26) :
    |Model.roundAt fmt (a + b) m - Real.sqrt (a ^ 2 + b ^ 2)| ≤ 1 / 2 ^ 25 * Real.sqrt (a ^ 2 + b ^ 2) := by
  have e := relM_add m ga gb
  rw [abs_of_pos (add_pos_of_pos_of_nonneg a0 b0)] at e
  obtain ⟨e1, e2⟩ := abs_le.1 e
  set v := Real.sqrt (a ^ 2 + b ^ 2)
  have v1 : a ≤ v := Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg b))
  have v2 : v ≤ a + b := by
    refine Real.sqrt_le_iff.2 ⟨add_nonneg a0.le b0, ?_⟩
    have := mul_nonneg a0.le b0
    linarith only [this, show (a + b) ^ 2 = a ^ 2 + b ^ 2 + 2 * (a * b) by ring]
  rw [abs_le]; constructor <;> linarith only [e1, e2, v1, v2, h, a0, b0]

/-- The root of the sum of the squares. -/
private theorem root_sum (m : Mode) {x y : Binary64} (fx : Fin64 x) (fy : Fin64 y)
    (x0 : (2 : ℝ) ^ (-500 : ℤ) ≤ |val x|) (x1 : |val x| ≤ 2 ^ (500 : ℤ)) (y0 : (2 : ℝ) ^ (-500 : ℤ) ≤ |val y|)
    (y1 : |val y| ≤ 2 ^ (500 : ℤ)) :
    let r := ExecFloat.Binary.sqrt
      (ExecFloat.Binary.add (ExecFloat.Binary.mul x x m) (ExecFloat.Binary.mul y y m) m) m
    Fin64 r ∧ |val r - norm (val x) (val y)| ≤ 1 / 2 ^ 25 * norm (val x) (val y) := by
  have big : 8 * (2 : ℝ) ^ (1000 : ℤ) ≤ 2 ^ (1023 : ℤ) := by
    rw [show (8 : ℝ) = 2 ^ (3 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-1000 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have low0 := two_zpow_pos (-1000)
  have square : ∀ {z : Binary64}, Fin64 z → (2 : ℝ) ^ (-500 : ℤ) ≤ |val z| → |val z| ≤ 2 ^ (500 : ℤ) →
      Fin64 (ExecFloat.Binary.mul z z m) ∧ (2 : ℝ) ^ (-1000 : ℤ) ≤ val z ^ 2 ∧ val z ^ 2 ≤ 2 ^ (1000 : ℤ) ∧
        |val (ExecFloat.Binary.mul z z m) - val z ^ 2| ≤ 1 / 2 ^ 52 * val z ^ 2 := by
    intro z fz z0 z1
    have a0 := mul_le_mul z0 z0 (two_zpow_pos _).le (abs_nonneg _)
    have a1 := mul_le_mul z1 z1 (abs_nonneg _) (two_zpow_pos _).le
    rw [← zpow_add₀ (by norm_num), abs_mul_abs_self, ← sq] at a0 a1
    have n : |val z * val z| = val z ^ 2 := by rw [← sq]; exact abs_of_nonneg (sq_nonneg _)
    obtain ⟨f, v⟩ := mulM_spec m fz fz (by
      rw [n]; refine a1.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    have e := relM m (z := val z * val z) (.inr (by rw [n]; exact low.trans a0))
    rw [← v, n, ← sq] at e
    exact ⟨f, a0, a1, e⟩
  obtain ⟨fp, p0, p1, ep⟩ := square fx x0 x1
  obtain ⟨fq, q0, q1, eq⟩ := square fy y0 y1
  dsimp only
  set p := ExecFloat.Binary.mul x x m
  set q := ExecFloat.Binary.mul y y m
  generalize (2 : ℝ) ^ (1000 : ℤ) = T at big p1 q1
  have S0 : 0 < val x ^ 2 + val y ^ 2 := by linarith only [p0, q0, low0]
  set S := val x ^ 2 + val y ^ 2 with hS
  obtain ⟨p2, p3⟩ := abs_le.1 ep
  obtain ⟨q2, q3⟩ := abs_le.1 eq
  have pq0 : 0 < val p + val q := by linarith only [p2, q2, p0, q0, low0]
  obtain ⟨fs, vs⟩ := addM_spec m fp fq (by rw [abs_of_pos pq0]; linarith only [p3, q3, p1, q1, big, p0, q0, low0])
  have es := relM_add m (onGrid_val fp) (onGrid_val fq)
  rw [← vs, abs_of_pos pq0] at es
  set s := ExecFloat.Binary.add p q m
  obtain ⟨s1, s2⟩ := abs_le.1 es
  have hs : |val s - S| ≤ 3 / 2 ^ 52 * S := by
    rw [abs_le]; constructor <;> linarith only [s1, s2, p2, p3, q2, q3, hS, S0]
  obtain ⟨s3, s4⟩ := abs_le.1 hs
  have s0 : 0 < val s := by linarith only [s3, S0]
  have N0 : 0 < norm (val x) (val y) := Real.sqrt_pos.2 S0
  have NN : norm (val x) (val y) ^ 2 = S := Real.sq_sqrt S0.le
  set N := norm (val x) (val y)
  have w0 : 0 < Real.sqrt (val s) := Real.sqrt_pos.2 s0
  have ww : Real.sqrt (val s) ^ 2 = val s := Real.sq_sqrt s0.le
  obtain ⟨fr, vr⟩ := sqrtM_spec m fs s0.le
  refine ⟨fr, ?_⟩
  have hw : |Real.sqrt (val s) - N| ≤ 3 / 2 ^ 52 * N := by
    have f : (Real.sqrt (val s) - N) * (Real.sqrt (val s) + N) = val s - S := by
      linear_combination ww - NN
    refine le_of_mul_le_mul_right ?_ N0
    calc |Real.sqrt (val s) - N| * N ≤ |Real.sqrt (val s) - N| * (Real.sqrt (val s) + N) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left w0.le) (abs_nonneg _)
      _ = |val s - S| := by rw [← f, abs_mul, abs_of_pos (add_pos w0 N0)]
      _ ≤ 3 / 2 ^ 52 * N * N := by rw [mul_assoc, ← sq, NN]; exact hs
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have er := roundAtM_err m (Real.sqrt (val s))
  rw [← vr, abs_of_pos w0, show 2 * u = 1 / 2 ^ 52 by unfold u; norm_num] at er
  have hη : 2 * η ≤ 1 / 2 ^ 52 * N := by
    have h1 : (2 : ℝ) ^ (-500 : ℤ) ≤ N := by
      refine y0.trans (Real.abs_le_sqrt ?_); linarith only [sq_nonneg (val x)]
    have h2 : 2 * η ≤ 1 / 2 ^ 52 * 2 ^ (-500 : ℤ) := by unfold η; norm_num
    exact h2.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
  have h := abs_sub_le (val (ExecFloat.Binary.sqrt s m)) (Real.sqrt (val s)) N
  linarith only [h, er, hw, w2, hη, N0]

/-- **The two cases in any mode**, or the program behind them. -/
theorem dirG_spec (m : Mode) (mid : Bool) (x y z : Binary64) :
    dirG m mid x y z = z ∨
      Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y) ∧ Fin64 (dirG m mid x y z) ∧
        |val (dirG m mid x y z) - norm (val x) (val y)| ≤ 2 ^ (28 : ℤ) * ulp (norm (val x) (val y)) := by
  have fin : ∀ {r : ℝ}, 0 < norm (val x) (val y) → |r - norm (val x) (val y)| ≤ 1 / 2 ^ 25 * norm (val x) (val y) →
      |r - norm (val x) (val y)| ≤ 2 ^ (28 : ℤ) * ulp (norm (val x) (val y)) := fun {r} n0 h => by
    have u0 := ulp_ge (norm (val x) (val y))
    rw [abs_of_pos n0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by rw [zpow_neg, one_div]; norm_num] at u0
    rw [show (2 : ℝ) ^ (28 : ℤ) = 2 ^ 28 by norm_num]
    linarith only [h, u0]
  have hx := wlt x
  have hy := wlt y
  unfold dirG
  by_cases h1 : (0x7fffffffffffffff#64).toNat < (farW (wAbs x) (wAbs y)).toNat
  · rw [ite_eq_left h1]
    right
    obtain ⟨a1, a2, a3⟩ := (farW_iff _ _ hx hy).1 h1
    have fx : Fin64 x := (fin_iff_wAbs x).2 (by omega)
    have fy : Fin64 y := (fin_iff_wAbs y).2 (by omega)
    obtain ⟨gx, vx⟩ := absW_spec fx
    obtain ⟨gy, vy⟩ := absW_spec fy
    obtain ⟨bx1, bx2⟩ := word_binade fx
    obtain ⟨by1, by2⟩ := word_binade fy
    have T : ∀ {k : ℕ}, k ≤ 2044 → (2 : ℝ) ^ ((k : ℤ) - 1022) ≤ 2 ^ (1022 : ℤ) := fun h =>
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have big : 2 * (2 : ℝ) ^ (1022 : ℤ) = 2 ^ (1023 : ℤ) := by
      rw [show (1023 : ℤ) = 1 + 1022 by norm_num, zpow_add₀ (by norm_num), zpow_one]
    obtain ⟨f, v⟩ := addM_spec m gx gy (by
      rw [vx, vy, abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _)), ← big]
      have h1 := bx1.le.trans (T (by omega))
      have h2 := by1.le.trans (T (by omega))
      linarith only [h1, h2])
    rw [vx, vy] at v
    have ratio : ∀ {p q : ℕ}, p + 27 ≤ q →
        (2 : ℝ) ^ ((p : ℤ) - 1022) ≤ 2 ^ ((q : ℤ) - 1023) / 2 ^ 26 := fun {p q} h => by
      rw [le_div_iff₀ (by positivity), show (2 : ℝ) ^ 26 = 2 ^ (26 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
      exact zpow_le_zpow_right₀ (by norm_num) (by omega)
    have gvx : OnGrid |val x| := vx ▸ onGrid_val gx
    have gvy : OnGrid |val y| := vy ▸ onGrid_val gy
    have eN : norm (val x) (val y) = Real.sqrt (|val x| ^ 2 + |val y| ^ 2) := by unfold norm; rw [sq_abs, sq_abs]
    rcases a3 with c | c
    · have b := by2 (by omega)
      have y0 := (two_zpow_pos _).trans_le b
      have e := far_sum m gvy gvx y0 (abs_nonneg _) (bx1.le.trans ((ratio (by omega)).trans
        (div_le_div_of_nonneg_right b (by positivity))))
      have n0 : 0 < norm (val x) (val y) := by
        rw [eN]; exact Real.sqrt_pos.2 (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos y0 2))
      refine ⟨fx, fy, n0, f, fin n0 ?_⟩
      rw [v, eN, add_comm, add_comm (|val x| ^ 2)]; exact e
    · have b := bx2 (by omega)
      have x0 := (two_zpow_pos _).trans_le b
      have e := far_sum m gvx gvy x0 (abs_nonneg _) (by1.le.trans ((ratio (by omega)).trans
        (div_le_div_of_nonneg_right b (by positivity))))
      have n0 : 0 < norm (val x) (val y) := by
        rw [eN]; exact Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg (pow_pos x0 2) (sq_nonneg _))
      refine ⟨fx, fy, n0, f, fin n0 ?_⟩
      rw [v, eN]; exact e
  rw [ite_eq_right h1]
  by_cases h2 : mid = true ∧ ((wAbs x - 0x2ff0000000000000#64) ||| (wAbs y - 0x2ff0000000000000#64)).toNat <
      (0x2000000000000000#64).toNat
  swap
  · rw [ite_eq_right h2]; exact .inl rfl
  rw [ite_eq_left h2]
  right
  have h2 := h2.2
  rw [BitVec.toNat_or, show (0x2000000000000000#64).toNat = 512 * 2 ^ 52 from rfl] at h2
  have h3 := Nat.left_le_or.trans_lt h2
  have h4 := Nat.right_le_or.trans_lt h2
  rw [BitVec.toNat_sub, show (0x2ff0000000000000#64).toNat = 767 * 2 ^ 52 from rfl] at h3 h4
  obtain ⟨r1, r2⟩ : 767 * 2 ^ 52 ≤ (wAbs x).toNat ∧ (wAbs x).toNat < 1279 * 2 ^ 52 := by omega
  have r3 : 767 * 2 ^ 52 ≤ (wAbs y).toNat ∧ (wAbs y).toNat < 1279 * 2 ^ 52 := by omega
  clear h1 h2 h3 h4
  have fx : Fin64 x := (fin_iff_wAbs x).2 (by omega)
  have fy : Fin64 y := (fin_iff_wAbs y).2 (by omega)
  obtain ⟨bx1, bx2⟩ := word_binade fx
  obtain ⟨by1, by2⟩ := word_binade fy
  have mono : ∀ {i j : ℤ}, i ≤ j → (2 : ℝ) ^ i ≤ 2 ^ j := fun h => zpow_le_zpow_right₀ (by norm_num) h
  have lx := (mono (by omega : (-500 : ℤ) ≤ _)).trans (bx2 (by omega))
  obtain ⟨f, e⟩ := root_sum m fx fy lx (bx1.le.trans (mono (by omega)))
    ((mono (by omega)).trans (by2 (by omega))) (by1.le.trans (mono (by omega)))
  have n0 : 0 < norm (val x) (val y) := Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg
    (by rw [← sq_abs]; exact pow_pos ((two_zpow_pos _).trans_le lx) 2) (sq_nonneg _))
  exact ⟨fx, fy, n0, f, fin n0 e⟩

/-! ## The program -/

/-- `dirG` in front of `e`, on `[y, x]`. -/
def dirIR (mid : Bool) (e : Exp [.f64, .f64] .f64) : Exp [.f64, .f64] .f64 :=
  .ite
    (.let_ "wx" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
      (.let_ "wy" (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64))
      (.let_ "d" (.isub (v# 1) (v# 0))
        (.ult (.word 0x7fffffffffffffff#64)
          (.and (.or (.isub (.word 0x01b0000000000000#64) (v# 0)) (.iadd (.word 0x01b0000000000000#64) (v# 0)))
            (.and (.isub (v# 2) (.word 0x7fd0000000000000#64)) (.isub (v# 1) (.word 0x7fd0000000000000#64))))))))
    (.note (.rem "One of |x|, |y| is below 2^-26 of the other, and both are below 2^1022.") <|
      .add64 (.ofBits64 (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)))
        (.ofBits64 (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))))
    (if mid then
      .ite (.expect (.ult (.or (.isub (.and (.bits64 (v# 1)) (.word 0x7fffffffffffffff#64)) (.word 0x2ff0000000000000#64))
          (.isub (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64)) (.word 0x2ff0000000000000#64)))
          (.word 0x2000000000000000#64)) true)
        (.note (.rem "|x|, |y| in [2^-256, 2^256): no square overflows or underflows.") <|
          .sqrt64 (.add64 (.mul64 (v# 1) (v# 1)) (.mul64 (v# 0) (v# 0))))
        e
    else e)

theorem dirIR_evalM (m : Mode) (mid : Bool) (e : Exp [.f64, .f64] .f64) (pool : Nat → Binary32) (x y : Binary64) :
    (dirIR mid e).evalM m pool (.cons y (.cons x .nil)) = dirG m mid x y (e.evalM m pool (.cons y (.cons x .nil))) := by
  cases mid <;>
  simp only [dirIR, Exp.evalM, Env.get, dirG, farW, absW, wAbs, decide_eq_true_eq, ↓reduceIte, Bool.false_eq_true,
    false_and, true_and]

/-- **The promise** of a program of `_p28` and up is kept with `dirG` in front of it. -/
theorem sound {f g : Fn2D} {p : ℤ} {mid : Bool} (hp : 28 ≤ p) (hf : HypotSpec64 f.run p)
    (hg : ∀ x y, g.run x y = dirG .nearest mid x y (f.run x y)) : HypotSpec64 g.run p := by
  have key : ∀ x y, g.run x y = f.run x y ∨ (Fin64 x ∧ Fin64 y ∧ 0 < norm (val x) (val y) ∧ Fin64 (g.run x y) ∧
      |val (g.run x y) - norm (val x) (val y)| ≤ 2 ^ (28 : ℤ) * ulp (norm (val x) (val y))) := fun x y => by
    rw [hg]; exact dirG_spec _ _ _ _ _
  obtain ⟨h1, h2, h3, h4⟩ := hf
  have inf_nf : ∀ x, IsInf64 x → ¬ Fin64 x := by
    rintro x (rfl | rfl) <;> unfold Fin64 <;> decide +kernel
  refine ⟨fun x y hx hy => ?_, fun x y hxy => ?_, fun x y hn hni => ?_, fun x y hx hy x0 y0 => ?_⟩
  · rcases key x y with h | ⟨-, -, -, fr, er⟩
    · rw [h]; exact h1 x y hx hy
    · have u0 : 0 ≤ ulp (norm (val x) (val y)) :=
        nonneg_of_mul_nonneg_right ((abs_nonneg _).trans er) (two_zpow_pos _)
      exact .inl ⟨fr, er.trans (mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hp) u0)⟩
  · rcases key x y with h | ⟨fx, fy, -⟩
    · rw [h]; exact h2 x y hxy
    · exact (hxy.elim (fun i => inf_nf x i fx) fun i => inf_nf y i fy).elim
  · rcases key x y with h | ⟨fx, fy, -⟩
    · rw [h]; exact h3 x y hn hni
    · exact (hn.elim (fun n => nan_not_fin n fx) fun n => nan_not_fin n fy).elim
  · rcases key x y with h | ⟨-, -, N0, -⟩
    · rw [h]; exact h4 x y hx hy x0 y0
    · rw [x0, y0] at N0; simp [norm] at N0

/-- `f` behind `dirG`: a program for scalar code only, hence its name. -/
def top (mid : Bool) (f : Fn2D) : Fn2D := ⟨f.name ++ "_scalar", dirIR mid f.body⟩

theorem top_run (mid : Bool) (f : Fn2D) (x y : Binary64) :
    (top mid f).run x y = dirG .nearest mid x y (f.run x y) := by
  rw [← Fn2D.runM_nearest, ← Fn2D.runM_nearest]
  exact dirIR_evalM .nearest mid f.body (fun w => ExecFloat.Binary.ofNatBits w) x y

/-- `_p45` in scalar code. -/
def p45 : CertifiedHypot where
  fn := top true P45.Gen.fn
  p := 45
  theorem_ := "Mathri.Hypot.F64.Direct.p45"
  sound := sound (by norm_num) P45.Gen.certified.sound (top_run _ _)

/-- `_p49` in scalar code: its kernel takes no root, so only the first case of `dirG` is before it. -/
def p49 : CertifiedHypot where
  fn := top false P49.Gen.fn
  p := 49
  theorem_ := "Mathri.Hypot.F64.Direct.p49"
  sound := sound (by norm_num) P49.Gen.certified.sound (top_run _ _)

/-! ## The directed modes -/

/-- `dirG` in front of `quickFn`. -/
def anyFn : Fn2D := ⟨"mathri_hypot_p45_any", dirIR true AnyMode.NoFma.quickFn.body⟩

theorem anyFn_spec (m : Mode) (x y : Binary64) : AnyMode.PointOK 28 x y (anyFn.runM m x y) := by
  have e : anyFn.runM m x y = dirG m true x y (AnyMode.NoFma.quickF m x y) := by
    rw [← AnyMode.NoFma.quickFn_runM]; exact dirIR_evalM m true _ _ x y
  rw [e]
  rcases dirG_spec m true x y (AnyMode.NoFma.quickF m x y) with h | h
  · rw [h]
    rcases AnyMode.NoFma.quickF_spec m x y with c | c | ⟨a, b, c, d, e⟩
    · exact .inl c
    · exact .inr (.inl c)
    · have u0 : 0 ≤ ulp (norm (val x) (val y)) :=
        nonneg_of_mul_nonneg_right ((abs_nonneg _).trans e) (two_zpow_pos _)
      exact .inr (.inr ⟨a, b, c, d, e.trans (mul_le_mul_of_nonneg_right
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)) u0)⟩)
  · exact .inr (.inr h)

/-- `c`, within at least `2^28` ulp, after `anyFn` outside round-to-nearest. -/
def alt (c : CertifiedHypot) (hp : 28 ≤ c.p) (thm : String) : TryMode :=
  ⟨hypot, fun g _ => fun
      | .cr => HypotSpec64CR (fun x y => g (x, y))
      | .p n => HypotSpec64 (fun x y => g (x, y)) n,
    fun _ a => by cases a <;> exact Iff.rfl, ofHypot c, anyFn,
    fun m hm => AnyMode.Inst.try_grade (q := 28) hp (fun m' _ x y => anyFn_spec m' x y) c.sound m hm, thm⟩

def altP45 : TryMode := alt P45.Gen.certified (by decide) "Mathri.Hypot.F64.Direct.altP45"
def altP45Scalar : TryMode := alt p45 (by decide) "Mathri.Hypot.F64.Direct.altP45Scalar"
def altP49 : TryMode := alt P49.Gen.certified (by decide) "Mathri.Hypot.F64.Direct.altP49"
def altP49Scalar : TryMode := alt p49 (by decide) "Mathri.Hypot.F64.Direct.altP49Scalar"

end Mathri.Hypot.F64.Direct
