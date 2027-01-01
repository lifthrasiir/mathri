/-
`√(1 + x) - 1` for a binary32 `x`, in binary64 without a division, in any rounding mode (`kerM_spec`, within `2^-26`):
the difference itself from `|x| = 2^-12` up, where the cancellation leaves enough bits, and `x(1/2 - x/8)` below.
`mathri_sqrt1pm1f_p0` and the program of its directed modes run it.
-/
module

public import Mathri.IR.Mode
public import Mathri.F64.Mode
public import Mathri.Special.Exprel.Real
import Mathri.F64.ModeRoot
import Mathri.F64.ModeSqrt
import Mathri.F64.Scale
import Mathri.F32.Cmp
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Special.Exprel.F32.P0.Sq

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-- The kernel, `small` for `|y| < 2^-12`. -/
noncomputable def kerM (m : Mode) (small : Bool) (y : Binary64) : Binary64 :=
  let a := ExecFloat.Binary.mul y (ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits 0x3fe0000000000000)
    (ExecFloat.Binary.mul y (ExecFloat.Binary.ofNatBits 0x3fc0000000000000) m) m) m
  let b := ExecFloat.Binary.sub (ExecFloat.Binary.sqrt
    (ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) y m) m)
    (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) m
  if small = true then a else b

/-- The series: `p = x/2 - x²/8`. -/
private theorem series {y v : ℝ} (hy : |y| ≤ 1 / 2 ^ 12) (v0 : -1 / 1000 ≤ v) (hv : (1 + v) ^ 2 = 1 + y) :
    |y * (1 / 2 - y / 8) - v| ≤ 1 / 2 ^ 12 / 2 ^ 12 / 15 * |y| ∧ 49 / 100 * |y| ≤ |v| := by
  obtain ⟨y1, y2⟩ := abs_le.1 hy
  norm_num at y1 y2
  set p := y * (1 / 2 - y / 8) with hp
  have f : (p - v) * (2 + p + v) = y ^ 2 * (-(1 / 8) + y / 64) * y := by rw [hp]; linear_combination -hv
  have y3 := abs_nonneg y
  have p1 : |p| ≤ 1 / 2 * |y| * (1001 / 1000) := by
    rw [hp, abs_mul]
    have : |1 / 2 - y / 8| ≤ 1001 / 2000 := by rw [abs_le]; constructor <;> linarith only [y1, y2]
    have := mul_le_mul_of_nonneg_left this y3; linarith only [this]
  have p2 : 499 / 1000 * |y| ≤ |p| := by
    rw [hp, abs_mul]
    have : 499 / 1000 ≤ |1 / 2 - y / 8| := le_trans (by linarith only [y1, y2]) (le_abs_self _)
    have := mul_le_mul_of_nonneg_left this y3; linarith only [this]
  have d : 199 / 100 ≤ 2 + p + v := by linarith only [(abs_le.1 p1).1, hy, v0]
  have sq : y ^ 2 ≤ 1 / 2 ^ 12 / 2 ^ 12 := by
    rw [← sq_abs]; have := mul_le_mul hy hy y3 (by positivity); rw [sq]; exact this.trans (by norm_num)
  have r : |p - v| * (199 / 100) ≤ 1 / 2 ^ 12 / 2 ^ 12 * (126 / 1000) * |y| := by
    calc |p - v| * (199 / 100) ≤ |p - v| * (2 + p + v) := mul_le_mul_of_nonneg_left d (abs_nonneg _)
      _ = |(p - v) * (2 + p + v)| := by rw [abs_mul, abs_of_pos (by linarith only [d] : 0 < 2 + p + v)]
      _ = y ^ 2 * |-(1 / 8) + y / 64| * |y| := by
          rw [f, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg y)]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul sq ?_ (abs_nonneg _) (by positivity)) y3
          rw [abs_le]; constructor <;> linarith only [y1, y2]
  have r' : |p - v| ≤ 1 / 2 ^ 12 / 2 ^ 12 / 15 * |y| := by
    have h0 := abs_nonneg (p - v)
    norm_num at r ⊢; linarith only [r, y3, h0]
  refine ⟨r', ?_⟩
  have := abs_sub_abs_le_abs_sub p v
  norm_num at r'; linarith only [this, r', p2, y3]

set_option maxHeartbeats 400000 in
/-- **The kernel** within `2^-26` of `√(1 + y) - 1`, for `y` the value of a nonzero binary32. -/
theorem kerM_spec (m : Mode) {small : Bool} {y : Binary64} (fy : Fin64 y) (h1 : -1 ≤ val y)
    (h0 : 1 / 2 ^ 149 ≤ |val y|) (h2 : |val y| ≤ 2 ^ 128)
    (hs : if small = true then |val y| ≤ 1 / 2 ^ 12 else 1 / 2 ^ 12 ≤ |val y|) :
    Fin64 (kerM m small y) ∧ |val (kerM m small y) - sqrt1pm1 (val y)| ≤ 1 / 2 ^ 26 * |sqrt1pm1 (val y)| := by
  obtain ⟨o1, o2⟩ : Fin64 (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3ff0000000000000 : Binary64) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨c1, c2⟩ : Fin64 (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3fe0000000000000 : Binary64) = 1 / 2 := by
    have := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨d1, d2⟩ : Fin64 (ExecFloat.Binary.ofNatBits 0x3fc0000000000000 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits 0x3fc0000000000000 : Binary64) = 1 / 8 := by
    have := of_decodes (w := 0x3fc0000000000000) (q := 1 / 8) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have big : (2 : ℝ) ^ 130 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 130 = 2 ^ (130 : ℤ) by norm_num]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have low : (2 : ℝ) ^ (-1022 : ℤ) ≤ 1 / 2 ^ 160 := by
    rw [show (1 : ℝ) / 2 ^ 160 = 2 ^ (-160 : ℤ) by rw [zpow_neg, one_div]; norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have t0 : 0 ≤ 1 + val y := by linarith only [h1]
  have R0 := Real.sqrt_nonneg (1 + val y)
  have RR : Real.sqrt (1 + val y) ^ 2 = 1 + val y := Real.sq_sqrt t0
  generalize hT : (2 : ℝ) ^ (1023 : ℤ) = T at big
  have y0 := abs_nonneg (val y)
  unfold sqrt1pm1
  set R := Real.sqrt (1 + val y) with hR
  unfold kerM
  dsimp only
  cases small
  · -- the difference
    rw [ite_eq_right Bool.false_ne_true] at hs ⊢
    obtain ⟨ft, vt⟩ := addM_spec m o1 fy (by
      rw [o2, abs_of_nonneg t0, hT]
      have := (abs_le.1 h2).2
      norm_num at big this ⊢; linarith only [big, this])
    have et := relM_add m (onGrid_val o1) (onGrid_val fy)
    rw [← vt, o2, abs_of_nonneg t0] at et
    set t := ExecFloat.Binary.add (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) y m
    obtain ⟨t1, t2⟩ := abs_le.1 et
    have t0' : 0 ≤ val t := by linarith only [t1, t0]
    obtain ⟨fs, vs⟩ := sqrtM_spec m ft t0'
    have w0 := Real.sqrt_nonneg (val t)
    have ww : Real.sqrt (val t) ^ 2 = val t := Real.sq_sqrt t0'
    set w := Real.sqrt (val t)
    -- `w` against `R`
    have hw : |w - R| ≤ 1 / 2 ^ 52 * R := by
      rcases R0.lt_or_eq with Rp | Rz
      · refine le_of_mul_le_mul_right ?_ Rp
        have f : (w - R) * (w + R) = val t - (1 + val y) := by linear_combination ww - RR
        calc |w - R| * R ≤ |w - R| * (w + R) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_left w0) (abs_nonneg _)
          _ = |val t - (1 + val y)| := by rw [← f, abs_mul, abs_of_nonneg (add_nonneg w0 R0)]
          _ ≤ _ := et.trans (le_of_eq (by rw [mul_assoc, ← sq, RR]))
      · rw [← Rz] at RR ⊢
        have z : 1 + val y = 0 := by linarith only [RR]
        rw [z, mul_zero, sub_zero] at et
        have z' : val t = 0 := abs_eq_zero.1 (le_antisymm et (abs_nonneg _))
        rw [z'] at ww
        have : w = 0 := by simpa using ww
        rw [this]; simp
    have es := roundAtM_err m w
    rw [← vs, show 2 * u = 1 / 2 ^ 52 by unfold u; norm_num, abs_of_nonneg w0] at es
    have hη : 2 * η ≤ 1 / 2 ^ 200 := by
      unfold η
      have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-201 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      rw [show (1 : ℝ) / 2 ^ 200 = 2 * 2 ^ (-201 : ℤ) by norm_num]; linarith only [this]
    set s := ExecFloat.Binary.sqrt t m
    -- `R` is not far above `|R - 1|`
    have q : (R - 1) * (R + 1) = val y := by linear_combination RR
    have rv : R + 1 ≤ 2 ^ 16 * |R - 1| := by
      have a : |R - 1| * (R + 1) = |val y| := by rw [← q, abs_mul, abs_of_nonneg (by linarith only [R0] : 0 ≤ R + 1)]
      have v0 := abs_nonneg (R - 1)
      by_cases c : R ≤ 2
      · have b : |val y| ≤ |R - 1| * 3 := by
          rw [← a]; exact mul_le_mul_of_nonneg_left (by linarith only [c]) v0
        norm_num at hs ⊢; linarith only [b, hs, c]
      · push Not at c
        have := le_abs_self (R - 1)
        norm_num; linarith only [this, c]
    have Rb : R ≤ 2 ^ 65 := by
      rw [hR, Real.sqrt_le_left (by positivity)]
      have := (abs_le.1 h2).2
      norm_num at this ⊢; linarith only [this]
    obtain ⟨w1, w2⟩ := abs_le.1 hw
    have sb : |val s - 1 - (R - 1)| ≤ 21 / 10 / 2 ^ 52 * (R + 1) := by
      have e : val s - 1 - (R - 1) = (val s - w) + (w - R) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      norm_num at hη es hw w2 ⊢; linarith only [hη, es, hw, w2, R0]
    obtain ⟨b1, b2⟩ := abs_le.1 sb
    obtain ⟨fb, vb⟩ := subM_spec m fs o1 (by
      rw [o2, abs_le, hT]
      norm_num at b1 b2 big Rb ⊢
      constructor <;> linarith only [b1, b2, R0, Rb, big])
    have eb := relM_sub m (onGrid_val fs) (onGrid_val o1)
    rw [← vb, o2] at eb
    refine ⟨fb, ?_⟩
    have tr := abs_sub_le (val (ExecFloat.Binary.sub s (ExecFloat.Binary.ofNatBits 0x3ff0000000000000) m))
      (val s - 1) (R - 1)
    have z := abs_sub_abs_le_abs_sub (val s - 1) (R - 1)
    have v0 := abs_nonneg (R - 1)
    norm_num at tr z eb sb rv ⊢
    linarith only [tr, z, eb, sb, rv, v0]
  · -- the series
    rw [ite_eq_left rfl] at hs ⊢
    obtain ⟨y1, y2⟩ := abs_le.1 hs
    have v0 : -1 / 1000 ≤ R - 1 := by
      have : 999 / 1000 ≤ R := Real.le_sqrt_of_sq_le (by norm_num at y1 ⊢; linarith only [y1])
      linarith only [this]
    obtain ⟨s1, s2⟩ := series hs v0 (by rw [show 1 + (R - 1) = R by ring]; exact RR)
    obtain ⟨fp, vp⟩ := mulM_spec m fy d1 (by
      rw [d2, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8), hT]
      norm_num at hs big ⊢; linarith only [hs, big])
    have ep := relM m (z := val y * (1 / 8)) (.inr (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]
      refine low.trans (le_trans ?_ (mul_le_mul_of_nonneg_right h0 (by norm_num))); norm_num))
    rw [d2] at vp
    rw [← vp] at ep
    set p := ExecFloat.Binary.mul y (ExecFloat.Binary.ofNatBits 0x3fc0000000000000) m
    have ep' : |val p - val y / 8| ≤ 1 / 2 ^ 52 * |val y| := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at ep
      rw [div_eq_mul_one_div (val y) 8]; refine ep.trans ?_; linarith only [y0]
    obtain ⟨p1, p2⟩ := abs_le.1 ep'
    obtain ⟨fd, vd⟩ := subM_spec m c1 fp (by
      rw [c2, abs_le, hT]; norm_num at p1 p2 hs y1 y2 big ⊢
      constructor <;> linarith only [p1, p2, hs, y1, y2, big])
    have ed := relM_sub m (onGrid_val c1) (onGrid_val fp)
    rw [← vd, c2] at ed
    set d := ExecFloat.Binary.sub (ExecFloat.Binary.ofNatBits 0x3fe0000000000000) p m
    have ed' : |val d - (1 / 2 - val y / 8)| ≤ 1 / 2 ^ 51 := by
      have a : |1 / 2 - val p| ≤ 3 / 4 := by
        norm_num at p1 p2 hs y1 y2
        rw [abs_le]; constructor <;> linarith only [p1, p2, hs, y1, y2]
      have b := abs_sub_le (val d) (1 / 2 - val p) (1 / 2 - val y / 8)
      rw [show 1 / 2 - val p - (1 / 2 - val y / 8) = -(val p - val y / 8) by ring, abs_neg] at b
      norm_num at ed ep' hs ⊢; linarith only [a, b, ed, ep', hs]
    obtain ⟨g1, g2⟩ := abs_le.1 ed'
    have dl : 1 / 4 ≤ |val d| := by
      refine le_trans ?_ (le_abs_self _)
      norm_num at g1 y2; linarith only [g1, y2]
    have du : |val d| ≤ 1 := by
      norm_num at g1 g2 y1 y2
      rw [abs_le]; constructor <;> linarith only [g1, g2, y1, y2]
    have pb : |val y * val d| ≤ |val y| := by rw [abs_mul]; exact mul_le_of_le_one_right y0 du
    obtain ⟨fa, va⟩ := mulM_spec m fy fd (by rw [hT]; norm_num at hs big; linarith only [pb, hs, big])
    have ea := relM m (z := val y * val d) (.inr (by
      rw [abs_mul]
      refine low.trans (le_trans ?_ (mul_le_mul h0 dl (by norm_num) y0)); norm_num))
    rw [← va] at ea
    refine ⟨fa, ?_⟩
    have k1 : |val y * val d - val y * (1 / 2 - val y / 8)| ≤ 1 / 2 ^ 51 * |val y| := by
      rw [← mul_sub, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right ed' y0
    have k2 := abs_sub_le (val (ExecFloat.Binary.mul y d m)) (val y * val d) (R - 1)
    have k3 := abs_sub_le (val y * val d) (val y * (1 / 2 - val y / 8)) (R - 1)
    generalize val y * (1 / 2 - val y / 8) = q at k1 k3 s1
    linarith only [k1, k2, k3, ea, s1, s2, pb, y0]

/-! ## The program -/

/-- The kernel on `[y, x]`. -/
def kerIR {Γ : List Ty} : Exp (.f64 :: .f32 :: Γ) .f64 :=
  .note (.rem "sqrt(1 + x) - 1: x/2 - x^2/8 for |x| < 2^-12, else the difference, which keeps 38 bits or more.") <|
    .let_ "a" (.mul64 (v# 0) (.sub64 (.f64 0x3fe0000000000000) (.mul64 (v# 0) (.f64 0x3fc0000000000000))))
  (.let_ "b" (.sub64 (.sqrt64 (.add64 (.f64 0x3ff0000000000000) (v# 1))) (.f64 0x3ff0000000000000))
    (.ite (.ult (.and (.bits (v# 3)) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (v# 1) (v# 0)))

/-- The test of `kerIR`. -/
def small (x : Binary32) : Bool :=
  decide ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat)

theorem kerIR_evalM {Γ : List Ty} (m : Mode) (pool : Nat → Binary32) (y : Binary64) (x : Binary32) (ρ : Env Γ) :
    kerIR.evalM m pool (.cons y (.cons x ρ)) = kerM m (small x) y := by
  simp only [kerIR, Exp.evalM, Env.get, kerM, small, decide_eq_true_eq]

/-- What the test says. -/
theorem small_spec {x : Binary32} (hx : F32.Fin32 x) :
    if small x = true then |F32.val x| ≤ 1 / 2 ^ 12 else 1 / 2 ^ 12 ≤ |F32.val x| := by
  have c := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  have e : F32.wordAbs32 0x39800000 = 1 / 2 ^ 12 := by unfold F32.wordAbs32; norm_num
  rw [e] at c
  unfold small
  rw [F32.word_abs_toNat _ (F32.bits32_lt x), show (0x39800000#32).toNat = 0x39800000 from rfl]
  rcases lt_trichotomy (ExecFloat.Binary.toNatBits x % 2 ^ 31) 0x39800000 with h | h | h
  · rw [ite_eq_left (decide_eq_true h)]; exact (c.1 h).le
  · rw [ite_eq_right (by rw [h]; decide)]; exact (c.2.1 h).ge
  · rw [ite_eq_right (by simpa using h.le)]; exact (c.2.2 h).le

end Mathri.Special.Exprel.F32.P0.Sq
