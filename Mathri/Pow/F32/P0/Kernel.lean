/-
The logarithm of the faithful binary32 powers with FMA (`Mathri.Pow.pqLog`): the kernel of `log2f`
with the tail `fma(w, fma(w·w, fma(w, Q4, Q3), fma(w, Q2, Q1)), Ll)`.

Under the obligation on the coefficients (`PqLInst`, checked by `interval` in
`Mathri.Pow.F32.P0.Cert`), `w·(Q1 + Q2·w + Q3·w² + Q4·w³)` is within `(3/4·2^-36 + 2^-55)·|w|` of
`log2 (1 + w)` on `|w| ≤ 1/256` (`pqLApprox`); with the rounding of the four operations the tail
keeps the promise `Mathri.Log2.L2TailOK` with `A = 2^-36` (`pqTail_ok`), and the kernel is within
`2^-35·|log2 x| + 8η` of `log2 x` (`pqLog_spec`).
-/
module

public import Mathri.Pow.F32.P0.Fn
public import Mathri.Log2.F32.Kernel
import Mathri.Log2.F32.Err
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats
open Mathri.Log2 (L2TailOK l2KerG_spec l2Rem le_add_η2)

set_option exponentiation.threshold 2000

/-- The obligations of the coefficient words of the logarithm, with their values `c1 … c4`: the
words decode to them, and `c1 + c2·w + c3·w² + c4·w³` is within `3/4·2^-36` of the Taylor
polynomial of `log2 (1 + w)/w` of degree `6`, in Horner form so that `interval` sees the
cancellation. -/
structure PqLInst (c1 c2 c3 c4 : ℚ) : Prop where
  dec : (F64.decodes pqL1 c1 && F64.decodes pqL2 c2 && F64.decodes pqL3 c3 &&
    F64.decodes pqL4 c4) = true
  bnd : |c1| ≤ 1443 / 1000 ∧ |c2| ≤ 73 / 100 ∧ |c3| ≤ 49 / 100 ∧ |c4| ≤ 37 / 100
  approx : ∀ w ∈ Set.Icc (-1 / 256 : ℝ) (1 / 256),
    |((c1 : ℝ) - 1 / Real.log 2) + w * (((c2 : ℝ) + 1 / (2 * Real.log 2)) +
      w * (((c3 : ℝ) - 1 / (3 * Real.log 2)) + w * (((c4 : ℝ) + 1 / (4 * Real.log 2)) +
        w * (-1 / (5 * Real.log 2) + w * (1 / (6 * Real.log 2) + w * (-1 / (7 * Real.log 2)))))))| ≤
      3 / 4 / 2 ^ 36

/-- **The approximation**: `w·(c1 + c2·w + c3·w² + c4·w³)` against `log2 (1 + w)`. -/
theorem pqLApprox {c1 c2 c3 c4 : ℚ} (hI : PqLInst c1 c2 c3 c4) {w : ℝ} (hw : |w| ≤ 1 / 256) :
    |w * (((c1 : ℝ) + w * (c2 : ℝ)) + w * w * ((c3 : ℝ) + w * (c4 : ℝ))) - Real.logb 2 (1 + w)| ≤
      (3 / 4 / 2 ^ 36 + 1 / 2 ^ 55) * |w| := by
  set L := Real.log 2 with hLd
  have hL0 : 0 < L := Real.log_pos (by norm_num)
  have hob := hI.approx w ⟨by linarith [(abs_le.1 hw).1], (abs_le.1 hw).2⟩
  have hT := l2Rem hw
  set R := ((c1 : ℝ) - 1 / L) + w * (((c2 : ℝ) + 1 / (2 * L)) +
      w * (((c3 : ℝ) - 1 / (3 * L)) + w * (((c4 : ℝ) + 1 / (4 * L)) +
        w * (-1 / (5 * L) + w * (1 / (6 * L) + w * (-1 / (7 * L))))))) with hRd
  set S := w - w ^ 2 / 2 + w ^ 3 / 3 - w ^ 4 / 4 + w ^ 5 / 5 - w ^ 6 / 6 + w ^ 7 / 7 with hS
  have e : w * (((c1 : ℝ) + w * (c2 : ℝ)) + w * w * ((c3 : ℝ) + w * (c4 : ℝ))) -
      Real.logb 2 (1 + w) = w * R - (Real.log (1 + w) - S) / L := by
    rw [Mathri.Real.logb2_eq, hS, hRd]; field_simp; ring
  rw [e]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  have : |w| * |R| ≤ |w| * (3 / 4 / 2 ^ 36) := mul_le_mul_of_nonneg_left hob (abs_nonneg w)
  linarith only [this, hT]

/-- The error of `fma(w·w, fma(w, c4, c3), fma(w, c2, c1))`, on real numbers. -/
private theorem pqLPoly_real {w c1 c2 c3 c4 a b m q : ℝ} (hw : |w| ≤ 1 / 256)
    (hc1 : |c1| ≤ 1443 / 1000) (hc2 : |c2| ≤ 73 / 100) (hc3 : |c3| ≤ 49 / 100)
    (hc4 : |c4| ≤ 37 / 100)
    (ea : |a - (w * c4 + c3)| ≤ u * |w * c4 + c3| + η)
    (eb : |b - (w * c2 + c1)| ≤ u * |w * c2 + c1| + η)
    (em : |m - w * w| ≤ u * |w * w| + η)
    (eq : |q - (m * a + b)| ≤ u * |m * a + b| + η) :
    |q - ((c1 + w * c2) + w * w * (c3 + w * c4))| ≤ 3 * u + 3 * η ∧ |q| ≤ 145 / 100 := by
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  rw [u_eq] at ea eb em eq ⊢
  generalize η = E at hη0 hη1 ea eb em eq ⊢
  have hw0 := abs_nonneg w
  -- `a`
  have ba : |w * c4 + c3| ≤ 4915 / 10000 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hw hc4
    linarith only [this, hc3]
  have hua : 1 / 9007199254740992 * |w * c4 + c3| ≤ 1 / 9007199254740992 * (4915 / 10000) :=
    mul_le_mul_of_nonneg_left ba (by norm_num)
  have da : |a - (c3 + w * c4)| ≤ 1 / 9007199254740992 * (4915 / 10000) + E := by
    rw [show c3 + w * c4 = w * c4 + c3 by ring]; linarith only [ea, hua]
  have ha : |a| ≤ 4916 / 10000 := by
    have := abs_le_of_sub ea; linarith only [this, ba, hua, hη1]
  -- `b`
  have bb : |w * c2 + c1| ≤ 14459 / 10000 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hw hc2
    linarith only [this, hc1]
  have hub : 1 / 9007199254740992 * |w * c2 + c1| ≤ 1 / 9007199254740992 * (14459 / 10000) :=
    mul_le_mul_of_nonneg_left bb (by norm_num)
  have db : |b - (c1 + w * c2)| ≤ 1 / 9007199254740992 * (14459 / 10000) + E := by
    rw [show c1 + w * c2 = w * c2 + c1 by ring]; linarith only [eb, hub]
  have hb : |b| ≤ 1446 / 1000 := by
    have := abs_le_of_sub eb; linarith only [this, bb, hub, hη1]
  -- `m`
  have bw2 : |w * w| ≤ 1 / 65536 := by
    have := pm hw hw; linarith only [this]
  have hum : 1 / 9007199254740992 * |w * w| ≤ 1 / 9007199254740992 * (1 / 65536) :=
    mul_le_mul_of_nonneg_left bw2 (by norm_num)
  have dm : |m - w * w| ≤ 1 / 9007199254740992 * (1 / 65536) + E := by linarith only [em, hum]
  have hm : |m| ≤ 1 / 65535 := by
    have := abs_le_of_sub em; linarith only [this, bw2, hum, hη1]
  -- `m·a` against `w²·(c3 + w·c4)`
  have h1 : |m * a - w * w * a| ≤ (1 / 9007199254740992 * (1 / 65536) + E) * (4916 / 10000) := by
    rw [← sub_mul, abs_mul]
    exact mul_le_mul dm ha (abs_nonneg _) (by positivity)
  have h2 : |w * w * a - w * w * (c3 + w * c4)| ≤
      1 / 65536 * (1 / 9007199254740992 * (4915 / 10000) + E) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul bw2 da (abs_nonneg _) (by norm_num)
  -- `q`
  have bq : |m * a + b| ≤ 1447 / 1000 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hm ha
    linarith only [this, hb]
  have huq : 1 / 9007199254740992 * |m * a + b| ≤ 1 / 9007199254740992 * (1447 / 1000) :=
    mul_le_mul_of_nonneg_left bq (by norm_num)
  constructor
  · have e : q - ((c1 + w * c2) + w * w * (c3 + w * c4)) = (q - (m * a + b)) +
        (m * a - w * w * a) + (w * w * a - w * w * (c3 + w * c4)) + (b - (c1 + w * c2)) := by ring
    rw [e]
    refine (abs_add4 _ _ _ _).trans ?_
    nlinarith only [eq, huq, h1, h2, db, hη0, hη1]
  · have := abs_le_of_sub eq; linarith only [this, bq, huq, hη1]

theorem cast_abs_le'' {q c : ℚ} (h : |q| ≤ c) : |(q : ℝ)| ≤ c := by
  have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this

/-- **The tail's promise**: within `2^-36·|w| + 2η` of `log2 (1 + w)`, before the last rounding. -/
theorem pqTail_ok {c1 c2 c3 c4 : ℚ} (hI : PqLInst c1 c2 c3 c4) : L2TailOK pqTail (1 / 2 ^ 36) := by
  intro w ll hwf hw hlf hll
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := F64.of_decodes d1
  obtain ⟨f2, v2⟩ := F64.of_decodes d2
  obtain ⟨f3, v3⟩ := F64.of_decodes d3
  obtain ⟨f4, v4⟩ := F64.of_decodes d4
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hI.bnd
  have r1 := cast_abs_le'' hc1
  have r2 := cast_abs_le'' hc2
  have r3 := cast_abs_le'' hc3
  have r4 := cast_abs_le'' hc4
  push_cast at r1 r2 r3 r4
  have b1 : |val (f64w pqL1)| ≤ 1443 / 1000 := by rw [v1]; exact r1
  have b2 : |val (f64w pqL2)| ≤ 73 / 100 := by rw [v2]; exact r2
  have b3 : |val (f64w pqL3)| ≤ 49 / 100 := by rw [v3]; exact r3
  have b4 : |val (f64w pqL4)| ≤ 37 / 100 := by rw [v4]; exact r4
  obtain ⟨ga, ea, aa⟩ := rn_fma hwf f4 f3 hw b4 b3 (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rn_fma hwf f2 f1 hw b2 b1 (by norm_num)
  obtain ⟨gm, em, am⟩ := rn_mul hwf hwf hw hw (by norm_num)
  obtain ⟨gq, eq, aq⟩ := rn_fma gm ga gb am aa ab (by norm_num)
  rw [v1, v2, v3, v4] at *
  obtain ⟨hq, hqa⟩ := pqLPoly_real hw r1 r2 r3 r4 ea eb em eq
  set q := ExecFloat.Binary.fma (w * w) (ExecFloat.Binary.fma w (f64w pqL4) (f64w pqL3))
    (ExecFloat.Binary.fma w (f64w pqL2) (f64w pqL1)) with hqd
  obtain ⟨gt, et, -⟩ := rn_fma hwf gq hlf hw hqa hll (by norm_num)
  have happ := pqLApprox hI hw
  have hη0 : 0 ≤ η := by positivity
  have hη1 : η ≤ 1 / 2 ^ 200 := η_le
  have hw0 := abs_nonneg (val w)
  set P := ((c1 : ℝ) + val w * (c2 : ℝ)) + val w * val w * ((c3 : ℝ) + val w * (c4 : ℝ)) with hPd
  -- `p = w·q`
  have hp : |val w * val q - Real.logb 2 (1 + val w)| ≤ 1 / 2 ^ 36 * |val w| + 2 * η := by
    have e : val w * val q - Real.logb 2 (1 + val w) =
        val w * (val q - P) + (val w * P - Real.logb 2 (1 + val w)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have h1 : |val w| * |val q - P| ≤ |val w| * (3 * u) + 1 / 256 * (3 * η) := by
      have := mul_le_mul_of_nonneg_left hq hw0
      rw [mul_add] at this
      have h2 : |val w| * (3 * η) ≤ 1 / 256 * (3 * η) := mul_le_mul_of_nonneg_right hw (by positivity)
      exact this.trans (add_le_add le_rfl h2)
    have hc : 3 * u + (3 / 4 / 2 ^ 36 + 1 / 2 ^ 55) ≤ 1 / 2 ^ 36 := by rw [u_eq]; norm_num
    have h3 : |val w| * (3 * u) + (3 / 4 / 2 ^ 36 + 1 / 2 ^ 55) * |val w| ≤
        1 / 2 ^ 36 * |val w| := by
      have := mul_le_mul_of_nonneg_right hc hw0
      linarith only [this]
    linarith only [h1, h3, happ, hη0]
  refine ⟨gt, ?_, val w * val q, hp, et⟩
  -- `|t| ≤ 1`
  have hb := abs_le_of_sub et
  have hpl : |val w * val q + val ll| ≤ 1 / 128 := by
    refine (abs_add_le _ _).trans ?_
    have := pm hw hqa
    linarith only [this, hll]
  have hu : u * |val w * val q + val ll| ≤ 1 * (1 / 128) :=
    mul_le_mul (by rw [u_eq]; norm_num) hpl (abs_nonneg _) (by norm_num)
  have hη2 : η ≤ 1 / 2 := η_le.trans (by norm_num)
  exact hb.trans ((add_le_add hpl (add_le_add hu hη2)).trans (by norm_num))

/-- **The logarithm** against `log2 x`: within `2^-35·|log2 x| + 8η`. -/
theorem pqLog_spec {c1 c2 c3 c4 : ℚ} (hI : PqLInst c1 c2 c3 c4) {x : Binary32} (hx : F32.Fin32 x)
    (hpos : 0 < F32.val x) :
    Fin64 (pqLog x) ∧
      |val (pqLog x) - Real.logb 2 (F32.val x)| ≤ 1 / 2 ^ 35 * |Real.logb 2 (F32.val x)| + 8 * η := by
  obtain ⟨hf, hb⟩ := l2KerG_spec Log2.F32.Inst.inst.tab (by norm_num) (by norm_num) (pqTail_ok hI)
    hx hpos
  refine ⟨hf, hb.trans (add_le_add_left (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)) _)⟩
  rw [u_eq]
  split_ifs <;> norm_num

end Mathri.Pow
