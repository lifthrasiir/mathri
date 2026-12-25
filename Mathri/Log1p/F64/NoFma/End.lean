/-
The ends of the fast paths of the correctly rounded logarithms without FMA, from the rest `a` up to
`2^-20·|s + t|` (`Mathri.Log.LFPreN`). Each FMA is a product and a sum:

    h = s + t,  v2 = v·v
    q = v2·(v2·(v·P5 + P4) + (v·P3 + P2)) + (v·P1 + P0),  l = v2·q + (((s - h) + t) + a)

The products of the polynomial are small against its sums, so `q` is as good as with FMA; `v2·q` rounds
once more, `B·2^-53·v²` at most, and the test's constant pays for it (`hcN`):

* `lpnHL_spec`: `h + l` against the result;
* `lfOutN_spec`: the rounding test, with `e = v2·cE + |h|·2^-69`;
* `lfHLN_p0`: `h + l` is faithful;  `lfHLN_in`: the neighbour test, with `w = w0 - v2·cE`.
-/
module

public import Mathri.Log.F64.CR.NoFma.End
public import Mathri.Log1p.F64.DDEnd
import Mathri.F64.Exact
import Mathri.Log2.F64.Kernel

@[expose] public section

namespace Mathri.Log

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log.LFN (lfQN lfHLN)

set_option exponentiation.threshold 2000

/-- `2^-69`. -/
def wP69 : Nat := 0x3ba0000000000000

/-! ## The Lean model -/

/-- `h + l`, and the test: a word that is `0` when both ends round alike. -/
def lfOutN (P : LFWords) (v s t a : Binary64) : Binary64 × BitVec 64 :=
  let hl := lfHLN P v s t a
  let e := v * v * d64 P.cE + lfAbs hl.1 * d64 wP69
  (hl.1 + hl.2, BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hl.1 + (hl.2 - e))) ^^^
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (hl.1 + (hl.2 + e))))

/-- The width of the neighbour test. -/
def lfNbrWN (P : LFWords) (v h : Binary64) : Binary64 := nbrHalf wNbrD h - v * v * d64 P.cE

/-- The ends of the neighbour test. -/
def lfNbrN (P : LFWords) (v s t a : Binary64) : Binary64 × Binary64 :=
  let hl := lfHLN P v s t a
  (hl.1 + (hl.2 - lfNbrWN P v hl.1), hl.1 + (hl.2 + lfNbrWN P v hl.1))

/-! ## The polynomial -/

/-- `RN(RN(a·b) + c)` against `A·b + C`. -/
private theorem madd_ok {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {A B C : ℝ}
    (ha : |val a| ≤ A) (hb : |val b| ≤ B) (hc : |val c| ≤ C) (hA : A ≤ 1) (hB : B ≤ 1) (hC : C ≤ 2 ^ 11) :
    Fin64 (a * b + c) ∧ |val (a * b + c) - (val a * val b + val c)| ≤
      (2001 / 1000 * (A * B) + C) / 2 ^ 53 + 3 / 2 ^ 200 ∧
      |val (a * b + c)| ≤ (1 + 1 / 2 ^ 50) * (A * B + C) + 1 / 2 ^ 198 := by
  have hA0 := (abs_nonneg _).trans ha
  have hB0 := (abs_nonneg _).trans hb
  have hC0 := (abs_nonneg _).trans hc
  have hab : |val a * val b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hA0
  have hAB : A * B ≤ 1 := by
    have := mul_le_mul hA hB hB0 (by norm_num); linarith only [this]
  have hAB0 : 0 ≤ A * B := mul_nonneg hA0 hB0
  obtain ⟨f1, r1⟩ := lf_mul fa fb (by linarith only [hab, hAB])
  obtain ⟨e1, b1⟩ := r1.abs_le hab
  have h1 := abs_add_le (val (a * b)) (val c)
  obtain ⟨f2, r2⟩ := lf_add f1 fc (by linarith only [h1, b1, hAB, hc, hC])
  obtain ⟨e2, b2⟩ := r2.abs_le (X := A * B + A * B / 2 ^ 53 + 1 / 2 ^ 200 + C)
    (by linarith only [h1, b1, hc])
  refine ⟨f2, ?_, by linarith only [b2, hAB0, hC0]⟩
  have h2 := abs_add_le (val (a * b + c) - (val (a * b) + val c)) (val (a * b) - val a * val b)
  rw [show val (a * b + c) - (val (a * b) + val c) + (val (a * b) - val a * val b) =
    val (a * b + c) - (val a * val b + val c) by ring] at h2
  linarith only [h2, e1, e2, hAB0]

/-- A product of two approximations. -/
private theorem prod_close {W v2 b B' db Bb : ℝ} (hW0 : 0 ≤ W) (rv : Rnd v2 W) (hb : |b| ≤ Bb)
    (hd : |b - B'| ≤ db) : |v2 * b - W * B'| ≤ (W / 2 ^ 53 + 1 / 2 ^ 200) * Bb + W * db := by
  rw [Rnd, abs_of_nonneg hW0] at rv
  rw [show v2 * b - W * B' = (v2 - W) * b + W * (b - B') by ring]
  have h := abs_add_le ((v2 - W) * b) (W * (b - B'))
  rw [abs_mul, abs_mul, abs_of_nonneg hW0] at h
  have m1 := mul_le_mul rv hb (abs_nonneg _) (by positivity)
  have m2 := mul_le_mul_of_nonneg_left hd hW0
  linarith only [h, m1, m2]

/-- **The quintic without FMA.** -/
theorem lfQN_spec {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v v2 : Binary64} (fv : Fin64 v)
    (hv : |val v| ≤ 23 / 4000) (fv2 : Fin64 v2) (rv2 : Rnd (val v2) (val v * val v)) :
    Fin64 (lfQN P v v2) ∧
      |val (lfQN P v v2) - quintR p0 p1 p2 p3 p4 p5 (val v)| ≤ 205 / 100 * (B : ℝ) / 2 ^ 53 ∧
      |val (lfQN P v v2)| ≤ 101 / 100 * (B : ℝ) := by
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨⟨⟨⟨⟨⟨d0, d1⟩, d2⟩, d3⟩, d4⟩, d5⟩, -⟩ := hd
  obtain ⟨f0, w0⟩ := of_decodes d0
  obtain ⟨f1, w1⟩ := of_decodes d1
  obtain ⟨f2, w2⟩ := of_decodes d2
  obtain ⟨f3, w3⟩ := of_decodes d3
  obtain ⟨f4, w4⟩ := of_decodes d4
  obtain ⟨f5, w5⟩ := of_decodes d5
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, b0⟩, b1⟩, b2⟩, b3⟩, b4⟩, b5⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace b0 := cast b0; replace b1 := cast b1
  replace b2 := cast b2; replace b3 := cast b3; replace b4 := cast b4; replace b5 := cast b5
  push_cast at hB0 hB1 b0 b1 b2 b3 b4 b5
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  have hv2 : |val v2| ≤ 11 / 10 / 2 ^ 14 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  have lin : ∀ {x y : Binary64} {X Y : ℚ}, Fin64 x → Fin64 y → val x = X → val y = Y → |(X : ℝ)| ≤ B →
      |(Y : ℝ)| ≤ B → Fin64 (v * x + y) ∧
        |val (v * x + y) - (val v * X + Y)| ≤ 1012 / 1000 * B / 2 ^ 53 + 3 / 2 ^ 200 ∧
        |val (v * x + y)| ≤ 1006 / 1000 * B := by
    intro x y X Y fx fy hx hy hX hY
    obtain ⟨f, e, b⟩ := madd_ok (B := (B : ℝ)) (C := (B : ℝ)) fv fx fy hv (by rw [hx]; exact hX) (by rw [hy]; exact hY) (by norm_num)
      (by linarith only [hB1]) (by linarith only [hB1])
    rw [hx, hy] at e
    exact ⟨f, by linarith only [e, hB0], by linarith only [b, hB0]⟩
  obtain ⟨g1, e1, s1⟩ := lin f5 f4 w5 w4 b5 b4
  obtain ⟨g2, e2, s2⟩ := lin f3 f2 w3 w2 b3 b2
  obtain ⟨g3, e3, s3⟩ := lin f1 f0 w1 w0 b1 b0
  unfold lfQN
  set t1 := v * d64 P.p5 + d64 P.p4
  set t2 := v * d64 P.p3 + d64 P.p2
  set t3 := v * d64 P.p1 + d64 P.p0
  obtain ⟨g4, e4, s4⟩ := madd_ok fv2 g1 g2 hv2 s1 s2 (by norm_num) (by linarith only [hB1])
    (by linarith only [hB1])
  have c1 := prod_close hW0 rv2 s1 e1
  set u := v2 * t1 + t2
  have hu : |val u| ≤ 1007 / 1000 * B := by linarith only [s4, hB0]
  have eu : |val u - (val v * val v * (val v * p5 + p4) + (val v * p3 + p2))| ≤
      203 / 100 * B / 2 ^ 53 := by
    have h1 := abs_add_le (val u - (val v2 * val t1 + val t2))
      ((val v2 * val t1 - val v * val v * (val v * p5 + p4)) + (val t2 - (val v * p3 + p2)))
    have h2 := abs_add_le (val v2 * val t1 - val v * val v * (val v * p5 + p4))
      (val t2 - (val v * p3 + p2))
    rw [show val u - (val v2 * val t1 + val t2) +
      ((val v2 * val t1 - val v * val v * (val v * p5 + p4)) + (val t2 - (val v * p3 + p2))) =
      val u - (val v * val v * (val v * p5 + p4) + (val v * p3 + p2)) by ring] at h1
    have m1 := mul_le_mul_of_nonneg_right hW1 (by linarith only [hB0] : 0 ≤ 2018 / 1000 * (B : ℝ) / 2 ^ 53 + 3 / 2 ^ 200)
    linarith only [h1, h2, e4, c1, e2, m1, hB0]
  obtain ⟨g5, e5, s5⟩ := madd_ok fv2 g4 g3 hv2 hu s3 (by norm_num) (by linarith only [hB1])
    (by linarith only [hB1])
  have c2 := prod_close hW0 rv2 hu eu
  refine ⟨g5, ?_, by linarith only [s5, hB0]⟩
  have h1 := abs_add_le (val (v2 * u + t3) - (val v2 * val u + val t3))
    ((val v2 * val u - val v * val v * (val v * val v * (val v * p5 + p4) + (val v * p3 + p2))) +
      (val t3 - (val v * p1 + p0)))
  have h2 := abs_add_le
    (val v2 * val u - val v * val v * (val v * val v * (val v * p5 + p4) + (val v * p3 + p2)))
    (val t3 - (val v * p1 + p0))
  rw [show val (v2 * u + t3) - (val v2 * val u + val t3) +
    ((val v2 * val u - val v * val v * (val v * val v * (val v * p5 + p4) + (val v * p3 + p2))) +
      (val t3 - (val v * p1 + p0))) =
    val (v2 * u + t3) - quintR p0 p1 p2 p3 p4 p5 (val v) by unfold quintR; ring] at h1
  have m1 := mul_le_mul_of_nonneg_right hW1 (by linarith only [hB0] : 0 ≤ 3037 / 1000 * (B : ℝ) / 2 ^ 53)
  linarith only [h1, h2, e5, c2, e3, m1, hB0]

/-! ## `h + l` -/

/-- **The head and the tail** against the result. -/
theorem lpnHL_spec {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreN G κ v s t a Y) :
    Fin64 (v * v) ∧ Rnd (val (v * v)) (val v * val v) ∧ val v * val v ≤ 1 / 2 ^ 14 ∧
      Fin64 (lfHLN P v s t a).1 ∧ Rnd (val (lfHLN P v s t a).1) (val s + val t) ∧
      Fin64 (lfHLN P v s t a).2 ∧
      |val (lfHLN P v s t a).1 + val (lfHLN P v s t a).2 - Y| ≤
        (52 / 10 * (B : ℝ) + (φ + κ)) / 2 ^ 53 * (val v * val v) +
          145 / 100 / 2 ^ 70 * |val s + val t| ∧
      |val (lfHLN P v s t a).2| ≤ 103 / 100 * (B : ℝ) * (val v * val v) + |val s + val t| / 2 ^ 19 := by
  obtain ⟨fv, fs, ft, fa, hv, hsg, hsb, htb, ht, hM0, ha, hY⟩ := H
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1
  push_cast at hB0 hB1
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2⟩ := lf_mul fv fv (by rw [abs_of_nonneg hW0]; linarith only [hW1])
  have bv2 : |val (v * v)| ≤ val v * val v + val v * val v / 2 ^ 53 + 1 / 2 ^ 200 :=
    (rv2.abs_le (by rw [abs_of_nonneg hW0])).2
  obtain ⟨fh, fe1, he1⟩ := l64_f2s fs ft hsg hsb htb ht
  have hst : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  have rh : Rnd (val (s + t)) (val s + val t) := by rw [Rnd, add_val fh]; exact rn_err _
  obtain ⟨eh, -⟩ := rh.abs_le le_rfl
  have be1 : |val ((s - (s + t)) + t)| ≤ |val s + val t| / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [show val ((s - (s + t)) + t) = -(val (s + t) - (val s + val t)) by linarith only [he1], abs_neg]
    exact eh
  have b0 : |val ((s - (s + t)) + t) + val a| ≤ 101 / 100 * |val s + val t| / 2 ^ 20 := by
    have := abs_add_le (val ((s - (s + t)) + t)) (val a); linarith only [this, be1, ha, hM0]
  obtain ⟨fl0, rl0⟩ := lf_add fe1 fa (by linarith only [b0, hst])
  obtain ⟨d0, bl0⟩ := rl0.abs_le b0
  obtain ⟨fq, hqQ, hq⟩ := lfQN_spec hP fv hv fv2 rv2
  unfold lfHLN
  dsimp only
  set l0 := ((s - (s + t)) + t) + a
  set q := lfQN P v (v * v)
  obtain ⟨fl, el, bl⟩ := madd_ok fv2 fq fl0 bv2 hq bl0 (by linarith only [hW1]) (by linarith only [hB1])
    (by linarith only [hst])
  have hBW : 0 ≤ (B : ℝ) * (val v * val v) := mul_nonneg (by linarith only [hB0]) hW0
  have hG := hP.poly (val v) hv
  have c0 := prod_close hW0 rv2 hq hqQ
  refine ⟨fv2, rv2, hW1, fh, rh, fl, ?_, by linarith only [bl, hBW, hB0, hB1, hM0]⟩
  set Q := quintR p0 p1 p2 p3 p4 p5 (val v)
  set l := v * v * q + l0
  have e : val (s + t) + val l - Y = (val l - (val (v * v) * val q + val l0)) +
      (val (v * v) * val q - val v * val v * Q) + (val v * val v * Q - G (val v)) +
      (val l0 - (val ((s - (s + t)) + t) + val a)) +
      (val s + val t + val a + G (val v) - Y) := by linarith only [he1]
  rw [e]
  have a1 := abs_add_le ((val l - (val (v * v) * val q + val l0)) +
      (val (v * v) * val q - val v * val v * Q) + (val v * val v * Q - G (val v)) +
      (val l0 - (val ((s - (s + t)) + t) + val a))) (val s + val t + val a + G (val v) - Y)
  have a2 := abs_add_le ((val l - (val (v * v) * val q + val l0)) +
      (val (v * v) * val q - val v * val v * Q) + (val v * val v * Q - G (val v)))
      (val l0 - (val ((s - (s + t)) + t) + val a))
  have a3 := abs_add_le ((val l - (val (v * v) * val q + val l0)) +
      (val (v * v) * val q - val v * val v * Q)) (val v * val v * Q - G (val v))
  have a4 := abs_add_le (val l - (val (v * v) * val q + val l0))
      (val (v * v) * val q - val v * val v * Q)
  linarith only [a1, a2, a3, a4, el, c0, hG, d0, hY, hBW, hB0, hB1, hM0]

/-- `lpnHL_spec` as `hl_real` takes it. -/
private theorem hl_nofma {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} {L : ℝ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5)
    (hcN : 63 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreN G κ v s t a Y) (hL : L ≤ 24 / 10) (hcL : cE * L ≤ 7)
    (hvv : val v * val v ≤ 17 / 1000 * (|val s + val t| * L)) :
    0 ≤ (cE : ℝ) ∧ (cE : ℝ) ≤ 16 ∧
    (52 / 10 * (B : ℝ) + (φ + κ)) + 103 / 100 * B + 1 / 100 ≤ 99 / 100 * cE ∧
    cE * (val v * val v) ≤ 1191 / 10000 * |val s + val t| ∧
      99 / 100 * |val s + val t| ≤ |val (lfHLN P v s t a).1| ∧
      |val (lfHLN P v s t a).1| ≤ 1001 / 1000 * |val s + val t| ∧
      |val (lfHLN P v s t a).2| ≤ 4 / 100 * |val s + val t| ∧
      |val (lfHLN P v s t a).1 + val (lfHLN P v s t a).2 - Y| ≤ |val s + val t| / 2 ^ 56 ∧
      94 / 100 * |val s + val t| ≤ |Y| := by
  obtain ⟨-, -, -, fh, rh, fl, c1, c2⟩ := lpnHL_spec hP H
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, hφ⟩, hκ⟩, hc1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace hc1 := cast hc1; replace hcN := cast hcN
  replace hφ := cast hφ; replace hκ := cast hκ
  push_cast at hB0 hB1 hc1 hcN hφ hκ
  have hc0 : 0 ≤ (cE : ℝ) := by linarith only [hcN, hB0, hφ, hκ]
  have hC : (52 / 10 * (B : ℝ) + (φ + κ)) + 103 / 100 * B + 1 / 100 ≤ 99 / 100 * cE := by
    linarith only [hcN, hB0]
  exact ⟨hc0, hc1, hC, hl_real (by linarith only [hB0]) hB1 hc0 hC hL (mul_self_nonneg _) hvv hcL rfl
    H.hM0 rh (c1.trans (by linarith only [abs_nonneg (val s + val t)])) c2⟩

/-- **The faithful end.** -/
theorem lfHLN_p0 {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} {L : ℝ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5)
    (hcN : 63 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreN G κ v s t a Y) (hL : L ≤ 24 / 10) (hcL : cE * L ≤ 7)
    (hvv : val v * val v ≤ 17 / 1000 * (|val s + val t| * L)) :
    Fin64 ((lfHLN P v s t a).1 + (lfHLN P v s t a).2) ∧
      |val ((lfHLN P v s t a).1 + (lfHLN P v s t a).2) - Y| ≤ ulp Y := by
  obtain ⟨-, -, -, fh, -, fl, -, -⟩ := lpnHL_spec hP H
  obtain ⟨-, -, -, -, -, h2, hl, hd, hY⟩ := hl_nofma hP hcN H hL hcL hvv
  exact p0_end fh fl ((abs_add_le _ _).trans (by linarith only [H.hsb, H.htb])) (abs_nonneg _) h2 hl hd hY

/-- `v²·cE`. -/
private theorem v2cE {v2 e : Binary64} {W cE M : ℝ} (fv2 : Fin64 v2) (fe : Fin64 e)
    (we : val e = cE / 2 ^ 53) (rv : Rnd (val v2) W) (hW0 : 0 ≤ W) (hW1 : W ≤ 1 / 2 ^ 14) (hc0 : 0 ≤ cE)
    (hc1 : cE ≤ 16) (k1 : cE * W ≤ 1191 / 10000 * M) (hM0 : 1 / 2 ^ 60 ≤ M) :
    Fin64 (v2 * e) ∧ Rnd (val (v2 * e)) (val v2 * (cE / 2 ^ 53)) ∧
      |val v2 * (cE / 2 ^ 53) - cE * W / 2 ^ 53| ≤ 12 / 100 * M / 2 ^ 105 ∧
      |val v2 * (cE / 2 ^ 53)| ≤ 12 / 100 * M / 2 ^ 53 := by
  have hv2 : |val v2| ≤ 1 := by
    have := (rv.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  have he : |cE / 2 ^ 53| ≤ 1 := by rw [abs_of_nonneg (by positivity)]; linarith only [hc1]
  obtain ⟨f, r⟩ := lf_mul fv2 fe (by
    rw [we, abs_mul]; have := mul_le_mul hv2 he (abs_nonneg _) (by norm_num); linarith only [this])
  rw [we] at r
  rw [Rnd, abs_of_nonneg hW0] at rv
  have hd : |val v2 * (cE / 2 ^ 53) - cE * W / 2 ^ 53| ≤ 12 / 100 * M / 2 ^ 105 := by
    rw [show val v2 * (cE / 2 ^ 53) - cE * W / 2 ^ 53 = (val v2 - W) * (cE / 2 ^ 53) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ cE / 2 ^ 53)]
    have := mul_le_mul_of_nonneg_right rv (by positivity : 0 ≤ cE / 2 ^ 53)
    linarith only [this, k1, hM0, hc1]
  refine ⟨f, r, hd, ?_⟩
  have := abs_sub_abs_le_abs_sub (val v2 * (cE / 2 ^ 53)) (cE * W / 2 ^ 53)
  rw [abs_of_nonneg (by positivity : 0 ≤ cE * W / 2 ^ 53)] at this
  linarith only [this, hd, k1, hM0]

/-- **The width of the rounding test**, `e = v2·cE + 2^-69·|h|`: small, and more than the error of `h + l`
and the rounding of `l ∓ e`. -/
theorem lfHLN_width {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} {L : ℝ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5)
    (hcN : 63 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreN G κ v s t a Y) (hL : L ≤ 24 / 10) (hcL : cE * L ≤ 7)
    (hvv : val v * val v ≤ 17 / 1000 * (|val s + val t| * L)) :
    let h := (lfHLN P v s t a).1
    let l := (lfHLN P v s t a).2
    let e := v * v * d64 P.cE + lfAbs h * d64 wP69
    Fin64 h ∧ Fin64 l ∧ Fin64 e ∧ 99 / 100 * |val s + val t| ≤ |val h| ∧ |val h| ≤ 1102 ∧
      0 ≤ val e ∧ val e ≤ 1 ∧ val e ≤ 1205 / 10000 / 2 ^ 53 * |val s + val t| ∧
      |val h + val l - Y| + (|val l| + val e) / 2 ^ 53 + 1 / 2 ^ 190 ≤ val e := by
  intro h l e
  obtain ⟨fv2, rv2, hW1, fh, rh, fl, c1, c2⟩ := lpnHL_spec hP H
  obtain ⟨hc0, hc1, hC, k1, h1, h2, hl, -, -⟩ := hl_nofma hP hcN H hL hcL hvv
  have hM0 := H.hM0
  have hM1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [H.hsb, H.htb])
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨fE, wE⟩ := of_decodes hd.2
  push_cast at wE
  obtain ⟨f69, w69⟩ := of_decodes (w := wP69) (q := 1 / 2 ^ 69) (by decide +kernel)
  push_cast at w69
  set M := |val s + val t|
  obtain ⟨fp, rp, dp, bp⟩ := v2cE fv2 fE wE rv2 hW0 hW1 hc0 hc1 k1 hM0
  obtain ⟨fab, vab⟩ := lfAbs_spec fh
  have bh : |(|val h|) * (1 / 2 ^ 69 : ℝ)| ≤ 1001 / 1000 * M / 2 ^ 69 := by
    rw [abs_mul, abs_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2 ^ 69)]; linarith only [h2]
  obtain ⟨fw, rw'⟩ := lf_mul fab f69 (by rw [vab, w69]; exact bh.trans (by linarith only [hM1]))
  rw [vab, w69] at rw'
  obtain ⟨ep, up⟩ := rp.abs_le bp
  obtain ⟨ew, uw⟩ := rw'.abs_le bh
  have h3 := abs_add_le (val (v * v * d64 P.cE)) (val (lfAbs h * d64 wP69))
  have bs : |val (v * v * d64 P.cE) + val (lfAbs h * d64 wP69)| ≤ 1201 / 10000 * M / 2 ^ 53 := by
    linarith only [h3, up, uw, hM0]
  obtain ⟨fe, re⟩ := lf_add fp fw (by linarith only [bs, hM1])
  obtain ⟨ee, ue⟩ := re.abs_le bs
  -- `e` from below
  have lo : cE * (val v * val v) / 2 ^ 53 + 198 / 100 / 2 ^ 70 * M ≤ val e := by
    obtain ⟨x1, -⟩ := abs_le.1 ee
    obtain ⟨x2, -⟩ := abs_le.1 ep
    obtain ⟨x3, -⟩ := abs_le.1 ew
    obtain ⟨x4, -⟩ := abs_le.1 dp
    have h1' : (1 - 1 / 2 ^ 52) * M ≤ |val h| := by
      have := abs_sub_abs_le_abs_sub (val s + val t) (val h)
      rw [abs_sub_comm] at this
      rw [Rnd] at rh
      linarith only [this, rh, hM0]
    linarith only [x1, x2, x3, x4, h1', hM0]
  have hcW : 0 ≤ cE * (val v * val v) := mul_nonneg hc0 hW0
  have hCW : (52 / 10 * (B : ℝ) + (φ + κ) + 103 / 100 * B) * (val v * val v) ≤
      99 / 100 * cE * (val v * val v) := by
    refine mul_le_mul_of_nonneg_right ?_ hW0; linarith only [hC]
  have ha := le_abs_self (val e)
  have h4 : |val h| ≤ 1102 := (rh.abs_le le_rfl).2.trans (by linarith only [hM1])
  refine ⟨fh, fl, fe, h1, h4, by linarith only [lo, hcW, hM0], by linarith only [ha, ue, hM1],
    by linarith only [ha, ue, hM0], ?_⟩
  linarith only [ha, c1, ue, lo, c2, hCW, hM0, hcW]

/-- **The rounding test**: where it passes, `h + l` is `RN(Y)`. -/
theorem lfOutN_spec {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} {L : ℝ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5)
    (hcN : 63 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreN G κ v s t a Y) (hL : L ≤ 24 / 10) (hcL : cE * L ≤ 7)
    (hvv : val v * val v ≤ 17 / 1000 * (|val s + val t| * L))
    (hx : ¬ 0 < (lfOutN P v s t a).2.toNat) :
    Fin64 (lfOutN P v s t a).1 ∧ val (lfOutN P v s t a).1 = Model.roundAt fmt Y := by
  obtain ⟨fh, fl, fe, -, h2, w0, w1, -, w3⟩ := lfHLN_width hP hcN H hL hcL hvv
  obtain ⟨-, -, -, -, -, -, hl, -, -⟩ := hl_nofma hP hcN H hL hcL hvv
  have hM1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [H.hsb, H.htb])
  unfold lfOutN at hx ⊢
  dsimp only at hx ⊢
  exact ziv_mid fh fl fe le_rfl w0 w1 (by linarith only [hl, hM1]) (by linarith only [h2])
    (by linarith only [w3]) (lf_eq_of_xor hx)

/-- **The interval end.** -/
theorem lfHLN_in {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ} {L : ℝ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5)
    (hcN : 63 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE) {v s t a : Binary64} {Y : ℝ}
    (H : LFPreN G κ v s t a Y) (hL : L ≤ 24 / 10) (hcL : cE * L ≤ 7)
    (hvv : val v * val v ≤ 17 / 1000 * (|val s + val t| * L))
    (ht : nbrOKS (lfNbrN P v s t a).1 (lfNbrN P v s t a).2) :
    EnclX (lfNbrN P v s t a).1 (lfNbrN P v s t a).2 Y := by
  obtain ⟨fv2, rv2, hW1, fh, -, fl, c1, c2⟩ := lpnHL_spec hP H
  obtain ⟨hc0, hc1, hC, k1, h1, h2, hl, -, -⟩ := hl_nofma hP hcN H hL hcL hvv
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hM0 := H.hM0
  have hM1 : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [H.hsb, H.htb])
  have hd := hP.dec
  simp only [Bool.and_eq_true] at hd
  obtain ⟨fE, wE⟩ := of_decodes hd.2
  push_cast at wE
  unfold lfNbrN at ht ⊢
  dsimp only at ht ⊢
  obtain ⟨fw0, i, vw0, i1, i2, hq9⟩ := wNbrD_spec fh hM0 hM1 h1 h2
  have hq := two_zpow_pos i
  obtain ⟨fp, rp, -, bp⟩ := v2cE fv2 fE wE rv2 hW0 hW1 hc0 hc1 k1 hM0
  obtain ⟨ep, up⟩ := rp.abs_le bp
  have b0 : |val (nbrHalf wNbrD (lfHLN P v s t a).1)| ≤ 2 ^ i := by
    rw [vw0, abs_of_nonneg (mul_nonneg hq.le (by norm_num))]; linarith only [hq]
  have h3 := abs_sub (val (nbrHalf wNbrD (lfHLN P v s t a).1)) (val (v * v * d64 P.cE))
  have b1 : |val (nbrHalf wNbrD (lfHLN P v s t a).1) - val (v * v * d64 P.cE)| ≤ 13 / 10 * 2 ^ i := by
    linarith only [h3, b0, up, i2, h1, hM0]
  obtain ⟨fw, vw⟩ := sub_ok fw0 fp (by linarith only [b1, hq9])
  have rw' := rn_err (val (nbrHalf wNbrD (lfHLN P v s t a).1) - val (v * v * d64 P.cE))
  rw [← vw] at rw'
  obtain ⟨g1, g2, g3⟩ := width_real (w := val (lfNbrWN P v (lfHLN P v s t a).1)) hc0 hc1 hC hW0 hM0 k1 h1
    i2 rv2 vw0 (by
      have h4 := abs_sub (val (lfNbrWN P v (lfHLN P v s t a).1) -
        (val (nbrHalf wNbrD (lfHLN P v s t a).1) - val (v * v * d64 P.cE)))
        (val (v * v * d64 P.cE) - val (v * v) * (cE / 2 ^ 53))
      rw [show val (lfNbrWN P v (lfHLN P v s t a).1) -
        (val (nbrHalf wNbrD (lfHLN P v s t a).1) - val (v * v * d64 P.cE)) -
        (val (v * v * d64 P.cE) - val (v * v) * (cE / 2 ^ 53)) =
        val (lfNbrWN P v (lfHLN P v s t a).1) - (-val (v * v) * (cE / 2 ^ 53) +
          val (nbrHalf wNbrD (lfHLN P v s t a).1)) by ring] at h4
      unfold lfNbrWN at h4 ⊢
      linarith only [h4, rw', b1, ep, i2, h1, hM0, hq]) c2
  exact in_end fh fl fw hM0 hM1 h1 h2 hl i1
    (c1.trans (by linarith only [abs_nonneg (val s + val t)])) g1 g2 g3 ht

end Mathri.Log
