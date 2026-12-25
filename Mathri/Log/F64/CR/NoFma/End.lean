/-
The end of the kernels without FMA (`Mathri.Log.F64.CR.FastEnd` with FMA): `h + l` for the front
`s + t + a` of `Mathri.Log.F64.CR.NoFma.Front` and the quintic of `Mathri.Log.F64.CR.FastQuint` with a
product and a sum for each FMA (`lfCoreN_spec`). An instance's polynomial (`LFPoly`) leaves
`κ = 1.1·B` of its budget to the additional roundings.
-/
module

public import Mathri.Log.F64.CR.NoFma.Front
public import Mathri.Log.F64.CR.FastEnd
import Mathri.Log2.F64.Kernel
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log.LFN

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The quintic without FMA. -/
def lfQN (P : LFWords) (v v2 : Binary64) : Binary64 :=
  v2 * (v2 * (v * d64 P.p5 + d64 P.p4) + (v * d64 P.p3 + d64 P.p2)) + (v * d64 P.p1 + d64 P.p0)

/-- `h` and `l` from `v`, `s`, `t` and `a`. -/
def lfHLN (P : LFWords) (v s t a : Binary64) : Binary64 × Binary64 :=
  (s + t, (v * v) * lfQN P v (v * v) + (((s - (s + t)) + t) + a))

/-! ## The error, on real numbers -/

/-- A product and a sum, each rounded: `r` for `a·b + c`. -/
def Rnd2 (r x c : ℝ) : Prop := ∃ m, Rnd m x ∧ Rnd r (m + c)

private theorem rnd2_le {r x c X C : ℝ} (h : Rnd2 r x c) (hx : |x| ≤ X) (hc : |c| ≤ C) :
    |r - (x + c)| ≤ (2 * X + C) / 2 ^ 53 + X / 2 ^ 105 + 1 / 2 ^ 198 ∧
      |r| ≤ X + C + ((2 * X + C) / 2 ^ 53 + X / 2 ^ 105 + 1 / 2 ^ 198) := by
  obtain ⟨m, h1, h2⟩ := h
  have hX : 0 ≤ X := (abs_nonneg _).trans hx
  obtain ⟨d1, b1⟩ := h1.abs_le hx
  have h3 : |m + c| ≤ X + X / 2 ^ 53 + 1 / 2 ^ 200 + C := by
    have := abs_add_le m c; linarith only [this, b1, hc]
  have d2 := (h2.abs_le h3).1
  have h4 := abs_add_le (r - (m + c)) (m - x)
  rw [show r - (m + c) + (m - x) = r - (x + c) by ring] at h4
  have h5 := abs_sub_abs_le_abs_sub r (x + c)
  have h6 := abs_add_le x c
  have h7 : |r - (x + c)| ≤ (2 * X + C) / 2 ^ 53 + X / 2 ^ 105 + 1 / 2 ^ 198 := by
    linarith only [h4, d1, d2, hX]
  exact ⟨h7, by linarith only [h5, h6, h7, hx, hc]⟩

/-- `x'·y'` against `x·y`. -/
private theorem prod_close {x x' y y' X Y dx dy : ℝ} (hx : |x| ≤ X) (hy : |y'| ≤ Y) (h1 : |x' - x| ≤ dx)
    (h2 : |y' - y| ≤ dy) : |x' * y' - x * y| ≤ dx * Y + X * dy := by
  have e : x' * y' - x * y = (x' - x) * y' + x * (y' - y) := by ring
  rw [e]
  have h := abs_add_le ((x' - x) * y') (x * (y' - y))
  rw [abs_mul, abs_mul] at h
  have m1 := mul_le_mul h1 hy (abs_nonneg _) ((abs_nonneg _).trans h1)
  have m2 := mul_le_mul hx h2 (abs_nonneg _) ((abs_nonneg _).trans hx)
  linarith only [h, m1, m2]

/-- **The quintic** without FMA. -/
private theorem quintN {B v v2 p0 p1 p2 p3 p4 p5 t1 t2 t3 t4 q : ℝ} (hB0 : 1 / 5 ≤ B)
    (hv : |v| ≤ 3 / 512) (h0 : |p0| ≤ B) (h1 : |p1| ≤ B) (h2 : |p2| ≤ B) (h3 : |p3| ≤ B)
    (h4 : |p4| ≤ B) (h5 : |p5| ≤ B) (hv2 : Rnd v2 (v * v)) (ht1 : Rnd2 t1 (v * p5) p4)
    (ht2 : Rnd2 t2 (v * p3) p2) (ht3 : Rnd2 t3 (v2 * t1) t2) (ht4 : Rnd2 t4 (v * p1) p0)
    (hq : Rnd2 q (v2 * t3) t4) :
    |q - quintR p0 p1 p2 p3 p4 p5 v| ≤ 208 / 100 * B / 2 ^ 53 ∧ |q| ≤ 101 / 100 * B := by
  have hvv : |v * v| ≤ 9 / 512 ^ 2 := by
    rw [abs_mul]
    have := mul_le_mul hv hv (abs_nonneg _) (by norm_num); linarith only [this]
  have pr : ∀ {p : ℝ}, |p| ≤ B → |v * p| ≤ 3 / 512 * B := fun h => by
    rw [abs_mul]; exact mul_le_mul hv h (abs_nonneg _) (by norm_num)
  obtain ⟨e2, b2⟩ := hv2.abs_le hvv
  obtain ⟨e1, b1⟩ := rnd2_le ht1 (pr h5) h4
  obtain ⟨e3, b3⟩ := rnd2_le ht2 (pr h3) h2
  obtain ⟨e4, b4⟩ := rnd2_le ht4 (pr h1) h0
  have b1' : |t1| ≤ 1007 / 1000 * B := by linarith only [b1, hB0]
  have b3' : |t2| ≤ 1007 / 1000 * B := by linarith only [b3, hB0]
  have b4' : |t4| ≤ 1007 / 1000 * B := by linarith only [b4, hB0]
  have b2' : |v2| ≤ 1 / 2 ^ 14 := b2.trans (by norm_num)
  have x3 : |v2 * t1| ≤ 1 / 2 ^ 14 * (1007 / 1000 * B) := by
    rw [abs_mul]; exact mul_le_mul b2' b1' (abs_nonneg _) (by norm_num)
  obtain ⟨e5, b5⟩ := rnd2_le ht3 x3 b3'
  have b5' : |t3| ≤ 1008 / 1000 * B := by linarith only [b5, hB0]
  have x5 : |v2 * t3| ≤ 1 / 2 ^ 14 * (1008 / 1000 * B) := by
    rw [abs_mul]; exact mul_le_mul b2' b5' (abs_nonneg _) (by norm_num)
  obtain ⟨e6, b6⟩ := rnd2_le hq x5 b4'
  refine ⟨?_, by linarith only [b6, hB0]⟩
  have c1 := prod_close hvv b1' e2 e1
  have d1 : |t3 - (v * v * (v * p5 + p4) + (v * p3 + p2))| ≤ 204 / 100 * B / 2 ^ 53 := by
    have a1 := abs_add_le (t3 - (v2 * t1 + t2)) (v2 * t1 - v * v * (v * p5 + p4))
    have a2 := abs_add_le (t3 - (v2 * t1 + t2) + (v2 * t1 - v * v * (v * p5 + p4))) (t2 - (v * p3 + p2))
    rw [show t3 - (v2 * t1 + t2) + (v2 * t1 - v * v * (v * p5 + p4)) + (t2 - (v * p3 + p2)) =
      t3 - (v * v * (v * p5 + p4) + (v * p3 + p2)) by ring] at a2
    linarith only [a1, a2, e5, c1, e3, hB0]
  have c2 := prod_close hvv b5' e2 d1
  have a1 := abs_add_le (q - (v2 * t3 + t4)) (v2 * t3 - v * v * (v * v * (v * p5 + p4) + (v * p3 + p2)))
  have a2 := abs_add_le (q - (v2 * t3 + t4) + (v2 * t3 - v * v * (v * v * (v * p5 + p4) + (v * p3 + p2))))
    (t4 - (v * p1 + p0))
  rw [show q - (v2 * t3 + t4) + (v2 * t3 - v * v * (v * v * (v * p5 + p4) + (v * p3 + p2))) +
    (t4 - (v * p1 + p0)) = q - quintR p0 p1 p2 p3 p4 p5 v by unfold quintR; ring] at a2
  linarith only [a1, a2, e6, c2, e4, hB0]

/-- **The sum** without FMA (`Mathri.Log.lf_sum`). -/
private theorem sumN {B φ W v2 q Q G M h e1 a l0 l Y st : ℝ} (hB0 : 1 / 5 ≤ B) (hB1 : B ≤ 3 / 4)
    (hW0 : 0 ≤ W) (hM : M = |st|) (hM0 : 1 / 2 ^ 60 ≤ M)
    (hv2 : Rnd v2 W) (hqQ : |q - Q| ≤ 208 / 100 * B / 2 ^ 53) (hq : |q| ≤ 101 / 100 * B)
    (hG : |W * Q - G| ≤ φ / 2 ^ 53 * W) (hh : Rnd h st) (he1 : h + e1 = st) (ha : |a| ≤ M / 2 ^ 22)
    (hY : |st + a + G - Y| ≤ 4 / 5 / 2 ^ 70 * M) (hl0 : Rnd l0 (e1 + a)) (hl : Rnd2 l (v2 * q) l0) :
    |h + l - Y| ≤ (52 / 10 * B + φ) / 2 ^ 53 * W + (9 / 10 / 2 ^ 70 + 1 / 2 ^ 75) * M ∧
      |l| ≤ 102 / 100 * B * W + M / 2 ^ 21 := by
  rw [Rnd, ← hM] at hh
  have be1 : |e1| ≤ M / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [show e1 = -(h - st) by linarith only [he1], abs_neg]; exact hh
  have be : |e1 + a| ≤ M / 2 ^ 22 + M / 2 ^ 52 := by
    have := abs_add_le e1 a
    linarith only [this, be1, ha, hM0]
  obtain ⟨d0, b0⟩ := hl0.abs_le be
  have b0' : |l0| ≤ M / 2 ^ 22 + M / 2 ^ 50 := by linarith only [b0, hM0]
  have dv : |v2 - W| ≤ W / 2 ^ 53 + 1 / 2 ^ 200 := by
    have := hv2; rwa [Rnd, abs_of_nonneg hW0] at this
  have hBW : 0 ≤ B * W := mul_nonneg (by linarith only [hB0]) hW0
  have c0 := prod_close (x := W) (by rw [abs_of_nonneg hW0]) hq dv hqQ
  have c1 : |v2 * q| ≤ (W + W / 2 ^ 53 + 1 / 2 ^ 200) * (101 / 100 * B) := by
    rw [abs_mul]
    have := abs_sub_abs_le_abs_sub v2 W
    rw [abs_of_nonneg hW0] at this
    exact mul_le_mul (by linarith only [this, dv]) hq (abs_nonneg _) (by positivity)
  have c1' : |v2 * q| ≤ 1011 / 1000 * (B * W) + 1 / 2 ^ 199 := by linarith only [c1, hBW, hB1]
  obtain ⟨dl, bl⟩ := rnd2_le hl c1' b0'
  refine ⟨?_, by linarith only [bl, hBW, hM0]⟩
  have e : h + l - Y = (l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G) + (l0 - (e1 + a)) +
      (st + a + G - Y) := by rw [← he1]; ring
  rw [e]
  have a1 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G) + (l0 - (e1 + a)))
    (st + a + G - Y)
  have a2 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q) + (W * Q - G)) (l0 - (e1 + a))
  have a3 := abs_add_le ((l - (v2 * q + l0)) + (v2 * q - W * Q)) (W * Q - G)
  have a4 := abs_add_le (l - (v2 * q + l0)) (v2 * q - W * Q)
  linarith only [a1, a2, a3, a4, dl, c0, hG, d0, hY, hBW, hB0, hB1, hM0]

/-! ## The error of the program -/

private theorem maN {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {A B C : ℝ}
    (ha : |val a| ≤ A) (hb : |val b| ≤ B) (hc : |val c| ≤ C) (h : 2 * (A * B) + C + 1 ≤ 2 ^ 13) :
    Fin64 (a * b + c) ∧ Rnd2 (val (a * b + c)) (val a * val b) (val c) := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  have hB : 0 ≤ B := (abs_nonneg _).trans hb
  have h2 : |val a * val b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul ha hb (abs_nonneg _) hA
  have h0 : 0 ≤ A * B := mul_nonneg hA hB
  have hC : 0 ≤ C := (abs_nonneg _).trans hc
  obtain ⟨f1, r1⟩ := lf_mul fa fb (by linarith only [h2, h, hC, h0])
  obtain ⟨f2, r2⟩ := lf_add f1 fc (by
    have h3 := (r1.abs_le h2).2
    have h4 := abs_add_le (val (a * b)) (val c)
    linarith only [h3, h4, hc, h, h0])
  exact ⟨f2, _, r1, r2⟩

/-- The quintic of an instance. -/
private theorem lfQN_spec {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v v2 : Binary64} (fv : Fin64 v)
    (hv : |val v| ≤ 23 / 4000) (fv2 : Fin64 v2) (rv2 : Rnd (val v2) (val v * val v)) :
    Fin64 (lfQN P v v2) ∧
      |val (lfQN P v v2) - quintR p0 p1 p2 p3 p4 p5 (val v)| ≤ 208 / 100 * (B : ℝ) / 2 ^ 53 ∧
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
  have b34 : ∀ {x : ℝ}, |x| ≤ B → |x| ≤ 1 := fun h => by linarith only [h, hB1]
  have hv' : |val v| ≤ 3 / 512 := hv.trans (by norm_num)
  have hW1 : |val v * val v| ≤ 1 / 2 ^ 14 := by
    rw [abs_mul]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  have hv2 : |val v2| ≤ 1 := by have := (rv2.abs_le hW1).2; linarith only [this]
  have hv1 : |val v| ≤ 1 := by linarith only [hv]
  have step : ∀ {a b c : Binary64} {C : ℝ}, Fin64 a → Fin64 b → Fin64 c → |val a| ≤ 1 → |val b| ≤ C →
      |val c| ≤ C → C ≤ 40 → Fin64 (a * b + c) ∧ Rnd2 (val (a * b + c)) (val a * val b) (val c) ∧
        |val (a * b + c)| ≤ 3 * C + 1 := by
    intro a b c C fa fb fc ha hb hc h
    obtain ⟨f, r⟩ := maN fa fb fc ha hb hc (by linarith only [h])
    refine ⟨f, r, ?_⟩
    have hC : 0 ≤ C := (abs_nonneg _).trans hc
    have := (rnd2_le r (X := C) (by
      rw [abs_mul]; have := mul_le_mul ha hb (abs_nonneg _) (by norm_num); linarith only [this]) hc).2
    linarith only [this, hC]
  obtain ⟨g1, r1, s1⟩ := step (C := 1) fv f5 f4 hv1 (by rw [w5]; exact b34 b5) (by rw [w4]; exact b34 b4) (by norm_num)
  obtain ⟨g2, r2, s2⟩ := step (C := 1) fv f3 f2 hv1 (by rw [w3]; exact b34 b3) (by rw [w2]; exact b34 b2) (by norm_num)
  obtain ⟨g4, r4, s4⟩ := step (C := 1) fv f1 f0 hv1 (by rw [w1]; exact b34 b1) (by rw [w0]; exact b34 b0) (by norm_num)
  obtain ⟨g3, r3, s3⟩ := step fv2 g1 g2 hv2 s1 s2 (by norm_num)
  obtain ⟨g5, r5, -⟩ := step fv2 g3 g4 hv2 s3 (s4.trans (by norm_num)) (by norm_num)
  rw [w5, w4] at r1; rw [w3, w2] at r2; rw [w1, w0] at r4
  exact ⟨g5, quintN hB0 hv' b0 b1 b2 b3 b4 b5 rv2 r1 r2 r3 r4 r5⟩

/-- **The kernel value** `h + l` without FMA: its error and the size of `l`, with `W = v²` and
`M = |s + t|`. -/
theorem lfHLN_spec {P : LFWords} {L : ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P (lfG L) κ B φ cE p0 p1 p2 p3 p4 p5) (hκ : 11 / 10 * B ≤ κ) {v s t a : Binary64} {Y : ℝ}
    (h : LFFrontN L v s t a Y) :
    Fin64 (lfHLN P v s t a).1 ∧ Fin64 (lfHLN P v s t a).2 ∧ Fin64 (v * v) ∧
      Rnd (val (v * v)) (val v * val v) ∧ Rnd (val (lfHLN P v s t a).1) (val s + val t) ∧
      |val (lfHLN P v s t a).1| ≤ 1102 ∧
      |val (lfHLN P v s t a).1 + val (lfHLN P v s t a).2 - Y| ≤
        (41 / 10 * (B : ℝ) + (φ + κ)) / 2 ^ 53 * (val v * val v) +
          (9 / 10 / 2 ^ 70 + 1 / 2 ^ 75) * |val s + val t| ∧
      |val (lfHLN P v s t a).2| ≤ 102 / 100 * B * (val v * val v) + |val s + val t| / 2 ^ 21 := by
  have hb := hP.bnd
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hB0, hB1⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩, -⟩ := hb
  have cast : ∀ {x y : ℚ}, x ≤ y → (x : ℝ) ≤ y := fun h => by exact_mod_cast h
  replace hB0 := cast hB0; replace hB1 := cast hB1; replace hκ := cast hκ
  push_cast at hB0 hB1 hκ
  obtain ⟨fv, fs, ft, fa, hv, hsg, hsb, htb, ht, hM0, ha, hY, -⟩ := h
  have hv' : |val v| ≤ 3 / 512 := hv.trans (by norm_num)
  have hW0 : 0 ≤ val v * val v := mul_self_nonneg _
  have hW1 : val v * val v ≤ 1 / 2 ^ 14 := by
    rw [← abs_mul_abs_self]
    have := mul_le_mul hv' hv' (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨fv2, rv2⟩ := lf_mul fv fv (by rw [abs_of_nonneg hW0]; linarith only [hW1])
  have hv2 : |val (v * v)| ≤ 1 := by
    have := (rv2.abs_le (X := 1 / 2 ^ 14) (by rw [abs_of_nonneg hW0]; exact hW1)).2
    linarith only [this]
  -- `h` and `(s - h) + t`
  obtain ⟨fh, fe1, he1⟩ := l64_f2s fs ft hsg hsb htb ht
  have hst : |val s + val t| ≤ 1101 := (abs_add_le _ _).trans (by linarith only [hsb, htb])
  have rh : Rnd (val (s + t)) (val s + val t) := by rw [Rnd, add_val fh]; exact rn_err _
  have hh := (rh.abs_le hst).2
  unfold lfHLN
  dsimp only
  set h := s + t with hhd
  set e1 := (s - h) + t with he1d
  have be1 : |val e1| ≤ 1 := by
    have := (rh.abs_le hst).1
    rw [show val e1 = -(val h - (val s + val t)) by linarith only [he1], abs_neg]
    linarith only [this]
  have ba : |val a| ≤ 1 := by linarith only [ha, hst]
  obtain ⟨fl0, rl0⟩ := lf_add fe1 fa (by
    have := abs_add_le (val e1) (val a); linarith only [this, be1, ba])
  have bl0 : |val (e1 + a)| ≤ 3 := by
    have := (rl0.abs_le (X := 2) (by
      have := abs_add_le (val e1) (val a); linarith only [this, be1, ba])).2
    linarith only [this]
  obtain ⟨fq, hqQ, hq⟩ := lfQN_spec hP fv hv fv2 rv2
  have hq1 : |val (lfQN P v (v * v))| ≤ (1 : ℝ) := hq.trans (by linarith only [hB1])
  obtain ⟨fl, rl⟩ := maN fv2 fq fl0 hv2 hq1 bl0 (by norm_num)
  have hG := hP.poly (val v) hv
  obtain ⟨c1, c2⟩ := sumN hB0 hB1 hW0 rfl hM0 rv2 hqQ hq hG rh he1 ha hY rl0 rl
  refine ⟨fh, fl, fv2, rv2, rh, by linarith only [hh], c1.trans ?_, c2⟩
  have := mul_le_mul_of_nonneg_right hκ hW0
  linarith only [this]

end Mathri.Log.LFN
