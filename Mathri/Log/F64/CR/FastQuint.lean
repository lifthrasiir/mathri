/-
The words of the fast paths of the binary64 correctly rounded logarithms (`LFWords`), and their quintic
by Estrin's scheme (`lfL`, `lfL_quint`), with what an instance's polynomial must satisfy (`LFPoly`).
-/
module

public import Mathri.Log.F64.CR.FastErr
public import Mathri.Log2.F64.Fn
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Log

open Mathri.IR Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words of a fast path: `CH`, `CL`, the leading pair `C0h`, `C0l`, the quintic, the constant
of the test (`cE·2^-53`) and the three tables. -/
structure LFWords where
  wCH : Nat
  wCL : Nat
  c0h : Nat
  c0l : Nat
  p0 : Nat
  p1 : Nat
  p2 : Nat
  p3 : Nat
  p4 : Nat
  p5 : Nat
  cE : Nat
  R : List (BitVec 64)
  Lh : List (BitVec 64)
  Ll : List (BitVec 64)

/-- The tail `l`. -/
noncomputable def lfL (P : LFWords) (v v2 l0 : Binary64) : Binary64 :=
  ExecFloat.Binary.fma v2
    (ExecFloat.Binary.fma v2
      (ExecFloat.Binary.fma v2 (ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4))
        (ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2)))
      (ExecFloat.Binary.fma v (d64 P.p1) (d64 P.p0))) l0

/-- The polynomial and the test of an instance, for `G`, the rest of the logarithm: the words
decode, every coefficient is at most `B`, `v²·Q(v)` is within `φ·2^-53·v²` of `G v`, and `cE` covers
the budget, `κ·2^-53·v²` of other errors included. -/
structure LFPoly (P : LFWords) (G : ℝ → ℝ) (κ B φ cE : ℚ) (p0 p1 p2 p3 p4 p5 : ℚ) : Prop where
  dec : (decodes P.p0 p0 && decodes P.p1 p1 && decodes P.p2 p2 && decodes P.p3 p3 &&
    decodes P.p4 p4 && decodes P.p5 p5 && decodes P.cE (cE / 2 ^ 53)) = true
  bnd : (decide (1 / 5 ≤ B) && decide (B ≤ 3 / 4) && decide (0 ≤ φ) && decide (0 ≤ κ) && decide (cE ≤ 16) &&
    decide (52 / 10 * B + (φ + κ) + 1 / 100 ≤ 99 / 100 * cE) && decide (|p0| ≤ B) && decide (|p1| ≤ B) &&
    decide (|p2| ≤ B) && decide (|p3| ≤ B) && decide (|p4| ≤ B) && decide (|p5| ≤ B)) = true
  poly : ∀ v : ℝ, |v| ≤ 23 / 4000 →
    |v * v * quintR p0 p1 p2 p3 p4 p5 v - G v| ≤ φ / 2 ^ 53 * (v * v)

theorem lf_fma {a b c : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fc : Fin64 c) {A B C : ℝ}
    (ha : |val a| ≤ A) (hb : |val b| ≤ B) (hc : |val c| ≤ C) (h : A * B + C ≤ 2 ^ 13) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧
      Rnd (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c) := by
  have h1 := abs_add_le (val a * val b) (val c)
  rw [abs_mul] at h1
  have h2 := mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)
  have f := fma_fin fa fb fc (big64 (by linarith only [h1, h2, hc, h]))
  exact ⟨f, by rw [Rnd, fma_val f]; exact rn_err _⟩

theorem lf_add {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a + val b| ≤ 2 ^ 13) : Fin64 (a + b) ∧ Rnd (val (a + b)) (val a + val b) := by
  have f := add_fin fa fb (big64 (h.trans (by norm_num)))
  exact ⟨f, by rw [Rnd, add_val f]; exact rn_err _⟩

theorem lf_mul {a b : Binary64} (fa : Fin64 a) (fb : Fin64 b)
    (h : |val a * val b| ≤ 2 ^ 13) : Fin64 (a * b) ∧ Rnd (val (a * b)) (val a * val b) := by
  have f := mul_fin fa fb (big64 (h.trans (by norm_num)))
  exact ⟨f, by rw [Rnd, mul_val f]; exact rn_err _⟩

/-- **The quintic**: `l = fma(v2, q, l0)` with `q` close to `Q(v)`. -/
theorem lfL_quint {P : LFWords} {G : ℝ → ℝ} {κ B φ cE p0 p1 p2 p3 p4 p5 : ℚ}
    (hP : LFPoly P G κ B φ cE p0 p1 p2 p3 p4 p5) {v v2 : Binary64} (fv : Fin64 v)
    (hv : |val v| ≤ 23 / 4000) (fv2 : Fin64 v2) (rv2 : Rnd (val v2) (val v * val v)) (l0 : Binary64) :
    ∃ q : Binary64, Fin64 q ∧
      |val q - quintR p0 p1 p2 p3 p4 p5 (val v)| ≤ 205 / 100 * (B : ℝ) / 2 ^ 53 ∧
      |val q| ≤ 101 / 100 * (B : ℝ) ∧ lfL P v v2 l0 = ExecFloat.Binary.fma v2 q l0 := by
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
  obtain ⟨g1, r1⟩ := lf_fma fv f5 f4 (A := 1) (B := 1) (C := 1) (by linarith only [hv])
    (by rw [w5]; exact b34 b5) (by rw [w4]; exact b34 b4) (by norm_num)
  obtain ⟨g2, r2⟩ := lf_fma fv f3 f2 (A := 1) (B := 1) (C := 1) (by linarith only [hv])
    (by rw [w3]; exact b34 b3) (by rw [w2]; exact b34 b2) (by norm_num)
  obtain ⟨g4, r4⟩ := lf_fma fv f1 f0 (A := 1) (B := 1) (C := 1) (by linarith only [hv])
    (by rw [w1]; exact b34 b1) (by rw [w0]; exact b34 b0) (by norm_num)
  rw [w5, w4] at r1; rw [w3, w2] at r2; rw [w1, w0] at r4
  have small : ∀ {r p q : ℝ}, |p| ≤ B → |q| ≤ B → Rnd r (val v * p + q) → |r| ≤ 3 := by
    intro r p q hp hq hr
    have m := mul_le_mul hv' (b34 hp) (abs_nonneg _) (by norm_num)
    have h1 := abs_add_le (val v * p) q
    rw [abs_mul] at h1
    have := (hr.abs_le (X := 2) (by linarith only [h1, m, b34 hq])).2
    linarith only [this]
  have s1 := small b5 b4 r1
  have s2 := small b3 b2 r2
  have s4 := small b1 b0 r4
  obtain ⟨g3, r3⟩ := lf_fma fv2 g1 g2 hv2 s1 s2 (by norm_num)
  have s3 : |val (ExecFloat.Binary.fma v2 (ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4))
      (ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2)))| ≤ 7 := by
    have h1 := abs_add_le (val v2 * val (ExecFloat.Binary.fma v (d64 P.p5) (d64 P.p4)))
      (val (ExecFloat.Binary.fma v (d64 P.p3) (d64 P.p2)))
    rw [abs_mul] at h1
    have h2 := mul_le_mul hv2 s1 (abs_nonneg _) (by norm_num)
    have := (r3.abs_le (X := 6) (by linarith only [h1, h2, s2])).2
    linarith only [this]
  obtain ⟨g5, r5⟩ := lf_fma fv2 g3 g4 hv2 s3 s4 (by norm_num)
  obtain ⟨hqQ, hq, -⟩ := lf_quint hB0 hB1 hv' b0 b1 b2 b3 b4 b5 rv2 r1 r2 r3 r4 r5
  exact ⟨_, g5, hqQ, hq, rfl⟩

end Mathri.Log
