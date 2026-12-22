/-
The cell polynomials of the binary64 `erf_p4`, evaluated without a double-double: on the words
`c0, c1, …, c8` of a cell and `|z| ≤ 1/32`,

    lo = c1 + z·(c2 + z·(c3 + z·c4))        hi = c5 + z·(c6 + z·(c7 + z·c8))
    z2 = z·z,  z4 = z2·z2,  Q = z4·hi + lo,  y = z·Q + c0

with `lo` and `hi` by a Horner scheme `HM` (`Mathri.Exp10m1.hornerM`, or with FMA
`Mathri.Exp10m1.hornerFM`) and the two last steps by a multiply-add `MA` (a product and a sum, or
one FMA): `e64QEval`. In any rounding mode the result is within `e64QErr` of the polynomial
(`e64QEval_spec`), and a cell, checked by `ECellQ.ok`, is within `2^-49·erf` of `erf`
(`ECellQ.ok_spec`), from `Mathri.Real.abs_sub_erf_le_cellErr`.
-/
module

public import Mathri.Erf.F32.Poly
public import Mathri.Erf.F32.HornerFma
public import Mathri.F64.Mode
public import Mathri.Erf.F64.Words
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Erf

open Mathri.Real Mathri.F64 FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerM hornerR hornerB hornerE hornerR_le hornerBE_le hornerB_nonneg
  hornerE_nonneg hU hH hornerFM)

set_option exponentiation.threshold 2000

/-! ## The multiply-add -/

/-- `a·b + c` in the mode `m`: a product and a sum (`nf`), or one FMA. -/
def maM (nf : Bool) (m : Mode) (a b c : Binary64) : Binary64 :=
  if nf then add64M m (mul64M m a b) c else fma64M m a b c

/-- The error of a multiply-add: `5·2^-53` of `|a·b| + |c|` and `3·2^-1074`. -/
def e64QK : ℚ := 5 / 2 * hU
def e64QH : ℚ := 3 * hH

/-- What a multiply-add `MA` promises in any mode. -/
def MAErr (MA : Mode → Binary64 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ (m : Mode) {a b c : Binary64} {A B C : ℝ}, Fin64 a → Fin64 b → Fin64 c → |val a| ≤ A →
    |val b| ≤ B → |val c| ≤ C → A * B + C ≤ 2 ^ 40 →
    Fin64 (MA m a b c) ∧ |val (MA m a b c) - (val a * val b + val c)| ≤
      e64QK * (A * B + C) + e64QH

private theorem hU_eq : ((hU : ℚ) : ℝ) = 2 * u := by unfold hU u; push_cast; norm_num
private theorem hH_eq : ((hH : ℚ) : ℝ) = 2 * η := by unfold hH η; push_cast; norm_num

theorem maM_err (nf : Bool) : MAErr (maM nf) := by
  intro m a b c A B C fa fb fc hA hB hC hABC
  have hA0 : 0 ≤ A := (abs_nonneg _).trans hA
  have hB0 : 0 ≤ B := (abs_nonneg _).trans hB
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  have hAB0 : 0 ≤ A * B := mul_nonneg hA0 hB0
  have hu : (0 : ℝ) < u := by unfold u; norm_num
  have hu4 : 4 * u ≤ 1 := by unfold u; norm_num
  have hη : (0 : ℝ) < η := by unfold η; norm_num
  have hη1 : 2 * η ≤ 1 := by unfold η; norm_num
  have hK : ((e64QK : ℚ) : ℝ) = 5 * u := by unfold e64QK; push_cast; rw [hU_eq]; ring
  have hHH : ((e64QH : ℚ) : ℝ) = 6 * η := by unfold e64QH; push_cast; rw [hH_eq]; ring
  have h64 : A * B + C ≤ 2 ^ 64 := hABC.trans (by norm_num)
  have hab : |val a * val b| ≤ A * B := by
    rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) hA0
  have h2u : (0 : ℝ) ≤ 2 * u := by linarith only [hu]
  have huX : 0 ≤ u * (A * B) := mul_nonneg hu.le hAB0
  have huC : 0 ≤ u * C := mul_nonneg hu.le hC0
  cases nf
  · unfold maM
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨hf, he, -⟩ := rm_fma m fa fb fc hA hB hC h64
    refine ⟨hf, ?_⟩
    have h1 : |val a * val b + val c| ≤ A * B + C := (abs_add_le _ _).trans (add_le_add hab hC)
    have h2 := mul_le_mul_of_nonneg_left h1 h2u
    rw [hK, hHH]
    linarith only [he, h2, huX, huC, hη]
  · unfold maM
    simp only [↓reduceIte]
    have hX1 : 2 * u * (A * B) ≤ A * B := mul_le_of_le_one_left hAB0 (by linarith only [hu4, hu])
    obtain ⟨fp, hep, -⟩ := rm_mul m fa fb hA hB (hAB := hABC.trans' (by linarith only [hC0]) |>.trans
      (by norm_num))
    set p := mul64M m a b with hpd
    have hp1 : |val p| ≤ A * B + 2 * u * (A * B) + 2 * η := by
      have := abs_sub_abs_le_abs_sub (val p) (val a * val b)
      have h3 := mul_le_mul_of_nonneg_left hab h2u
      linarith only [this, hep, hab, h3]
    obtain ⟨fs, hes, -⟩ := rm_add m fp fc (A := A * B + 2 * u * (A * B) + 2 * η) (B := C) hp1 hC
      (by linarith only [hABC, hX1, hη1, hC0, hAB0, (by norm_num : (2 : ℝ) ^ 40 + 2 ^ 40 + 1 ≤ 2 ^ 64)])
    have h5 : |val p + val c| ≤ A * B + 2 * u * (A * B) + 2 * η + C :=
      (abs_add_le _ _).trans (by linarith only [hp1, hC])
    have h6 := mul_le_mul_of_nonneg_left h5 h2u
    have h8 := mul_le_mul_of_nonneg_left hab h2u
    have h9 : 4 * u * (u * (A * B)) ≤ u * (A * B) := mul_le_of_le_one_left huX hu4
    have h10 : 4 * u * η ≤ η := mul_le_of_le_one_left hη.le hu4
    refine ⟨fs, ?_⟩
    rw [hK, hHH]
    have e1 : val (add64M m p c) - (val a * val b + val c) =
        (val (add64M m p c) - (val p + val c)) + (val p - val a * val b) := by ring
    have h11 := abs_add_le (val (add64M m p c) - (val p + val c)) (val p - val a * val b)
    rw [e1]
    linarith only [h11, hes, hep, h6, h8, h9, h10, huX, huC, hη]

/-! ## The evaluation -/

/-- The cell's value: `lo` and `hi` by `HM`, `z4 = (z·z)·(z·z)`, then two multiply-adds. -/
def e64QEval (HM : Mode → Binary64 → List Nat → Binary64)
    (MA : Mode → Binary64 → Binary64 → Binary64 → Binary64) (m : Mode) (z : Binary64)
    (ws : List ℕ) : Binary64 :=
  MA m z (MA m (mul64M m (mul64M m z z) (mul64M m z z)) (HM m z (ws.drop 5))
    (HM m z ((ws.drop 1).take 4))) (f64w (ws.getD 0 0))

/-- The error of `z·z`, a bound on `|z·z|` as computed, the error of `z4` and a bound on it. -/
def qz2E : ℚ := hU * (1 / 32) ^ 2 + hH
def qZ2p : ℚ := (1 / 32) ^ 2 + qz2E
def qZ4 : ℚ := (1 + hU) * qZ2p ^ 2 + hH
def qz4E : ℚ := hU * qZ2p ^ 2 + hH + qz2E * (qZ2p + (1 / 32) ^ 2)

/-- The error of `Q = z4·hi + lo` against `lo + z⁴·hi`, and a bound on `|Q|`. -/
def qQE (lo hi : List ℚ) : ℚ :=
  e64QK * (qZ4 * (hornerB (1 / 32) hi + hornerE (1 / 32) hi) +
    (hornerB (1 / 32) lo + hornerE (1 / 32) lo)) + e64QH +
  qz4E * (hornerB (1 / 32) hi + hornerE (1 / 32) hi) + (1 / 32) ^ 4 * hornerE (1 / 32) hi +
  hornerE (1 / 32) lo
def qQB (lo hi : List ℚ) : ℚ := hornerB (1 / 32) lo + (1 / 32) ^ 4 * hornerB (1 / 32) hi + qQE lo hi

/-- **The error of the evaluation** against the polynomial. -/
def e64QErr (c0 : ℚ) (lo hi : List ℚ) : ℚ :=
  e64QK * (1 / 32 * qQB lo hi + |c0|) + e64QH + 1 / 32 * qQE lo hi

private theorem qz2E_eq : ((qz2E : ℚ) : ℝ) = 2 * u * (1 / 32) ^ 2 + 2 * η := by
  unfold qz2E; push_cast; rw [hU_eq, hH_eq]

private theorem qZ2p_eq : ((qZ2p : ℚ) : ℝ) = (1 / 32) ^ 2 + (2 * u * (1 / 32) ^ 2 + 2 * η) := by
  unfold qZ2p; push_cast; rw [qz2E_eq]

/-- `z4 = (z·z)·(z·z)`: within `qz4E` of `z⁴`, and at most `qZ4`. -/
theorem z4_spec (m : Mode) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1 / 32) :
    Fin64 (mul64M m (mul64M m z z) (mul64M m z z)) ∧
      |val (mul64M m (mul64M m z z) (mul64M m z z)) - val z ^ 4| ≤ qz4E ∧
      |val (mul64M m (mul64M m z z) (mul64M m z z))| ≤ qZ4 := by
  have hu : (0 : ℝ) < u := by unfold u; norm_num
  have hη : (0 : ℝ) < η := by unfold η; norm_num
  have hzz : |val z * val z| ≤ (1 / 32) ^ 2 := by
    rw [abs_mul]; nlinarith only [hz, abs_nonneg (val z)]
  have r2 : Fin64 (mul64M m z z) ∧
      |val (mul64M m z z) - val z * val z| ≤ 2 * u * |val z * val z| + 2 * η ∧
      |val (mul64M m z z)| ≤ 2 * ((1 / 32) * (1 / 32)) + 1 :=
    rm_mul m fz fz hz hz (A := 1 / 32) (B := 1 / 32) (by norm_num)
  generalize mul64M m z z = z2 at r2 ⊢
  obtain ⟨f2, e2, -⟩ := r2
  have hE2 : |val z2 - val z * val z| ≤ 2 * u * (1 / 32) ^ 2 + 2 * η := by
    have := mul_le_mul_of_nonneg_left hzz (by linarith only [hu] : (0 : ℝ) ≤ 2 * u)
    exact e2.trans (add_le_add this le_rfl)
  have hB2 : |val z2| ≤ (qZ2p : ℝ) := by
    rw [qZ2p_eq]
    have := abs_sub_abs_le_abs_sub (val z2) (val z * val z)
    linarith only [this, hE2, hzz]
  have hq0 : (0 : ℝ) ≤ qZ2p := (abs_nonneg _).trans hB2
  have r4 : Fin64 (mul64M m z2 z2) ∧
      |val (mul64M m z2 z2) - val z2 * val z2| ≤ 2 * u * |val z2 * val z2| + 2 * η ∧
      |val (mul64M m z2 z2)| ≤ 2 * ((qZ2p : ℝ) * qZ2p) + 1 :=
    rm_mul m f2 f2 hB2 hB2 (A := qZ2p) (B := qZ2p) (by
      rw [qZ2p_eq]; nlinarith only [hu, hη, (by unfold u; norm_num : u ≤ 1 / 2 ^ 53),
        (by unfold η; norm_num : η ≤ 1 / 2 ^ 1000)])
  generalize mul64M m z2 z2 = z4 at r4 ⊢
  obtain ⟨f4, e4, -⟩ := r4
  have hp : |val z2 * val z2| ≤ (qZ2p : ℝ) * qZ2p := by
    rw [abs_mul]; exact mul_le_mul hB2 hB2 (abs_nonneg _) hq0
  have hE4a : |val z4 - val z2 * val z2| ≤ hU * ((qZ2p : ℝ) * qZ2p) + hH := by
    rw [hU_eq, hH_eq]
    have := mul_le_mul_of_nonneg_left hp (by linarith only [hu] : (0 : ℝ) ≤ 2 * u)
    linarith only [e4, this]
  have hE4b : |val z2 * val z2 - val z ^ 4| ≤ (qz2E : ℝ) * (qZ2p + (1 / 32) ^ 2) := by
    have e : val z2 * val z2 - val z ^ 4 = (val z2 - val z * val z) * (val z2 + val z * val z) := by
      ring
    rw [e, abs_mul]
    rw [qz2E_eq]
    refine mul_le_mul hE2 ((abs_add_le _ _).trans (by linarith only [hB2, hzz])) (abs_nonneg _)
      ((abs_nonneg _).trans hE2)
  refine ⟨f4, ?_, ?_⟩
  · have := abs_add_le (val z4 - val z2 * val z2) (val z2 * val z2 - val z ^ 4)
    have e : val z4 - val z ^ 4 = (val z4 - val z2 * val z2) + (val z2 * val z2 - val z ^ 4) := by ring
    rw [e]; unfold qz4E; push_cast
    linarith only [this, hE4a, hE4b]
  · have := abs_sub_abs_le_abs_sub (val z4) (val z2 * val z2)
    unfold qZ4; push_cast
    have h1 : (hU : ℝ) * ((qZ2p : ℝ) * qZ2p) = (qZ2p : ℝ) ^ 2 * hU := by ring
    linarith only [this, hE4a, hp, h1]

private theorem qnum : e64QK ≤ 1 / 2 ^ 50 ∧ e64QH ≤ 1 / 2 ^ 1000 ∧ qZ4 ≤ 1 ∧ qz4E ≤ 1 / 2 ^ 50 := by
  unfold e64QK e64QH qZ4 qz4E qZ2p qz2E hU hH; norm_num

/-- With the bounds of `hornerBE_le`, the error `qQE` is at most `3` and `qQB` at most `21`. -/
private theorem qQ_small {lo hi : List ℚ} (hb1 : hornerB (1 / 32) lo ≤ 16)
    (he1 : hornerE (1 / 32) lo ≤ 1) (hb2 : hornerB (1 / 32) hi ≤ 16)
    (he2 : hornerE (1 / 32) hi ≤ 1) (hB1 : 0 ≤ hornerB (1 / 32) lo)
    (hB2 : 0 ≤ hornerB (1 / 32) hi) (hE1 : 0 ≤ hornerE (1 / 32) lo)
    (hE2 : 0 ≤ hornerE (1 / 32) hi) : qQE lo hi ≤ 3 ∧ qQB lo hi ≤ 21 := by
  obtain ⟨k1, k2, k3, k4⟩ := qnum
  have kn : 0 ≤ e64QK := by unfold e64QK hU; norm_num
  have q0 : 0 ≤ qZ4 := by unfold qZ4 qZ2p qz2E hU hH; norm_num
  have q1 : 0 ≤ qz4E := by unfold qz4E qZ2p qz2E hU hH; norm_num
  have h1 : qZ4 * (hornerB (1 / 32) hi + hornerE (1 / 32) hi) ≤ 17 := by
    nlinarith only [k3, q0, hb2, he2, hB2, hE2]
  have h2 : e64QK * (qZ4 * (hornerB (1 / 32) hi + hornerE (1 / 32) hi) +
      (hornerB (1 / 32) lo + hornerE (1 / 32) lo)) ≤ 1 / 2 ^ 50 * (17 + 17) :=
    mul_le_mul k1 (by linarith only [h1, hb1, he1]) (by positivity) (by positivity)
  have h3 : qz4E * (hornerB (1 / 32) hi + hornerE (1 / 32) hi) ≤ 1 / 2 ^ 50 * 17 :=
    mul_le_mul k4 (by linarith only [hb2, he2]) (by positivity) (by positivity)
  have h4 : (1 / 32 : ℚ) ^ 4 * hornerE (1 / 32) hi ≤ 1 := by
    nlinarith only [he2, hE2]
  have hq : qQE lo hi ≤ 3 := by
    unfold qQE
    linarith only [h2, h3, h4, k2, he1, hE1]
  refine ⟨hq, ?_⟩
  unfold qQB
  have h5 : (1 / 32 : ℚ) ^ 4 * hornerB (1 / 32) hi ≤ 1 := by nlinarith only [hb2, hB2]
  linarith only [hq, h5, hb1]

/-- The evaluation's error. -/
theorem e64QEval_spec {HM : Mode → Binary64 → List Nat → Binary64}
    {MA : Mode → Binary64 → Binary64 → Binary64 → Binary64} (hHM : HornerErr HM) (hMA : MAErr MA)
    (m : Mode) {z : Binary64} (fz : Fin64 z) (hz : |val z| ≤ 1 / 32)
    {w0 w1 w2 w3 w4 w5 w6 w7 w8 : ℕ} {c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℚ}
    (h0 : decodes w0 c0 = true) (h1 : decodes w1 c1 = true) (h2 : decodes w2 c2 = true)
    (h3 : decodes w3 c3 = true) (h4 : decodes w4 c4 = true) (h5 : decodes w5 c5 = true)
    (h6 : decodes w6 c6 = true) (h7 : decodes w7 c7 = true) (h8 : decodes w8 c8 = true)
    (b0 : |c0| ≤ 8) (b1 : |c1| ≤ 8) (b2 : |c2| ≤ 8) (b3 : |c3| ≤ 8) (b4 : |c4| ≤ 8)
    (b5 : |c5| ≤ 8) (b6 : |c6| ≤ 8) (b7 : |c7| ≤ 8) (b8 : |c8| ≤ 8) :
    Fin64 (e64QEval HM MA m z [w0, w1, w2, w3, w4, w5, w6, w7, w8]) ∧
      |val (e64QEval HM MA m z [w0, w1, w2, w3, w4, w5, w6, w7, w8]) -
        hornerR (val z) [c0, c1, c2, c3, c4, c5, c6, c7, c8]| ≤
          e64QErr c0 [c1, c2, c3, c4] [c5, c6, c7, c8] := by
  have hR : (0 : ℚ) ≤ 1 / 32 := by norm_num
  have hR2 : (1 / 32 : ℚ) ≤ 1 / 2 := by norm_num
  have hz' : |val z| ≤ ((1 / 32 : ℚ) : ℝ) := by push_cast; exact hz
  have b4s : ∀ c ∈ [c1, c2, c3, c4], |c| ≤ 8 := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> assumption
  have b8s : ∀ c ∈ [c5, c6, c7, c8], |c| ≤ 8 := by
    intro c hc; simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl <;> assumption
  obtain ⟨flo, elo⟩ := hHM m hR hR2 fz hz' (ws := [w1, w2, w3, w4]) (cs := [c1, c2, c3, c4])
    (.cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))) b4s (by simp)
  obtain ⟨fhi, ehi⟩ := hHM m hR hR2 fz hz' (ws := [w5, w6, w7, w8]) (cs := [c5, c6, c7, c8])
    (.cons h5 (.cons h6 (.cons h7 (.cons h8 .nil)))) b8s (by simp)
  obtain ⟨hB1, hE1⟩ := hornerBE_le (1 / 32) hR hR2 [c1, c2, c3, c4] b4s
  obtain ⟨hB2, hE2⟩ := hornerBE_le (1 / 32) hR hR2 [c5, c6, c7, c8] b8s
  have n1 := hornerB_nonneg (1 / 32) hR [c1, c2, c3, c4]
  have n2 := hornerB_nonneg (1 / 32) hR [c5, c6, c7, c8]
  have n3 := hornerE_nonneg (1 / 32) hR [c1, c2, c3, c4]
  have n4 := hornerE_nonneg (1 / 32) hR [c5, c6, c7, c8]
  obtain ⟨hQE, hQB⟩ := qQ_small hB1 hE1 hB2 hE2 n1 n2 n3 n4
  have rlo := hornerR_le hR hz' [c1, c2, c3, c4]
  have rhi := hornerR_le hR hz' [c5, c6, c7, c8]
  obtain ⟨fz4, ez4, bz4⟩ := z4_spec m fz hz
  obtain ⟨fc0, vc0⟩ := of_decodes h0
  change Fin64 (MA m z (MA m (mul64M m (mul64M m z z) (mul64M m z z)) (HM m z [w5, w6, w7, w8])
    (HM m z [w1, w2, w3, w4])) (f64w w0)) ∧
    |val (MA m z (MA m (mul64M m (mul64M m z z) (mul64M m z z)) (HM m z [w5, w6, w7, w8])
    (HM m z [w1, w2, w3, w4])) (f64w w0)) - hornerR (val z) [c0, c1, c2, c3, c4, c5, c6, c7, c8]| ≤ _
  generalize mul64M m (mul64M m z z) (mul64M m z z) = z4 at fz4 ez4 bz4 ⊢
  generalize HM m z [w5, w6, w7, w8] = hi at fhi ehi ⊢
  generalize HM m z [w1, w2, w3, w4] = lo at flo elo ⊢
  -- the bounds, in `ℝ`
  have hB1r : ((hornerB (1 / 32) [c1, c2, c3, c4] : ℚ) : ℝ) ≤ 16 := by exact_mod_cast hB1
  have hB2r : ((hornerB (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ) ≤ 16 := by exact_mod_cast hB2
  have hE1r : ((hornerE (1 / 32) [c1, c2, c3, c4] : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hE1
  have hE2r : ((hornerE (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ) ≤ 1 := by exact_mod_cast hE2
  have n1r : (0 : ℝ) ≤ ((hornerB (1 / 32) [c1, c2, c3, c4] : ℚ) : ℝ) := by exact_mod_cast n1
  have n2r : (0 : ℝ) ≤ ((hornerB (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ) := by exact_mod_cast n2
  have n3r : (0 : ℝ) ≤ ((hornerE (1 / 32) [c1, c2, c3, c4] : ℚ) : ℝ) := by exact_mod_cast n3
  have n4r : (0 : ℝ) ≤ ((hornerE (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ) := by exact_mod_cast n4
  have hqz : ((qZ4 : ℚ) : ℝ) ≤ 1 := by exact_mod_cast qnum.2.2.1
  have hqz0 : (0 : ℝ) ≤ ((qZ4 : ℚ) : ℝ) := (abs_nonneg _).trans bz4
  have hQEr : ((qQE [c1, c2, c3, c4] [c5, c6, c7, c8] : ℚ) : ℝ) ≤ 3 := by exact_mod_cast hQE
  have hQBr : ((qQB [c1, c2, c3, c4] [c5, c6, c7, c8] : ℚ) : ℝ) ≤ 21 := by exact_mod_cast hQB
  have lob : |val lo| ≤ ((hornerB (1 / 32) [c1, c2, c3, c4] : ℚ) : ℝ) +
      ((hornerE (1 / 32) [c1, c2, c3, c4] : ℚ) : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val lo) (hornerR (val z) [c1, c2, c3, c4])
    linarith only [this, elo, rlo]
  have hib : |val hi| ≤ ((hornerB (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ) +
      ((hornerE (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val hi) (hornerR (val z) [c5, c6, c7, c8])
    linarith only [this, ehi, rhi]
  obtain ⟨fmid, emid⟩ := hMA m fz4 fhi flo bz4 hib lob (by
    have := mul_le_mul hqz (by linarith only [hB2r, hE2r] : ((hornerB (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ) +
        ((hornerE (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ) ≤ 17) (by linarith only [n2r, n4r])
      (by norm_num)
    linarith only [this, hB1r, hE1r, (by norm_num : (17 : ℝ) * 1 + 17 ≤ 2 ^ 40)])
  -- the exact polynomial and the error of `Q`
  have hz4 : |val z ^ 4| ≤ (1 / 32) ^ 4 := by
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 4
  have eQ : |val z4 * val hi + val lo - (hornerR (val z) [c1, c2, c3, c4] +
      val z ^ 4 * hornerR (val z) [c5, c6, c7, c8])| ≤
      (qz4E : ℝ) * (((hornerB (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ) +
        ((hornerE (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ)) +
      (1 / 32) ^ 4 * ((hornerE (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ) +
      ((hornerE (1 / 32) [c1, c2, c3, c4] : ℚ) : ℝ) := by
    have e : val z4 * val hi + val lo - (hornerR (val z) [c1, c2, c3, c4] +
        val z ^ 4 * hornerR (val z) [c5, c6, c7, c8]) =
        (val z4 - val z ^ 4) * val hi + val z ^ 4 * (val hi - hornerR (val z) [c5, c6, c7, c8]) +
          (val lo - hornerR (val z) [c1, c2, c3, c4]) := by ring
    rw [e]
    have t1 : |(val z4 - val z ^ 4) * val hi| ≤ (qz4E : ℝ) * (((hornerB (1 / 32) [c5, c6, c7, c8] :
        ℚ) : ℝ) + ((hornerE (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ)) := by
      rw [abs_mul]; exact mul_le_mul ez4 hib (abs_nonneg _) ((abs_nonneg _).trans ez4)
    have t2 : |val z ^ 4 * (val hi - hornerR (val z) [c5, c6, c7, c8])| ≤
        (1 / 32) ^ 4 * ((hornerE (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ) := by
      rw [abs_mul]; exact mul_le_mul hz4 ehi (abs_nonneg _) (by positivity)
    have a1 := abs_add_le ((val z4 - val z ^ 4) * val hi + val z ^ 4 * (val hi -
      hornerR (val z) [c5, c6, c7, c8])) (val lo - hornerR (val z) [c1, c2, c3, c4])
    have a2 := abs_add_le ((val z4 - val z ^ 4) * val hi) (val z ^ 4 * (val hi -
      hornerR (val z) [c5, c6, c7, c8]))
    linarith only [a1, a2, t1, t2, elo]
  have eM : |val (MA m z4 hi lo) - (hornerR (val z) [c1, c2, c3, c4] +
      val z ^ 4 * hornerR (val z) [c5, c6, c7, c8])| ≤ (qQE [c1, c2, c3, c4] [c5, c6, c7, c8] : ℝ) := by
    unfold qQE; push_cast
    have := abs_add_le (val (MA m z4 hi lo) - (val z4 * val hi + val lo))
      (val z4 * val hi + val lo - (hornerR (val z) [c1, c2, c3, c4] +
        val z ^ 4 * hornerR (val z) [c5, c6, c7, c8]))
    have e : val (MA m z4 hi lo) - (hornerR (val z) [c1, c2, c3, c4] +
        val z ^ 4 * hornerR (val z) [c5, c6, c7, c8]) = (val (MA m z4 hi lo) -
        (val z4 * val hi + val lo)) + (val z4 * val hi + val lo -
        (hornerR (val z) [c1, c2, c3, c4] + val z ^ 4 * hornerR (val z) [c5, c6, c7, c8])) := by ring
    rw [e]
    linarith only [this, emid, eQ]
  have bM : |val (MA m z4 hi lo)| ≤ (qQB [c1, c2, c3, c4] [c5, c6, c7, c8] : ℝ) := by
    have hq : |hornerR (val z) [c1, c2, c3, c4] + val z ^ 4 * hornerR (val z) [c5, c6, c7, c8]| ≤
        ((hornerB (1 / 32) [c1, c2, c3, c4] : ℚ) : ℝ) + (1 / 32) ^ 4 *
          ((hornerB (1 / 32) [c5, c6, c7, c8] : ℚ) : ℝ) := by
      refine (abs_add_le _ _).trans (add_le_add rlo ?_)
      rw [abs_mul]; exact mul_le_mul hz4 rhi (abs_nonneg _) (by positivity)
    have := abs_sub_abs_le_abs_sub (val (MA m z4 hi lo)) (hornerR (val z) [c1, c2, c3, c4] +
      val z ^ 4 * hornerR (val z) [c5, c6, c7, c8])
    unfold qQB; push_cast
    linarith only [this, eM, hq]
  generalize MA m z4 hi lo = mid at fmid eM bM ⊢
  have hc0 : |val (f64w w0)| ≤ ((|c0| : ℚ) : ℝ) := by rw [vc0]; push_cast; exact le_rfl
  have hc0' : |c0| ≤ 8 := b0
  obtain ⟨fy, ey⟩ := hMA m fz fmid fc0 hz bM hc0 (A := 1 / 32) (by
    have : ((|c0| : ℚ) : ℝ) ≤ 8 := by exact_mod_cast hc0'
    nlinarith only [hQBr, this, (by norm_num : (21 : ℝ) / 32 + 8 ≤ 2 ^ 40), hQB])
  refine ⟨fy, ?_⟩
  have hpoly : hornerR (val z) [c0, c1, c2, c3, c4, c5, c6, c7, c8] = c0 +
      val z * (hornerR (val z) [c1, c2, c3, c4] + val z ^ 4 * hornerR (val z) [c5, c6, c7, c8]) := by
    simp only [hornerR]; ring
  rw [hpoly]
  have e : val (MA m z mid (f64w w0)) - (c0 + val z * (hornerR (val z) [c1, c2, c3, c4] +
      val z ^ 4 * hornerR (val z) [c5, c6, c7, c8])) =
      (val (MA m z mid (f64w w0)) - (val z * val mid + val (f64w w0))) +
        val z * (val mid - (hornerR (val z) [c1, c2, c3, c4] +
          val z ^ 4 * hornerR (val z) [c5, c6, c7, c8])) := by rw [vc0]; ring
  rw [e]
  have t3 : |val z * (val mid - (hornerR (val z) [c1, c2, c3, c4] +
      val z ^ 4 * hornerR (val z) [c5, c6, c7, c8]))| ≤ 1 / 32 * (qQE [c1, c2, c3, c4]
        [c5, c6, c7, c8] : ℝ) := by
    rw [abs_mul]; exact mul_le_mul hz eM (abs_nonneg _) (by norm_num)
  have := abs_add_le (val (MA m z mid (f64w w0)) - (val z * val mid + val (f64w w0)))
    (val z * (val mid - (hornerR (val z) [c1, c2, c3, c4] +
      val z ^ 4 * hornerR (val z) [c5, c6, c7, c8])))
  unfold e64QErr; push_cast
  push_cast at ey t3
  linarith only [this, ey, t3]

end Mathri.Erf
