/-
The polynomials of `Mathri.Special.Dawson.F64.Fma.Fn` in every rounding mode: within `24·u` of the sum of the terms'
magnitudes (`p8_rel`, `p12_rel`), and with the first term (`poly9_near`, `poly13_near`).
-/
module

public import Mathri.Special.Dawson.F64.Fma.Fn
public import Mathri.Special.F64.RelM
public import Mathri.Erf.F32.Poly
public import Mathri.Real.PieceBound
import Mathri.F64.Near
import Mathri.F64.Err
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Special.Dawson.F64.Fma

open Mathri.IR (Mode)
open Mathri.F64 Mathri.Real Mathri.Special.F64 Mathri.Special.Erfinv FloatLib.Floats
open Mathri.Erf (dq isFinW decodes_dq)

set_option exponentiation.threshold 2000

private theorem hu : (u : ℝ) = 1 / 2 ^ 53 := by rw [u_eq]; norm_num

/-- `|q|`, away from zero. -/
def mq (q : ℚ) : ℚ := |q| + 1 / 2 ^ 300

/-- Four terms. -/
def s4 {K : Type} [Add K] [Mul K] (t a b c d : K) : K := t * t * (t * d + c) + (t * b + a)
/-- Eight terms. -/
def s8 {K : Type} [Add K] [Mul K] (t c1 c2 c3 c4 c5 c6 c7 c8 : K) : K :=
  t * t * (t * t) * s4 t c5 c6 c7 c8 + s4 t c1 c2 c3 c4
/-- Twelve terms. -/
def s12 {K : Type} [Add K] [Mul K] (t c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : K) : K :=
  t * t * (t * t) * (t * t * (t * t)) * s4 t c9 c10 c11 c12 + s8 t c1 c2 c3 c4 c5 c6 c7 c8

private theorem mq_cast (q : ℚ) : ((mq q : ℚ) : ℝ) = |(q : ℝ)| + 1 / 2 ^ 300 := by unfold mq; push_cast; ring
private theorem mq_lo (q : ℚ) : (1 : ℝ) / 2 ^ 300 ≤ (mq q : ℚ) := by
  rw [mq_cast]; linarith only [abs_nonneg (q : ℝ)]
private theorem mq_hi {q : ℚ} (h : |(q : ℝ)| ≤ 8) : ((mq q : ℚ) : ℝ) ≤ 9 := by
  rw [mq_cast]; linarith only [h, (by norm_num : (1 : ℝ) / 2 ^ 300 ≤ 1)]

variable {t : Binary64} {r : ℝ}

/-- A coefficient's word. -/
structure IsC (w : ℕ) : Prop where
  fin : Fin64 (f64w w)
  val : val (f64w w) = (dq w : ℚ)
  le : |((dq w : ℚ) : ℝ)| ≤ 8

theorem isC_of {w : ℕ} (h : (isFinW w && decide (|dq w| ≤ 8)) = true) : IsC w := by
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨f, v⟩ := of_decodes (decodes_dq h.1)
  exact ⟨f, v, by exact_mod_cast h.2⟩

private theorem coef {w : ℕ} (h : IsC w) : Rel (f64w w) (dq w : ℚ) (mq (dq w) : ℚ) 0 := by
  rw [mq_cast]; exact .coef h.fin h.val

private theorem pair (m : Mode) (ht : Rel t (val t) r 0) (r0 : 0 ≤ r) (r1 : r ≤ 1) {a b : ℕ} (ha : IsC a) (hb : IsC b) :
    Rel (fma64M m t (f64w a) (f64w b)) (val t * (dq a : ℚ) + (dq b : ℚ)) (r * (mq (dq a) : ℚ) + (mq (dq b) : ℚ))
      (21 / 10 * u) ∧ 1 / 2 ^ 300 ≤ r * (mq (dq a) : ℚ) + (mq (dq b) : ℚ) ∧
      r * (mq (dq a) : ℚ) + (mq (dq b) : ℚ) ≤ 18 := by
  have a0 : (0 : ℝ) ≤ (mq (dq a) : ℚ) := le_trans (by positivity) (mq_lo _)
  have p1 : r * (mq (dq a) : ℚ) ≤ 1 * 9 := mul_le_mul r1 (mq_hi ha.le) a0 (by norm_num)
  have p0 := mul_nonneg r0 a0
  have b0 := mq_lo (dq b)
  have b1 := mq_hi hb.le
  refine ⟨relM_fma m ht (coef ha) (coef hb) (by norm_num) (by norm_num) (by norm_num)
    (le_trans (by norm_num) b0) (p1.trans (by norm_num)) (b1.trans (by norm_num)) (by linarith only) (by linarith only),
    by linarith only [p0, b0], by linarith only [p1, b1]⟩

private theorem four (m : Mode) (ht : Rel t (val t) r 0) (r0 : 0 ≤ r) (r1 : r ≤ 1)
    (h2 : Rel (mul64M m t t) (val t * val t) (r * r) (21 / 10 * u)) {a b c d : ℕ} (ha : IsC a) (hb : IsC b) (hc : IsC c)
    (hd : IsC d) :
    Rel (fma64M m (mul64M m t t) (fma64M m t (f64w d) (f64w c)) (fma64M m t (f64w b) (f64w a)))
      (s4 (val t) ((dq a : ℚ) : ℝ) (dq b : ℚ) (dq c : ℚ) (dq d : ℚ))
      (s4 r ((mq (dq a) : ℚ) : ℝ) (mq (dq b) : ℚ) (mq (dq c) : ℚ) (mq (dq d) : ℚ)) (631 / 100 * u) ∧
      1 / 2 ^ 300 ≤ s4 r ((mq (dq a) : ℚ) : ℝ) (mq (dq b) : ℚ) (mq (dq c) : ℚ) (mq (dq d) : ℚ) ∧
      s4 r ((mq (dq a) : ℚ) : ℝ) (mq (dq b) : ℚ) (mq (dq c) : ℚ) (mq (dq d) : ℚ) ≤ 36 := by
  obtain ⟨A1, A2, A3⟩ := pair m ht r0 r1 hd hc
  obtain ⟨B1, B2, B3⟩ := pair m ht r0 r1 hb ha
  unfold s4
  generalize r * ((mq (dq d) : ℚ) : ℝ) + ((mq (dq c) : ℚ) : ℝ) = MA at *
  generalize r * ((mq (dq b) : ℚ) : ℝ) + ((mq (dq a) : ℚ) : ℝ) = MB at *
  have a0 : 0 ≤ MA := le_trans (by positivity) A2
  have rr : r * r ≤ 1 := by have := mul_le_mul r1 r1 r0 (by norm_num); linarith only [this]
  have p1 : r * r * MA ≤ 1 * 18 := mul_le_mul rr A3 a0 (by norm_num)
  have p0 : 0 ≤ r * r * MA := by positivity
  exact ⟨relM_fma m h2 A1 B1 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    (le_trans (by norm_num) B2) (p1.trans (by norm_num)) (B3.trans (by norm_num)) (by rw [hu]; norm_num)
    (by rw [hu]; norm_num), by linarith only [p0, B2], by linarith only [p1, B3]⟩

private theorem powers (m : Mode) (ht : Rel t (val t) r 0) (hr0 : 1 / 2 ^ 20 ≤ r) (r1 : r ≤ 1) :
    Rel (mul64M m t t) (val t * val t) (r * r) (21 / 10 * u) ∧
      Rel (mul64M m (mul64M m t t) (mul64M m t t)) (val t * val t * (val t * val t)) (r * r * (r * r)) (631 / 100 * u) ∧
      1 / 2 ^ 80 ≤ r * r * (r * r) ∧ r * r * (r * r) ≤ 1 := by
  have r0 : 0 < r := lt_of_lt_of_le (by positivity) hr0
  have a0 : (1 : ℝ) / 2 ^ 40 ≤ r * r := by
    calc (1 : ℝ) / 2 ^ 40 = 1 / 2 ^ 20 * (1 / 2 ^ 20) := by norm_num
      _ ≤ _ := mul_le_mul hr0 hr0 (by positivity) r0.le
  have a1 : r * r ≤ 1 := by have := mul_le_mul r1 r1 r0.le (by norm_num); linarith only [this]
  have b0 : (1 : ℝ) / 2 ^ 80 ≤ r * r * (r * r) := by
    calc (1 : ℝ) / 2 ^ 80 = 1 / 2 ^ 40 * (1 / 2 ^ 40) := by norm_num
      _ ≤ _ := mul_le_mul a0 a0 (by positivity) (by positivity)
  have b1 : r * r * (r * r) ≤ 1 := by
    have := mul_le_mul a1 a1 (by positivity) (by norm_num); linarith only [this]
  have h2 := relM_mul m ht ht (by norm_num) (by norm_num) (le_trans (by norm_num) a0) (a1.trans (by norm_num))
    (g := 21 / 10 * u) (by linarith only)
  exact ⟨h2, relM_mul m h2 h2 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (le_trans (by norm_num) b0)
    (b1.trans (by norm_num)) (by rw [hu]; norm_num), b0, b1⟩

private theorem eight (m : Mode) (ht : Rel t (val t) r 0) (hr0 : 1 / 2 ^ 20 ≤ r) (r1 : r ≤ 1)
    {c1 c2 c3 c4 c5 c6 c7 c8 : ℕ} (h1 : IsC c1) (h2 : IsC c2) (h3 : IsC c3) (h4 : IsC c4) (h5 : IsC c5) (h6 : IsC c6)
    (h7 : IsC c7) (h8 : IsC c8) :
    Rel (p8 m t (f64w c1) (f64w c2) (f64w c3) (f64w c4) (f64w c5) (f64w c6) (f64w c7) (f64w c8))
      (s8 (val t) ((dq c1 : ℚ) : ℝ) (dq c2 : ℚ) (dq c3 : ℚ) (dq c4 : ℚ) (dq c5 : ℚ) (dq c6 : ℚ) (dq c7 : ℚ) (dq c8 : ℚ))
      (s8 r ((mq (dq c1) : ℚ) : ℝ) (mq (dq c2) : ℚ) (mq (dq c3) : ℚ) (mq (dq c4) : ℚ) (mq (dq c5) : ℚ) (mq (dq c6) : ℚ)
        (mq (dq c7) : ℚ) (mq (dq c8) : ℚ)) (148 / 10 * u) ∧
      1 / 2 ^ 300 ≤ s8 r ((mq (dq c1) : ℚ) : ℝ) (mq (dq c2) : ℚ) (mq (dq c3) : ℚ) (mq (dq c4) : ℚ) (mq (dq c5) : ℚ)
        (mq (dq c6) : ℚ) (mq (dq c7) : ℚ) (mq (dq c8) : ℚ) ∧
      s8 r ((mq (dq c1) : ℚ) : ℝ) (mq (dq c2) : ℚ) (mq (dq c3) : ℚ) (mq (dq c4) : ℚ) (mq (dq c5) : ℚ)
        (mq (dq c6) : ℚ) (mq (dq c7) : ℚ) (mq (dq c8) : ℚ) ≤ 72 := by
  have r0 : 0 ≤ r := le_trans (by positivity) hr0
  obtain ⟨P2, P4, l4, u4⟩ := powers m ht hr0 r1
  obtain ⟨A1, A2, A3⟩ := four m ht r0 r1 P2 h5 h6 h7 h8
  obtain ⟨B1, B2, B3⟩ := four m ht r0 r1 P2 h1 h2 h3 h4
  unfold s8 p8
  generalize s4 r ((mq (dq c5) : ℚ) : ℝ) (mq (dq c6) : ℚ) (mq (dq c7) : ℚ) (mq (dq c8) : ℚ) = MA at *
  generalize s4 r ((mq (dq c1) : ℚ) : ℝ) (mq (dq c2) : ℚ) (mq (dq c3) : ℚ) (mq (dq c4) : ℚ) = MB at *
  have a0 : 0 ≤ MA := le_trans (by positivity) A2
  have p1 : r * r * (r * r) * MA ≤ 1 * 36 := mul_le_mul u4 A3 a0 (by norm_num)
  have p0 : 0 ≤ r * r * (r * r) * MA := by positivity
  exact ⟨relM_fma m P4 A1 B1 (by rw [hu]; norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    (le_trans (by norm_num) B2) (p1.trans (by norm_num)) (B3.trans (by norm_num)) (by rw [hu]; norm_num)
    (by rw [hu]; norm_num), by linarith only [p0, B2], by linarith only [p1, B3]⟩

/-- **Nine terms**: `B` is the error of the exact polynomial against `y`. -/
theorem poly9_near (m : Mode) {R : ℚ} (ft : Fin64 t) (ht : |val t| ≤ R) (hr0 : 1 / 2 ^ 20 ≤ R) (r1 : R ≤ 1)
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℕ} (h : ∀ c ∈ [c0, c1, c2, c3, c4, c5, c6, c7, c8], IsC c) {y B : ℝ}
    (hy : |pv ([c0, c1, c2, c3, c4, c5, c6, c7, c8].map dq) (val t) - y| ≤ B) :
    Fin64 (fma64M m t (p8 m t (f64w c1) (f64w c2) (f64w c3) (f64w c4) (f64w c5) (f64w c6) (f64w c7) (f64w c8)) (f64w c0)) ∧
      |val (fma64M m t (p8 m t (f64w c1) (f64w c2) (f64w c3) (f64w c4) (f64w c5) (f64w c6) (f64w c7) (f64w c8)) (f64w c0)) -
        y| ≤ 2 * u * |y| + (B + (148 / 10 / 2 ^ 53 * (R * s8 R (mq (dq c1)) (mq (dq c2)) (mq (dq c3)) (mq (dq c4))
          (mq (dq c5)) (mq (dq c6)) (mq (dq c7)) (mq (dq c8))) + 1 / 2 ^ 200 : ℚ)) * (1 + 2 * u) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hr0' : 1 / 2 ^ 20 ≤ (R : ℝ) := by have := (Rat.cast_le (K := ℝ)).2 hr0; push_cast at this; exact this
  have r1' : (R : ℝ) ≤ 1 := by exact_mod_cast r1
  obtain ⟨A, -, hM⟩ := eight m (t := t) (r := R) ⟨ft, ht, by rw [sub_self, abs_zero, zero_mul]⟩ hr0' r1' h1 h2 h3 h4 h5 h6
    h7 h8
  have hl := lastM m ft ht (by linarith only [r1']) A (by rw [hu]; norm_num) (hM.trans (by norm_num)) h0.fin h0.val
    (h0.le.trans (by norm_num)) (y := y) (B := B) (by
      refine le_of_eq_of_le ?_ hy
      simp only [List.map_cons, List.map_nil, pv_cons, pv_nil, s8, s4]
      congr 1; ring)
  refine ⟨hl.1, hl.2.trans (le_of_eq ?_)⟩
  rw [hu]; simp only [s8, s4]; push_cast; ring

/-- **Thirteen terms.** -/
theorem poly13_near (m : Mode) {R : ℚ} (ft : Fin64 t) (ht : |val t| ≤ R) (hr0 : 1 / 2 ^ 20 ≤ R) (r1 : R ≤ 1)
    {c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 : ℕ}
    (h : ∀ c ∈ [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12], IsC c) :
    Fin64 (poly13 m [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12] t) ∧
      |val (poly13 m [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12] t) -
        pv ([c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12].map dq) (val t)| ≤
      2 * u * |pv ([c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12].map dq) (val t)| +
        ((24 / 2 ^ 53 * (R * s12 R (mq (dq c1)) (mq (dq c2)) (mq (dq c3)) (mq (dq c4))
          (mq (dq c5)) (mq (dq c6)) (mq (dq c7)) (mq (dq c8)) (mq (dq c9)) (mq (dq c10)) (mq (dq c11)) (mq (dq c12))) +
            1 / 2 ^ 200 : ℚ)) * (1 + 2 * u) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at h
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h
  have hr0' : 1 / 2 ^ 20 ≤ (R : ℝ) := by have := (Rat.cast_le (K := ℝ)).2 hr0; push_cast at this; exact this
  have r1' : (R : ℝ) ≤ 1 := by exact_mod_cast r1
  have r0 : (0 : ℝ) ≤ R := le_trans (by positivity) hr0'
  have hT : Rel t (val t) R 0 := ⟨ft, ht, by rw [sub_self, abs_zero, zero_mul]⟩
  obtain ⟨A, lA, hM⟩ := eight m hT hr0' r1' h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨P2, P4, l4, u4⟩ := powers m hT hr0' r1'
  obtain ⟨C1, C2, C3⟩ := four m hT r0 r1' P2 h9 h10 h11 h12
  have l8 : (1 : ℝ) / 2 ^ 160 ≤ R * R * (R * R) * (R * R * (R * R)) := by
    calc (1 : ℝ) / 2 ^ 160 = 1 / 2 ^ 80 * (1 / 2 ^ 80) := by norm_num
      _ ≤ _ := mul_le_mul l4 l4 (by positivity) (by positivity)
  have u8 : (R : ℝ) * R * (R * R) * (R * R * (R * R)) ≤ 1 := by
    have := mul_le_mul u4 u4 (by positivity) (by norm_num); linarith only [this]
  have P8 := relM_mul m P4 P4 (g := 148 / 10 * u) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    (le_trans (by norm_num) l8) (u8.trans (by norm_num)) (by rw [hu]; norm_num)
  have c0' : (0 : ℝ) ≤ s4 (R : ℝ) ((mq (dq c9) : ℚ) : ℝ) (mq (dq c10) : ℚ) (mq (dq c11) : ℚ) (mq (dq c12) : ℚ) :=
    le_trans (by positivity) C2
  have p1 := mul_le_mul u8 C3 c0' (by norm_num)
  have E := relM_fma m P8 C1 A (g := 24 * u) (by rw [hu]; norm_num) (by rw [hu]; norm_num) (by rw [hu]; norm_num)
    (le_trans (by norm_num) lA) (p1.trans (by norm_num)) (hM.trans (by norm_num)) (by rw [hu]; norm_num)
    (by rw [hu]; norm_num)
  have hl := lastM m ft ht (by linarith only [r1']) E (by rw [hu]; norm_num)
    (by linarith only [p1, hM, (by norm_num : (1 : ℝ) * 36 + 72 ≤ 2 ^ 400)]) h0.fin h0.val
    (h0.le.trans (by norm_num)) (y := pv ([c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12].map dq) (val t))
    (B := 0) (by
      refine le_of_eq ?_
      rw [abs_eq_zero]
      simp only [List.map_cons, List.map_nil, pv_cons, pv_nil, s8, s4]
      ring)
  refine ⟨hl.1, hl.2.trans (le_of_eq ?_)⟩
  rw [hu]; simp only [s12, s8, s4]; push_cast; ring

/-- The roundings of `poly13` on `|t| ≤ R`, but for the last one. -/
def e13 (R : ℚ) : List ℕ → ℚ
  | [_, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12] =>
    24 / 2 ^ 53 * (R * s12 R (mq (dq c1)) (mq (dq c2)) (mq (dq c3)) (mq (dq c4)) (mq (dq c5)) (mq (dq c6)) (mq (dq c7))
      (mq (dq c8)) (mq (dq c9)) (mq (dq c10)) (mq (dq c11)) (mq (dq c12))) + 1 / 2 ^ 200
  | _ => 0

/-- **Thirteen terms**, for a list of words that passes the check. -/
theorem poly13_err (m : Mode) {R : ℚ} (ft : Fin64 t) (ht : |val t| ≤ R) (hr0 : 1 / 2 ^ 20 ≤ R) (r1 : R ≤ 1) {P : List ℕ}
    (hl : P.length = 13) (hP : (P.all fun c => isFinW c && decide (|dq c| ≤ 8)) = true) :
    Fin64 (poly13 m P t) ∧ |val (poly13 m P t) - pv (P.map dq) (val t)| ≤
      2 * u * |pv (P.map dq) (val t)| + (e13 R P : ℚ) * (1 + 2 * u) := by
  have hc : ∀ c ∈ P, IsC c := fun c hm => isC_of (List.all_eq_true.1 hP c hm)
  match P, hl, hc with
  | [_, _, _, _, _, _, _, _, _, _, _, _, _], _, hc => exact poly13_near m ft ht hr0 r1 hc

end Mathri.Special.Dawson.F64.Fma
