/-
The polynomials of the half-angle kernel in binary64 (`Mathri.Asinh.F64.Half`), in Estrin's scheme, on
the data of `tools/gen/hyp/synth_half.py`:

* `hq9`, degree 8: `s + s³·Q(s²)` within `2^-57·|s|` of `artanh s` (`hq9_ok`);
* `hq4`, degree 3: within `2^-28·|s|` (`hq4_ok`).

`Ap v x e M`: `v` is within `e` of `x`, `|x| ≤ M`; it follows the errors through the products and FMAs.
-/
module

public import Mathri.Asinh.F64.Half
public import Mathri.Asinh.F64.HalfData
import Mathri.Asinh.HalfSeries
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Asinh

open Mathri.IR Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Asinh.F64.HalfData

/-! ## The models and the programs -/

/-- The coefficients. -/
def hw9 (i : ℕ) : Nat := w9.getD i 0
def hw4 (i : ℕ) : Nat := w4.getD i 0

/-- Degree 8. -/
noncomputable def hq9 (t : Binary64) : Binary64 :=
  let t2 := t * t
  let t4 := t2 * t2
  ExecFloat.Binary.fma t4
    (ExecFloat.Binary.fma t4 (d64 (hw9 8))
      (ExecFloat.Binary.fma t2 (ExecFloat.Binary.fma t (d64 (hw9 7)) (d64 (hw9 6)))
        (ExecFloat.Binary.fma t (d64 (hw9 5)) (d64 (hw9 4)))))
    (ExecFloat.Binary.fma t2 (ExecFloat.Binary.fma t (d64 (hw9 3)) (d64 (hw9 2)))
      (ExecFloat.Binary.fma t (d64 (hw9 1)) (d64 (hw9 0))))

/-- Degree 3. -/
noncomputable def hq4 (t : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (t * t) (ExecFloat.Binary.fma t (d64 (hw4 3)) (d64 (hw4 2)))
    (ExecFloat.Binary.fma t (d64 (hw4 1)) (d64 (hw4 0)))

/-- `hq9` on `[t, …]`. -/
def hq9IR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .let_ "t2" (.mul64 (v# 0) (v# 0)) (.let_ "t4" (.mul64 (v# 0) (v# 0))
  -- [t4, t2, t, …]
  (.fma64 (v# 0)
    (.fma64 (v# 0) (.f64 (hw9 8)) (.fma64 (v# 1) (.fma64 (v# 2) (.f64 (hw9 7)) (.f64 (hw9 6)))
      (.fma64 (v# 2) (.f64 (hw9 5)) (.f64 (hw9 4)))))
    (.fma64 (v# 1) (.fma64 (v# 2) (.f64 (hw9 3)) (.f64 (hw9 2)))
      (.fma64 (v# 2) (.f64 (hw9 1)) (.f64 (hw9 0))))))

/-- `hq4` on `[t, …]`. -/
def hq4IR {Γ : List Ty} : Exp (.f64 :: Γ) .f64 :=
  .fma64 (.mul64 (v# 0) (v# 0)) (.fma64 (v# 0) (.f64 (hw4 3)) (.f64 (hw4 2)))
    (.fma64 (v# 0) (.f64 (hw4 1)) (.f64 (hw4 0)))

/-- The MathriIR of a polynomial, which reads only its argument. -/
structure HalfPoly where
  ir : (Γ : List Ty) → Exp (.f64 :: Γ) .f64
  eval0 : ∀ (Γ : List Ty) (t : Binary64) (ρ : Env Γ) (pool : Nat → Binary32),
    (ir Γ).evalP pool (.cons t ρ) = (ir []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t .nil)

/-- Its value. -/
noncomputable def HalfPoly.Q (H : HalfPoly) (t : Binary64) : Binary64 :=
  (H.ir []).evalP (fun w => ExecFloat.Binary.ofNatBits w) (.cons t .nil)

theorem HalfPoly.eval (H : HalfPoly) {Γ : List Ty} (t : Binary64) (ρ : Env Γ) (pool : Nat → Binary32) :
    (H.ir Γ).evalP pool (.cons t ρ) = H.Q t := H.eval0 Γ t ρ pool

def hp9 : HalfPoly := ⟨fun _ => hq9IR, fun _ t ρ pool => by simp only [hq9IR, Exp.evalP, Env.get]⟩

def hp4 : HalfPoly := ⟨fun _ => hq4IR, fun _ t ρ pool => by simp only [hq4IR, Exp.evalP, Env.get]⟩

theorem hp9_Q : hp9.Q = hq9 := by
  funext t; unfold HalfPoly.Q hp9 hq9IR; simp only [Exp.evalP, Env.get]; rfl

theorem hp4_Q : hp4.Q = hq4 := by
  funext t; unfold HalfPoly.Q hp4 hq4IR; simp only [Exp.evalP, Env.get]; rfl

/-! ## The errors -/

/-- `v` is within `e` units of `2^-53` of `x`, at most `M`. -/
structure Ap (v : Binary64) (x e M : ℝ) : Prop where
  fin : Fin64 v
  err : |val v - x| ≤ e / 2 ^ 53
  le : |x| ≤ M

theorem Ap.const {w : Nat} {q : ℚ} {M : ℝ} (h : decodes w q = true) (hM : |(q : ℝ)| ≤ M) :
    Ap (d64 w) q 0 M := by
  obtain ⟨f, v⟩ := of_decodes h
  exact ⟨f, by rw [v, sub_self, abs_zero, zero_div], hM⟩

/-- A product and a sum, rounded once. -/
private theorem ap_step {a b c x y z ea eb ec A B C M e r : ℝ} (ha : |a - x| ≤ ea / 2 ^ 53) (hA : |x| ≤ A)
    (hb : |b - y| ≤ eb / 2 ^ 53) (hB : |y| ≤ B) (hc : |c - z| ≤ ec / 2 ^ 53) (hC : |z| ≤ C)
    (hea : ea ≤ 8) (heb : eb ≤ 8) (hec : ec ≤ 8) (hA1 : A ≤ 1) (hB1 : B ≤ 1) (hM : A * B + C ≤ M)
    (hM1 : M ≤ 1) (he : ea * B + A * eb + ec + M + 1 / 2 ^ 40 ≤ e)
    (hr : |r - (a * b + c)| ≤ |a * b + c| / 2 ^ 53 + 1 / 2 ^ 200) :
    |a * b + c| ≤ 2 ∧ |r - (x * y + z)| ≤ e / 2 ^ 53 ∧ |x * y + z| ≤ M := by
  have ea0 : 0 ≤ ea := by have := (abs_nonneg _).trans ha; rw [div_nonneg_iff] at this; rcases this with h | h
                          · exact h.1
                          · exact absurd h.2 (by norm_num)
  have eb0 : 0 ≤ eb := by have := (abs_nonneg _).trans hb; rw [div_nonneg_iff] at this; rcases this with h | h
                          · exact h.1
                          · exact absurd h.2 (by norm_num)
  have A0 := (abs_nonneg _).trans hA
  have B0 := (abs_nonneg _).trans hB
  have p1 : |x * y| ≤ A * B := by rw [abs_mul]; exact mul_le_mul hA hB (abs_nonneg _) A0
  have p2 : |x * y + z| ≤ M := (abs_add_le _ _).trans (by linarith only [p1, hC, hM])
  have b1 : |b| ≤ B + eb / 2 ^ 53 := by have := abs_sub_abs_le_abs_sub b y; linarith only [this, hb, hB]
  have d : |a * b + c - (x * y + z)| ≤ (ea * B + A * eb + ec + 1 / 2 ^ 42) / 2 ^ 53 := by
    have e1 : a * b + c - (x * y + z) = (a - x) * b + x * (b - y) + (c - z) := by ring
    rw [e1]
    have a1 := abs_add_le ((a - x) * b + x * (b - y)) (c - z)
    have a2 := abs_add_le ((a - x) * b) (x * (b - y))
    rw [abs_mul, abs_mul] at a2
    have m1 := mul_le_mul ha b1 (abs_nonneg _) (by positivity)
    have m2 := mul_le_mul hA hb (abs_nonneg _) A0
    have m3 : ea * eb ≤ 64 := by have := mul_le_mul hea heb eb0 (by norm_num); linarith only [this]
    linarith only [a1, a2, m1, m2, m3, hc]
  have k1 : ea * B ≤ 8 := by have := mul_le_mul hea hB1 B0 (by norm_num); linarith only [this]
  have k2 : A * eb ≤ 8 := by have := mul_le_mul hA1 heb eb0 (by norm_num); linarith only [this]
  have b3 : |a * b + c| ≤ M + 25 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub (a * b + c) (x * y + z)
    linarith only [this, d, p2, k1, k2, hec]
  refine ⟨by linarith only [b3, hM1], ?_, p2⟩
  have := abs_sub_le r (a * b + c) (x * y + z)
  linarith only [this, hr, b3, d, he]

theorem Ap.fma {a b c : Binary64} {x y z ea eb ec A B C : ℝ} (M e : ℝ) (ha : Ap a x ea A) (hb : Ap b y eb B)
    (hc : Ap c z ec C) (h : ea ≤ 8 ∧ eb ≤ 8 ∧ ec ≤ 8 ∧ A ≤ 1 ∧ B ≤ 1 ∧ A * B + C ≤ M ∧ M ≤ 1 ∧
      ea * B + A * eb + ec + M + 1 / 2 ^ 40 ≤ e) :
    Ap (ExecFloat.Binary.fma a b c) (x * y + z) e M := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  obtain ⟨k1, -, -⟩ := ap_step (r := Model.roundAt fmt (val a * val b + val c)) ha.err ha.le hb.err hb.le
    hc.err hc.le h1 h2 h3 h4 h5 h6 h7 h8 (rn_err _)
  have f := fma_fin ha.fin hb.fin hc.fin (big64 (k1.trans (by norm_num)))
  obtain ⟨-, k2, k3⟩ := ap_step (r := val (ExecFloat.Binary.fma a b c)) ha.err ha.le hb.err hb.le
    hc.err hc.le h1 h2 h3 h4 h5 h6 h7 h8 (by rw [fma_val f]; exact rn_err _)
  exact ⟨f, k2, k3⟩

theorem Ap.mul {a b : Binary64} {x y ea eb A B : ℝ} (M e : ℝ) (ha : Ap a x ea A) (hb : Ap b y eb B)
    (h : ea ≤ 8 ∧ eb ≤ 8 ∧ A ≤ 1 ∧ B ≤ 1 ∧ A * B ≤ M ∧ M ≤ 1 ∧
      ea * B + A * eb + M + 1 / 2 ^ 40 ≤ e) : Ap (a * b) (x * y) e M := by
  obtain ⟨h1, h2, h4, h5, h6, h7, h8⟩ := h
  have hz : |(0 : ℝ) - 0| ≤ 0 / 2 ^ 53 := by simp
  have key := fun (r : ℝ) hr => ap_step (c := 0) (z := 0) (ec := 0) (C := 0) (M := M) (e := e) (r := r) ha.err ha.le hb.err hb.le
    hz (by simp) h1 h2 (by norm_num) h4 h5 (by linarith only [h6]) h7 (by linarith only [h8]) hr
  simp only [add_zero] at key
  obtain ⟨k1, -, -⟩ := key _ (rn_err _)
  have f := mul_fin ha.fin hb.fin (big64 (k1.trans (by norm_num)))
  obtain ⟨-, k2, k3⟩ := key (val (a * b)) (by rw [mul_val f]; exact rn_err _)
  exact ⟨f, k2, k3⟩

/-- `t ≈ s²`. -/
private theorem ap_t {s : ℝ} {t : Binary64} (ft : Fin64 t) (hs : |s| ≤ 2735 / 10000)
    (ht : Rel hU (val t) (s * s)) : Ap t (s * s) (8 / 100) (75 / 1000) := by
  have h : |s * s| ≤ 75 / 1000 := by
    rw [abs_mul]
    have := mul_le_mul hs hs (abs_nonneg _) (by norm_num); linarith only [this]
  refine ⟨ft, ht.trans ?_, h⟩
  have := mul_le_mul_of_nonneg_left h hU_pos
  have h2 : hU ≤ 101 / 100 / 2 ^ 53 := by unfold hU; norm_num
  linarith only [this, h2]

private theorem qv {l : List ℚ} {i : ℕ} {M : ℝ} {N : ℚ} (h : decide (|l.getD i 0| ≤ N) = true) (hN : (N : ℝ) = M) :
    |((l.getD i 0 : ℚ) : ℝ)| ≤ M := by
  rw [← hN]; exact_mod_cast of_decide_eq_true h

private theorem cst9 (i : ℕ) (M : ℝ) (N : ℚ) (h : decodes (hw9 i) (q9.getD i 0) = true)
    (h2 : decide (|q9.getD i 0| ≤ N) = true) (hN : (N : ℝ) = M) : Ap (d64 (hw9 i)) (q9.getD i 0 : ℚ) 0 M :=
  .const h (qv h2 hN)

private theorem cst4 (i : ℕ) (M : ℝ) (N : ℚ) (h : decodes (hw4 i) (q4.getD i 0) = true)
    (h2 : decide (|q4.getD i 0| ≤ N) = true) (hN : (N : ℝ) = M) : Ap (d64 (hw4 i)) (q4.getD i 0 : ℚ) 0 M :=
  .const h (qv h2 hN)

/-- What an evaluation within `3` units gives. -/
private theorem halfQ_of {Q : Binary64 → Binary64} {l : List ℚ} {ε : ℝ}
    (he : ∀ (s : ℝ) (t : Binary64), Ap t (s * s) (8 / 100) (75 / 1000) → Ap (Q t) (pv l (s * s)) (29 / 10) (355 / 1000))
    (hf : ∀ s : ℝ, |s| ≤ 2735 / 10000 → |s + s * (s * s) * pv l (s * s) - Real.artanh s| ≤ ε * |s|) :
    HalfQ Q ε := by
  intro s t ft hs ht
  have h := he s t (ap_t ft hs ht)
  have h2 : 1 / 2 ^ 53 ≤ hU := by unfold hU; norm_num
  have h3 := abs_sub_abs_le_abs_sub (val (Q t)) (pv l (s * s))
  have e1 := h.err
  have e2 := h.le
  exact ⟨h.fin, by linarith only [h3, e1, e2], _, by linarith only [e1, h2], hf s hs⟩

/-- **Degree 8.** -/
theorem hq9_ok : HalfQ hp9.Q (1 / 2 ^ 57) := by
  rw [hp9_Q]
  refine halfQ_of (l := q9) (fun s t ht => ?_) (fun s hs => ?_)
  · have h2 := Ap.mul (6 / 1000) (2 / 100) ht ht (by norm_num)
    have h4 := Ap.mul (4 / 100000) (1 / 1000) h2 h2 (by norm_num)
    have c8 := cst9 8 (1 / 10) (1 / 10) (by decide +kernel) (by decide +kernel) (by norm_num)
    have c7 := cst9 7 (1 / 10) (1 / 10) (by decide +kernel) (by decide +kernel) (by norm_num)
    have c6 := cst9 6 (1 / 10) (1 / 10) (by decide +kernel) (by decide +kernel) (by norm_num)
    have c5 := cst9 5 (1 / 10) (1 / 10) (by decide +kernel) (by decide +kernel) (by norm_num)
    have c4 := cst9 4 (1 / 10) (1 / 10) (by decide +kernel) (by decide +kernel) (by norm_num)
    have c3 := cst9 3 (12 / 100) (12 / 100) (by decide +kernel) (by decide +kernel) (by norm_num)
    have c2 := cst9 2 (15 / 100) (15 / 100) (by decide +kernel) (by decide +kernel) (by norm_num)
    have c1 := cst9 1 (201 / 1000) (201 / 1000) (by decide +kernel) (by decide +kernel) (by norm_num)
    have c0 := cst9 0 (334 / 1000) (334 / 1000) (by decide +kernel) (by decide +kernel) (by norm_num)
    have g1 := Ap.fma (12 / 100) (2 / 10) ht c7 c6 (by norm_num)
    have g2 := Ap.fma (12 / 100) (2 / 10) ht c5 c4 (by norm_num)
    have g3 := Ap.fma (13 / 100) (4 / 10) h2 g1 g2 (by norm_num)
    have g4 := Ap.fma (14 / 100) (6 / 10) h4 c8 g3 (by norm_num)
    have k1 := Ap.fma (16 / 100) (2 / 10) ht c3 c2 (by norm_num)
    have k2 := Ap.fma (3495 / 10000) (4 / 10) ht c1 c0 (by norm_num)
    have k3 := Ap.fma (351 / 1000) (8 / 10) h2 k1 k2 (by norm_num)
    have r := Ap.fma (355 / 1000) (29 / 10) h4 g4 k3 (by norm_num)
    unfold hq9
    convert r using 1
    simp only [q9, pv_cons, pv_nil, List.getD_cons_zero, List.getD_cons_succ]
    push_cast
    ring
  · have h := artanh_fit (q := q9) (z := z9) (d := den9) (b := err9) (by decide +kernel) (fun σ => by
      simp only [q9, z9, den9, hSer, Tab.sc_cons, Tab.sc_nil, pv_cons, pv_nil]
      push_cast
      ring) hs
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg s))
    unfold err9 den9
    norm_num

/-- **Degree 3.** -/
theorem hq4_ok : HalfQ hp4.Q (1 / 2 ^ 28) := by
  rw [hp4_Q]
  refine halfQ_of (l := q4) (fun s t ht => ?_) (fun s hs => ?_)
  · have h2 := Ap.mul (6 / 1000) (2 / 100) ht ht (by norm_num)
    have c3 := cst4 3 (15 / 100) (15 / 100) (by decide +kernel) (by decide +kernel) (by norm_num)
    have c2 := cst4 2 (15 / 100) (15 / 100) (by decide +kernel) (by decide +kernel) (by norm_num)
    have c1 := cst4 1 (201 / 1000) (201 / 1000) (by decide +kernel) (by decide +kernel) (by norm_num)
    have c0 := cst4 0 (334 / 1000) (334 / 1000) (by decide +kernel) (by decide +kernel) (by norm_num)
    have k1 := Ap.fma (17 / 100) (2 / 10) ht c3 c2 (by norm_num)
    have k2 := Ap.fma (3495 / 10000) (4 / 10) ht c1 c0 (by norm_num)
    have r := Ap.fma (355 / 1000) (29 / 10) h2 k1 k2 (by norm_num)
    unfold hq4
    convert r using 1
    simp only [q4, pv_cons, pv_nil, List.getD_cons_zero, List.getD_cons_succ]
    push_cast
    ring
  · have h := artanh_fit (q := q4) (z := z4) (d := den4) (b := err4) (by decide +kernel) (fun σ => by
      simp only [q4, z4, den4, hSer, Tab.sc_cons, Tab.sc_nil, pv_cons, pv_nil]
      push_cast
      ring) hs
    refine h.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg s))
    unfold err4 den4
    norm_num

end Mathri.Asinh
