/-
Straight-line binary64 schemes in one variable (Estrin's, with FMA) as data, and a bound on their
error that a kernel-checked certificate evaluates:

* `Tr`: a scheme in the variable `h` and the coefficients `cᵢ`; `Tr.flt` runs it on words to
  nearest, `Tr.real` is its real value;
* `Tr.bnd a b cs`: an interval that holds the real value and a bound on the error for
  `a ≤ h ≤ b`, every operation rounding within `u·|z| + η`; `Tr.ok` checks that no operation
  overflows. `Tr.spec`: they are right.

The interval of `h` may be a piece of a cell: near a zero of the function the error is relative to
the value on the piece.
-/
module

public import Mathri.F64.Cvt
public import Mathri.Erf.F32.Poly
import Mathri.F64.Err
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats

/-- A scheme. -/
inductive Tr where
  | h
  | c (i : ℕ)
  | mul (a b : Tr)
  | fma (a b c : Tr)

/-- Its value on binary64 to nearest. -/
def Tr.flt (h : Binary64) (ws : List ℕ) : Tr → Binary64
  | .h => h
  | .c i => f64w (ws.getD i 0)
  | .mul a b => a.flt h ws * b.flt h ws
  | .fma a b d => ExecFloat.Binary.fma (a.flt h ws) (b.flt h ws) (d.flt h ws)

/-- Its real value. -/
noncomputable def Tr.real (h : ℝ) (cs : List ℚ) : Tr → ℝ
  | .h => h
  | .c i => (cs.getD i 0 : ℚ)
  | .mul a b => a.real h cs * b.real h cs
  | .fma a b d => a.real h cs * b.real h cs + d.real h cs

/-- An interval and an error bound. -/
structure Bnd where
  lo : ℚ
  hi : ℚ
  e : ℚ

/-- The largest magnitude in the interval. -/
def Bnd.mag (x : Bnd) : ℚ := max |x.lo| |x.hi|

/-- The product of two intervals. -/
def imul (x y : Bnd) : ℚ × ℚ :=
  (min (min (x.lo * y.lo) (x.lo * y.hi)) (min (x.hi * y.lo) (x.hi * y.hi)),
   max (max (x.lo * y.lo) (x.lo * y.hi)) (max (x.hi * y.lo) (x.hi * y.hi)))

/-- The error of a product from those of its factors. -/
def emul (x y : Bnd) : ℚ := x.e * y.mag + y.e * x.mag + x.e * y.e

/-- One rounding on top of the error `e0`. -/
def ernd (lo hi e0 : ℚ) : Bnd :=
  ⟨lo, hi, e0 + (max |lo| |hi| + e0) / 2 ^ 53 + 1 / 2 ^ 200⟩

/-- The bounds of `x·y + z`, rounded once. -/
def bfma (x y z : Bnd) : Bnd :=
  ernd ((imul x y).1 + z.lo) ((imul x y).2 + z.hi) (emul x y + z.e)

/-- The bounds of a scheme for `a ≤ h ≤ b`. -/
def Tr.bnd (a b : ℚ) (cs : List ℚ) : Tr → Bnd
  | .h => ⟨a, b, 0⟩
  | .c i => ⟨cs.getD i 0, cs.getD i 0, 0⟩
  | .mul x y => bfma (x.bnd a b cs) (y.bnd a b cs) ⟨0, 0, 0⟩
  | .fma x y z => bfma (x.bnd a b cs) (y.bnd a b cs) (z.bnd a b cs)

/-- No operand is large. -/
def Bnd.small (x : Bnd) : Bool := decide (x.mag + x.e ≤ 2 ^ 20)

/-- No operation overflows. -/
def Tr.ok (a b : ℚ) (cs : List ℚ) : Tr → Bool
  | .h => true
  | .c _ => true
  | .mul x y => x.ok a b cs && y.ok a b cs && (x.bnd a b cs).small && (y.bnd a b cs).small
  | .fma x y z => x.ok a b cs && y.ok a b cs && z.ok a b cs && (x.bnd a b cs).small &&
      (y.bnd a b cs).small && (z.bnd a b cs).small

/-- What a bound says of a computed value `v` and a real value `r`. -/
def Bnd.Holds (x : Bnd) (v : Binary64) (r : ℝ) : Prop :=
  Fin64 v ∧ x.lo ≤ r ∧ r ≤ x.hi ∧ |val v - r| ≤ x.e

theorem Bnd.Holds.abs_le {x : Bnd} {v : Binary64} {r : ℝ} (h : x.Holds v r) :
    |r| ≤ x.mag ∧ |val v| ≤ x.mag + x.e ∧ (0 : ℝ) ≤ x.e := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have hr : |r| ≤ x.mag := by
    unfold Bnd.mag; push_cast; exact abs_le_max_abs_abs h1 h2
  refine ⟨hr, ?_, (abs_nonneg _).trans h3⟩
  have := abs_sub_abs_le_abs_sub (val v) r
  linarith only [this, hr, h3]

private theorem imul_mem {x y : Bnd} {r s : ℝ} (h1 : x.lo ≤ r) (h2 : r ≤ x.hi) (h3 : y.lo ≤ s)
    (h4 : s ≤ y.hi) : (imul x y).1 ≤ r * s ∧ r * s ≤ (imul x y).2 := by
  unfold imul; push_cast
  have a := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h1)
  have b := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h1)
  have c := mul_le_mul_of_nonneg_left h3 (sub_nonneg.2 h2)
  have d := mul_le_mul_of_nonneg_left h4 (sub_nonneg.2 h2)
  constructor
  · rcases le_total 0 s with hs | hs
    · refine le_trans ?_ (mul_le_mul_of_nonneg_right h1 hs)
      rcases le_total 0 (x.lo : ℝ) with hl | hl
      · exact ((min_le_left _ _).trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left h3 hl)
      · exact ((min_le_left _ _).trans (min_le_right _ _)).trans (mul_le_mul_of_nonpos_left h4 hl)
    · refine le_trans ?_ (mul_le_mul_of_nonpos_right h2 hs)
      rcases le_total 0 (x.hi : ℝ) with hl | hl
      · exact ((min_le_right _ _).trans (min_le_left _ _)).trans (mul_le_mul_of_nonneg_left h3 hl)
      · exact ((min_le_right _ _).trans (min_le_right _ _)).trans (mul_le_mul_of_nonpos_left h4 hl)
  · rcases le_total 0 s with hs | hs
    · refine (mul_le_mul_of_nonneg_right h2 hs).trans ?_
      rcases le_total 0 (x.hi : ℝ) with hl | hl
      · exact (mul_le_mul_of_nonneg_left h4 hl).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (mul_le_mul_of_nonpos_left h3 hl).trans ((le_max_left _ _).trans (le_max_right _ _))
    · refine (mul_le_mul_of_nonpos_right h1 hs).trans ?_
      rcases le_total 0 (x.lo : ℝ) with hl | hl
      · exact (mul_le_mul_of_nonneg_left h4 hl).trans ((le_max_right _ _).trans (le_max_left _ _))
      · exact (mul_le_mul_of_nonpos_left h3 hl).trans ((le_max_left _ _).trans (le_max_left _ _))

private theorem glue {v z r w M E n H : ℝ} (ht : |v - r| ≤ |v - z| + |z - r|)
    (he : |v - z| ≤ w * |z| + n) (hu : w * |z| ≤ w * (M + E)) (h0 : |z - r| ≤ E) (hn : n ≤ H) :
    |v - r| ≤ E + w * (M + E) + H := by linarith only [ht, he, hu, h0, hn]

/-- One FMA. -/
theorem bfma_spec {x y z : Bnd} {a b c : Binary64} {r s t : ℝ} (hx : x.Holds a r)
    (hy : y.Holds b s) (hz : z.Holds c t) (sx : x.small = true) (sy : y.small = true)
    (sz : z.small = true) : (bfma x y z).Holds (ExecFloat.Binary.fma a b c) (r * s + t) := by
  obtain ⟨rx, vx, ex⟩ := hx.abs_le
  obtain ⟨ry, vy, ey⟩ := hy.abs_le
  obtain ⟨-, vz, ez⟩ := hz.abs_le
  obtain ⟨fa, x1, x2, x3⟩ := hx
  obtain ⟨fb, y1, y2, y3⟩ := hy
  obtain ⟨fc, z1, z2, z3⟩ := hz
  have hb : ∀ {q : Bnd}, q.small = true → ((q.mag : ℚ) : ℝ) + q.e ≤ 2 ^ 20 := fun h => by
    have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h); push_cast at this; exact this
  obtain ⟨hf, he, -⟩ := rn_fma fa fb fc (vx.trans (hb sx)) (vy.trans (hb sy)) (vz.trans (hb sz))
    (by norm_num)
  obtain ⟨i1, i2⟩ := imul_mem x1 x2 y1 y2
  have hlo : (((imul x y).1 + z.lo : ℚ) : ℝ) ≤ r * s + t := by push_cast; linarith only [i1, z1]
  have hhi : r * s + t ≤ (((imul x y).2 + z.hi : ℚ) : ℝ) := by push_cast; linarith only [i2, z2]
  -- the propagated error
  have h0 : |val a * val b + val c - (r * s + t)| ≤ ((emul x y + z.e : ℚ) : ℝ) := by
    have e : val a * val b + val c - (r * s + t) =
        (val a - r) * s + (val b - s) * r + (val a - r) * (val b - s) + (val c - t) := by ring
    rw [e]; unfold emul; push_cast
    refine (abs_add4 _ _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have t1 := mul_le_mul x3 ry (abs_nonneg _) ex
    have t2 := mul_le_mul y3 rx (abs_nonneg _) ey
    have t3 := mul_le_mul x3 y3 (abs_nonneg _) ex
    linarith only [t1, t2, t3, z3]
  have hv : |r * s + t| ≤ ((max |(imul x y).1 + z.lo| |(imul x y).2 + z.hi| : ℚ) : ℝ) := by
    push_cast; push_cast at hlo hhi; exact abs_le_max_abs_abs hlo hhi
  refine ⟨hf, hlo, hhi, ?_⟩
  have hη := η_le
  have hz' := abs_sub_abs_le_abs_sub (val a * val b + val c) (r * s + t)
  have hu : u * |val a * val b + val c| ≤
      u * (((max |(imul x y).1 + z.lo| |(imul x y).2 + z.hi| : ℚ) : ℝ) + ((emul x y + z.e : ℚ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hz', h0, hv]) (by norm_num)
  have ht := abs_sub_le (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c) (r * s + t)
  have hB : (((bfma x y z).e : ℚ) : ℝ) = ((emul x y + z.e : ℚ) : ℝ) +
      u * (((max |(imul x y).1 + z.lo| |(imul x y).2 + z.hi| : ℚ) : ℝ) +
        ((emul x y + z.e : ℚ) : ℝ)) + 1 / 2 ^ 200 := by
    unfold bfma ernd; rw [u_val]; push_cast; ring
  rw [hB]; exact glue ht he hu h0 hη

/-- One product. -/
theorem bmul_spec {x y : Bnd} {a b : Binary64} {r s : ℝ} (hx : x.Holds a r) (hy : y.Holds b s)
    (sx : x.small = true) (sy : y.small = true) :
    (bfma x y ⟨0, 0, 0⟩).Holds (a * b) (r * s) := by
  obtain ⟨rx, vx, ex⟩ := hx.abs_le
  obtain ⟨ry, vy, ey⟩ := hy.abs_le
  obtain ⟨fa, x1, x2, x3⟩ := hx
  obtain ⟨fb, y1, y2, y3⟩ := hy
  have hb : ∀ {q : Bnd}, q.small = true → ((q.mag : ℚ) : ℝ) + q.e ≤ 2 ^ 20 := fun h => by
    have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h); push_cast at this; exact this
  obtain ⟨hf, he, -⟩ := rn_mul fa fb (vx.trans (hb sx)) (vy.trans (hb sy)) (by norm_num)
  obtain ⟨i1, i2⟩ := imul_mem x1 x2 y1 y2
  have h0 : |val a * val b - r * s| ≤ ((emul x y : ℚ) : ℝ) := by
    have e : val a * val b - r * s =
        (val a - r) * s + (val b - s) * r + (val a - r) * (val b - s) + 0 := by ring
    rw [e]; unfold emul; push_cast
    refine (abs_add4 _ _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_zero]
    have t1 := mul_le_mul x3 ry (abs_nonneg _) ex
    have t2 := mul_le_mul y3 rx (abs_nonneg _) ey
    have t3 := mul_le_mul x3 y3 (abs_nonneg _) ex
    linarith only [t1, t2, t3]
  have hv : |r * s| ≤ ((max |(imul x y).1| |(imul x y).2| : ℚ) : ℝ) := by
    push_cast; exact abs_le_max_abs_abs i1 i2
  have hη := η_le
  have hz' := abs_sub_abs_le_abs_sub (val a * val b) (r * s)
  have hu : u * |val a * val b| ≤
      u * (((max |(imul x y).1| |(imul x y).2| : ℚ) : ℝ) + ((emul x y : ℚ) : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hz', h0, hv]) (by norm_num)
  have ht := abs_sub_le (val (a * b)) (val a * val b) (r * s)
  have hB : (((bfma x y ⟨0, 0, 0⟩).e : ℚ) : ℝ) = ((emul x y : ℚ) : ℝ) +
      u * (((max |(imul x y).1| |(imul x y).2| : ℚ) : ℝ) + ((emul x y : ℚ) : ℝ)) + 1 / 2 ^ 200 := by
    unfold bfma ernd; rw [u_val]; simp only [add_zero]; push_cast; ring
  refine ⟨hf, ?_, ?_, ?_⟩
  · unfold bfma ernd; push_cast; linarith only [i1]
  · unfold bfma ernd; push_cast; linarith only [i2]
  · rw [hB]; exact glue ht he hu h0 hη

/-- **A scheme on a piece.** -/
theorem Tr.spec {a b : ℚ} {h : Binary64} (hf : Fin64 h) (h1 : a ≤ val h) (h2 : val h ≤ b)
    {ws : List ℕ} (hw : ∀ i, Fin64 (f64w (ws.getD i 0)) ∧
      val (f64w (ws.getD i 0)) = ((ws.map dq).getD i 0 : ℚ)) :
    ∀ t : Tr, t.ok a b (ws.map dq) = true →
      (t.bnd a b (ws.map dq)).Holds (t.flt h ws) (t.real (val h) (ws.map dq))
  | .h, _ => ⟨hf, h1, h2, by simp only [Tr.flt, Tr.real, Tr.bnd, sub_self, abs_zero, Rat.cast_zero, le_refl]⟩
  | .c i, _ => ⟨(hw i).1, le_rfl, le_rfl, by
      have := (hw i).2
      simp only [Tr.flt, Tr.real, Tr.bnd, this, sub_self, abs_zero, Rat.cast_zero, le_refl]⟩
  | .mul x y, ho => by
    simp only [Tr.ok, Bool.and_eq_true] at ho
    exact bmul_spec (Tr.spec hf h1 h2 hw x ho.1.1.1) (Tr.spec hf h1 h2 hw y ho.1.1.2) ho.1.2 ho.2
  | .fma x y z, ho => by
    simp only [Tr.ok, Bool.and_eq_true] at ho
    exact bfma_spec (Tr.spec hf h1 h2 hw x ho.1.1.1.1.1) (Tr.spec hf h1 h2 hw y ho.1.1.1.1.2)
      (Tr.spec hf h1 h2 hw z ho.1.1.1.2) ho.1.1.2 ho.1.2 ho.2

/-- The coefficients of a list of finite words, `0` past its end. -/
theorem getD_dq {ws : List ℕ} (h : ws.all isFinW = true) (i : ℕ) :
    Fin64 (f64w (ws.getD i 0)) ∧ val (f64w (ws.getD i 0)) = ((ws.map dq).getD i 0 : ℚ) := by
  have e : (ws.map dq).getD i 0 = dq (ws.getD i 0) := by
    have : dq 0 = 0 := by decide +kernel
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ws[i]? <;> simp [this]
  rw [e]
  refine of_decodes (decodes_dq ?_)
  rw [List.getD_eq_getElem?_getD]
  cases hi : ws[i]? with
  | none => decide +kernel
  | some w => exact List.all_eq_true.1 h _ (List.mem_of_getElem? hi)

/-! ## Degree 7 -/

/-- `h²`. -/
def Tr.h2 : Tr := .mul .h .h
/-- `h⁴`. -/
def Tr.h4 : Tr := .mul .h2 .h2

/-- `c₍ᵢ₎ + c₍ᵢ₊₁₎h + c₍ᵢ₊₂₎h² + c₍ᵢ₊₃₎h³`. -/
def Tr.quad (i : ℕ) : Tr := .fma .h2 (.fma .h (.c (i + 3)) (.c (i + 2))) (.fma .h (.c (i + 1)) (.c i))

/-- Estrin's scheme of degree 7. -/
def Tr.est8 : Tr := .fma .h4 (.quad 4) (.quad 0)

theorem Tr.est8_real (h : ℝ) {cs : List ℚ} (hl : cs.length = 8) :
    Tr.est8.real h cs = Mathri.Real.pv cs h := by
  match cs, hl with
  | [q0, q1, q2, q3, q4, q5, q6, q7], _ =>
    simp only [Tr.est8, Tr.quad, Tr.h4, Tr.h2, Tr.real, Mathri.Real.pv_cons, Mathri.Real.pv_nil,
      List.getD_cons_zero, List.getD_cons_succ]
    ring

end Mathri.Erf
