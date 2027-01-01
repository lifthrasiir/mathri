/-
The straight-line schemes of `Mathri.Erf.Estrin` with FMA in any rounding mode: `Tr.fltFM` runs one,
`Tr.bndFM` bounds its error with `2^-52` for the unit, twice that of round-to-nearest (`Tr.specFM`).

`Tr.est8d` is a scheme of degree 7 for the modes other than round-to-nearest: its last operation is
`fma(h, g(h), c₀)`, so that near a constant, or near zero, one rounding of a value on the right side of it is
the result, and the errors of `g` count `|h|` times.
-/
module

public import Mathri.Erf.Estrin
public import Mathri.F64.Mode
public import Mathri.IR.Mode
import Mathri.F64.Err
import Mathri.F64.ModeNear
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The value of a scheme on binary64 in the mode `m`. -/
def Tr.fltFM (m : Mode) (h : Binary64) (ws : List ℕ) : Tr → Binary64
  | .h => h
  | .c i => f64w (ws.getD i 0)
  | .mul a b => ExecFloat.Binary.mul (a.fltFM m h ws) (b.fltFM m h ws) m
  | .fma a b d => ExecFloat.Binary.fma (a.fltFM m h ws) (b.fltFM m h ws) (d.fltFM m h ws) m

/-- What a rounding of a magnitude up to `M` moves, in units of `2^-52`: between `1` and `2` a whole unit in
the last place, not `M` of them. -/
def capM (M : ℚ) : ℚ := if 1 ≤ M ∧ M < 2 then 1 else M

/-- One rounding in any mode on top of the error `e0`. -/
def erndFM (lo hi e0 : ℚ) : Bnd :=
  ⟨lo, hi, e0 + capM (max |lo| |hi| + e0) / 2 ^ 52 + 1 / 2 ^ 199⟩

/-- The bounds of `x·y + z`, rounded once. -/
def bfmaFM (x y z : Bnd) : Bnd :=
  erndFM ((imul x y).1 + z.lo) ((imul x y).2 + z.hi) (emul x y + z.e)

/-- The bounds of a scheme for `a ≤ h ≤ b`, in any mode. -/
def Tr.bndFM (a b : ℚ) (cs : List ℚ) : Tr → Bnd
  | .h => ⟨a, b, 0⟩
  | .c i => ⟨cs.getD i 0, cs.getD i 0, 0⟩
  | .mul x y => bfmaFM (x.bndFM a b cs) (y.bndFM a b cs) ⟨0, 0, 0⟩
  | .fma x y z => bfmaFM (x.bndFM a b cs) (y.bndFM a b cs) (z.bndFM a b cs)

/-- No operation overflows. -/
def Tr.okFM (a b : ℚ) (cs : List ℚ) : Tr → Bool
  | .h => true
  | .c _ => true
  | .mul x y => x.okFM a b cs && y.okFM a b cs && (x.bndFM a b cs).small && (y.bndFM a b cs).small
  | .fma x y z => x.okFM a b cs && y.okFM a b cs && z.okFM a b cs && (x.bndFM a b cs).small &&
      (y.bndFM a b cs).small && (z.bndFM a b cs).small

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

/-- **One rounding** in any mode. -/
theorem roundM_cap (m : Mode) {z : ℝ} {M : ℚ} (h : |z| ≤ M) :
    |Model.roundAt fmt z m - z| ≤ (capM M : ℚ) / 2 ^ 52 + 1 / 2 ^ 199 := by
  have hη : 2 * η ≤ 1 / 2 ^ 199 := by have := η_le; linarith only [this]
  have h1 := roundAtM_err m z
  rw [show 2 * u = 1 / 2 ^ 52 by rw [u_val]; norm_num] at h1
  unfold capM
  split_ifs with hM
  · rcases lt_or_ge |z| 1 with h2 | h2
    · push_cast; linarith only [h1, h2, hη]
    · have h3 : |z| < 2 := h.trans_lt (by exact_mod_cast hM.2)
      have := (round_nearM m z 0 (by norm_num) (by norm_num; exact h2) (by norm_num; exact h3)).1
      have h4 : (2 : ℝ) ^ ((0 : ℤ) - 52) = 1 / 2 ^ 52 := by norm_num
      rw [h4] at this
      have h5 : (0 : ℝ) < 1 / 2 ^ 199 := by positivity
      push_cast; linarith only [this, h5]
  · linarith only [h1, h, hη]

private theorem erndFM_holds (m : Mode) {lo hi e0 : ℚ} {v : Binary64} {z r : ℝ} (hf : Fin64 v)
    (hv : val v = Model.roundAt fmt z m) (hlo : (lo : ℝ) ≤ r) (hhi : r ≤ hi) (h0 : |z - r| ≤ e0) :
    (erndFM lo hi e0).Holds v r := by
  refine ⟨hf, hlo, hhi, ?_⟩
  have h1 : |r| ≤ ((max |lo| |hi| : ℚ) : ℝ) := by push_cast; exact abs_le_max_abs_abs hlo hhi
  have h2 := abs_sub_abs_le_abs_sub z r
  have h3 := roundM_cap m (z := z) (M := max |lo| |hi| + e0) (by
    push_cast at h1 ⊢; linarith only [h1, h2, h0])
  have h4 := abs_sub_le (val v) z r
  rw [hv] at h4 ⊢
  have e : (((erndFM lo hi e0).e : ℚ) : ℝ) =
      e0 + (capM (max |lo| |hi| + e0) : ℚ) / 2 ^ 52 + 1 / 2 ^ 199 := by unfold erndFM; push_cast; ring
  rw [e]; linarith only [h3, h4, h0]

private theorem fmaM_val (m : Mode) {a b c : Binary64} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hr : |val a * val b + val c| ≤ 2 ^ (1023 : ℤ)) :
    Fin64 (ExecFloat.Binary.fma a b c m) ∧
      val (ExecFloat.Binary.fma a b c m) = Model.roundAt fmt (val a * val b + val c) m := by
  unfold Fin64 val ExecFloat.Binary.isFinite ExecFloat.Binary.toReal
  rw [ExecFloat.Binary.toModel_fma]
  exact Model.fma_finite_roundAt fmt_ieee ha hb hc (hr.trans big_le_posMax)

private theorem big1023 : (2 : ℝ) ^ 20 * 2 ^ 20 + 2 ^ 20 ≤ 2 ^ (1023 : ℤ) := by
  refine le_trans (by norm_num : (2 : ℝ) ^ 20 * 2 ^ 20 + 2 ^ 20 ≤ 2 ^ (41 : ℤ)) ?_
  exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)

/-- One FMA. -/
theorem bfmaFM_spec (m : Mode) {x y z : Bnd} {a b c : Binary64} {r s t : ℝ} (hx : x.Holds a r)
    (hy : y.Holds b s) (hz : z.Holds c t) (sx : x.small = true) (sy : y.small = true)
    (sz : z.small = true) : (bfmaFM x y z).Holds (ExecFloat.Binary.fma a b c m) (r * s + t) := by
  obtain ⟨rx, vx, ex⟩ := hx.abs_le
  obtain ⟨ry, vy, ey⟩ := hy.abs_le
  obtain ⟨-, vz, ez⟩ := hz.abs_le
  obtain ⟨fa, x1, x2, x3⟩ := hx
  obtain ⟨fb, y1, y2, y3⟩ := hy
  obtain ⟨fc, z1, z2, z3⟩ := hz
  have hb : ∀ {q : Bnd}, q.small = true → ((q.mag : ℚ) : ℝ) + q.e ≤ 2 ^ 20 := fun h => by
    have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h); push_cast at this; exact this
  obtain ⟨hf, he⟩ := fmaM_val m fa fb fc (by
    refine (abs_add_le _ _).trans (le_trans (add_le_add ?_ (vz.trans (hb sz))) big1023)
    rw [abs_mul]; exact mul_le_mul (vx.trans (hb sx)) (vy.trans (hb sy)) (abs_nonneg _) (by positivity))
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
  exact erndFM_holds m hf he hlo hhi h0

/-- One product. -/
theorem bmulFM_spec (m : Mode) {x y : Bnd} {a b : Binary64} {r s : ℝ} (hx : x.Holds a r) (hy : y.Holds b s)
    (sx : x.small = true) (sy : y.small = true) :
    (bfmaFM x y ⟨0, 0, 0⟩).Holds (ExecFloat.Binary.mul a b m) (r * s) := by
  obtain ⟨rx, vx, ex⟩ := hx.abs_le
  obtain ⟨ry, vy, ey⟩ := hy.abs_le
  obtain ⟨fa, x1, x2, x3⟩ := hx
  obtain ⟨fb, y1, y2, y3⟩ := hy
  have hb : ∀ {q : Bnd}, q.small = true → ((q.mag : ℚ) : ℝ) + q.e ≤ 2 ^ 20 := fun h => by
    have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h); push_cast at this; exact this
  obtain ⟨hf, he⟩ := mulM_spec m fa fb (by
    refine le_trans ?_ (le_trans (le_add_of_nonneg_right (by positivity)) big1023)
    rw [abs_mul]; exact mul_le_mul (vx.trans (hb sx)) (vy.trans (hb sy)) (abs_nonneg _) (by positivity))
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
  unfold bfmaFM
  exact erndFM_holds m hf he (by push_cast; linarith only [i1]) (by push_cast; linarith only [i2])
    (by push_cast; linarith only [h0])

/-- **A scheme on a piece**, in any mode. -/
theorem Tr.specFM (m : Mode) {a b : ℚ} {h : Binary64} (hf : Fin64 h) (h1 : a ≤ val h) (h2 : val h ≤ b)
    {ws : List ℕ} (hw : ∀ i, Fin64 (f64w (ws.getD i 0)) ∧
      val (f64w (ws.getD i 0)) = ((ws.map dq).getD i 0 : ℚ)) :
    ∀ t : Tr, t.okFM a b (ws.map dq) = true →
      (t.bndFM a b (ws.map dq)).Holds (t.fltFM m h ws) (t.real (val h) (ws.map dq))
  | .h, _ => ⟨hf, h1, h2, by
      simp only [Tr.fltFM, Tr.real, Tr.bndFM, sub_self, abs_zero, Rat.cast_zero, le_refl]⟩
  | .c i, _ => ⟨(hw i).1, le_rfl, le_rfl, by
      have := (hw i).2
      simp only [Tr.fltFM, Tr.real, Tr.bndFM, this, sub_self, abs_zero, Rat.cast_zero, le_refl]⟩
  | .mul x y, ho => by
    simp only [Tr.okFM, Bool.and_eq_true] at ho
    exact bmulFM_spec m (Tr.specFM m hf h1 h2 hw x ho.1.1.1) (Tr.specFM m hf h1 h2 hw y ho.1.1.2) ho.1.2 ho.2
  | .fma x y z, ho => by
    simp only [Tr.okFM, Bool.and_eq_true] at ho
    exact bfmaFM_spec m (Tr.specFM m hf h1 h2 hw x ho.1.1.1.1.1) (Tr.specFM m hf h1 h2 hw y ho.1.1.1.1.2)
      (Tr.specFM m hf h1 h2 hw z ho.1.1.1.2) ho.1.1.2 ho.1.2 ho.2

/-! ## Degree 7, the constant last -/

/-- `c₁ + c₂h + … + c₇h⁶`. -/
def Tr.est7 : Tr :=
  .fma .h4 (.fma .h2 (.c 7) (.fma .h (.c 6) (.c 5)))
    (.fma .h2 (.fma .h (.c 4) (.c 3)) (.fma .h (.c 2) (.c 1)))

/-- `c₀ + h·(c₁ + … + c₇h⁶)`. -/
def Tr.est8d : Tr := .fma .h .est7 (.c 0)

theorem Tr.est7_real (h : ℝ) {q0 q1 q2 q3 q4 q5 q6 q7 : ℚ} :
    Tr.est7.real h [q0, q1, q2, q3, q4, q5, q6, q7] =
      Mathri.Real.pv [q1, q2, q3, q4, q5, q6, q7] h := by
  simp only [Tr.est7, Tr.h4, Tr.h2, Tr.real, Mathri.Real.pv_cons, Mathri.Real.pv_nil,
    List.getD_cons_zero, List.getD_cons_succ]
  ring

theorem Tr.est8d_real (h : ℝ) {cs : List ℚ} (hl : cs.length = 8) :
    Tr.est8d.real h cs = Mathri.Real.pv cs h := by
  match cs, hl with
  | [q0, q1, q2, q3, q4, q5, q6, q7], _ =>
    simp only [Tr.est8d, Tr.est7, Tr.h4, Tr.h2, Tr.real, Mathri.Real.pv_cons, Mathri.Real.pv_nil,
      List.getD_cons_zero, List.getD_cons_succ]
    ring

end Mathri.Erf
