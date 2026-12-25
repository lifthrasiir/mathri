/-
The straight-line schemes of `Mathri.Erf.Estrin` run in binary32 (`Tr.flt32`), and the bound on their
error that a kernel-checked certificate evaluates (`Tr.bnd32`, `Tr.spec32`): as `Tr.flt`, `Tr.bnd` and
`Tr.spec` for binary64, with a rounding within `2^-24·|z| + 2^-150`.
-/
module

public import Mathri.Erf.Estrin
public import Mathri.F32.Ops
public import Mathri.F32.Decode
import all Mathri.Erf.Estrin

@[expose] public section

namespace Mathri.Erf

open Mathri.F32 FloatLib.Floats

/-- The binary32 of a word. -/
def f32w (w : ℕ) : Binary32 := ExecFloat.Binary.ofNatBits w

/-- The value of a finite binary32 word. -/
def dq32 (w : ℕ) : ℚ := (ExecFloat.Binary.toRat? (f32w w)).getD 0

/-- Whether a binary32 word is finite. -/
def isFinW32 (w : ℕ) : Bool := (ExecFloat.Binary.toRat? (f32w w)).isSome

theorem decodes_dq32 {w : ℕ} (h : isFinW32 w = true) : F32.decodes w (dq32 w) = true := by
  unfold isFinW32 at h
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.1 h
  unfold F32.decodes dq32
  rw [hq]
  have : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) = some q := hq
  rw [this]; simp

/-- The value of a scheme on binary32 to nearest. -/
def Tr.flt32 (h : Binary32) (ws : List ℕ) : Tr → Binary32
  | .h => h
  | .c i => f32w (ws.getD i 0)
  | .mul a b => a.flt32 h ws * b.flt32 h ws
  | .fma a b d => ExecFloat.Binary.fma (a.flt32 h ws) (b.flt32 h ws) (d.flt32 h ws)

/-- One rounding on top of the error `e0`. -/
def ernd32 (lo hi e0 : ℚ) : Bnd :=
  ⟨lo, hi, e0 + (max |lo| |hi| + e0) / 2 ^ 24 + 1 / 2 ^ 150⟩

/-- The bounds of `x·y + z`, rounded once. -/
def bfma32 (x y z : Bnd) : Bnd :=
  ernd32 ((imul x y).1 + z.lo) ((imul x y).2 + z.hi) (emul x y + z.e)

/-- The bounds of a scheme for `a ≤ h ≤ b`. -/
def Tr.bnd32 (a b : ℚ) (cs : List ℚ) : Tr → Bnd
  | .h => ⟨a, b, 0⟩
  | .c i => ⟨cs.getD i 0, cs.getD i 0, 0⟩
  | .mul x y => bfma32 (x.bnd32 a b cs) (y.bnd32 a b cs) ⟨0, 0, 0⟩
  | .fma x y z => bfma32 (x.bnd32 a b cs) (y.bnd32 a b cs) (z.bnd32 a b cs)

/-- No operation overflows. -/
def Tr.ok32 (a b : ℚ) (cs : List ℚ) : Tr → Bool
  | .h => true
  | .c _ => true
  | .mul x y => x.ok32 a b cs && y.ok32 a b cs && (x.bnd32 a b cs).small && (y.bnd32 a b cs).small
  | .fma x y z => x.ok32 a b cs && y.ok32 a b cs && z.ok32 a b cs && (x.bnd32 a b cs).small &&
      (y.bnd32 a b cs).small && (z.bnd32 a b cs).small

/-- What a bound says of a computed value `v` and a real value `r`. -/
def Bnd.Holds32 (x : Bnd) (v : Binary32) (r : ℝ) : Prop :=
  Fin32 v ∧ x.lo ≤ r ∧ r ≤ x.hi ∧ |val v - r| ≤ x.e

theorem Bnd.Holds32.abs_le {x : Bnd} {v : Binary32} {r : ℝ} (h : x.Holds32 v r) :
    |r| ≤ x.mag ∧ |val v| ≤ x.mag + x.e ∧ (0 : ℝ) ≤ x.e := by
  obtain ⟨-, h1, h2, h3⟩ := h
  have hr : |r| ≤ x.mag := by
    unfold Bnd.mag; push_cast; exact abs_le_max_abs_abs h1 h2
  refine ⟨hr, ?_, (abs_nonneg _).trans h3⟩
  have := abs_sub_abs_le_abs_sub (val v) r
  linarith only [this, hr, h3]

private theorem small_mul {a b : ℝ} (ha : |a| ≤ 2 ^ 20) (hb : |b| ≤ 2 ^ 20) : |a * b| ≤ 2 ^ 40 := by
  rw [abs_mul]
  exact (mul_le_mul ha hb (abs_nonneg _) (by positivity)).trans (by norm_num)

private theorem abs_add4' (a b c d : ℝ) : |a + b + c + d| ≤ |a| + |b| + |c| + |d| :=
  (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)) le_rfl)

private theorem glue32 {v z r M E H : ℝ} (ht : |v - r| ≤ |v - z| + |z - r|)
    (he : |v - z| ≤ u * |z| + η) (hz : |z| ≤ M + E) (h0 : |z - r| ≤ E) (hn : η = H) :
    |v - r| ≤ E + (M + E) / 2 ^ 24 + H := by
  rw [u_eq, hn] at he
  norm_num at he ⊢
  linarith only [ht, he, hz, h0]

/-- One FMA. -/
theorem bfma32_spec {x y z : Bnd} {a b c : Binary32} {r s t : ℝ} (hx : x.Holds32 a r)
    (hy : y.Holds32 b s) (hz : z.Holds32 c t) (sx : x.small = true) (sy : y.small = true)
    (sz : z.small = true) : (bfma32 x y z).Holds32 (ExecFloat.Binary.fma a b c) (r * s + t) := by
  obtain ⟨rx, vx, ex⟩ := hx.abs_le
  obtain ⟨ry, vy, ey⟩ := hy.abs_le
  obtain ⟨-, vz, ez⟩ := hz.abs_le
  obtain ⟨fa, x1, x2, x3⟩ := hx
  obtain ⟨fb, y1, y2, y3⟩ := hy
  obtain ⟨fc, z1, z2, z3⟩ := hz
  have hb : ∀ {q : Bnd}, q.small = true → ((q.mag : ℚ) : ℝ) + q.e ≤ 2 ^ 20 := fun h => by
    have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h); push_cast at this; exact this
  have hf : Fin32 (ExecFloat.Binary.fma a b c) := fma_fin fa fb fc (by
    refine (abs_add_le _ _).trans ?_
    rw [two_127]
    linarith only [small_mul (vx.trans (hb sx)) (vy.trans (hb sy)), vz.trans (hb sz)])
  have he := fma_err hf
  obtain ⟨i1, i2⟩ := imul_mem x1 x2 y1 y2
  have hlo : (((imul x y).1 + z.lo : ℚ) : ℝ) ≤ r * s + t := by push_cast; linarith only [i1, z1]
  have hhi : r * s + t ≤ (((imul x y).2 + z.hi : ℚ) : ℝ) := by push_cast; linarith only [i2, z2]
  have h0 : |val a * val b + val c - (r * s + t)| ≤ ((emul x y + z.e : ℚ) : ℝ) := by
    have e : val a * val b + val c - (r * s + t) =
        (val a - r) * s + (val b - s) * r + (val a - r) * (val b - s) + (val c - t) := by ring
    rw [e]; unfold emul; push_cast
    refine (abs_add4' _ _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have t1 := mul_le_mul x3 ry (abs_nonneg _) ex
    have t2 := mul_le_mul y3 rx (abs_nonneg _) ey
    have t3 := mul_le_mul x3 y3 (abs_nonneg _) ex
    linarith only [t1, t2, t3, z3]
  have hv : |r * s + t| ≤ ((max |(imul x y).1 + z.lo| |(imul x y).2 + z.hi| : ℚ) : ℝ) := by
    push_cast; push_cast at hlo hhi; exact abs_le_max_abs_abs hlo hhi
  refine ⟨hf, hlo, hhi, ?_⟩
  have hz' := abs_sub_abs_le_abs_sub (val a * val b + val c) (r * s + t)
  have ht := abs_sub_le (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c) (r * s + t)
  have hB : (((bfma32 x y z).e : ℚ) : ℝ) = ((emul x y + z.e : ℚ) : ℝ) +
      (((max |(imul x y).1 + z.lo| |(imul x y).2 + z.hi| : ℚ) : ℝ) +
        ((emul x y + z.e : ℚ) : ℝ)) / 2 ^ 24 + 1 / 2 ^ 150 := by
    unfold bfma32 ernd32; push_cast; ring
  rw [hB]
  exact glue32 ht he (by linarith only [hz', h0, hv]) h0 (by rw [η_eq]; norm_num)

/-- One product. -/
theorem bmul32_spec {x y : Bnd} {a b : Binary32} {r s : ℝ} (hx : x.Holds32 a r) (hy : y.Holds32 b s)
    (sx : x.small = true) (sy : y.small = true) :
    (bfma32 x y ⟨0, 0, 0⟩).Holds32 (a * b) (r * s) := by
  obtain ⟨rx, vx, ex⟩ := hx.abs_le
  obtain ⟨ry, vy, ey⟩ := hy.abs_le
  obtain ⟨fa, x1, x2, x3⟩ := hx
  obtain ⟨fb, y1, y2, y3⟩ := hy
  have hb : ∀ {q : Bnd}, q.small = true → ((q.mag : ℚ) : ℝ) + q.e ≤ 2 ^ 20 := fun h => by
    have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h); push_cast at this; exact this
  have hf : Fin32 (a * b) := mul_fin fa fb (by
    rw [two_127]; linarith only [small_mul (vx.trans (hb sx)) (vy.trans (hb sy))])
  have he := mul_err hf
  obtain ⟨i1, i2⟩ := imul_mem x1 x2 y1 y2
  have h0 : |val a * val b - r * s| ≤ ((emul x y : ℚ) : ℝ) := by
    have e : val a * val b - r * s =
        (val a - r) * s + (val b - s) * r + (val a - r) * (val b - s) + 0 := by ring
    rw [e]; unfold emul; push_cast
    refine (abs_add4' _ _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul, abs_zero]
    have t1 := mul_le_mul x3 ry (abs_nonneg _) ex
    have t2 := mul_le_mul y3 rx (abs_nonneg _) ey
    have t3 := mul_le_mul x3 y3 (abs_nonneg _) ex
    linarith only [t1, t2, t3]
  have hv : |r * s| ≤ ((max |(imul x y).1| |(imul x y).2| : ℚ) : ℝ) := by
    push_cast; exact abs_le_max_abs_abs i1 i2
  have hz' := abs_sub_abs_le_abs_sub (val a * val b) (r * s)
  have ht := abs_sub_le (val (a * b)) (val a * val b) (r * s)
  have hB : (((bfma32 x y ⟨0, 0, 0⟩).e : ℚ) : ℝ) = ((emul x y : ℚ) : ℝ) +
      (((max |(imul x y).1| |(imul x y).2| : ℚ) : ℝ) + ((emul x y : ℚ) : ℝ)) / 2 ^ 24 +
        1 / 2 ^ 150 := by
    unfold bfma32 ernd32; simp only [add_zero]; push_cast; ring
  refine ⟨hf, ?_, ?_, ?_⟩
  · unfold bfma32 ernd32; push_cast; linarith only [i1]
  · unfold bfma32 ernd32; push_cast; linarith only [i2]
  · rw [hB]
    exact glue32 ht he (by linarith only [hz', h0, hv]) h0 (by rw [η_eq]; norm_num)

/-- **A scheme on a piece.** -/
theorem Tr.spec32 {a b : ℚ} {h : Binary32} (hf : Fin32 h) (h1 : a ≤ val h) (h2 : val h ≤ b)
    {ws : List ℕ} (hw : ∀ i, Fin32 (f32w (ws.getD i 0)) ∧
      val (f32w (ws.getD i 0)) = ((ws.map dq32).getD i 0 : ℚ)) :
    ∀ t : Tr, t.ok32 a b (ws.map dq32) = true →
      (t.bnd32 a b (ws.map dq32)).Holds32 (t.flt32 h ws) (t.real (val h) (ws.map dq32))
  | .h, _ => ⟨hf, h1, h2, by
      simp only [Tr.flt32, Tr.real, Tr.bnd32, sub_self, abs_zero, Rat.cast_zero, le_refl]⟩
  | .c i, _ => ⟨(hw i).1, le_rfl, le_rfl, by
      have := (hw i).2
      simp only [Tr.flt32, Tr.real, Tr.bnd32, this, sub_self, abs_zero, Rat.cast_zero, le_refl]⟩
  | .mul x y, ho => by
    simp only [Tr.ok32, Bool.and_eq_true] at ho
    exact bmul32_spec (Tr.spec32 hf h1 h2 hw x ho.1.1.1) (Tr.spec32 hf h1 h2 hw y ho.1.1.2) ho.1.2 ho.2
  | .fma x y z, ho => by
    simp only [Tr.ok32, Bool.and_eq_true] at ho
    exact bfma32_spec (Tr.spec32 hf h1 h2 hw x ho.1.1.1.1.1) (Tr.spec32 hf h1 h2 hw y ho.1.1.1.1.2)
      (Tr.spec32 hf h1 h2 hw z ho.1.1.1.2) ho.1.1.2 ho.1.2 ho.2

/-- The coefficients of a list of finite words, `0` past its end. -/
theorem getD_dq32 {ws : List ℕ} (h : ws.all isFinW32 = true) (i : ℕ) :
    Fin32 (f32w (ws.getD i 0)) ∧ val (f32w (ws.getD i 0)) = ((ws.map dq32).getD i 0 : ℚ) := by
  have e : (ws.map dq32).getD i 0 = dq32 (ws.getD i 0) := by
    have : dq32 0 = 0 := by decide +kernel
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases ws[i]? <;> simp [this]
  rw [e]
  refine F32.of_decodes (decodes_dq32 ?_)
  rw [List.getD_eq_getElem?_getD]
  cases hi : ws[i]? with
  | none => decide +kernel
  | some w => exact List.all_eq_true.1 h _ (List.mem_of_getElem? hi)

/-! ## Degrees 3, 2 and 1 -/

/-- `c₀ + c₁h`. -/
def Tr.lin : Tr := .fma .h (.c 1) (.c 0)

/-- `c₀ + h(c₁ + h(c₂ + c₃h))`: no `h²` alone, whose underflow costs x86 a microcode assist. -/
def Tr.cub : Tr := .fma .h (.fma .h (.fma .h (.c 3) (.c 2)) (.c 1)) (.c 0)

theorem Tr.cub_real (h : ℝ) {cs : List ℚ} (hl : cs.length = 4) :
    Tr.cub.real h cs = Mathri.Real.pv cs h := by
  match cs, hl with
  | [q0, q1, q2, q3], _ =>
    simp only [Tr.cub, Tr.real, Mathri.Real.pv_cons, Mathri.Real.pv_nil,
      List.getD_cons_zero, List.getD_cons_succ]
    ring

/-- `c₀ + h(c₁ + c₂h)`. -/
def Tr.sq : Tr := .fma .h (.fma .h (.c 2) (.c 1)) (.c 0)

theorem Tr.sq_real (h : ℝ) {cs : List ℚ} (hl : cs.length = 3) :
    Tr.sq.real h cs = Mathri.Real.pv cs h := by
  match cs, hl with
  | [q0, q1, q2], _ =>
    simp only [Tr.sq, Tr.real, Mathri.Real.pv_cons, Mathri.Real.pv_nil,
      List.getD_cons_zero, List.getD_cons_succ]
    ring

theorem Tr.lin_real (h : ℝ) {cs : List ℚ} (hl : cs.length = 2) :
    Tr.lin.real h cs = Mathri.Real.pv cs h := by
  match cs, hl with
  | [q0, q1], _ =>
    simp only [Tr.lin, Tr.real, Mathri.Real.pv_cons, Mathri.Real.pv_nil, List.getD_cons_zero,
      List.getD_cons_succ]
    ring

end Mathri.Erf
