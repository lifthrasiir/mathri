/-
The straight-line schemes of `Mathri.Erf.Estrin` run in binary32 with FMA or without (`Tr.flt32`, a flag),
and the bound on their error that a kernel-checked certificate evaluates (`Tr.bnd32`, `Tr.spec32`): as
`Tr.fltF`, `Tr.bnd2` and `Tr.spec2` for binary64, with a rounding within `2^-24·|z| + 2^-150`. One bound, of
two roundings for each `x·y + z`, serves both forms.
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

/-- `a·b + c`, one `fma` or a product and a sum. -/
def fmaF32 (f : Bool) (a b c : Binary32) : Binary32 :=
  if f then ExecFloat.Binary.fma a b c else a * b + c

/-- The value of a scheme on binary32 to nearest, with FMA or without. -/
def Tr.flt32 (f : Bool) (h : Binary32) (ws : List ℕ) : Tr → Binary32
  | .h => h
  | .c i => f32w (ws.getD i 0)
  | .mul a b => a.flt32 f h ws * b.flt32 f h ws
  | .fma a b d => fmaF32 f (a.flt32 f h ws) (b.flt32 f h ws) (d.flt32 f h ws)

/-- One rounding on top of the error `e0`. -/
def ernd32 (lo hi e0 : ℚ) : Bnd :=
  ⟨lo, hi, e0 + (max |lo| |hi| + e0) / 2 ^ 24 + 1 / 2 ^ 150⟩

/-- The bounds of `x·y`. -/
def bmul32 (x y : Bnd) : Bnd := ernd32 (imul x y).1 (imul x y).2 (emul x y)

/-- The bounds of `x·y + z`, the product rounded, then the sum. -/
def bfma32 (x y z : Bnd) : Bnd :=
  ernd32 ((bmul32 x y).lo + z.lo) ((bmul32 x y).hi + z.hi) ((bmul32 x y).e + z.e)

/-- The bounds of a scheme for `a ≤ h ≤ b`. -/
def Tr.bnd32 (a b : ℚ) (cs : List ℚ) : Tr → Bnd
  | .h => ⟨a, b, 0⟩
  | .c i => ⟨cs.getD i 0, cs.getD i 0, 0⟩
  | .mul x y => bmul32 (x.bnd32 a b cs) (y.bnd32 a b cs)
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

/-- **Either form** is a sum rounded once, of a product within one rounding of `a·b` and of `c`. -/
theorem fmaF32_rn (f : Bool) {a b c : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hc : Fin32 c)
    (hA : |val a * val b| ≤ 2 ^ 40) (hC : |val c| ≤ 2 ^ 20) :
    Fin32 (fmaF32 f a b c) ∧ ∃ p : ℝ, |p - val a * val b| ≤ u * |val a * val b| + η ∧
      |val (fmaF32 f a b c) - (p + val c)| ≤ u * |p + val c| + η := by
  have hu := u_eq
  have hη := η_eq
  cases f with
  | true =>
    have hf : Fin32 (ExecFloat.Binary.fma a b c) := fma_fin ha hb hc (by
      refine (abs_add_le _ _).trans ?_
      rw [two_127]; linarith only [hA, hC])
    refine ⟨hf, _, ?_, fma_err hf⟩
    rw [sub_self, abs_zero, hu, hη]; positivity
  | false =>
    have hm : Fin32 (a * b) := mul_fin ha hb (by rw [two_127]; linarith only [hA])
    have em := mul_err hm
    have k := abs_sub_abs_le_abs_sub (val (a * b)) (val a * val b)
    have hs : Fin32 (a * b + c) := add_fin hm hc (by
      refine (abs_add_le _ _).trans ?_
      rw [two_127]; rw [hu, hη] at em
      generalize |val a * val b| = P at *
      norm_num at em hA hC ⊢
      linarith only [em, k, hA, hC])
    exact ⟨hs, _, em, (ExecFloat.Binary.abs_toReal_add_sub_le hs).trans (halfUlp_le _)⟩

/-- With `c = 0` there is one rounding. -/
theorem fmaF32_zero (f : Bool) {a b c : Binary32} (ha : Fin32 a) (hb : Fin32 b) (hc : Fin32 c)
    (hA : |val a * val b| ≤ 2 ^ 40) (h0 : val c = 0) :
    Fin32 (fmaF32 f a b c) ∧ |val (fmaF32 f a b c) - val a * val b| ≤ u * |val a * val b| + η := by
  have h1 := (fmaF32_rn f ha hb hc hA (by rw [h0]; norm_num)).1
  refine ⟨h1, ?_⟩
  cases f with
  | true => have := fma_err h1; rwa [h0, add_zero] at this
  | false =>
    have hm : Fin32 (a * b) := mul_fin ha hb (by rw [two_127]; linarith only [hA])
    have e : val (a * b + c) = val (a * b) + val c := by
      rw [add_val h1, h0, add_zero]; exact roundAt_of_onGrid (onGrid_val hm)
    change |val (a * b + c) - _| ≤ _
    rw [e, h0, add_zero]; exact mul_err hm

private theorem glue32 {A Z R E H M w n : ℝ} (k3 : R ≤ A + Z) (hv : A ≤ w + n) (k2 : w ≤ M) (h0 : Z ≤ E)
    (hη : n ≤ H) : R ≤ E + M + H := by linarith only [k3, hv, k2, h0, hη]

/-- One rounding `v` of `z`, itself near `r`. -/
private theorem ernd32_holds {lo hi e : ℚ} {v z r : ℝ} (h1 : lo ≤ r) (h2 : r ≤ hi) (h0 : |z - r| ≤ e)
    (hv : |v - z| ≤ u * |z| + η) :
    (ernd32 lo hi e).lo ≤ r ∧ r ≤ (ernd32 lo hi e).hi ∧ |v - r| ≤ (ernd32 lo hi e).e := by
  refine ⟨h1, h2, ?_⟩
  have hm : |r| ≤ ((max |lo| |hi| : ℚ) : ℝ) := by push_cast; exact abs_le_max_abs_abs h1 h2
  have k1 := abs_sub_abs_le_abs_sub z r
  have k2 := mul_le_mul_of_nonneg_left (show |z| ≤ ((max |lo| |hi| : ℚ) : ℝ) + e by
    linarith only [k1, hm, h0]) (show 0 ≤ u by rw [u_eq]; positivity)
  have hη : η ≤ 1 / 2 ^ 150 := by rw [η_eq]; norm_num
  have e1 : (((ernd32 lo hi e).e : ℚ) : ℝ) =
      e + u * (((max |lo| |hi| : ℚ) : ℝ) + e) + 1 / 2 ^ 150 := by
    unfold ernd32; rw [u_eq]; push_cast; ring
  rw [e1]
  exact glue32 (abs_sub_le v z r) hv k2 h0 hη

private theorem prod_near {x y : Bnd} {a b : Binary32} {r s : ℝ} (hx : x.Holds32 a r) (hy : y.Holds32 b s) :
    |val a * val b - r * s| ≤ ((emul x y : ℚ) : ℝ) := by
  obtain ⟨rx, -, ex⟩ := hx.abs_le
  obtain ⟨ry, -, ey⟩ := hy.abs_le
  obtain ⟨-, -, -, x3⟩ := hx
  obtain ⟨-, -, -, y3⟩ := hy
  have e : val a * val b - r * s =
      (val a - r) * s + (val b - s) * r + (val a - r) * (val b - s) := by ring
  rw [e]; unfold emul; push_cast
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_mul, abs_mul, abs_mul]
  have t1 := mul_le_mul x3 ry (abs_nonneg _) ex
  have t2 := mul_le_mul y3 rx (abs_nonneg _) ey
  have t3 := mul_le_mul x3 y3 (abs_nonneg _) ex
  linarith only [t1, t2, t3]

private theorem small_le {q : Bnd} (h : q.small = true) : ((q.mag : ℚ) : ℝ) + q.e ≤ 2 ^ 20 := by
  have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h); push_cast at this; exact this

/-- One product. -/
theorem bmul32_spec {x y : Bnd} {a b : Binary32} {r s : ℝ} (hx : x.Holds32 a r) (hy : y.Holds32 b s)
    (sx : x.small = true) (sy : y.small = true) : (bmul32 x y).Holds32 (a * b) (r * s) := by
  have hf : Fin32 (a * b) := mul_fin hx.1 hy.1 (by
    rw [two_127]
    linarith only [small_mul (hx.abs_le.2.1.trans (small_le sx)) (hy.abs_le.2.1.trans (small_le sy))])
  obtain ⟨i1, i2⟩ := imul_mem hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1
  exact ⟨hf, ernd32_holds i1 i2 (prod_near hx hy) (mul_err hf)⟩

/-- `x·y + z`, with FMA or without. -/
theorem bfma32_spec (f : Bool) {x y z : Bnd} {a b c : Binary32} {r s t : ℝ} (hx : x.Holds32 a r)
    (hy : y.Holds32 b s) (hz : z.Holds32 c t) (sx : x.small = true) (sy : y.small = true)
    (sz : z.small = true) : (bfma32 x y z).Holds32 (fmaF32 f a b c) (r * s + t) := by
  obtain ⟨hf, p, hp, hv⟩ := fmaF32_rn f hx.1 hy.1 hz.1
    (small_mul (hx.abs_le.2.1.trans (small_le sx)) (hy.abs_le.2.1.trans (small_le sy)))
    (hz.abs_le.2.1.trans (small_le sz))
  obtain ⟨i1, i2⟩ := imul_mem hx.2.1 hx.2.2.1 hy.2.1 hy.2.2.1
  obtain ⟨p1, p2, p3⟩ := ernd32_holds i1 i2 (prod_near hx hy) hp
  obtain ⟨-, z1, z2, z3⟩ := hz
  refine ⟨hf, ernd32_holds (by push_cast; exact add_le_add p1 z1) (by push_cast; exact add_le_add p2 z2) ?_ hv⟩
  rw [show p + val c - (r * s + t) = (p - r * s) + (val c - t) by ring]
  push_cast; exact (abs_add_le _ _).trans (add_le_add p3 z3)

/-- **A scheme on a piece**, with FMA or without. -/
theorem Tr.spec32 (f : Bool) {a b : ℚ} {h : Binary32} (hf : Fin32 h) (h1 : a ≤ val h) (h2 : val h ≤ b)
    {ws : List ℕ} (hw : ∀ i, Fin32 (f32w (ws.getD i 0)) ∧
      val (f32w (ws.getD i 0)) = ((ws.map dq32).getD i 0 : ℚ)) :
    ∀ t : Tr, t.ok32 a b (ws.map dq32) = true →
      (t.bnd32 a b (ws.map dq32)).Holds32 (t.flt32 f h ws) (t.real (val h) (ws.map dq32))
  | .h, _ => ⟨hf, h1, h2, by
      simp only [Tr.flt32, Tr.real, Tr.bnd32, sub_self, abs_zero, Rat.cast_zero, le_refl]⟩
  | .c i, _ => ⟨(hw i).1, le_rfl, le_rfl, by
      have := (hw i).2
      simp only [Tr.flt32, Tr.real, Tr.bnd32, this, sub_self, abs_zero, Rat.cast_zero, le_refl]⟩
  | .mul x y, ho => by
    simp only [Tr.ok32, Bool.and_eq_true] at ho
    exact bmul32_spec (Tr.spec32 f hf h1 h2 hw x ho.1.1.1) (Tr.spec32 f hf h1 h2 hw y ho.1.1.2) ho.1.2 ho.2
  | .fma x y z, ho => by
    simp only [Tr.ok32, Bool.and_eq_true] at ho
    exact bfma32_spec f (Tr.spec32 f hf h1 h2 hw x ho.1.1.1.1.1) (Tr.spec32 f hf h1 h2 hw y ho.1.1.1.1.2)
      (Tr.spec32 f hf h1 h2 hw z ho.1.1.1.2) ho.1.1.2 ho.1.2 ho.2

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
