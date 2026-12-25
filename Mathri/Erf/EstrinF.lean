/-
The straight-line schemes of `Mathri.Erf.Estrin` with FMA or without (`Tr.fltF`, a flag): each `x·y + z` one
`fma`, or a product and a sum. One bound serves both (`Tr.bnd2`): that of two roundings, `bfma2`, since an
`fma` is the sum of an exact product (`fmaF_rn`). `Tr.spec2`: it is right, so that one certificate serves the
two programs.
-/
module

public import Mathri.Erf.Estrin
public import Mathri.IR
import Mathri.F64.Err
import Mathri.F64.Ops

@[expose] public section

namespace Mathri.Erf

open Mathri.F64 FloatLib.Floats

/-- `a·b + c`, one `fma` or a product and a sum. -/
def fmaF (f : Bool) (a b c : Binary64) : Binary64 :=
  if f then ExecFloat.Binary.fma a b c else a * b + c

/-- Its IR. -/
def fmaIR {Γ : List IR.Ty} (f : Bool) (a b c : IR.Exp Γ .f64) : IR.Exp Γ .f64 :=
  if f then .fma64 a b c else .add64 (.mul64 a b) c

theorem fmaIR_evalP {Γ : List IR.Ty} (f : Bool) (a b c : IR.Exp Γ .f64) (pool : ℕ → Binary32)
    (ρ : IR.Env Γ) : (fmaIR f a b c).evalP pool ρ =
      fmaF f (a.evalP pool ρ) (b.evalP pool ρ) (c.evalP pool ρ) := by
  cases f <;> rfl

/-- The value of a scheme on binary64 to nearest, with FMA or without. -/
def Tr.fltF (f : Bool) (h : Binary64) (ws : List ℕ) : Tr → Binary64
  | .h => h
  | .c i => f64w (ws.getD i 0)
  | .mul a b => a.fltF f h ws * b.fltF f h ws
  | .fma a b d => fmaF f (a.fltF f h ws) (b.fltF f h ws) (d.fltF f h ws)

/-- The bounds of `x + y`, rounded once. -/
def badd (x y : Bnd) : Bnd := ernd (x.lo + y.lo) (x.hi + y.hi) (x.e + y.e)

/-- The bounds of `x·y + z`, the product rounded, then the sum. -/
def bfma2 (x y z : Bnd) : Bnd := badd (bfma x y ⟨0, 0, 0⟩) z

/-- The bounds of a scheme for `a ≤ h ≤ b`, with FMA or without. -/
def Tr.bnd2 (a b : ℚ) (cs : List ℚ) : Tr → Bnd
  | .h => ⟨a, b, 0⟩
  | .c i => ⟨cs.getD i 0, cs.getD i 0, 0⟩
  | .mul x y => bfma (x.bnd2 a b cs) (y.bnd2 a b cs) ⟨0, 0, 0⟩
  | .fma x y z => bfma2 (x.bnd2 a b cs) (y.bnd2 a b cs) (z.bnd2 a b cs)

/-- No operation overflows. -/
def Tr.ok2 (a b : ℚ) (cs : List ℚ) : Tr → Bool
  | .h => true
  | .c _ => true
  | .mul x y => x.ok2 a b cs && y.ok2 a b cs && (x.bnd2 a b cs).small && (y.bnd2 a b cs).small
  | .fma x y z => x.ok2 a b cs && y.ok2 a b cs && z.ok2 a b cs && (x.bnd2 a b cs).small &&
      (y.bnd2 a b cs).small && (z.bnd2 a b cs).small

/-- **Either form** is a sum rounded once, of a product within one rounding of `a·b` and of `c`. -/
theorem fmaF_rn (f : Bool) {a b c : Binary64} {A B C : ℝ} (ha : Fin64 a) (hb : Fin64 b) (hc : Fin64 c)
    (hA : |val a| ≤ A) (hB : |val b| ≤ B) (hC : |val c| ≤ C) (hAB : 2 * (A * B) + 1 + C ≤ 2 ^ 64) :
    Fin64 (fmaF f a b c) ∧ ∃ p : ℝ, |p - val a * val b| ≤ u * |val a * val b| + η ∧
      |val (fmaF f a b c) - (p + val c)| ≤ u * |p + val c| + η := by
  have hp : 0 ≤ A * B := mul_nonneg ((abs_nonneg _).trans hA) ((abs_nonneg _).trans hB)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hC
  cases f with
  | true =>
    obtain ⟨h1, h2, -⟩ := rn_fma ha hb hc hA hB hC (by linarith only [hAB, hp])
    refine ⟨h1, _, ?_, h2⟩
    rw [sub_self, abs_zero]
    have : 0 ≤ η := by unfold η; positivity
    have : 0 ≤ u * |val a * val b| := mul_nonneg (by norm_num) (abs_nonneg _)
    linarith only [this, ‹0 ≤ η›]
  | false =>
    obtain ⟨p1, p2, p3⟩ := rn_mul ha hb hA hB (by linarith only [hAB, hp, hC0])
    obtain ⟨s1, s2, -⟩ := rn_add p1 hc p3 hC hAB
    exact ⟨s1, _, p2, s2⟩

/-- What a bound says of a real value `v` near `r`. -/
private def HoldsR (x : Bnd) (v r : ℝ) : Prop := x.lo ≤ r ∧ r ≤ x.hi ∧ |v - r| ≤ x.e

private theorem HoldsR.abs_le {x : Bnd} {v r : ℝ} (h : HoldsR x v r) :
    |r| ≤ x.mag ∧ |v| ≤ x.mag + x.e ∧ (0 : ℝ) ≤ x.e := by
  obtain ⟨h1, h2, h3⟩ := h
  have hr : |r| ≤ x.mag := by
    unfold Bnd.mag; push_cast; exact abs_le_max_abs_abs h1 h2
  refine ⟨hr, ?_, (abs_nonneg _).trans h3⟩
  have := abs_sub_abs_le_abs_sub v r
  linarith only [this, hr, h3]

private theorem glue {A Z n R H E w M : ℝ} (k3 : R ≤ A + Z) (hv : A ≤ w + n) (k2 : w ≤ M) (h0 : Z ≤ E)
    (hη : n ≤ H) : R ≤ E + M + H := by linarith only [k3, hv, k2, h0, hη]

/-- One rounding `v` of `z`, itself near `r`. -/
private theorem ernd_holds {lo hi e : ℚ} {v z r : ℝ} (h1 : lo ≤ r) (h2 : r ≤ hi) (h0 : |z - r| ≤ e)
    (hv : |v - z| ≤ u * |z| + η) : HoldsR (ernd lo hi e) v r := by
  refine ⟨h1, h2, ?_⟩
  have hm : |r| ≤ ((max |lo| |hi| : ℚ) : ℝ) := by push_cast; exact abs_le_max_abs_abs h1 h2
  have k1 := abs_sub_abs_le_abs_sub z r
  have k2 := mul_le_mul_of_nonneg_left (show |z| ≤ ((max |lo| |hi| : ℚ) : ℝ) + e by
    linarith only [k1, hm, h0]) (show 0 ≤ u by norm_num)
  have k3 := abs_sub_le v z r
  have hη := η_le
  have e1 : (((ernd lo hi e).e : ℚ) : ℝ) =
      e + u * (((max |lo| |hi| : ℚ) : ℝ) + e) + 1 / 2 ^ 200 := by
    unfold ernd; rw [u_val]; push_cast; ring
  rw [e1]
  exact glue k3 hv k2 h0 hη

/-- `x·y + z`, with FMA or without. -/
theorem bfma2_spec (f : Bool) {x y z : Bnd} {a b c : Binary64} {r s t : ℝ} (hx : x.Holds a r)
    (hy : y.Holds b s) (hz : z.Holds c t) (sx : x.small = true) (sy : y.small = true)
    (sz : z.small = true) : (bfma2 x y z).Holds (fmaF f a b c) (r * s + t) := by
  have hb : ∀ {q : Bnd}, q.small = true → ((q.mag : ℚ) : ℝ) + q.e ≤ 2 ^ 20 := fun h => by
    have := (Rat.cast_le (K := ℝ)).2 (of_decide_eq_true h); push_cast at this; exact this
  obtain ⟨hf, p, hp, hv⟩ := fmaF_rn f hx.1 hy.1 hz.1 (hx.abs_le.2.1.trans (hb sx))
    (hy.abs_le.2.1.trans (hb sy)) (hz.abs_le.2.1.trans (hb sz)) (by norm_num)
  -- the product
  have hm := bmul_spec hx hy sx sy
  have hP : HoldsR (bfma x y ⟨0, 0, 0⟩) p (r * s) := by
    unfold bfma
    refine ernd_holds hm.2.1 hm.2.2.1 ?_ hp
    obtain ⟨-, rx, vx, x3⟩ := hx
    obtain ⟨-, ry, vy, y3⟩ := hy
    have mx : |r| ≤ x.mag := by unfold Bnd.mag; push_cast; exact abs_le_max_abs_abs rx vx
    have my : |s| ≤ y.mag := by unfold Bnd.mag; push_cast; exact abs_le_max_abs_abs ry vy
    have ex := (abs_nonneg _).trans x3
    have ey := (abs_nonneg _).trans y3
    have e : val a * val b - r * s =
        (val a - r) * s + (val b - s) * r + (val a - r) * (val b - s) := by ring
    rw [e]; unfold emul; push_cast
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul, abs_mul, abs_mul]
    have t1 := mul_le_mul x3 my (abs_nonneg _) ex
    have t2 := mul_le_mul y3 mx (abs_nonneg _) ey
    have t3 := mul_le_mul x3 y3 (abs_nonneg _) ex
    linarith only [t1, t2, t3]
  -- the sum
  obtain ⟨-, z1, z2, z3⟩ := hz
  have := ernd_holds (lo := (bfma x y ⟨0, 0, 0⟩).lo + z.lo) (hi := (bfma x y ⟨0, 0, 0⟩).hi + z.hi)
    (e := (bfma x y ⟨0, 0, 0⟩).e + z.e) (z := p + val c) (r := r * s + t)
    (by push_cast; exact add_le_add hP.1 z1) (by push_cast; exact add_le_add hP.2.1 z2)
    (by
      rw [show p + val c - (r * s + t) = (p - r * s) + (val c - t) by ring]
      push_cast; exact (abs_add_le _ _).trans (add_le_add hP.2.2 z3)) hv
  exact ⟨hf, this⟩

/-- **A scheme on a piece**, with FMA or without. -/
theorem Tr.spec2 (f : Bool) {a b : ℚ} {h : Binary64} (hf : Fin64 h) (h1 : a ≤ val h) (h2 : val h ≤ b)
    {ws : List ℕ} (hw : ∀ i, Fin64 (f64w (ws.getD i 0)) ∧
      val (f64w (ws.getD i 0)) = ((ws.map dq).getD i 0 : ℚ)) :
    ∀ t : Tr, t.ok2 a b (ws.map dq) = true →
      (t.bnd2 a b (ws.map dq)).Holds (t.fltF f h ws) (t.real (val h) (ws.map dq))
  | .h, _ => ⟨hf, h1, h2, by
      simp only [Tr.fltF, Tr.real, Tr.bnd2, sub_self, abs_zero, Rat.cast_zero, le_refl]⟩
  | .c i, _ => ⟨(hw i).1, le_rfl, le_rfl, by
      have := (hw i).2
      simp only [Tr.fltF, Tr.real, Tr.bnd2, this, sub_self, abs_zero, Rat.cast_zero, le_refl]⟩
  | .mul x y, ho => by
    simp only [Tr.ok2, Bool.and_eq_true] at ho
    exact bmul_spec (Tr.spec2 f hf h1 h2 hw x ho.1.1.1) (Tr.spec2 f hf h1 h2 hw y ho.1.1.2) ho.1.2 ho.2
  | .fma x y z, ho => by
    simp only [Tr.ok2, Bool.and_eq_true] at ho
    exact bfma2_spec f (Tr.spec2 f hf h1 h2 hw x ho.1.1.1.1.1) (Tr.spec2 f hf h1 h2 hw y ho.1.1.1.1.2)
      (Tr.spec2 f hf h1 h2 hw z ho.1.1.1.2) ho.1.1.2 ho.1.2 ho.2

end Mathri.Erf
