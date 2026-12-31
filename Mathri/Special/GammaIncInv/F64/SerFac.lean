/-
The series for `a ≥ 1` (`ser4_fac` for `x ≤ a/2`, `a ≤ 16`, and `ser3_fac` for `x ≤ a/4`, `a ≥ 16`): the slope of `log P` is at least
`a·(1 - x/(a + 1))`.
-/
module

public import Mathri.Special.GammaIncInv.F64.ProdFac
public import Mathri.Special.GammaIncInv.F64.Ops
import Mathri.Special.GammaIncInv.F64.SerArg
import Mathri.Special.GammaIncInv.F64.TemFac
import all Mathri.Special.GammaInc.Large
import Mathri.Special.GammaIncInv.SlopeL
import Mathri.F64.TwoSum
import Mathri.F64.FastSum
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc
open FloatLib.Numerics Mathri.Real Cheb

set_option exponentiation.threshold 2000

/-- The factor by the series. -/
def serR (b : Bool) (co : List ℕ) (s y a ia : Binary64) : Binary64 × Binary64 :=
  let r := SL.run (SL.flat (if b then fo1F else fo1N)) ([s, y] ++ co.map SL.word)
  let g := gPair b a ia (ExecFloat.Binary.sqrt a)
  pMul b (r.getD 14 (SL.word 0)) (r.getD 0 (SL.word 0) + d64 0) g.1 g.2

theorem add_z {v : Binary64} (fv : Fin64 v) (h : |val v| ≤ 2 ^ 1000) : Fin64 (v + d64 0) ∧ val (v + d64 0) = val v := by
  have z := of_decodes (w := 0) (q := 0) (by decide +kernel)
  push_cast at z
  change Fin64 (d64 0) ∧ val (d64 0) = 0 at z
  obtain ⟨f, e, -⟩ := op_add fv z.1 (by rw [z.2, add_zero]; exact h)
  exact ⟨f, by rw [e, z.2, add_zero]; exact roundAt_of_onGrid (onGrid_val fv)⟩

/-- What the sum needs of an argument near `Y`. -/
def ArgOK (f : ℕ) (y : Binary64) (Y : ℝ) : Prop := Fin64 y ∧ |val y - Y| ≤ (f : ℝ) / 8 / 2 ^ 53 ∧ ∃ k : ℤ, val y * 2 ^ 200 = k

theorem ArgOK.mono {f f' : ℕ} {y : Binary64} {Y : ℝ} (h : ArgOK f y Y) (hf : f ≤ f') : ArgOK f' y Y :=
  ⟨h.1, h.2.1.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right (by exact_mod_cast hf) (by norm_num)) (by positivity)), h.2.2⟩

variable {B : Sb} {t : ℝ} {co : List ℕ}

/-- **The series**, its errors against the slope. -/
theorem ser_fac (b : Bool) {C : AC} {g Y f h lo u : ℕ} {a ia x s y E El : Binary64} {z xl ρ : ℝ}
    (HC : FCertE g 5 lo C.f (if b then fo1F else fo1N) co 14 0 B Y f h lo u) (ht : |t| ≤ 2) (s1 : |(B.A + B.B * t) / B.E| ≤ 1) (hs : ArgOK g s ((B.A + B.B * t) / B.E))
    (hz : z = mz C.f1 C.f2 C.fH (val x / val a)) (z2 : |z| ≤ 2) (y1 : |(B.a + B.b * z) / B.D| * 2 ^ 256 ≤ Y) (hy : ArgOK f y ((B.a + B.b * z) / B.D))
    (fa : Fin64 a) (fi : Fin64 ia) (a1 : 1 ≤ val a) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x0 : 0 < val x) (x1 : val x ≤ val a / 2)
    (HE : ENear E El (val a * phi (val x / val a))) (hE : val E ≤ 760)
    (eE : |val E + val El - val a * phi (val x / val a)| ≤ 1 / 2 ^ 69 * val a + 1 / 2 ^ 67 * (val a * phi (val x / val a))) (l0 : 2500 ≤ lo)
    (hN : |ee (val a) (val x / val a) * C.F t (val x / val a) - igamma (val a) (val x)| ≤ 1 / 2 ^ 60 * igamma (val a) (val x))
    (hl : xl ≤ C.F t (val x / val a) / √(2 * Real.pi)) (ρ0 : 0 ≤ ρ) (hρ : (h : ℝ) / 10000 ≤ ρ * xl) (ρ7 : ρ ≤ 69 / 10)
    (tot : 1001 / 1000 * (ρ + 2 / 100) + val a / 2 ^ 16 + val a * phi (val x / val a) / 2 ^ 14 + 1 / 2 ^ 12 ≤ 286 / 100 * |slp false (val a) (val x)|) :
    Fac false (val a) (val x) E El (serR b co s y a ia).1 (serR b co s y a ia).2 := by
  have a0 : 0 < val a := by linarith only [a1]
  have L0 : 0 < val x / val a := by positivity
  have L1 : val x / val a ≤ 1 / 2 := by rw [div_le_iff₀ a0]; linarith only [x1]
  have φ := phi_low L0 L1
  have W1 := W_le' HE hE
  have aφ : val a * (19 / 100) ≤ val a * phi (val x / val a) := mul_le_mul_of_nonneg_left φ a0.le
  have a2 : val a ≤ 2 ^ 12 := by norm_num; linarith only [aφ, W1]
  have r1 : 1 ≤ √(val a) := Real.one_le_sqrt.2 a1
  have r0 : 0 < √(val a) := by linarith only [r1]
  have g1 : 1 / √(val a) ≤ 1 := by rw [div_le_one r0]; exact r1
  have g0 : 1 / 2 ^ 16 ≤ 1 / √(val a) := one_div_le_one_div_of_le r0 (Real.sqrt_le_iff.2 ⟨by positivity, a2.trans (by norm_num)⟩)
  have P0 : 0 < igamma (val a) (val x) := igamma_pos a0 x0
  have pi0 := Real.pi_pos
  have r2 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have hN' := abs_le.1 hN
  have eF : ee (val a) (val x / val a) * C.F t (val x / val a) = Real.exp (-(val a * phi (val x / val a))) * (C.F t (val x / val a) / √(2 * Real.pi) * (1 / √(val a))) := ee_split a0
  have n60 : 1 / 2 ^ 60 * igamma (val a) (val x) ≤ 1 / 1000 * igamma (val a) (val x) := mul_le_mul_of_nonneg_right (by norm_num) P0.le
  have F0 : 0 < C.F t (val x / val a) := by
    by_contra hh
    have k : ee (val a) (val x / val a) * C.F t (val x / val a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by unfold ee; positivity) (not_lt.1 hh)
    linarith only [k, hN'.1, n60, P0]
  subst hz
  obtain ⟨Z, hZ, Z1, Z2, hS1, hS2, hS3, hS4⟩ := HC.near (.inr rfl) ht z2 hs.1 hy.1 s1 hs.2.1 y1 hy.2.1 hs.2.2 hy.2.2
    (by unfold AC.F at F0; by_contra hh; exact absurd F0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hh) (by positivity)))) (fun _ _ h => h)
  change Z = C.F t (val x / val a) / √(2 * Real.pi) at hZ
  rw [eF, ← hZ] at hN
  rw [← hZ] at hl
  have l0' : (1 : ℝ) / 4 ≤ lo / 10000 := by
    have : (2500 : ℝ) ≤ lo := by exact_mod_cast l0
    rw [le_div_iff₀ (by norm_num)]; linarith only [this]
  have u1 : (u : ℝ) / 10000 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast HC.u1.2.1
  have hg := gPair_near b fa fi a1 (a2.trans (by norm_num)) hi
  have W0 : 0 ≤ val a * phi (val x / val a) := by linarith only [aφ, a0]
  have hS3' := hS3
  push_cast at hS3'
  obtain ⟨z1, z2⟩ := add_z hS2 (hS3'.trans (by
    have : |Z| ≤ 1 := by rw [abs_of_pos (by linarith only [l0', Z1])]; linarith only [Z2, u1]
    norm_num at this ⊢; linarith only [this]))
  unfold serR
  refine prod_fac b (Z := Z) (g := 1 / √(val a)) (ρ := ρ) (pqR_pos false a0 x0) HE.fE HE.fl W0 (W1.trans (by norm_num)) eE ?_ ?_ hS1 z1 (by rw [z2]; exact_mod_cast hS3) (by rw [z2]; exact hS4) hg (by linarith only [l0', Z1])
    (Z2.trans (u1.trans (by norm_num))) (le_trans (by norm_num) g0) g1 (hρ.trans (mul_le_mul_of_nonneg_left hl ρ0)) (ρ7.trans (by norm_num)) ρ0 ?_ (.inl ?_)
  · norm_num at a2 ⊢; linarith only [W1, a2]
  · linarith only [HE.lo, W0]
  · unfold pqR; simp only [Bool.false_eq_true, ite_false]
    rw [show Z * (1 / √(val a)) * Real.exp (-(val a * phi (val x / val a))) = Real.exp (-(val a * phi (val x / val a))) * (Z * (1 / √(val a))) by ring]; exact hN
  · linarith only [tot]

/-- The slope for `x ≤ a/k`. -/
theorem slp_lin {a x k : ℝ} (a1 : 1 ≤ a) (x0 : 0 < x) (k1 : 1 ≤ k) (hx : x ≤ a / k) : a - (a - 1 / 2) / k ≤ |slp false a x| := by
  have a0 : 0 < a := by linarith only [a1]
  have k0 : 0 < k := by linarith only [k1]
  have h : a / k ≤ a := div_le_self a0.le k1
  refine le_trans ?_ (slpP_ge a0 x0 (by linarith only [hx, h]))
  have e : a * (x / (a + 1)) ≤ (a - 1 / 2) / k := by
    rw [mul_div_assoc', div_le_div_iff₀ (by linarith only [a0]) k0]
    rw [le_div_iff₀ k0] at hx
    have := mul_le_mul_of_nonneg_left hx a0.le
    linarith only [this, a1]
  linarith only [e]

private theorem c04 : Fin64 (d64 4600877379321698714) ∧ |val (d64 4600877379321698714) - 2 / 5| ≤ 1 / 5 / 2 ^ 53 ∧ 0 < val (d64 4600877379321698714) ∧ val (d64 4600877379321698714) ≤ 1 := by
  have := of_decodes (w := 4600877379321698714) (q := 3602879701896397 / 9007199254740992) (by decide +kernel)
  push_cast at this
  change Fin64 (d64 4600877379321698714) ∧ val (d64 4600877379321698714) = _ at this
  refine ⟨this.1, ?_, ?_, ?_⟩ <;> rw [this.2]
  · rw [abs_le]; constructor <;> norm_num
  · norm_num
  · norm_num

/-- `y` for `x ≤ a/2`, `a ≤ 16`. -/
def yS4 (a x : Binary64) : Binary64 := d64 4607182418800017408 - ((a - (x + x)) + (a - (x + x))) / (a - x * d64 4600877379321698714)

/-- `y` for `x ≤ a/4`, `a ≥ 16`. -/
def yS3 (a x : Binary64) : Binary64 := d64 4607182418800017408 - ((a - (x + x + (x + x))) + (a - (x + x + (x + x)))) / (a - x)

private theorem dbl {x : Binary64} (fx : Fin64 x) (h : |val x| ≤ 2 ^ 900) : Fin64 (x + x) ∧ val (x + x) = 2 * val x := by
  obtain ⟨f, v, -⟩ := op_add fx fx (by rw [← two_mul, abs_mul]; norm_num at h ⊢; linarith only [h])
  rw [← two_mul, roundAt_of_onGrid (Mathri.F64.onGrid_two_mul (onGrid_val fx))] at v
  exact ⟨f, v⟩

theorem yS4_ok {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 600) (x0 : 0 < val x) {f : ℕ}
    (h : f = 46 ∧ val x ≤ val a / 16 ∨ f = 44 ∧ val a / 16 ≤ val x ∧ val x ≤ val a / 4 ∨ f = 25 ∧ val a / 4 ≤ val x ∧ val x ≤ val a / 2) :
    ArgOK f (yS4 a x) (mz 4 5 2 (val x / val a) / 2) := by
  have a0 : 0 < val a := by linarith only [a1]
  have x1 : val x ≤ val a / 2 := by rcases h with h | h | h <;> [linarith only [h.2, a0]; linarith only [h.2.2, a0]; exact h.2.2]
  have B : (2 : ℝ) ^ 600 * 4 ≤ 2 ^ 900 := by norm_num
  obtain ⟨f1, v1⟩ := dbl fx (by rw [abs_of_pos x0]; linarith only [x1, a2, B, a0])
  obtain ⟨c1, c2, c3, c4⟩ := c04
  have cx : |val x * val (d64 4600877379321698714)| ≤ val x := by rw [abs_of_pos (mul_pos x0 c3)]; exact mul_le_of_le_one_right x0.le c4
  obtain ⟨f2, v2, e2⟩ := op_mul fx c1 (cx.trans (by linarith only [x1, a2, B, a0, (by norm_num : (2 : ℝ) ^ 900 ≤ 2 ^ 1000)]))
  have hm : |val (x * d64 4600877379321698714) - 2 / 5 * val x| ≤ 152 / 100 / 2 ^ 53 * (2 / 5 * val x) + 1 / 2 ^ 1000 := by
    have k := abs_add_le (val (x * d64 4600877379321698714) - val x * val (d64 4600877379321698714)) (val x * (val (d64 4600877379321698714) - 2 / 5))
    rw [show val (x * d64 4600877379321698714) - val x * val (d64 4600877379321698714) + val x * (val (d64 4600877379321698714) - 2 / 5) = val (x * d64 4600877379321698714) - 2 / 5 * val x by ring,
      abs_mul, abs_of_pos x0] at k
    have k2 := mul_le_mul_of_nonneg_left c2 x0.le
    have k3 : |val x * val (d64 4600877379321698714)| ≤ 401 / 1000 * val x := by
      rw [abs_of_pos (mul_pos x0 c3)]
      have := mul_le_mul_of_nonneg_left (abs_le.1 c2).2 x0.le
      have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 5 / 2 ^ 53 ≤ 1 / 1000) x0.le
      linarith only [this, n]
    have k4 := mul_le_mul_of_nonneg_left k3 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 53)
    linarith only [k, k2, k4, e2, x0]
  have mw : val (x * d64 4600877379321698714) ≤ val (x + x) := by
    rw [v1, v2, ← roundAt_of_onGrid (Mathri.F64.onGrid_two_mul (onGrid_val fx))]
    exact Model.roundAt_mono fmt (by have := mul_le_of_le_one_right x0.le c4; linarith only [this, x0])
  have Dp : 0 < val a - 2 / 5 * val x := by linarith only [x1, a0]
  have hzy : mz 4 5 2 (val x / val a) / 2 = 1 - 2 * (val a - 2 * val x) / (val a - 2 / 5 * val x) := by
    unfold mz; push_cast
    have d3 : (5 : ℝ) + (4 - 5) * (2 * (val x / val a)) = (5 * val a - 2 * val x) / val a := by field_simp; ring
    have D5 : 0 < 5 * val a - 2 * val x := by linarith only [Dp]
    rw [d3, show val a - 2 / 5 * val x = (5 * val a - 2 * val x) / 5 by ring]; field_simp; ring
  have go : ∀ {e Q R : ℝ}, (e = 1 ∨ e = 0 ∧ val a / 2 ≤ val (x + x)) → 2 * (val a - 2 * val x) ≤ Q * (val a - 2 / 5 * val x) → 2 / 5 * val x ≤ R * (val a - 2 / 5 * val x) → R ≤ 1 / 2 →
      Q * (e + 1 + 152 / 100 * R + 1 / 50) + 3 / 2 ≤ (f : ℝ) / 8 → ArgOK f (yS4 a x) (mz 4 5 2 (val x / val a) / 2) := fun he hQ hR R1 hf => by
    obtain ⟨g1, g2, g3⟩ := yN_near fa f1 f2 a1 a2 (by rw [v1]; linarith only [x0]) (by rw [v1]; linarith only [x1]) mw (by linarith only [x0]) (by linarith only [x1, a0]) hm (by norm_num) (by norm_num)
      he (by rw [v1]; exact hQ) hR R1
    rw [v1] at g2
    exact ⟨g1, by rw [hzy]; exact g2.trans (div_le_div_of_nonneg_right hf (by positivity)), g3⟩
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h, h'⟩ | ⟨rfl, h, h'⟩
  · exact go (e := 1) (Q := 2) (R := 1 / 39) (.inl rfl) (by linarith only [x0]) (by linarith only [h]) (by norm_num) (by norm_num)
  · exact go (e := 1) (Q := 18 / 10) (R := 1 / 9) (.inl rfl) (by linarith only [h, a0]) (by linarith only [h']) (by norm_num) (by norm_num)
  · exact go (e := 0) (Q := 10 / 9) (R := 1 / 4) (.inr ⟨rfl, by rw [v1]; linarith only [h]⟩) (by linarith only [h]) (by linarith only [h']) (by norm_num) (by norm_num)

theorem yS3_ok {a x : Binary64} (fa : Fin64 a) (fx : Fin64 x) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 600) (x0 : 0 < val x) (x1 : val x ≤ val a / 4) :
    ArgOK 46 (yS3 a x) (mz 3 4 4 (val x / val a) / 2) := by
  have a0 : 0 < val a := by linarith only [a1]
  have B : (2 : ℝ) ^ 600 * 4 ≤ 2 ^ 900 := by norm_num
  obtain ⟨f1, v1⟩ := dbl fx (by rw [abs_of_pos x0]; linarith only [x1, a2, B, a0])
  obtain ⟨f2, v2⟩ := dbl f1 (by rw [v1, abs_of_pos (by linarith only [x0])]; linarith only [x1, a2, B, a0])
  rw [v1] at v2
  have Dp : 0 < val a - val x := by linarith only [x1, a0]
  have hzy : mz 3 4 4 (val x / val a) / 2 = 1 - 2 * (val a - 2 * (2 * val x)) / (val a - val x) := by
    unfold mz; push_cast
    have d3 : (4 : ℝ) + (3 - 4) * (4 * (val x / val a)) = 4 * (val a - val x) / val a := by field_simp; ring
    rw [d3]; field_simp; ring
  obtain ⟨g1, g2, g3⟩ := yN_near (κ := 0) (Q := 2) (R := 1 / 3) (e := 1) fa f2 fx a1 a2 (by rw [v2]; linarith only [x0]) (by rw [v2]; linarith only [x1]) (by rw [v2]; linarith only [x0]) x0.le
    (by linarith only [x1, a0]) (by rw [sub_self, abs_zero]; positivity) le_rfl (by norm_num) (.inl rfl) (by rw [v2]; linarith only [x0]) (by linarith only [x1]) (by norm_num)
  rw [v2] at g2
  exact ⟨g1, by rw [hzy]; exact g2.trans (div_le_div_of_nonneg_right (by norm_num) (by positivity)), g3⟩

/-- The value of the series on `x ≥ a/j`. -/
theorem F_low {C : AC} (HC : C.On) {a x t j m : ℝ} (a1 : 1 ≤ a) (ht : |t| ≤ 2) (hu : 1 / a = (C.A + C.B * t) / 2 ^ C.i) (x0 : 0 < x) (hx : C.fH * x ≤ a) (j0 : 0 < j) (hj : a / j ≤ x) (m0 : 0 ≤ m)
    (hm : m * (a + 1) ≤ a) : 3586 / 10000 * (1 + m / j) ≤ C.F t (x / a) / √(2 * Real.pi) := by
  have a0 : 0 < a := by linarith only [a1]
  refine HC.F_ge_mul a1 ht hu x0 hx (by have := div_nonneg m0 j0.le; linarith only [this]) (le_trans (mul_le_mul_of_nonneg_left ?_ (by have := (dens_pos a0 x0).le; positivity)) (xdens_le_P2 a0 x0))
  have : m / j ≤ x / (a + 1) := by
    rw [div_le_div_iff₀ j0 (by linarith only [a0])]
    rw [div_le_iff₀ j0] at hj; linarith only [hm, hj]
  linarith only [this]

private theorem W_lin {a x : ℝ} (n : ℕ) {w : ℝ} (a0 : 0 < a) (x0 : 0 < x) (h : a / 2 ^ n ≤ x) (hw : x / a - 1 + n * (6932 / 10000) ≤ w) : a * phi (x / a) ≤ w * a := by
  have l0 := div_pos x0 a0
  have k := Real.log_le_log (by positivity) (show 1 / 2 ^ n ≤ x / a by rw [le_div_iff₀ a0, one_div_mul_eq_div]; exact h)
  rw [one_div, Real.log_inv, Real.log_pow] at k
  have := mul_le_mul_of_nonneg_left (show Real.log 2 ≤ 6932 / 10000 by linarith only [Real.log_two_lt_d9]) (Nat.cast_nonneg (α := ℝ) n)
  rw [mul_comm w]
  exact mul_le_mul_of_nonneg_left (by unfold phi; linarith only [k, this, hw]) a0.le

/-- The numbers of a row, at the least `a` (`A0`), with `m` below `a/(a + 1)`: for `x ≤ a/64`, from there to `a/16`, to `a/4` and to `a/2`. -/
structure SerNum (A0 m hA hB hC : ℝ) : Prop where
  n1 : 1001 / 1000 * (hA / 3586 + 2 / 100) + A0 / 2 ^ 16 + 761 / 2 ^ 14 + 1 / 2 ^ 12 ≤ 286 / 100 * (A0 - (A0 - 1 / 2) / 64)
  n2 : 1001 / 1000 * (hA / (3586 * (1 + m / 64)) + 2 / 100) + A0 / 2 ^ 16 + 4 * A0 / 2 ^ 14 + 1 / 2 ^ 12 ≤ 286 / 100 * (A0 - (A0 - 1 / 2) / 16)
  n3 : 1001 / 1000 * (hB / (3586 * (1 + m / 16)) + 2 / 100) + A0 / 2 ^ 16 + 3 * A0 / 2 ^ 14 + 1 / 2 ^ 12 ≤ 286 / 100 * (A0 - (A0 - 1 / 2) / 4)
  n4 : 1001 / 1000 * (hC / (3586 * (1 + m / 4)) + 2 / 100) + A0 / 2 ^ 16 + 1 * A0 / 2 ^ 14 + 1 / 2 ^ 12 ≤ 286 / 100 * (A0 - (A0 - 1 / 2) / 2)
  r1 : hA ≤ 23000 ∧ hB ≤ 23000 ∧ hC ≤ 23000
  m0 : 0 ≤ m
  mA : m * (A0 + 1) ≤ A0

/-- **The series for `x ≤ a/2`**, `1 ≤ a ≤ 16`. -/
theorem ser4_fac (b : Bool) {C : AC} (HC : C.On) (hC : C.fH = 2 ∧ C.f1 = 4 ∧ C.f2 = 5) (hB : B.a = 0 ∧ B.b = 1 ∧ B.D = 2) {g YB fA fB hA hB' hC' lo u : ℕ} {A0 m : ℝ} (hfA : 46 ≤ fA) (hfB : 44 ≤ fB)
    (hYB : 4 * 2 ^ 256 ≤ 5 * YB) (CA : FCertE g 5 lo C.f (if b then fo1F else fo1N) co 14 0 B (2 ^ 256) fA hA lo u) (CB : FCertE g 5 lo C.f (if b then fo1F else fo1N) co 14 0 B YB fB hB' lo u)
    (CC : FCertE g 5 lo C.f (if b then fo1F else fo1N) co 14 0 B (2 ^ 256) 25 hC' lo u) (N : SerNum A0 m hA hB' hC') (l0 : 2500 ≤ lo)
    {a ia x s E El : Binary64} (ht : |t| ≤ 2) (hu : 1 / val a = (C.A + C.B * t) / 2 ^ C.i) (s1 : |(B.A + B.B * t) / B.E| ≤ 1) (hs : ArgOK g s ((B.A + B.B * t) / B.E))
    (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (A1 : 1 ≤ A0) (a1 : A0 ≤ val a) (a2 : val a ≤ 16) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x0 : 0 < val x) (x1 : val x ≤ val a / 2)
    (HE : ENear E El (val a * phi (val x / val a))) (hE : val E ≤ 760)
    (eE : |val E + val El - val a * phi (val x / val a)| ≤ 1 / 2 ^ 69 * val a + 1 / 2 ^ 67 * (val a * phi (val x / val a))) :
    Fac false (val a) (val x) E El (serR b co s (yS4 a x) a ia).1 (serR b co s (yS4 a x) a ia).2 := by
  have a1' : 1 ≤ val a := A1.trans a1
  have a0 : 0 < val a := by linarith only [a1']
  obtain ⟨hI, hJ⟩ := HC.near a1' ht hu
  have x1' : (C.fH : ℝ) * val x ≤ val a := by rw [hC.1]; push_cast; linarith only [x1]
  have hN := HC.ok.ser hI hJ x0 x1'
  have hz := mz_abs (r1 := 4) (r2 := 5) (H := 2) (by norm_num) (by norm_num) (div_pos x0 a0).le (by push_cast; rw [← mul_div_assoc, div_le_one a0]; linarith only [x1])
  have eB : ∀ z : ℝ, (B.a + B.b * z) / B.D = z / 2 := fun z => by rw [hB.1, hB.2.1, hB.2.2]; push_cast; ring
  have mA : m * (val a + 1) ≤ val a := by
    have m1 : m ≤ 1 := by by_contra h; have := mul_le_mul_of_nonneg_right (not_le.1 h).le (by linarith only [A1] : 0 ≤ A0 + 1); linarith only [this, N.mA]
    have := mul_le_mul_of_nonneg_right m1 (sub_nonneg.2 a1); linarith only [this, N.mA]
  have m0 := N.m0
  obtain ⟨rA, rB, rC⟩ := N.r1
  -- one case: `xl` the value, `k` the upper end, `w` the exponent over `a`
  have go : ∀ {Y f h : ℕ} {j k W0 w : ℝ}, FCertE g 5 lo C.f (if b then fo1F else fo1N) co 14 0 B Y f h lo u → |mz 4 5 2 (val x / val a) / 2| * 2 ^ 256 ≤ Y →
      ArgOK f (yS4 a x) (mz 4 5 2 (val x / val a) / 2) → 1 ≤ j → 3586 / 10000 * j ≤ C.F t (val x / val a) / √(2 * Real.pi) → (h : ℝ) ≤ 23000 → 1 ≤ k → val x ≤ val a / k → 0 ≤ W0 → 0 ≤ w → w ≤ 4 → 2 ≤ k →
      val a * phi (val x / val a) ≤ W0 + w * val a →
      1001 / 1000 * ((h : ℝ) / (3586 * j) + 2 / 100) + A0 / 2 ^ 16 + (W0 + w * A0) / 2 ^ 14 + 1 / 2 ^ 12 ≤ 286 / 100 * (A0 - (A0 - 1 / 2) / k) →
      Fac false (val a) (val x) E El (serR b co s (yS4 a x) a ia).1 (serR b co s (yS4 a x) a ia).2 := fun {Y f h j k W0 w} c hY hy j1 hl h2 k1 hk W00 w0 w4 k2 hW hn => by
    have j0 : 0 < j := by linarith only [j1]
    refine ser_fac b (C := C) (B := B) (z := mz 4 5 2 (val x / val a)) (xl := 3586 / 10000 * j) (ρ := (h : ℝ) / (3586 * j)) c ht s1 hs (by rw [hC.1, hC.2.1, hC.2.2]) hz (by rw [eB]; exact hY) (by rw [eB]; exact hy)
      fa fi a1' hi x0 x1 HE hE eE l0 hN hl (by positivity) (le_of_eq (by field_simp)) ?_ ?_
    · rw [div_le_iff₀ (by positivity)]; linarith only [h2, j1]
    · refine le_trans ?_ (mul_le_mul_of_nonneg_left (slp_lin a1' x0 k1 hk) (by norm_num))
      have d := sub_nonneg.2 a1
      have q := mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by norm_num) k2) d
      have q2 := mul_le_mul_of_nonneg_right w4 d
      have e : ∀ y : ℝ, (y - 1 / 2) / k = y * (1 / k) - 1 / 2 * (1 / k) := fun y => by ring
      rw [e] at hn ⊢
      linarith only [hn, hW, q, q2, d]
  have yF : |mz 4 5 2 (val x / val a) / 2| * 2 ^ 256 ≤ ((2 ^ 256 : ℕ) : ℝ) := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; push_cast
    have := mul_le_mul_of_nonneg_right hz (by positivity : (0 : ℝ) ≤ 2 ^ 256); linarith only [this]
  have a2' : val a ≤ 2 ^ 600 := a2.trans (by norm_num)
  have L : ∀ c : ℝ, val x ≤ val a / c → 0 < c → val x / val a ≤ 1 / c := fun c h c0 => by
    rw [div_le_div_iff₀ a0 c0]; rw [le_div_iff₀ c0] at h; linarith only [h]
  rcases le_total (val x) (val a / 64) with h6 | h6
  · exact go CA yF ((yS4_ok fa fx a1' a2' x0 (.inl ⟨rfl, by linarith only [h6, a0]⟩)).mono hfA) (j := 1) (k := 64) (W0 := 761) (w := 0) le_rfl (by rw [mul_one]; exact HC.F_ge a1' ht hu x0 x1') rA (by norm_num) h6
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by have := W_le' HE hE; linarith only [this]) (by have := N.n1; rw [mul_one, zero_mul, add_zero]; exact this)
  rcases le_total (val x) (val a / 16) with h4 | h4
  · exact go CA yF ((yS4_ok fa fx a1' a2' x0 (.inl ⟨rfl, h4⟩)).mono hfA) (k := 16) (W0 := 0) (w := 4) (by have := div_nonneg m0 (by norm_num : (0 : ℝ) ≤ 64); linarith only [this]) (F_low HC a1' ht hu x0 x1' (by norm_num) h6 m0 mA) rA
      (by norm_num) h4 le_rfl (by norm_num) le_rfl (by norm_num) (by rw [zero_add]; exact W_lin 6 a0 x0 (by norm_num; exact h6) (by have := L 16 h4 (by norm_num); push_cast; linarith only [this]))
      (by rw [zero_add]; exact N.n2)
  rcases le_total (val x) (val a / 4) with h2 | h2
  · refine go CB ?_ ((yS4_ok fa fx a1' a2' x0 (.inr (.inl ⟨rfl, h4, h2⟩))).mono hfB) (k := 4) (W0 := 0) (w := 3) (by have := div_nonneg m0 (by norm_num : (0 : ℝ) ≤ 16); linarith only [this]) (F_low HC a1' ht hu x0 x1' (by norm_num) h4 m0 mA) rB
      (by norm_num) h2 le_rfl (by norm_num) (by norm_num) (by norm_num) (by rw [zero_add]; exact W_lin 4 a0 x0 (by norm_num; exact h4) (by have := L 4 h2 (by norm_num); push_cast; linarith only [this]))
      (by rw [zero_add]; exact N.n3)
    have Y4 : (4 * 2 ^ 256 : ℝ) ≤ 5 * YB := by exact_mod_cast hYB
    have y4 : |mz 4 5 2 (val x / val a) / 2| ≤ 4 / 5 := by
      have d1 : 0 < 5 * val a - 2 * val x := by linarith only [x1, a0]
      have e : mz 4 5 2 (val x / val a) / 2 = (18 * val x - 5 * val a) / (5 * val a - 2 * val x) := by
        unfold mz; push_cast
        have d3 : (5 : ℝ) + (4 - 5) * (2 * (val x / val a)) = (5 * val a - 2 * val x) / val a := by field_simp; ring
        rw [d3]; field_simp; ring
      rw [e, abs_div, abs_of_pos d1, div_le_iff₀ d1, abs_le]
      constructor <;> linarith only [h4, h2, a0]
    have := mul_le_mul_of_nonneg_right y4 (by positivity : (0 : ℝ) ≤ 2 ^ 256); linarith only [this, Y4]
  · exact go CC yF (yS4_ok fa fx a1' a2' x0 (.inr (.inr ⟨rfl, h2, x1⟩))) (k := 2) (W0 := 0) (w := 1) (by have := div_nonneg m0 (by norm_num : (0 : ℝ) ≤ 4); linarith only [this]) (F_low HC a1' ht hu x0 x1' (by norm_num) h2 m0 mA) rC
      (by norm_num) x1 le_rfl (by norm_num) (by norm_num) le_rfl (by rw [zero_add]; exact W_lin 2 a0 x0 (by norm_num; exact h2) (by have := L 2 x1 (by norm_num); push_cast; linarith only [this]))
      (by rw [zero_add]; exact N.n4)

/-- **The series for `x ≤ a/4`**, `a ≥ 16`. -/
theorem ser3_fac (b : Bool) {C : AC} (HC : C.On) (hC : C.fH = 4 ∧ C.f1 = 3 ∧ C.f2 = 4) (hB : B.a = 0 ∧ B.b = 1 ∧ B.D = 2) {g h lo u : ℕ} (CA : FCertE g 5 lo C.f (if b then fo1F else fo1N) co 14 0 B (2 ^ 256) 46 h lo u)
    (h1 : h ≤ 23000) (l0 : 2500 ≤ lo) {a ia x s E El : Binary64} (ht : |t| ≤ 2) (hu : 1 / val a = (C.A + C.B * t) / 2 ^ C.i) (s1 : |(B.A + B.B * t) / B.E| ≤ 1) (hs : ArgOK g s ((B.A + B.B * t) / B.E))
    (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (a1 : 16 ≤ val a) (a2 : val a ≤ 2 ^ 498) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (x0 : 0 < val x) (x1 : val x ≤ val a / 4)
    (HE : ENear E El (val a * phi (val x / val a))) (hE : val E ≤ 760)
    (eE : |val E + val El - val a * phi (val x / val a)| ≤ 1 / 2 ^ 69 * val a + 1 / 2 ^ 67 * (val a * phi (val x / val a))) :
    Fac false (val a) (val x) E El (serR b co s (yS3 a x) a ia).1 (serR b co s (yS3 a x) a ia).2 := by
  have a1' : 1 ≤ val a := by linarith only [a1]
  have a0 : 0 < val a := by linarith only [a1]
  obtain ⟨hI, hJ⟩ := HC.near a1' ht hu
  have x1' : (C.fH : ℝ) * val x ≤ val a := by rw [hC.1]; push_cast; linarith only [x1]
  have hN := HC.ok.ser hI hJ x0 x1'
  have hz := mz_abs (r1 := 3) (r2 := 4) (H := 4) (by norm_num) (by norm_num) (div_pos x0 a0).le (by push_cast; rw [← mul_div_assoc, div_le_one a0]; linarith only [x1])
  have eB : ∀ z : ℝ, (B.a + B.b * z) / B.D = z / 2 := fun z => by rw [hB.1, hB.2.1, hB.2.2]; push_cast; ring
  have h1' : (h : ℝ) ≤ 23000 := by exact_mod_cast h1
  refine ser_fac b (C := C) (B := B) (z := mz 3 4 4 (val x / val a)) (xl := 3586 / 10000) (ρ := (h : ℝ) / 3586) CA ht s1 hs (by rw [hC.1, hC.2.1, hC.2.2]) hz ?_
    (by rw [eB]; exact yS3_ok fa fx a1' (a2.trans (by norm_num)) x0 x1) fa fi a1' hi x0 (by linarith only [x1, a0]) HE hE eE l0 hN (HC.F_ge a1' ht hu x0 x1') (by positivity) (le_of_eq (by ring)) ?_ ?_
  · rw [eB, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; push_cast
    have := mul_le_mul_of_nonneg_right hz (by positivity : (0 : ℝ) ≤ 2 ^ 256); linarith only [this]
  · linarith only [h1']
  · have k := slp_lin a1' x0 (by norm_num) x1
    have W1 := W_le' HE hE
    linarith only [k, W1, h1', a1]

end Mathri.Special.GammaIncInv.F64
