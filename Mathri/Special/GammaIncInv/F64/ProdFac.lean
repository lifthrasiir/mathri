/-
A factor that is a product of two pairs (`prod_fac`), and the fraction for `a ≥ 1`, `x ≥ 4a` (`frac_fac`).
-/
module

public import Mathri.Special.GammaIncInv.F64.Fac
public import Mathri.Special.GammaInc.Large
import Mathri.Special.GammaIncInv.F64.TemFac
import all Mathri.Special.GammaInc.Large
import Mathri.Special.GammaIncInv.SlopeL
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.GammaIncInv.F64

open Mathri.IR Mathri.F64 Mathri.Erf Mathri.Exp2 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Special.GammaInc
open FloatLib.Numerics Mathri.Real Cheb

set_option exponentiation.threshold 2000

/-- **A product** `Z·g`, `Z` within `ρ·2^-53` of its size. -/
theorem prod_fac (b : Bool) {c : Bool} {a x W Z g η ρ ε : ℝ} {E El Sh Sl gh gl : Binary64} (P0 : 0 < pqR c a x) (fE : Fin64 E) (fl : Fin64 El) (W0 : 0 ≤ W) (W1 : W ≤ 800)
    (hE : |val E + val El - W| ≤ ε) (ε1 : ε ≤ 1 / 2 ^ 50) (hl : |val El| ≤ 1 / 2 ^ 52 * W) (fS : Fin64 Sh) (fSl : Fin64 Sl) (sS : |val Sl| ≤ 5 / 4 / 2 ^ 49 * |Z|) (nS : |val Sh + val Sl - Z| ≤ η / 2 ^ 53) (hg : PNear gh gl g (1 / 2 ^ 100 * g))
    (Z0 : 1 / 4 ≤ Z) (Z1 : Z ≤ 2) (g0 : 1 / 2 ^ 470 ≤ g) (g1 : g ≤ 1) (hρ : η ≤ ρ * Z) (ρ7 : ρ ≤ 7) (ρ0 : 0 ≤ ρ)
    (hY : |Z * g * Real.exp (-W) - pqR c a x| ≤ 1 / 2 ^ 60 * pqR c a x)
    (tot : 1001 / 1000 * ((ρ + 2 / 100) / 2 ^ 53) + ε + 1 / 2 ^ 66 + 1 / 2 ^ 67 ≤ 286 / 100 / 2 ^ 53 * |slp c a x| ∨
      W ≤ 1 / 32 ∧ 1001 / 1000 * ((ρ + 2 / 100) / 2 ^ 53) + ε + 1 / 2 ^ 66 + (11 / 10 / 2 ^ 62 * W ^ 2 + 1 / 2 ^ 95 * W + 1 / 2 ^ 97) ≤ 286 / 100 / 2 ^ 53 * |slp c a x|) :
    Fac c a x E El (pMul b Sh Sl gh gl).1 (pMul b Sh Sl gh gl).2 := by
  have Zp : 0 < Z := by linarith only [Z0]
  have gp : 0 < g := lt_of_lt_of_le (by positivity) g0
  have hη : η / 2 ^ 53 ≤ ρ / 2 ^ 53 * Z := by rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hρ (by positivity)
  have k7 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ρ7 (by positivity : (0 : ℝ) ≤ 2 ^ 53)) Zp.le
  have n7 := mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) / 2 ^ 53 ≤ 1 / 2 ^ 50) Zp.le
  have Zg : 1 / 2 ^ 472 ≤ Z * g := le_trans (by norm_num) (mul_le_mul Z0 g0 (by positivity) Zp.le)
  obtain ⟨f1, f2, h1, h2, h3⟩ := pMul_low' b fS fSl sS nS hg ⟨by rw [abs_of_pos Zp]; exact le_trans (by norm_num) Z0, by rw [abs_of_pos Zp]; exact Z1.trans (by norm_num)⟩
    ⟨by rw [abs_of_pos gp]; exact le_trans (by norm_num) g0, by rw [abs_of_pos gp]; exact g1.trans (by norm_num)⟩
    (by rw [abs_of_pos Zp, abs_of_pos gp]; exact le_trans (by norm_num) Zg) (by rw [abs_of_pos Zp]; linarith only [hη, k7, n7])
    (by rw [abs_of_pos gp]; exact mul_le_mul_of_nonneg_right (by norm_num) gp.le)
  have G0 : 0 < Z * g := mul_pos Zp gp
  have G2 : Z * g ≤ 2 := by have := mul_le_mul Z1 g1 gp.le (by norm_num); linarith only [this]
  rw [abs_of_pos G0] at h1 h2 h3
  rw [abs_of_pos gp, abs_of_pos Zp] at h3
  generalize pMul b Sh Sl gh gl = r at *
  have Xp := Real.exp_pos W
  have XX : Real.exp W * Real.exp (-W) = 1 := by rw [← Real.exp_add]; simp
  have hG : |Z * g - Real.exp W * pqR c a x| ≤ 1 / 2 ^ 60 * (Real.exp W * pqR c a x) := by
    have k := mul_le_mul_of_nonneg_left hY Xp.le
    rw [← abs_of_pos Xp, ← abs_mul, abs_of_pos Xp] at k
    rw [show Z * g - Real.exp W * pqR c a x = Real.exp W * (Z * g * Real.exp (-W) - pqR c a x) by linear_combination (-(Z * g)) * XX]
    exact k.trans (le_of_eq (by ring))
  have M0 : 0 < Real.exp W * pqR c a x := mul_pos Xp P0
  have MM : Real.exp W * pqR c a x * Real.exp (-W) = pqR c a x := by linear_combination pqR c a x * XX
  generalize Real.exp W * pqR c a x = M at *
  have a1 := abs_le.1 h1
  have k := abs_le.1 hG
  have n := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 1 / 10 ^ 6) M0.le
  have n1 := mul_le_mul_of_nonneg_right (by norm_num : (7 : ℝ) / 2 ^ 50 ≤ 1 / 10 ^ 6) G0.le
  have n2 := mul_le_mul_of_nonneg_right (by norm_num : (5 : ℝ) / 2 ^ 49 ≤ 1 / 10 ^ 6) G0.le
  have R0 : 0 < val r.1 := by linarith only [a1.1, n1, G0]
  refine ⟨fE, fl, f1, f2, ?_, ?_, M, W, (ρ + 2 / 100) / 2 ^ 53, ε, MM.symm, ?_, ?_, W0, W1, ?_, ?_, hE, ε1, hl, tot⟩
  · rw [abs_of_pos R0]; linarith only [h2, a1.1, n1, n2, G0]
  · rw [abs_of_pos R0]; linarith only [a1.2, n1, G2]
  · linarith only [k.1, n, Zg, M0, k.2, (by norm_num : (1 : ℝ) / 2 ^ 479 * 2 ≤ 1 / 2 ^ 472)]
  · linarith only [k.1, n, G2]
  · have t := abs_add_le (val r.1 + val r.2 - Z * g) (Z * g - M)
    rw [sub_add_sub_cancel] at t
    have a := mul_le_mul_of_nonneg_right hη gp.le
    have n4 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 100 + 1 / 2 ^ 94 ≤ 1 / 1000 / 2 ^ 53) G0.le
    have n5 := mul_le_mul_of_nonneg_right (by norm_num : (1 : ℝ) / 2 ^ 60 ≤ 8 / 1000 / 2 ^ 53) M0.le
    have ZM : Z * g ≤ (1 + 1 / 10 ^ 6) * M := by linarith only [k.2, n]
    have n6 := mul_le_mul_of_nonneg_left ZM (by positivity : 0 ≤ (ρ + 1 / 1000) / 2 ^ 53)
    have n8 := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ρ7 (by positivity : (0 : ℝ) ≤ 2 ^ 53)) M0.le
    linarith only [t, h3, a, n4, hG, n5, n6, n8, M0]
  · rw [div_le_iff₀ (by positivity)]; norm_num; linarith only [ρ7]

variable {T : FProg} {B : Sb} {Y f h lo u : ℕ} {t : ℝ}

/-- The factor by the fraction. -/
def fracR (b : Bool) (T : FProg) (a ia x ix : Binary64) : Binary64 × Binary64 :=
  let S := T.S b a ia x
  let g := rxPair b a ia x ix (ExecFloat.Binary.sqrt a)
  pMul b S.1 S.2 g.1 g.2

/-- **The fraction**, `x ≥ 4a`: the slope is at least `x - a`. -/
theorem frac_fac (b : Bool) {C : AC} {a ia x ix E El : Binary64} {ρ : ℝ} (H : T.At B (val a) t)
    (HY : T.YAt b B Y f a x (mz C.c1 C.c2 C.cH (1 / (val x / val a)))) (HC : FCert C.c (T.os b) T.co (T.i b) (T.j b) B Y f h lo u)
    (fa : Fin64 a) (fi : Fin64 ia) (a1 : 1 ≤ val a) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (fx : Fin64 x) (fix : Fin64 ix)
    (hx : val ix = Model.roundAt fmt (1 / val x)) (x1 : 4 * val a ≤ val x)
    (HE : ENear E El (val a * phi (val x / val a))) (hE : val E ≤ 760) (l0 : 2500 ≤ lo)
    (hN : |ee (val a) (val x / val a) / (val x / val a) * C.C t (val x / val a) - igammac (val a) (val x)| ≤ 1 / 2 ^ 60 * igammac (val a) (val x))
    (ρ0 : 0 ≤ ρ) (hρ : (h : ℝ) ≤ ρ * lo) (ρ7 : ρ ≤ 496 / 100) :
    Fac true (val a) (val x) E El (fracR b T a ia x ix).1 (fracR b T a ia x ix).2 := by
  have a0 : 0 < val a := by linarith only [a1]
  have x0 : 0 < val x := by linarith only [x1, a0]
  have L1 : 4 ≤ val x / val a := by rw [le_div_iff₀ a0]; exact x1
  have L0 : 0 < val x / val a := by linarith only [L1]
  have W1 := W_le' HE hE
  have xφ : 2 / 5 * val x ≤ val a * phi (val x / val a) := by
    have := mul_le_mul_of_nonneg_left (phi_lin L1) a0.le
    rw [show val a * (2 / 5 * (val x / val a)) = 2 / 5 * val x by field_simp] at this; exact this
  have x2 : val x ≤ 2 ^ 11 := by norm_num; linarith only [xφ, W1]
  have r1 : 1 ≤ √(val a) := Real.one_le_sqrt.2 a1
  have r0 : 0 < √(val a) := by linarith only [r1]
  have r3 : √(val a) ≤ val a := Real.sqrt_le_iff.2 ⟨a0.le, by have := le_mul_of_one_le_left a0.le a1; rw [sq]; exact this⟩
  have g1 : √(val a) / val x ≤ 1 / 4 := by rw [div_le_iff₀ x0]; linarith only [r3, x1]
  have g0 : 1 / 2 ^ 16 ≤ √(val a) / val x := by
    rw [le_div_iff₀ x0]; have := mul_le_mul_of_nonneg_left x2 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 16)
    have n : (1 : ℝ) / 2 ^ 16 * 2 ^ 11 ≤ 1 := by norm_num
    linarith only [this, n, r1]
  have Q0 : 0 < igammac (val a) (val x) := igammac_pos a0 x0.le
  have pi0 := Real.pi_pos
  have r2 : 0 < √(2 * Real.pi) := Real.sqrt_pos.2 (by positivity)
  have eF : ee (val a) (val x / val a) / (val x / val a) * C.C t (val x / val a) =
      Real.exp (-(val a * phi (val x / val a))) * (C.C t (val x / val a) / √(2 * Real.pi) * (√(val a) / val x)) := by
    have k := ee_split (l := val x / val a) (X := C.C t (val x / val a) / (val x / val a)) a0
    rw [show ee (val a) (val x / val a) / (val x / val a) * C.C t (val x / val a) = ee (val a) (val x / val a) * (C.C t (val x / val a) / (val x / val a)) by ring, k]
    have sq := Real.mul_self_sqrt a0.le
    have e : 1 / √(val a) * val a = √(val a) := by rw [div_mul_eq_mul_div, one_mul, div_eq_iff r0.ne', sq]
    rw [show C.C t (val x / val a) / (val x / val a) / √(2 * Real.pi) * (1 / √(val a)) = C.C t (val x / val a) / √(2 * Real.pi) * ((1 / √(val a) * val a) / val x) by field_simp, e]
  have hN' := abs_le.1 hN
  have n60 : 1 / 2 ^ 60 * igammac (val a) (val x) ≤ 1 / 1000 * igammac (val a) (val x) := mul_le_mul_of_nonneg_right (by norm_num) Q0.le
  have X := Real.exp_pos (-(val a * phi (val x / val a)))
  have F0 : 0 < C.C t (val x / val a) := by
    by_contra hh
    have k : ee (val a) (val x / val a) / (val x / val a) * C.C t (val x / val a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by unfold ee; positivity) (not_lt.1 hh)
    linarith only [k, hN'.1, n60, Q0]
  obtain ⟨f1, e1⟩ := sArg_near b fi H.fσ H.fτ a1 hi H.s4 H.s1
  obtain ⟨Z, hZ, Z1, Z2, hS⟩ := HC.near (.inr rfl) H.ht HY.hz f1 HY.fy (by rw [H.hs]; exact H.s1) (by rw [H.hs]; exact e1) HY.y1 HY.ey (sArg_grid b fi H.fσ H.fτ a1 hi H.s4 H.s1 H.gs.1 H.gs.2.1 H.gs.2.2) HY.gy
    (by unfold AC.C at F0; by_contra hh; exact absurd F0 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hh) (by positivity)))) (fun _ _ h => h)
  change Z = C.C t (val x / val a) / √(2 * Real.pi) at hZ
  rw [eF, ← hZ] at hN hN'
  have l0' : (1 : ℝ) / 4 ≤ lo / 10000 := by
    have : (2500 : ℝ) ≤ lo := by exact_mod_cast l0
    rw [le_div_iff₀ (by norm_num)]; linarith only [this]
  have Zp : 0 < Z := by linarith only [l0', Z1]
  have u1 : (u : ℝ) / 10000 ≤ 1 := by rw [div_le_one (by norm_num)]; exact_mod_cast HC.u1.2.1
  have hg := rxPair_near b fa fi a1 (by linarith only [x1, x2, a0, (by norm_num : (2 : ℝ) ^ 11 ≤ 2 ^ 498)]) hi fx fix (by linarith only [x1, a1]) (x2.trans (by norm_num)) hx
  have k9 : (h : ℝ) / 10000 ≤ ρ * Z := by
    have := mul_le_mul_of_nonneg_left Z1 ρ0; linarith only [this, hρ]
  have sl := slpQ_ge a0 (by linarith only [x1, a0] : val a < val x)
  have W2 : val a * phi (val x / val a) ≤ val x - val a := by
    have k := mul_nonneg a0.le (Real.log_nonneg (by linarith only [L1] : 1 ≤ val x / val a))
    have e : val a * phi (val x / val a) = val x - val a - val a * Real.log (val x / val a) := by unfold phi; field_simp
    rw [e]; linarith only [k]
  have eE := HE.sum
  have eL := HE.lo
  have W0 : 0 ≤ val a * phi (val x / val a) := by linarith only [xφ, x0]
  unfold fracR
  refine prod_fac b (Z := Z) (g := √(val a) / val x) (ρ := ρ) (pqR_pos true a0 x0) HE.fE HE.fl W0 (W1.trans (by norm_num)) eE ?_ ?_ hS.fin hS.fin' (hS.small.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))) hS.near hg (by linarith only [l0', Z1])
    (Z2.trans (u1.trans (by norm_num))) (le_trans (by norm_num) g0) (g1.trans (by norm_num)) k9 (ρ7.trans (by norm_num)) ρ0 ?_ (.inl ?_)
  · linarith only [W1]
  · linarith only [eL, W0]
  · unfold pqR; simp only [ite_true]
    rw [show Z * (√(val a) / val x) * Real.exp (-(val a * phi (val x / val a))) = Real.exp (-(val a * phi (val x / val a))) * (Z * (√(val a) / val x)) by ring]; exact hN
  · linarith only [sl, W2, ρ7, x1, a1]

/-- The fraction's factor is right on `R a x`. -/
def FracFOK (b : Bool) (T : FProg) (R : ℝ → ℝ → Prop) : Prop :=
  ∀ {a ia x ix E El : Binary64}, Fin64 a → Fin64 ia → Fin64 x → |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400 → Fin64 ix → val ix = Model.roundAt fmt (1 / val x) → val x ≤ 2 ^ 600 → R (val a) (val x) →
    ENear E El (val a * phi (val x / val a)) → val E ≤ 760 → Fac true (val a) (val x) E El (fracR b T a ia x ix).1 (fracR b T a ia x ix).2

/-- **The fraction for `x ≥ 4a`.** -/
theorem fracC_fac (b : Bool) {C : AC} (HC : C.On) (h4 : C.cH = 4) {T : FProg} {B : Sb} (HS : SAt T.σ T.τ C B)
    (hB : B.a = 0 ∧ B.b = 1 ∧ B.D = 2) {f h lo u : ℕ} (HQ : QC T C.c1 C.c2 f) (C1 : FCert C.c (T.os b) T.co (T.i b) (T.j b) B (2 ^ 256) f h lo u) (l0 : 2500 ≤ lo)
    (n1 : 100 * h ≤ 496 * lo) {a ia x ix E El : Binary64} {t : ℝ} (fa : Fin64 a) (fi : Fin64 ia) (fx : Fin64 x) (a1 : 1 ≤ val a) (a2 : val a ≤ 2 ^ 498)
    (ht : |t| ≤ 2) (hu' : 1 / val a = (C.A + C.B * t) / 2 ^ C.i) (hi : |val ia * val a - 1| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 400) (fix : Fin64 ix) (hx : val ix = Model.roundAt fmt (1 / val x))
    (x1 : 4 * val a ≤ val x) (x2 : val x ≤ 2 ^ 600) (HE : ENear E El (val a * phi (val x / val a))) (hE : val E ≤ 760) :
    Fac true (val a) (val x) E El (fracR b T a ia x ix).1 (fracR b T a ia x ix).2 := by
  obtain ⟨hI, hJ⟩ := HC.near a1 ht hu'
  obtain ⟨s4, s1, hs⟩ := HS.at ht hu'
  have hN := HC.ok.frac hI hJ (x := val x) (by rw [h4]; exact_mod_cast x1)
  have hr' : (100 : ℝ) * h ≤ 496 * lo := by exact_mod_cast n1
  exact frac_fac b (C := C) (B := B) (ρ := 496 / 100) ⟨HS.fσ, HS.fτ, ht, s4, s1, hs, HS.gs.1, HS.gs.2.1, HS.gs.2.2.1⟩ (by rw [h4]; exact yC b HQ hB fa fx a1 a2 x1 x2) C1 fa fi a1 hi fx fix hx x1 HE hE
    l0 hN (by norm_num) (by linarith only [hr']) le_rfl

end Mathri.Special.GammaIncInv.F64
