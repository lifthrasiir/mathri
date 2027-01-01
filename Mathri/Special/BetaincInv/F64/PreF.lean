/-
What the logarithmic form takes from the target alone (`pre_ok`): `log2(v ∏(1 + a/(b+i)))/a - L` and `l`.
-/
module

public import Mathri.Special.BetaincInv.F64.VpF2
import Mathri.Special.BetaincInv.F64.LgpR
import Mathri.Special.BetaincInv.F64.LresF
import Mathri.Special.BetaincInv.F64.Pow2
import Mathri.Special.BetaincReg.F64.LnF
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.BetaincReg.F64.DWDiv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv

/-- **The logarithm** of `X`, from `X - 1` or `X` itself. -/
theorem lgx_ok (f tb : Bool) {a κ X : ℝ} {h0 h1 T0 T1 : Binary64} (a0 : 0 < a) (a1 : a ≤ 1) (κ0 : 0 ≤ κ) (κa : κ * a ≤ 1) (hv : VpOk a κ X (s300 tb) (h0, h1, T0, T1, ())) :
    Da ((1 / 2 ^ 64 + 1 / 2 ^ 80) * |Real.logb 2 X| + a * (3 / 2 ^ 154 * κ + 1 / 2 ^ 59) + 1 / 2 ^ 840) ((lgpT f h0 h1 tb T0 T1).1, (lgpT f h0 h1 tb T0 T1).2.1) (Real.logb 2 X) ∧
      |Real.logb 2 X| ≤ 1200 := by
  obtain ⟨⟨H, dH, H1, H2⟩, dT, nT, X0, X9, rT⟩ := hv
  simp only at dH dT nT
  have L0 := Mathri.Real.log2_pos
  have L2 := Mathri.Real.log2_gt
  have L1 := Mathri.Real.log2_lt
  obtain ⟨g, g2⟩ := lg300_spec f tb dT nT X0 rT (by norm_num)
  refine ⟨?_, g2⟩
  have t900 : (if tb = true then (900 : ℝ) else 0) ≤ 900 := by split_ifs <;> norm_num
  have lx0 := abs_nonneg (Real.logb 2 X)
  have hd : |val h0 - H| ≤ 1 / 2 ^ 49 * |H| := by
    have e := dH.err; have sh := dH.sh
    rw [zero_div, zero_mul] at e
    simp only at e sh
    have t1 := abs_sub_abs_le_abs_sub (val h0) (H - val h1)
    have t2 := abs_sub H (val h1)
    rw [show val h0 - (H - val h1) = val h0 + val h1 - H by ring] at t1
    have t3 := abs_sub (val h0 + val h1 - H) (val h1)
    rw [show val h0 + val h1 - H - val h1 = val h0 - H by ring] at t3
    linarith only [t1, t2, t3, e, sh, abs_nonneg H]
  have aκ : 0 ≤ a * (3 / 2 ^ 154 * κ + 1 / 2 ^ 59) := by positivity
  rcases le_or_gt (val h0) (-(1 / 2)) with c | c
  · -- the number itself
    rw [lgp_far f tb dH.fh c]
    refine Da.mono g ?_
    have X1 : X ≤ 51 / 100 := by
      have hd' := abs_le.1 hd
      have H1' := abs_le.1 H1
      rcases abs_cases H with ⟨h, k⟩ | ⟨h, k⟩
      · rw [h] at hd'; linarith only [hd'.1, c, k]
      · rw [h] at hd'
        rcases abs_cases (X - 1) with ⟨h', k'⟩ | ⟨h', k'⟩ <;> rw [h'] at H1' <;> linarith only [hd'.1, hd'.2, H1'.1, H1'.2, c, k, k', X0]
    have l9 : 6 / 10 ≤ |Real.logb 2 X| := by
      have l := Real.log_le_sub_one_of_pos X0
      rw [Real.logb, abs_div, abs_of_pos L0, le_div_iff₀ L0, abs_of_neg (by linarith only [l, X1])]
      linarith only [l, X1, L1]
    linarith only [t900, l9, aκ, show (0 : ℝ) < 1 / 2 ^ 840 by positivity]
  · have X1 : 49 / 100 ≤ X := by
      have hd' := abs_le.1 hd
      have H1' := abs_le.1 H1
      rcases abs_cases H with ⟨h, k⟩ | ⟨h, k⟩ <;> rw [h] at hd' <;>
        rcases abs_cases (X - 1) with ⟨h', k'⟩ | ⟨h', k'⟩ <;> rw [h'] at H1' <;> linarith only [hd'.1, hd'.2, H1'.1, H1'.2, c, k, k', X0]
    have Hη := H2 (by linarith only [X1])
    obtain ⟨z, hz⟩ : ∃ z, z = |Real.log X| := ⟨_, rfl⟩
    have z2 : z = |Real.logb 2 X| * Real.log 2 := by rw [hz, Real.logb, abs_div, abs_of_pos L0, div_mul_cancel₀ _ L0.ne']
    have z0 : 0 ≤ z := by rw [hz]; positivity
    obtain ⟨η, hη⟩ : ∃ η, η = a * (1 / 2 ^ 153 * κ + 1 / 2 ^ 60) + 1 / 2 ^ 84 * z := ⟨_, rfl⟩
    have η0 : 0 ≤ η := by rw [hη]; positivity
    have η1 : η ≤ 1 / 2 ^ 50 := by
      have : a * (1 / 2 ^ 153 * κ + 1 / 2 ^ 60) = 1 / 2 ^ 153 * (κ * a) + 1 / 2 ^ 60 * a := by ring
      have : z ≤ 1200 := by rw [z2]; exact (mul_le_mul g2 (show Real.log 2 ≤ 1 by linarith only [L1]) L0.le (by norm_num)).trans (by norm_num)
      rw [hη]; linarith only [‹a * _ = _›, this, κa, a1]
    have Hη' : |H - (X - 1)| ≤ X * η := by
      refine Hη.trans (le_of_eq ?_)
      rw [← hz, hη]; field_simp
    have r1 : |(1 + H) / X - 1| ≤ η := by
      rw [show (1 + H) / X - 1 = (H - (X - 1)) / X by field_simp; ring, abs_div, abs_of_pos X0, div_le_iff₀ X0]
      linarith only [Hη']
    have ln := log_near (B := 1) (by norm_num) r1 (η1.trans (by norm_num))
    have H0 : 0 < 1 + H := by
      have := (abs_le.1 Hη').1; have := mul_le_mul_of_nonneg_left η1 X0.le; linarith only [this, ‹-(X * η) ≤ _›, X0]
    rw [Real.log_one, sub_zero, div_one, Real.log_div H0.ne' X0.ne'] at ln
    have lb : |Real.logb 2 (1 + H) - Real.logb 2 X| ≤ 145 / 100 * η := by
      rw [Real.logb, Real.logb, ← sub_div, abs_div, abs_of_pos L0, div_le_iff₀ L0]
      have := mul_le_mul_of_nonneg_left L2.le η0
      linarith only [ln, this, η0]
    have H8 : H ≤ 2 ^ 880 := by
      have := (abs_le.1 Hη').2
      have := mul_le_mul_of_nonneg_left η1 X0.le
      linarith only [this, ‹H - (X - 1) ≤ X * η›, X9, X0, show (2 : ℝ) ^ 400 * 2 ≤ 2 ^ 880 by norm_num]
    have n := lgp_near f tb (Th := T0) (Tl := T1) dH c H8
    refine Da.mono (n.to lb) ?_
    have lb2 := abs_sub_abs_le_abs_sub (Real.logb 2 (1 + H)) (Real.logb 2 X)
    have z3 : z ≤ |Real.logb 2 X| := by rw [z2]; exact mul_le_of_le_one_right lx0 (by linarith only [L1])
    have k0 : 0 ≤ a * (1 / 2 ^ 153 * κ) := by positivity
    linarith only [lb, lb2, hη, z3, k0, a0, lx0, show (1 : ℝ) / 2 ^ 850 ≤ 1 / 2 ^ 840 by norm_num]

/-- What `preT` gives: `q - L` and `l`, for the shift `n` of `b`. -/
def PrOk (a b P : ℝ) (r : Binary64 × Binary64 × Binary64 × Binary64 × Unit) : Prop :=
  ∃ n : ℕ, 8 ≤ b + n ∧ n ≤ 8 ∧
    |Real.logb 2 (P * prS a b n)| ≤ 1200 ∧
    Da (17 / 10 / 2 ^ 53 + 1 / 2 ^ 58 + 1 / 2 ^ 152 * (1 / (a + b)) + (1 / 2 ^ 64 + 1 / 2 ^ 78) * |Real.logb 2 (P * prS a b n) / a|) (r.1, r.2.1)
      (Real.logb 2 (P * prS a b n) / a - smL (b + n) a) ∧
    |smL (b + n) a| ≤ 4 ∧ Dw 16 (r.2.2.1, r.2.2.2.1) (b + n + (a - 1) / 2) ∧ Nm (r.2.2.1, r.2.2.2.1)

/-- The quotient, the constant and their difference. -/
private theorem qr_ok (f : Bool) {a z : Binary64} {K q R : Pair} {L0 L1 : Binary64} {LX E S EL κ : ℝ} (fa : Fin64 a) (fz : Fin64 z) (vz : val z = 0) (a0 : 1 / 2 ^ 330 ≤ val a) (a1 : val a ≤ 1)
    (hK : Da E K LX) (LX1 : |LX| ≤ 1200) (hE : E = (1 / 2 ^ 64 + 1 / 2 ^ 80) * |LX| + val a * (3 / 2 ^ 154 * κ + 1 / 2 ^ 59) + 1 / 2 ^ 840) (κ0 : 0 ≤ κ) (κa : κ * val a ≤ 1)
    (hL : Da EL (L0, L1) S) (S4 : |S| ≤ 4) (EL1 : EL ≤ 1) (eq : pDivN f K (a, z) = q) (eR : pAd2 q (-L0, -L1) = R) :
    Da (EL + 1 / 2 ^ 58 + 1 / 2 ^ 152 * κ + (1 / 2 ^ 64 + 1 / 2 ^ 78) * |LX / val a|) R (LX / val a - S) := by
  have A0 : 0 < val a := lt_of_lt_of_le (by positivity) a0
  obtain ⟨g, dK, hg⟩ := Da.ex hK
  obtain ⟨dA, -⟩ := Dw.single fa fz vz
  have lx0 := abs_nonneg LX
  have aκ : val a * (3 / 2 ^ 154 * κ + 1 / 2 ^ 59) ≤ 1 := by
    rw [show val a * (3 / 2 ^ 154 * κ + 1 / 2 ^ 59) = 3 / 2 ^ 154 * (κ * val a) + 1 / 2 ^ 59 * val a by ring]; linarith only [κa, a1]
  have E1 : E ≤ 2 := by rw [hE]; linarith only [LX1, aκ, show (1 : ℝ) / 2 ^ 840 ≤ 1 / 2 by norm_num]
  have g1 : |g| ≤ 1202 := by have := abs_sub_abs_le_abs_sub g LX; linarith only [this, hg, LX1, E1]
  have ia : 1 / val a ≤ 2 ^ 330 := by rw [div_le_iff₀ A0]; have := mul_le_mul_of_nonneg_left a0 (by positivity : (0 : ℝ) ≤ 2 ^ 330); refine le_trans (by norm_num) this
  have ia0 : 0 < 1 / val a := by positivity
  have aq : ∀ x : ℝ, |x / val a| = |x| * (1 / val a) := fun x => by rw [abs_div, abs_of_pos A0]; ring
  have Q := pDivN_any f dK dA (M := 2 ^ 341) (one_le_pow₀ (by norm_num)) (pow_le_pow_right₀ (by norm_num) (by norm_num)) (by rw [abs_of_pos A0]; exact le_trans (by norm_num) a0)
    (by rw [abs_of_pos A0]; exact a1.trans (by norm_num)) (by rw [aq]; exact (mul_le_mul g1 ia ia0.le (by norm_num)).trans (by norm_num)) (g1.trans (by norm_num))
  rw [eq, abs_of_pos A0] at Q
  have t1 : (2 : ℝ) ^ 341 / 2 ^ 870 / val a ≤ 1 / 2 ^ 190 := by
    rw [div_eq_mul_one_div _ (val a)]; exact (mul_le_mul_of_nonneg_left ia (by positivity)).trans (by norm_num)
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, Λ = |LX / val a| := ⟨_, rfl⟩
  have Λ0 : 0 ≤ Λ := by rw [hΛ]; positivity
  have h2 : |g / val a - LX / val a| ≤ (1 / 2 ^ 64 + 1 / 2 ^ 80) * Λ + (3 / 2 ^ 154 * κ + 1 / 2 ^ 59) + 1 / 2 ^ 190 := by
    rw [← sub_div, aq]
    refine (mul_le_mul_of_nonneg_right hg ia0.le).trans ?_
    have t2 : 1 / 2 ^ 840 * (1 / val a) ≤ 1 / 2 ^ 190 := (mul_le_mul_of_nonneg_left ia (by positivity)).trans (by norm_num)
    rw [hE, hΛ, aq, show ((1 / 2 ^ 64 + 1 / 2 ^ 80) * |LX| + val a * (3 / 2 ^ 154 * κ + 1 / 2 ^ 59) + 1 / 2 ^ 840) * (1 / val a) =
      (1 / 2 ^ 64 + 1 / 2 ^ 80) * (|LX| * (1 / val a)) + (3 / 2 ^ 154 * κ + 1 / 2 ^ 59) + 1 / 2 ^ 840 * (1 / val a) by field_simp]
    linarith only [t2]
  have κb : 3 / 2 ^ 154 * κ ≤ 2 ^ 331 := by
    have h := mul_le_mul_of_nonneg_right κa ia0.le
    rw [mul_assoc, mul_one_div_cancel A0.ne', mul_one, one_mul] at h
    linarith only [h, ia, show (2 : ℝ) ^ 331 = 2 * 2 ^ 330 by norm_num, show (0 : ℝ) < 2 ^ 330 by positivity]
  have h3 := abs_sub_abs_le_abs_sub (g / val a) (LX / val a)
  rw [← hΛ] at h3
  have q1 := Q.to h2
  have Λb : Λ ≤ 2 ^ 341 := by rw [hΛ, aq]; exact (mul_le_mul LX1 ia ia0.le (by norm_num)).trans (by norm_num)
  have q2 : Da ((1 / 2 ^ 64 + 1 / 2 ^ 79) * Λ + 7 / 2 ^ 155 * κ + 101 / 100 / 2 ^ 59) q (LX / val a) := Da.mono q1 (by linarith only [h2, h3, t1, Λ0, κ0])
  have big : (2 : ℝ) ^ 341 * 4 ≤ 2 ^ 899 ∧ (2 : ℝ) ^ 331 ≤ 2 ^ 341 ∧ (100 : ℝ) ≤ 2 ^ 341 := by refine ⟨?_, ?_, ?_⟩ <;> norm_num
  have nL := Da.neg hL
  rw [show pNeg (L0, L1) = (-L0, -L1) from rfl] at nL
  have r := (Da.add q2 nL (by rw [← hΛ]; linarith only [Λb, κb, κ0, big, Λ0]) (by rw [abs_neg]; linarith only [S4, EL1, big])).1
  rw [eR, ← hΛ, abs_neg, ← sub_eq_add_neg] at r
  rw [← hΛ]
  refine Da.mono r ?_
  linarith only [Λ0, κ0, S4, EL1, hL.E0]

/-- `l`, and `1/l^2`. -/
private theorem ll_ok {a b e h m : Binary64} {ε : ℝ} (fa : Fin64 a) (fb : Fin64 b) (a0' : 1 / 2 ^ 330 ≤ val a) (a1 : val a ≤ 1) (b0 : 0 ≤ val b) (b1 : val b ≤ 2 ^ 91) (fe : Fin64 e) (ve : val e = ε)
    (e0 : 0 ≤ ε) (e8 : ε ≤ 8) (A8 : 8 ≤ val b + ε) (fh : Fin64 h) (vh : val h = 1 / 2) (fm : Fin64 m) (vm : val m = -(1 / 2)) {A C : Pair} {l0 l1 o : Binary64} (fo : Fin64 o)
    (vo : val o = 1) (hA : t2s b e = A) (hC : t2s (h * a) m = C) (hl : pAd2 A C = (l0, l1)) :
    (Dw 16 (l0, l1) (val b + ε + (val a - 1) / 2) ∧ Nm (l0, l1)) ∧ Fin64 (o / (l0 * l0)) ∧ 0 ≤ val (o / (l0 * l0)) ∧
      |val (o / (l0 * l0)) - 1 / (val b + ε + (val a - 1) / 2) ^ 2| ≤ 1 / 2 ^ 56 := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) a0'
  have big : (2 : ℝ) ^ 91 * 2 ≤ 2 ^ 92 ∧ (8 : ℝ) ≤ 2 ^ 91 ∧ (2 : ℝ) ^ 92 ≤ 2 ^ 899 ∧ (2 : ℝ) ^ 899 ≤ 2 ^ 900 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  have ha : Fin64 (h * a) ∧ val (h * a) = val a / 2 := by
    obtain ⟨g1, g2, -⟩ := op_mul fh fa (by rw [vh, abs_of_pos (by positivity)]; exact (show _ ≤ (1 : ℝ) by linarith only [a1]).trans (one_le_pow₀ (by norm_num)))
    refine ⟨g1, ?_⟩
    rw [g2, vh, show 1 / 2 * val a = val a * 2 ^ (-1 : ℤ) by norm_num; ring]
    refine (roundAt_of_onGrid (grid_shift (onGrid_val fa) ?_)).trans (by norm_num [div_eq_mul_inv])
    rw [abs_of_pos (by positivity)]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_right a0' (by positivity))
  obtain ⟨dA, -⟩ := Dw.two fb fe (by rw [abs_of_nonneg b0]; linarith only [b1, big]) (by rw [ve, abs_of_nonneg e0]; linarith only [e8, big])
  obtain ⟨dC, -⟩ := Dw.two ha.1 fm (by rw [ha.2, abs_of_pos (by positivity)]; linarith only [a1, big]) (by rw [vm, abs_neg, abs_of_pos (by norm_num)]; linarith only [big])
  rw [hA, ve] at dA
  rw [hC, ha.2, vm] at dC
  have x0 : 0 ≤ val b + ε := by linarith only [b0, e0]
  have aC : |val a / 2 + -(1 / 2)| ≤ 1 / 2 := abs_le.2 ⟨by linarith only [a0], by linarith only [a1]⟩
  obtain ⟨d, n⟩ := Da.add dA dC (by rw [abs_of_nonneg x0]; linarith only [b1, e8, big]) (by linarith only [aC, big])
  obtain ⟨l, el⟩ : ∃ l, l = val b + ε + (val a - 1) / 2 := ⟨_, rfl⟩
  have l7 : 15 / 2 ≤ l := by rw [el]; linarith only [A8, a0]
  have l0' : 0 < l := by linarith only [l7]
  have lb : l ≤ 2 ^ 92 := by rw [el]; linarith only [b1, e8, a1, big]
  rw [show val b + ε + (val a / 2 + -(1 / 2)) = l by rw [el]; ring, abs_of_nonneg x0, abs_of_pos l0'] at n
  rw [show val b + ε + (val a / 2 + -(1 / 2)) = l by rw [el]; ring, abs_of_nonneg x0] at d
  rw [hl] at d n
  have dl : Dw 16 (l0, l1) l := Da.mono d (by rw [abs_of_pos l0']; linarith only [aC, el, a0, l7])
  have nm : |val l1| ≤ |val l0| / 2 ^ 53 := n (by linarith only [l0']) (by linarith only [aC, el, a0, l7])
  rw [← el]
  refine ⟨⟨dl, nm⟩, ?_⟩
  have er := dl.err
  rw [abs_of_pos l0'] at er
  simp only at er
  have L0 : 0 ≤ val l0 := by
    by_contra c
    rw [not_le] at c
    rw [abs_of_neg c] at nm
    linarith only [(abs_le.1 er).1, (abs_le.1 nm).2, c, l0']
  rw [abs_of_nonneg L0] at nm
  have er' := abs_le.1 er
  have nm' := abs_le.1 nm
  have hu : val l0 ≤ l * (1 + 101 / 100 / 2 ^ 53) := by linarith only [er'.2, nm'.1, l0']
  have hd : l * (1 - 101 / 100 / 2 ^ 53) ≤ val l0 := by linarith only [er'.1, nm'.2, l0']
  have sq1 := mul_le_mul hu hu L0 (by positivity)
  have sq2 := mul_le_mul hd hd (mul_nonneg l0'.le (by norm_num)) L0
  have ll : 0 < l * l := by positivity
  have ll2 : l * l ≤ 2 ^ 184 := (mul_le_mul lb lb l0'.le (by positivity)).trans (by norm_num)
  have ll7 : 225 / 4 ≤ l * l := le_trans (by norm_num) (mul_le_mul l7 l7 (by norm_num) l0'.le)
  have p0 : 0 ≤ val l0 * val l0 := by positivity
  obtain ⟨s1, -, s3⟩ := op_mul d.fh d.fh (by
    show |val l0 * val l0| ≤ _
    rw [abs_of_nonneg p0]
    linarith only [sq1, ll2, ll, show (2 : ℝ) ^ 184 * 4 ≤ 2 ^ 1000 by norm_num])
  simp only at s1 s3
  rw [abs_of_nonneg p0] at s3
  have s3' := abs_le.1 s3
  have η : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 70 := by norm_num
  obtain ⟨s, hs⟩ : ∃ s, s = val (l0 * l0) := ⟨_, rfl⟩
  rw [← hs] at s3'
  have su : s ≤ l * l * (1 + 304 / 100 / 2 ^ 53) := by linarith only [s3'.2, sq1, ll, ll7, η]
  have sd : l * l * (1 - 304 / 100 / 2 ^ 53) ≤ s := by linarith only [s3'.1, sq2, ll, ll7, η]
  have sp : 0 < s := lt_of_lt_of_le (mul_pos ll (by norm_num)) sd
  have is0 : 0 < 1 / s := by positivity
  have is1 : 1 / s ≤ 1 / (l * l) * (1 + 1 / 2 ^ 50) := by
    rw [div_mul_eq_mul_div, div_le_div_iff₀ sp ll]; linarith only [sd, ll]
  have df : |1 / s - 1 / (l * l)| ≤ 1 / (l * l) * (31 / 10 / 2 ^ 53) := by
    rw [div_sub_div _ _ sp.ne' ll.ne', one_mul, mul_one, abs_div, abs_of_pos (mul_pos sp ll), div_le_iff₀ (mul_pos sp ll),
      show 1 / (l * l) * (31 / 10 / 2 ^ 53) * (s * (l * l)) = 31 / 10 / 2 ^ 53 * s by field_simp]
    exact abs_le.2 ⟨by linarith only [su, sd, ll], by linarith only [su, sd, ll]⟩
  have il : 1 / (l * l) ≤ 4 / 225 := by rw [div_le_iff₀ ll]; linarith only [ll7]
  have il0 : 0 < 1 / (l * l) := by positivity
  have q : val o / val (l0 * l0) = 1 / s := by rw [vo, hs]
  have F := div_fin fo s1 (by rw [← hs]; exact sp.ne') (by rw [q, abs_of_pos is0]; exact (show _ ≤ (1 : ℝ) by linarith only [is1, il]).trans ((one_le_pow₀ (by norm_num)).trans big900))
  have v := div_val s1 F
  rw [q] at v
  have r := rerr (1 / s)
  rw [← v, abs_of_pos is0] at r
  refine ⟨F, ?_, ?_⟩
  · linarith only [(abs_le.1 r).1, is0, show (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 190 by norm_num, show 1 / 2 ^ 185 ≤ 1 / s by
      rw [div_le_div_iff₀ (by positivity) sp]; linarith only [su, ll2, ll, show (2 : ℝ) ^ 185 = 2 * 2 ^ 184 by norm_num]]
  · rw [pow_two]
    have := abs_sub_le (val (o / (l0 * l0))) (1 / s) (1 / (l * l))
    linarith only [this, r, df, is1, il, η, il0]

/-- **What the target gives.** -/
theorem pre_ok (f : Bool) {a b ph pl qh ql : Binary64} {P : ℝ} (fa : Fin64 a) (fb : Fin64 b) (a0 : 1 / 2 ^ 330 ≤ val a) (a1 : val a ≤ 1) (b0 : 1 / 2 ^ 330 ≤ val b)
    (b1 : val b ≤ 2 ^ 91) (ab : 1 / 2 ^ 422 ≤ val a * val b) (mx : 1 / 2 ^ 100 ≤ val a ∨ 1 / 2 ^ 100 ≤ val b) (h : PQ P ph pl qh ql) :
    PrOk (val a) (val b) P (preT f a b ph pl qh ql) := by
  have A0 : 0 < val a := lt_of_lt_of_le (by positivity) a0
  have B0 : 0 < val b := lt_of_lt_of_le (by positivity) b0
  have P0 : 0 < P := lt_of_lt_of_le (by positivity) h.p0
  have κ0 : 0 ≤ 1 / (val a + val b) := by positivity
  have κa : 1 / (val a + val b) * val a ≤ 1 := by rw [one_div, ← div_eq_inv_mul, div_le_one (by positivity)]; linarith only [B0]
  obtain ⟨o1, o2⟩ := one_d
  obtain ⟨z1, z2⟩ := zero_d
  obtain ⟨g1, g2⟩ : Fin64 (d64 0x4020000000000000) ∧ val (d64 0x4020000000000000) = 8 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x4020000000000000) (q := 8) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨y1, y2⟩ : Fin64 (d64 0x3fe0000000000000) ∧ val (d64 0x3fe0000000000000) = 1 / 2 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
  obtain ⟨m1, m2⟩ : Fin64 (d64 0xbfe0000000000000) ∧ val (d64 0xbfe0000000000000) = -(1 / 2) := by
    obtain ⟨f, v⟩ := of_decodes (w := 0xbfe0000000000000) (q := -(1 / 2)) (by decide +kernel); exact ⟨f, by push_cast at v; exact v⟩
  unfold preT
  refine sg_bd fun tb htb => sg_bd fun sc hsc => sg_bd fun sh hsh => sg_bd fun sl hsl => sg_bd fun lo hlo => sg_bd fun nh hnh => sg_bd fun nl hnl =>
    qd_bd fun h0 h1 T0 T1 hh => tr_bd fun k0 k1 hk => pr_bd fun q0 q1 hq => pr_bd fun A0' A1 hA => pr_bd fun c0 c1 hc => pr_bd fun l0 l1 hl => pr_bd fun L0 L1 hL =>
    sg_bd fun nL hnL => sg_bd fun nM hnM => pr_bd fun R0 R1 hR => ?_
  obtain ⟨n, n8, hV, hε⟩ : ∃ n : ℕ, 8 ≤ val b + n ∧ VpOk (val a) (1 / (val a + val b)) (P * prS (val a) (val b) n) (s300 tb) (h0, h1, T0, T1, ()) ∧
      (Fin64 (if lo = true then d64 0x4020000000000000 else d64 0x0) ∧ val (if lo = true then d64 0x4020000000000000 else d64 0x0) = n ∧ n ≤ 8) := by
    cases lo with
    | true =>
      have c := of_decide_eq_true hlo.symm
      rw [lt_iff fb g1, g2] at c
      have V := vp_ok f fa fb a0 a1 b0 c.le ab mx h htb hsc
      rw [← hsh, ← hsl] at V
      simp only [ite_true] at hh ⊢
      rw [hh] at V
      exact ⟨8, by push_cast; linarith only [B0], V, g1, by rw [g2]; norm_num, le_rfl⟩
    | false =>
      have c := of_decide_eq_false hlo.symm
      rw [lt_iff fb g1, g2, not_lt] at c
      simp only [Bool.false_eq_true, ite_false, Prod.mk.injEq] at hh ⊢
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := hh
      have S := sc_ok h htb hsc
      rw [← hsh, ← hsl] at S
      have Q0 : 0 < 1 - P := lt_of_lt_of_le (by positivity) h.q0
      refine ⟨0, by push_cast; linarith only [c], ?_, z1, by rw [z2]; norm_num, by norm_num⟩
      have w := h.symm
      have dw : Dw 0 (qh, ql) (1 - P) := ⟨h.hd.fw, h.gl, by
        have n' : |val ql| ≤ |val qh| / 2 ^ 53 := h.nq
        show |val ql| ≤ |val qh| / 2 ^ 50; linarith only [n', abs_nonneg (val qh)], by show |val qh + val ql - (1 - P)| ≤ _; rw [h.eq, sub_self, abs_zero]; positivity⟩
      have dn := Da.neg dw
      rw [show pNeg (qh, ql) = (-qh, -ql) from rfl, ← hnh, ← hnl] at dn
      simp only [prS, mul_one]
      refine ⟨⟨-(1 - P), Da.mono dn (by rw [zero_div, zero_mul, zero_mul]), ?_, fun _ => ?_⟩, S.dw.mono (by norm_num), S.nm, P0, ?_, S.rg (by norm_num) (by norm_num)⟩
      · rw [show -(1 - P) - (P - 1) = 0 by ring, abs_zero]; positivity
      · rw [show -(1 - P) - (P - 1) = 0 by ring, abs_zero]; positivity
      · exact (show P ≤ 1 by linarith only [Q0]).trans (one_le_pow₀ (by norm_num))
  obtain ⟨e1, e2, e3⟩ := hε
  obtain ⟨K, LX1⟩ := lgx_ok f tb A0 a1 κ0 κa hV
  rw [hk] at K
  obtain ⟨⟨dl, nl⟩, fn, n0, nn⟩ := ll_ok fa fb a0 a1 B0.le b1 e1 e2 (Nat.cast_nonneg n) (by exact_mod_cast e3) n8 y1 y2 m1 m2 o1 o2 hA hc hl
  obtain ⟨Lh, S4⟩ := lnF_spec f n8 fa A0 a1 fn n0 nn
  rw [hL] at Lh
  rw [hnL, hnM] at hR
  exact ⟨n, n8, e3, LX1, qr_ok f fa z1 z2 a0 a1 K LX1 rfl κ0 κa Lh S4 (by norm_num) hq hR, S4, dl, nl⟩

end Mathri.Special.BetaincInv.F64
