/-
The sum of the series of the logarithmic form in pairs (`g_ok`): `1 + g` against `jr`, and stepping through the bindings of a program (`pr_bd`, `sg_bd`).
-/
module

public import Mathri.Special.BetaincInv.F64.SerSum
public import Mathri.Special.BetaincInv.LogR
public import Mathri.Special.BetaincReg.F64.DW
import Mathri.Special.BetaincInv.LogForm
import Mathri.Special.BetaincReg.F64.DWAny
import Mathri.Special.BetaincReg.F64.DWDiv
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.BetaincReg Mathri.Special.BetaincReg.F64 Mathri.Special.GammaInc.F64 Mathri.Special.BetaincInv

/-- A binding of a pair. -/
theorem pr_bd {β : Type} {P : β → Prop} {F : Binary64 → Binary64 → β} {p : Pair} (h : ∀ x y, p = (x, y) → P (F x y)) :
    P (bnd (tP p).1 fun x => bnd (tP p).2.1 fun y => F x y) := h _ _ rfl

/-- A binding of two results. -/
theorem tr_bd {β : Type} {P : β → Prop} {F : Binary64 → Binary64 → β} {p : Binary64 × Binary64 × Unit} (h : ∀ x y, p = (x, y, ()) → P (F x y)) :
    P (bnd p.1 fun x => bnd p.2.1 fun y => F x y) := h _ _ rfl

/-- A binding. -/
theorem sg_bd {α β : Type} {P : β → Prop} {F : α → β} {v : α} (h : ∀ x, x = v → P (F x)) : P (bnd v F) := h _ rfl

/-- `Da` through a chain: the exact value of the pair instead of what it is near. -/
theorem Da.ex {E : ℝ} {p : Pair} {X : ℝ} (h : Da E p X) : ∃ V, Dw 0 p V ∧ |V - X| ≤ E := ⟨_, Da.self h, h.err⟩

private theorem prod_near {A B X Y E F M N : ℝ} (hA : |A - X| ≤ E) (hB : |B - Y| ≤ F) (hX : |X| ≤ M) (hY : |B| ≤ N) : |A * B - X * Y| ≤ E * N + M * F := by
  rw [show A * B - X * Y = (A - X) * B + X * (B - Y) by ring]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
  · exact mul_le_mul hA hY (abs_nonneg _) ((abs_nonneg _).trans hA)
  · exact mul_le_mul hX hB (abs_nonneg _) ((abs_nonneg _).trans hX)

private theorem one_div {f : Bool} {o z : Binary64} {q : Pair} {Y : ℝ} (fo : Fin64 o) (vo : val o = 1) (fz : Fin64 z) (vz : val z = 0) (hq : Dw 0 q Y) (h1 : 1 ≤ Y) (h2 : Y ≤ 8) :
    Da (1 / 2 ^ 96) (pDivN f (o, z) q) (1 / Y) := by
  have o' := (Dw.single fo fz vz).1
  rw [vo] at o'
  have Y0 : 0 < Y := by linarith only [h1]
  have i : 1 / Y ≤ 1 := by rw [div_le_one Y0]; exact h1
  have b : (1 : ℝ) ≤ 2 ^ 890 := one_le_pow₀ (by norm_num)
  have g := pDivN_any f o' hq (M := 8) (by norm_num) (by norm_num) (by rw [abs_of_pos Y0]; exact le_trans (by norm_num) h1) (by rw [abs_of_pos Y0]; exact h2)
    (by rw [abs_of_pos (by positivity)]; linarith only [i]) (by rw [abs_one]; exact b)
  rw [abs_of_pos Y0, abs_of_pos (by positivity : 0 < 1 / Y)] at g
  refine Da.mono g ?_
  have : (8 : ℝ) / 2 ^ 870 / Y ≤ 8 / 2 ^ 870 := div_le_self (by positivity) h1
  linarith only [this, i, show (8 : ℝ) / 2 ^ 870 ≤ 1 / 2 ^ 100 by norm_num]

/-- **The sum in pairs**, `(1 - b) x (1/(1 + a) + (2 - b) x (1/(4 + 2 a) + T))` for a double `T`, times `a`. -/
theorem g_ok (f : Bool) {a b x T one z two' four : Binary64} (fa : Fin64 a) (fb : Fin64 b) (fx : Fin64 x) (fT : Fin64 T) (f1 : Fin64 one) (v1 : val one = 1) (fz : Fin64 z)
    (vz : val z = 0) (f2 : Fin64 two') (v2 : val two' = 2) (f4 : Fin64 four) (v4 : val four = 4) (a0 : 0 < val a) (a1 : val a ≤ 1) (b0 : 0 < val b) (b1 : val b ≤ 2 ^ 300)
    (x0 : 0 < val x) (x1 : val x ≤ 1 / 2) (bx : val b * val x ≤ 1 + 1 / 2 ^ 20) (hT : |val T| ≤ 1 / 3) {i j s t h o g d k m n : Pair}
    (ei : i = pDivN f (one, z) (t2s four (a + a))) (ej : j = pAd2 i (T, z)) (es : s = t2s two' (-b)) (et : t = pMulD f s x) (eh : h = pMul f t j)
    (eo : o = t2s one (-b)) (eg : g = pMulD f o x) (ed : d = pDivN f (one, z) (t2s one a)) (ek : k = pAd2 d h) (em : m = pMul f g k) (en : n = pMulD f m a) :
    ∃ N, Dw 0 n N ∧ |N - val a * ((1 - val b) * val x * (1 / (1 + val a) + (2 - val b) * val x * (1 / (4 + 2 * val a) + val T)))| ≤ val a * (1 / 2 ^ 80) + 1 / 2 ^ 860 := by
  have bx0 := mul_pos b0 x0
  have n1 : (1 : ℝ) / 2 ^ 870 ≤ 1 / 2 ^ 130 := by norm_num
  have big : (2 : ℝ) ^ 300 ≤ 2 ^ 900 ∧ (2 : ℝ) ^ 301 ≤ 2 ^ 870 ∧ (8 : ℝ) ≤ 2 ^ 899 ∧ (4 : ℝ) ≤ 2 ^ 900 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
  -- a + a
  obtain ⟨g1, h1, -⟩ := op_add fa fa (by rw [abs_of_pos (by linarith only [a0])]; exact (show _ ≤ (2 : ℝ) by linarith only [a1]).trans (by norm_num))
  have aa : val (a + a) = 2 * val a := by
    rw [h1, show val a + val a = val a * 2 ^ (1 : ℤ) by norm_num; ring]
    refine (roundAt_of_onGrid ?_).trans (by norm_num; ring)
    obtain ⟨m, e, q1, q2, q3⟩ := onGrid_val fa
    exact ⟨m, e + 1, by rw [q1, mul_assoc, ← zpow_add₀ (by norm_num)], q2, by omega⟩
  have u := (Dw.two f4 g1 (by rw [v4, abs_of_pos (by norm_num)]; exact big.2.2.2) (by rw [aa, abs_of_pos (by linarith only [a0])]; linarith only [a1, big.2.2.2])).1
  rw [v4, aa] at u
  have ii : 0 < 1 / (4 + 2 * val a) ∧ 1 / (4 + 2 * val a) ≤ 1 / 4 := ⟨by positivity, one_div_le_one_div_of_le (by norm_num) (by linarith only [a0])⟩
  have i' : Da (1 / 2 ^ 96) i (1 / (4 + 2 * val a)) := by rw [ei]; exact one_div f1 v1 fz vz u (by linarith only [a0]) (by linarith only [a1])
  have Tp := (Dw.single fT fz vz).1
  rw [Dw, zero_div, zero_mul] at Tp
  have j' := (Da.add i' Tp (by rw [abs_of_pos ii.1]; linarith only [ii.2, big.2.2.1]) (by linarith only [hT, big.2.2.1])).1
  rw [← ej, abs_of_pos ii.1] at j'
  obtain ⟨J, dJ, hJ⟩ := Da.ex j'
  have hJ : |J - (1 / (4 + 2 * val a) + val T)| ≤ 1 / 2 ^ 95 := hJ.trans (by linarith only [ii.2, hT])
  have J0 : |1 / (4 + 2 * val a) + val T| ≤ 7 / 12 := (abs_add_le _ _).trans (by rw [abs_of_pos ii.1]; linarith only [ii.2, hT])
  have J1 : |J| ≤ 6 / 10 := by have := abs_sub_abs_le_abs_sub J (1 / (4 + 2 * val a) + val T); linarith only [this, hJ, J0]
  -- (2 - b) x and (1 - b) x
  have cf : ∀ {c : Binary64} {C : ℝ}, Fin64 c → val c = C → 1 ≤ C → C ≤ 2 → Da (1 / 2 ^ 97) (pMulD f (t2s c (-b)) x) ((C - val b) * val x) ∧ |(C - val b) * val x| ≤ 1 + 1 / 2 ^ 20 :=
    fun {c C} fc vc C1 C2 => by
      have nb := val_neg fb
      have w := (Dw.two fc (neg_fin fb) (by rw [vc, abs_of_pos (by linarith only [C1])]; linarith only [C2, big.2.2.2])
        (by rw [nb, abs_neg, abs_of_pos b0]; exact b1.trans big.1)).1
      rw [vc, nb, ← sub_eq_add_neg] at w
      have cb : |C - val b| ≤ 2 ^ 301 := abs_le.2 ⟨by linarith only [b1, C1], by linarith only [b0, C2, show (2 : ℝ) ≤ 2 ^ 301 by norm_num]⟩
      have B : |(C - val b) * val x| ≤ 1 + 1 / 2 ^ 20 := by
        have := mul_le_mul_of_nonneg_right C2 x0.le
        have := mul_nonneg (by linarith only [C1] : 0 ≤ C) x0.le
        exact abs_le.2 ⟨by linarith only [bx, this], by linarith only [‹C * val x ≤ 2 * val x›, x1, bx0]⟩
      have := pMulD_wide f w fx (M := 2 ^ 301) (by norm_num) (by norm_num) cb (by rw [abs_of_pos x0]; linarith only [x1, show (1 : ℝ) ≤ 2 ^ 301 by norm_num])
        (B.trans (by norm_num))
      refine ⟨Da.mono this ?_, B⟩
      linarith only [B, show (2 : ℝ) ^ 301 / 2 ^ 870 ≤ 1 / 2 ^ 200 by norm_num]
  obtain ⟨t', t1⟩ := cf f2 v2 (by norm_num) le_rfl
  rw [← es, ← et] at t'
  obtain ⟨g', g2⟩ := cf f1 v1 le_rfl (by norm_num)
  rw [← eo, ← eg] at g'
  obtain ⟨U, dU, hU⟩ := Da.ex t'
  obtain ⟨V, dV, hV⟩ := Da.ex g'
  have U1 : |U| ≤ 11 / 10 := by have := abs_sub_abs_le_abs_sub U ((2 - val b) * val x); linarith only [this, hU, t1]
  have V1 : |V| ≤ 11 / 10 := by have := abs_sub_abs_le_abs_sub V ((1 - val b) * val x); linarith only [this, hV, g2]
  have h' := pMul_any f dU dJ (M := 2) (by norm_num) (by norm_num) (by linarith only [U1]) (by linarith only [J1])
  rw [← eh] at h'
  obtain ⟨W, dW, hW⟩ := Da.ex h'
  have UJ : |U * J| ≤ 66 / 100 := by rw [abs_mul]; exact (mul_le_mul U1 J1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hW2 : |W - (2 - val b) * val x * (1 / (4 + 2 * val a) + val T)| ≤ 1 / 2 ^ 93 := by
    have p := prod_near hU hJ t1 J1
    have := abs_sub_le W (U * J) ((2 - val b) * val x * (1 / (4 + 2 * val a) + val T))
    linarith only [this, p, hW, UJ, n1]
  have W1 : |(2 - val b) * val x * (1 / (4 + 2 * val a) + val T)| ≤ 6 / 10 := by
    rw [abs_mul]; exact (mul_le_mul t1 J0 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  -- 1/(1 + a) + ..
  have q := (Dw.two f1 fa (by rw [v1, abs_one]; linarith only [big.2.2.2]) (by rw [abs_of_pos a0]; linarith only [a1, big.2.2.2])).1
  rw [v1] at q
  have d' : Da (1 / 2 ^ 96) d (1 / (1 + val a)) := by rw [ed]; exact one_div f1 v1 fz vz q (by linarith only [a0]) (by linarith only [a1])
  have dd : 0 < 1 / (1 + val a) ∧ 1 / (1 + val a) ≤ 1 := ⟨by positivity, by rw [div_le_one (by linarith only [a0])]; linarith only [a0]⟩
  rw [Dw, zero_div, zero_mul] at dW
  have W2 : |W| ≤ 7 / 10 := by have := abs_sub_abs_le_abs_sub W ((2 - val b) * val x * (1 / (4 + 2 * val a) + val T)); linarith only [this, hW2, W1]
  have k' := (Da.add d' dW (by rw [abs_of_pos dd.1]; linarith only [dd.2, big.2.2.1]) (by linarith only [W2, big.2.2.1])).1
  rw [← ek, abs_of_pos dd.1] at k'
  obtain ⟨K, dK, hK⟩ := Da.ex k'
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = 1 / (1 + val a) + (2 - val b) * val x * (1 / (4 + 2 * val a) + val T) := ⟨_, rfl⟩
  have hK2 : |K - Z| ≤ 1 / 2 ^ 92 := by
    have := abs_add_le (K - (1 / (1 + val a) + W)) (W - (2 - val b) * val x * (1 / (4 + 2 * val a) + val T))
    rw [show K - (1 / (1 + val a) + W) + (W - (2 - val b) * val x * (1 / (4 + 2 * val a) + val T)) = K - Z by rw [hZ]; ring] at this
    linarith only [this, hK, hW2, dd.2, W2]
  have Z1 : |Z| ≤ 16 / 10 := by rw [hZ]; exact (abs_add_le _ _).trans (by rw [abs_of_pos dd.1]; linarith only [dd.2, W1])
  have K1 : |K| ≤ 17 / 10 := by have := abs_sub_abs_le_abs_sub K Z; linarith only [this, hK2, Z1]
  have m' := pMul_any f dV dK (M := 2) (by norm_num) (by norm_num) (by linarith only [V1]) (by linarith only [K1])
  rw [← em] at m'
  obtain ⟨M, dM, hM⟩ := Da.ex m'
  have VK : |V * K| ≤ 187 / 100 := by rw [abs_mul]; exact (mul_le_mul V1 K1 (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hM2 : |M - (1 - val b) * val x * Z| ≤ 1 / 2 ^ 90 := by
    have p := prod_near hV hK2 g2 K1
    have := abs_sub_le M (V * K) ((1 - val b) * val x * Z)
    linarith only [this, p, hM, VK, n1]
  have M1 : |M| ≤ 2 := by have := abs_sub_abs_le_abs_sub M (V * K); linarith only [this, hM, VK, n1]
  have n' := pMulD_any f dM fa (M := 2) (by norm_num) (by norm_num) M1 (by rw [abs_of_pos a0]; linarith only [a1])
  rw [← en] at n'
  obtain ⟨N, dN, hN⟩ := Da.ex n'
  refine ⟨N, dN, ?_⟩
  rw [← hZ]
  have Ma : |M * val a| ≤ 2 * val a := by rw [abs_mul, abs_of_pos a0]; exact mul_le_mul_of_nonneg_right M1 a0.le
  have := abs_add_le (N - M * val a) ((M - (1 - val b) * val x * Z) * val a)
  rw [show N - M * val a + (M - (1 - val b) * val x * Z) * val a = N - val a * ((1 - val b) * val x * Z) by ring, abs_mul (M - _), abs_of_pos a0] at this
  have := mul_le_mul_of_nonneg_right hM2 a0.le
  linarith only [this, ‹|N - val a * ((1 - val b) * val x * Z)| ≤ _›, hN, Ma, a0, show (2 : ℝ) / 2 ^ 870 ≤ 1 / 2 ^ 860 by norm_num]

end Mathri.Special.BetaincInv.F64
