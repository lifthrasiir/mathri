/-
Both parameters below 8: `I_x(a, B) = I_x(a+8, B) + D·p`, `p` the sum of 8 terms (`s8V`). The power `x^8` (`x8P_spec`), the sum with
`1 - D·f·x^8` or the small form (`bothW_spec`) and the one with `D·f·x^8` (`bothT_spec`).
-/
module

public import Mathri.Special.BetaincReg.F64.Sum8
public import Mathri.Special.BetaincReg.F64.KerC
public import Mathri.Special.BetaincReg.F64.SerJ
import Mathri.Special.BetaincReg.F64.LnF
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open FloatLib.Numerics Mathri.IR Mathri.F64 Mathri.Special.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem T {a c A C : ℝ} (h1 : |a| ≤ A) (h2 : |c| ≤ C) : |a + c| ≤ A + C := (abs_add_le _ _).trans (add_le_add h1 h2)

private theorem rgP {z : ℝ} (h0 : 1 / 2 ^ 890 ≤ z) (h1 : z ≤ 2 ^ 890) : Rg z := by
  have : 0 < z := lt_of_lt_of_le (by positivity) h0
  exact ⟨by rwa [abs_of_pos this], by rwa [abs_of_pos this]⟩

theorem s8R_ge {a B x : ℝ} (ha : 0 < a) (hB : 0 < B) (h0 : 0 < x) : ∀ i : ℕ, i ≤ 7 → (s8R a B x i).2 ≤ (s8R a B x i).1
  | 0, _ => le_rfl
  | i + 1, hi => by
    have i1 : (i : ℝ) ≤ 6 := by exact_mod_cast (by omega : i ≤ 6)
    have p := (s8R_pos ha hB h0 i (by omega)).1
    have : 0 ≤ (a + B + (6 - i)) * x * (s8R a B x i).1 := mul_nonneg (mul_nonneg (by linarith only [ha, hB, i1]) h0.le) (by linarith only [p])
    rw [s8R]; dsimp only
    have c : (0 : ℝ) ≤ a + (7 - i) := by linarith only [ha, i1]
    have q := s8R_ge ha hB h0 i (by omega)
    linarith only [this, mul_comm (s8R a B x i).2 (a + (7 - i))]

/-- The first of the eight terms alone. -/
theorem s8V_low {a B x : ℝ} (ha : 0 < a) (a8 : a ≤ 8) (hB : 0 < B) (B8 : B ≤ 8) (h0 : 0 < x) : B / 2 ^ 18 ≤ s8V a B x := by
  have q : (s8R a B x 7).2 = (a + 7) * (a + 6) * (a + 5) * (a + 4) * (a + 3) * (a + 2) * (a + 1) := by
    simp only [s8R]; push_cast; ring
  have g := s8R_ge ha hB h0 7 le_rfl
  rw [q] at g
  have c : ∀ j : ℝ, 0 < j → j / (j + 8) * (a + B + j) ≤ a + j := fun j hj => by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith only [hj])]
    linarith only [mul_le_mul_of_nonneg_left B8 hj.le, mul_pos ha (by linarith only [hj] : 0 < j + 8), ha, hj, mul_pos ha hj]
  have pr : 7 / (7 + 8) * (a + B + 7) * (6 / (6 + 8) * (a + B + 6)) * (5 / (5 + 8) * (a + B + 5)) * (4 / (4 + 8) * (a + B + 4)) * (3 / (3 + 8) * (a + B + 3)) *
      (2 / (2 + 8) * (a + B + 2)) * (1 / (1 + 8) * (a + B + 1)) ≤ (a + 7) * (a + 6) * (a + 5) * (a + 4) * (a + 3) * (a + 2) * (a + 1) := by
    have k : ∀ j : ℝ, 0 < j → 0 ≤ j / (j + 8) * (a + B + j) := fun j hj => by positivity
    refine mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (mul_le_mul (c 7 (by norm_num)) (c 6 (by norm_num)) (k 6 (by norm_num)) (by positivity))
      (c 5 (by norm_num))
      (k 5 (by norm_num)) (by positivity)) (c 4 (by norm_num)) (k 4 (by norm_num)) (by positivity)) (c 3 (by norm_num)) (k 3 (by norm_num)) (by positivity))
        (c 2 (by norm_num))
      (k 2 (by norm_num)) (by positivity)) (c 1 (by norm_num)) (k 1 (by norm_num)) (by positivity)
  obtain ⟨Q, hQ⟩ : ∃ Q, Q = (a + B + 7) * (a + B + 6) * (a + B + 5) * (a + B + 4) * (a + B + 3) * (a + B + 2) * (a + B + 1) := ⟨_, rfl⟩
  have Q0 : 0 < Q := by rw [hQ]; positivity
  have r : 1 / 6435 ≤ (s8R a B x 7).1 / Q := by
    rw [le_div_iff₀ Q0]
    refine le_trans (le_of_eq ?_) (pr.trans g)
    rw [hQ]; ring
  have t : B / 16 ≤ B / (a + B) := div_le_div_of_nonneg_left hB.le (by linarith only [ha, hB]) (by linarith only [a8, B8])
  rw [s8V, ← hQ]
  have := mul_le_mul r t (by positivity) ((by norm_num : (0 : ℝ) ≤ 1 / 6435).trans r)
  linarith only [this, hB]

/-! ## `x^8` -/

/-- `x^8`, `x` at least `2^-100`: below that the term it is in is without effect. -/
def x8P (b : Bool) (x : Pair) : Pair :=
  let c := if x.1 < d64 0x39b0000000000000 then (d64 0x39b0000000000000, d64 0) else x
  let s := pMul b c c
  let t := pMul b s s
  pMul b t t

theorem x8P_spec (b : Bool) {x : Pair} {X : ℝ} (hx : Dw 8 x X) (X0 : 0 < X) (X1 : X ≤ 1) :
    ∃ Z, Dw 100 (x8P b x) (Z ^ 8) ∧ 1 / 2 ^ 101 ≤ Z ∧ Z ≤ 1 ∧ (Z = X ∨ X ≤ 1 / 2 ^ 99 ∧ Z ≤ 1 / 2 ^ 99) := by
  obtain ⟨f1, v1⟩ := of_decodes (w := 0x39b0000000000000) (q := 1 / 2 ^ 100) (by decide +kernel)
  push_cast at v1
  obtain ⟨z1, z2⟩ := d64_zero
  have h := (Dw.head hx (by norm_num)).2.2
  rw [abs_of_pos X0] at h
  have h := abs_le.1 h
  have e : (1 : ℝ) / 2 ^ 99 = 4 * (1 / 2 ^ 101) := by norm_num
  have e' : (1 : ℝ) / 2 ^ 100 = 2 * (1 / 2 ^ 101) := by norm_num
  have e0 : (0 : ℝ) < 1 / 2 ^ 101 := by positivity
  obtain ⟨Z, hZ, Z0, Z1, h3⟩ : ∃ Z, Dw 8 (if x.1 < d64 0x39b0000000000000 then (d64 0x39b0000000000000, d64 0) else x) Z ∧ 1 / 2 ^ 101 ≤ Z ∧ Z ≤ 1 ∧
      (Z = X ∨ X ≤ 1 / 2 ^ 99 ∧ Z ≤ 1 / 2 ^ 99) := by
    have lt := lt_iff hx.fh f1
    rw [v1] at lt
    split_ifs with c
    · have c := lt.1 c
      have s := (Dw.single f1 z1 z2).1
      rw [v1] at s
      exact ⟨_, s.mono (by norm_num), by linarith only [e', e0], by norm_num, .inr ⟨by linarith only [h.1, c, e, e', e0, X0], by linarith only [e, e', e0]⟩⟩
    · have c := not_lt.1 fun k => c (lt.2 k)
      exact ⟨X, hx, by linarith only [h.2, c, e', X0], X1, .inl rfl⟩
  have Z' : 0 < Z := lt_of_lt_of_le e0 Z0
  have o : (1 : ℝ) ≤ 2 ^ 890 := one_le_pow₀ (by norm_num)
  have rg : ∀ n : ℕ, n ≤ 8 → Rg (Z ^ n) := fun n hn => by
    refine rgP ?_ ((pow_le_one₀ Z'.le Z1).trans o)
    refine le_trans ?_ (pow_le_pow_left₀ e0.le Z0 n)
    refine le_trans ?_ (pow_le_pow_of_le_one e0.le (by norm_num) hn)
    norm_num
  have p1 := rg 1 (by norm_num)
  rw [pow_one] at p1
  have s2 : Z * Z = Z ^ 2 := by ring
  have s4 : Z ^ 2 * Z ^ 2 = Z ^ 4 := by ring
  have s8 : Z ^ 4 * Z ^ 4 = Z ^ 8 := by ring
  have m1 := (Dw.mul b hZ hZ (by norm_num) (by norm_num) p1 p1 (by rw [s2]; exact rg 2 (by norm_num))).1
  rw [s2] at m1
  have m2 := (Dw.mul b m1 m1 (by norm_num) (by norm_num) (rg 2 (by norm_num)) (rg 2 (by norm_num)) (by rw [s4]; exact rg 4 (by norm_num))).1
  rw [s4] at m2
  have m3 := (Dw.mul b m2 m2 (by norm_num) (by norm_num) (rg 4 (by norm_num)) (rg 4 (by norm_num)) (by rw [s8]; exact rg 8 (by norm_num))).1
  rw [s8] at m3
  exact ⟨Z, m3.mono (by norm_num), Z0, Z1, h3⟩

/-! ## The sums -/

/-- **`w + D·p`**: `w` within `η` of `W`, `D·p` within a smaller error of `G·V`. -/
theorem bothW_spec (b : Bool) {w D p : Pair} {k : BitVec 64} {K : ℤ} {E G V W η ρ B : ℝ} (hk : (k.toNat : ℤ) = K + 2048) (k0 : -1902 ≤ K) (k1 : K ≤ 64) (hw : Da E w W)
    (hE : E ≤ (η / 2 ^ 53 - 1 / 2 ^ 68) * W + 1 / 2 ^ 70 * (G * V * 2 ^ K)) (hD : Da (ρ / 2 ^ 53 * G) D G) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ η - 1 / 2 ^ 10) (η1 : η ≤ 8)
      (G0 : 1 / 2 ^ 19 ≤ G) (G1 : G ≤ 2 ^ 5)
    (hp : Dw (2 ^ 16) p V) (B0 : 1 / 2 ^ 780 ≤ B) (V0 : B / 2 ^ 18 ≤ V) (V1 : V ≤ 2 ^ 42) (W0 : 1 / 2 ^ 855 ≤ W) (W1 : W ≤ 2) :
    Da (η / 2 ^ 53 * (W + G * V * 2 ^ K)) (pAd2 w (scP k (pMul b D p))) (W + G * V * 2 ^ K) := by
  have B' : 0 < B := lt_of_lt_of_le (by positivity) B0
  have V' : 0 < V := lt_of_lt_of_le (by positivity) V0
  have G' : 0 < G := lt_of_lt_of_le (by positivity) G0
  have W' : 0 < W := lt_of_lt_of_le (by positivity) W0
  have K0 : (0 : ℝ) < 2 ^ K := zpow_pos (by norm_num) K
  obtain ⟨m, -⟩ := Da.mulR b (e := ρ / 2 ^ 53) (f := 2 ^ 16 / 2 ^ 100) hD (by have := hp; unfold Dw at this; rwa [abs_of_pos V'] at this) (by positivity) (by positivity)
    (by linarith only [ρ1, η1]) (by norm_num) (le_trans (by norm_num) G0) (G1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
    (by linarith only [V0, B0, (by norm_num : (1 : ℝ) / 2 ^ 840 ≤ 1 / 2 ^ 780 / 2 ^ 18)]) (V1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num)))
  have gv : 0 < G * V := mul_pos G' V'
  have gv1 : G * V ≤ 2 ^ 5 * 2 ^ 42 := mul_le_mul G1 V1 V'.le (by norm_num)
  have m' : |val (pMul b D p).1 + val (pMul b D p).2 - G * V| ≤ (η / 2 ^ 53 - 1 / 2 ^ 68) * (G * V) := by
    refine m.err.trans (mul_le_mul_of_nonneg_right ?_ gv.le)
    have : ρ / 2 ^ 53 * (2 ^ 16 / 2 ^ 100) ≤ 8 / 2 ^ 53 * (2 ^ 16 / 2 ^ 100) := mul_le_mul_of_nonneg_right (by linarith only [ρ1, η1]) (by positivity)
    linarith only [this, ρ1]
  have ms := m.self
  obtain ⟨S, hS⟩ : ∃ S, S = val (pMul b D p).1 + val (pMul b D p).2 := ⟨_, rfl⟩
  rw [← hS] at m' ms
  have c : (η / 2 ^ 53 - 1 / 2 ^ 68) * (G * V) ≤ 1 / 2 ^ 40 * (G * V) := mul_le_mul_of_nonneg_right (by linarith only [η1]) gv.le
  have cW : (η / 2 ^ 53 - 1 / 2 ^ 68) * W ≤ 1 / 2 ^ 40 * W := mul_le_mul_of_nonneg_right (by linarith only [η1]) W'.le
  have a := abs_le.1 (m'.trans c)
  have S0 : 0 < S := by linarith only [a.1, gv]
  have gvK : 0 < G * V * 2 ^ K := mul_pos gv K0
  have gvK1 : G * V * 2 ^ K ≤ 2 ^ 5 * 2 ^ 42 * 2 ^ 64 := by
    refine mul_le_mul gv1 ?_ K0.le (by positivity)
    have := zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2) k1
    exact this.trans (le_of_eq (by norm_num))
  have s := add_sc (E := (η / 2 ^ 53 - 1 / 2 ^ 68) * W + 1 / 2 ^ 70 * (G * V * 2 ^ K)) hk k0 k1 (hw.mono hE) ms (by rw [abs_of_pos S0]; linarith only [a.2, gv1])
    (by rw [abs_of_pos W']; linarith only [cW, W1, gvK1, W', (by norm_num : (1 : ℝ) / 2 ^ 70 * (2 ^ 5 * 2 ^ 42 * 2 ^ 64) + 4 ≤ 2 ^ 60)])
  have SK : 0 < S * 2 ^ K := mul_pos S0 K0
  have t : |S * 2 ^ K - G * V * 2 ^ K| ≤ (η / 2 ^ 53 - 1 / 2 ^ 68) * (G * V) * 2 ^ K := by
    rw [← sub_mul, abs_mul, abs_of_pos K0]; exact mul_le_mul_of_nonneg_right m' K0.le
  refine (Da.to s (Y := W + G * V * 2 ^ K) (F := (η / 2 ^ 53 - 1 / 2 ^ 68) * (G * V) * 2 ^ K) (by rwa [add_sub_add_left_eq_sub])).mono ?_
  rw [abs_of_pos W', abs_of_pos SK]
  have S2 : S * 2 ^ K ≤ 2 * (G * V * 2 ^ K) := by
    have := mul_le_mul_of_nonneg_right (by linarith only [a.2, gv] : S ≤ 2 * (G * V)) K0.le
    linarith only [this]
  linarith only [S2, cW, W0, W', gvK, (by norm_num : (1 : ℝ) / 2 ^ 930 ≤ 1 / 2 ^ 70 * (1 / 2 ^ 855))]

/-- **`D·(p + f·x^8)`**: `f` within `e` of `F`, `Z` for `X` is without effect. -/
theorem bothT_spec (b : Bool) {D p f x8 : Pair} {G V F B X Z ρ e : ℝ} (hD : Da (ρ / 2 ^ 53 * G) D G) (ρ0 : 0 ≤ ρ) (ρ1 : ρ ≤ 2) (G0 : 1 / 2 ^ 19 ≤ G) (G1 : G ≤ 2 ^ 5)
    (hp : Dw (2 ^ 16) p V) (B0 : 1 / 2 ^ 780 ≤ B) (V0 : B / 2 ^ 18 ≤ V) (V1 : V ≤ 2 ^ 42) (hf : Da (e / 2 ^ 53 * F) f F) (e0 : 0 ≤ e) (e1 : e ≤ 8) (F0 : 0 < F)
    (F1 : F ≤ 2 ^ 64 * B) (F2 : F ≤ 2 ^ 70) (hx : Dw 100 x8 (Z ^ 8)) (Z0 : 0 < Z) (Z1 : Z ≤ 1) (X0 : 0 < X) (h : Z = X ∨ X ≤ 1 / 2 ^ 99 ∧ Z ≤ 1 / 2 ^ 99) :
    Da ((ρ + e + 1 / 2 ^ 10) / 2 ^ 53 * (G * (V + F * X ^ 8))) (pMul b D (pAd2 p (pMul b f x8))) (G * (V + F * X ^ 8)) ∧ Nm (pMul b D (pAd2 p (pMul b f x8))) ∧
      Da (((ρ + 1 / 2 ^ 10) * (G * (V + F * X ^ 8)) + e * (G * (F * X ^ 8))) / 2 ^ 53) (pMul b D (pAd2 p (pMul b f x8))) (G * (V + F * X ^ 8)) := by
  have B' : 0 < B := lt_of_lt_of_le (by positivity) B0
  have V' : 0 < V := lt_of_lt_of_le (by positivity) V0
  have ZZ : 0 < Z ^ 8 := by positivity
  have XX : 0 < X ^ 8 := by positivity
  have Z8 : Z ^ 8 ≤ 1 := pow_le_one₀ Z0.le Z1
  -- `f·x^8`
  have fe := hf.err
  have fs := hf.self
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = val f.1 + val f.2 := ⟨_, rfl⟩
  rw [← hφ] at fe fs
  have xe := hx.err
  have xs := hx.self
  obtain ⟨ξ, hξ⟩ : ∃ ξ, ξ = val x8.1 + val x8.2 := ⟨_, rfl⟩
  rw [← hξ, abs_of_pos ZZ] at xe
  rw [← hξ] at xs
  have ce : e / 2 ^ 53 * F ≤ 1 / 2 ^ 50 * F := mul_le_mul_of_nonneg_right (by linarith only [e1]) F0.le
  have fa := abs_le.1 (fe.trans ce)
  have xa := abs_le.1 xe
  have φ0 : 0 < φ := by linarith only [fa.1, F0]
  have ξ0 : 0 < ξ := by linarith only [xa.1, ZZ]
  have ξ1 : ξ ≤ 2 := by linarith only [xa.2, Z8]
  have hm := pMul_any b fs xs (M := 2 + 2 * F) (by linarith only [F0]) (by linarith only [F2, (by norm_num : (2 : ℝ) + 2 * 2 ^ 70 ≤ 2 ^ 100)])
    (by rw [abs_of_pos φ0]; linarith only [fa.2, F0]) (by rw [abs_of_pos ξ0]; linarith only [ξ1, F0])
  rw [abs_of_pos (mul_pos φ0 ξ0)] at hm
  obtain ⟨a, ha⟩ : ∃ a, a = F * Z ^ 8 := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c, c = F * X ^ 8 := ⟨_, rfl⟩
  have a0 : 0 < a := by rw [ha]; positivity
  have c0 : 0 < c := by rw [hc]; positivity
  have aF : a ≤ F := by rw [ha]; exact mul_le_of_le_one_right F0.le Z8
  -- the clamp
  have cl : |a - c| ≤ 1 / 2 ^ 600 * V := by
    rcases h with h | ⟨h1, h2⟩
    · rw [ha, hc, h, sub_self, abs_zero]; positivity
    · have z8 : Z ^ 8 ≤ (1 / 2 ^ 99) ^ 8 := pow_le_pow_left₀ Z0.le h2 8
      have x8 : X ^ 8 ≤ (1 / 2 ^ 99) ^ 8 := pow_le_pow_left₀ X0.le h1 8
      have t : F * (1 / 2 ^ 99) ^ 8 ≤ 1 / 2 ^ 600 * V := by
        refine (mul_le_mul_of_nonneg_right F1 (by positivity)).trans (le_trans ?_ (mul_le_mul_of_nonneg_left V0 (by positivity)))
        have : (2 : ℝ) ^ 64 * (1 / 2 ^ 99) ^ 8 ≤ 1 / 2 ^ 600 / 2 ^ 18 := by norm_num
        have := mul_le_mul_of_nonneg_right this B'.le
        linarith only [this]
      have t1 := mul_le_mul_of_nonneg_left z8 F0.le
      have t2 := mul_le_mul_of_nonneg_left x8 F0.le
      rw [ha, hc, abs_le]; rw [ha] at a0; rw [hc] at c0
      constructor <;> linarith only [t, t1, t2, a0, c0]
  have cl := abs_le.1 cl
  -- the product
  have e2 : |φ * ξ - a| ≤ (e / 2 ^ 53 + 1 / 2 ^ 90) * a := by
    have k1 : |(φ - F) * ξ| ≤ e / 2 ^ 53 * F * ((1 + 100 / 2 ^ 100) * Z ^ 8) := by
      rw [abs_mul, abs_of_pos ξ0]; exact mul_le_mul fe (by linarith only [xa.2]) ξ0.le (by positivity)
    have k2 : |F * (ξ - Z ^ 8)| ≤ F * (100 / 2 ^ 100 * Z ^ 8) := by
      rw [abs_mul, abs_of_pos F0]; exact mul_le_mul_of_nonneg_left xe F0.le
    have := T k1 k2
    rw [show (φ - F) * ξ + F * (ξ - Z ^ 8) = φ * ξ - F * Z ^ 8 by ring, ← ha] at this
    refine this.trans ?_
    rw [show e / 2 ^ 53 * F * ((1 + 100 / 2 ^ 100) * Z ^ 8) + F * (100 / 2 ^ 100 * Z ^ 8) = (e / 2 ^ 53 * (1 + 100 / 2 ^ 100) + 100 / 2 ^ 100) * a by rw [ha]; ring]
    exact mul_le_mul_of_nonneg_right (by linarith only [e1]) a0.le
  have ea : e / 2 ^ 53 * a ≤ 1 / 2 ^ 50 * a := mul_le_mul_of_nonneg_right (by linarith only [e1]) a0.le
  have ec : e / 2 ^ 53 * c ≤ 1 / 2 ^ 50 * c := mul_le_mul_of_nonneg_right (by linarith only [e1]) c0.le
  have eac : e / 2 ^ 53 * a ≤ e / 2 ^ 53 * c + 1 / 2 ^ 650 * V := by
    have k := mul_le_mul_of_nonneg_left (by linarith only [cl.2] : a ≤ c + 1 / 2 ^ 600 * V) (by positivity : 0 ≤ e / 2 ^ 53)
    have k2 := mul_le_mul_of_nonneg_right (by linarith only [e1] : e / 2 ^ 53 ≤ 1 / 2 ^ 50) (by positivity : 0 ≤ 1 / 2 ^ 600 * V)
    linarith only [k, k2]
  have r2 := abs_le.1 e2
  have tn : (2 + 2 * F) / 2 ^ 870 ≤ 1 / 2 ^ 69 * V := by
    rw [div_le_iff₀ (by positivity)]
    have k1 : (1 : ℝ) / 2 ^ 69 * (1 / 2 ^ 780 / 2 ^ 18) * 2 ^ 870 ≥ 4 := by norm_num
    have k2 : (2 : ℝ) * 2 ^ 64 ≤ 1 / 2 * (1 / 2 ^ 69 * (1 / 2 ^ 18) * 2 ^ 870) := by norm_num
    have k3 := mul_le_mul_of_nonneg_right k2 B'.le
    linarith only [k1, k3, F1, V0, B0]
  have y := hm.to e2
  have y' := y.mono (F := e / 2 ^ 53 * c + 1 / 2 ^ 80 * c + 1 / 2 ^ 68 * V) (by linarith only [r2.2, ea, eac, tn, cl.2, c0, V'])
  have y2 := y'.to (Y := c) (F := 1 / 2 ^ 600 * V) (abs_le.2 ⟨by linarith only [cl.1], by linarith only [cl.2]⟩)
  -- the sum
  have hp' : Da (1 / 2 ^ 84 * V) p V := by
    refine Da.mono hp ?_
    rw [abs_of_pos V']; exact mul_le_mul_of_nonneg_right (by norm_num) V'.le
  have cF : c ≤ 2 ^ 71 := by linarith only [cl.1, aF, F2, V1, (by norm_num : (1 : ℝ) / 2 ^ 600 * 2 ^ 42 ≤ 1)]
  have big : (2 : ℝ) ^ 80 ≤ 2 ^ 899 := pow_le_pow_right₀ (by norm_num) (by norm_num)
  obtain ⟨s, -⟩ := Da.add hp' y2 (by rw [abs_of_pos V']; linarith only [V1, big]) (by rw [abs_of_pos c0]; linarith only [V1, big, cF, ec])
  have s' := s.mono (F := (e + 1 / 2 ^ 14) / 2 ^ 53 * (V + c)) (by
    rw [abs_of_pos V', abs_of_pos c0]
    have := mul_nonneg e0 V'.le
    linarith only [ec, this, V', c0])
  have s2 := s.mono (F := (e * (c / (V + c)) + 1 / 2 ^ 14) / 2 ^ 53 * (V + c)) (by
    rw [abs_of_pos V', abs_of_pos c0, show (e * (c / (V + c)) + 1 / 2 ^ 14) / 2 ^ 53 * (V + c) = e / 2 ^ 53 * c + 1 / 2 ^ 14 / 2 ^ 53 * (V + c) by field_simp]
    linarith only [ec, V', c0])
  have w0 : 0 ≤ e * (c / (V + c)) := by positivity
  have w1 : e * (c / (V + c)) ≤ 8 := by
    have := mul_le_mul_of_nonneg_left ((div_le_one (by positivity)).2 (by linarith only [V']) : c / (V + c) ≤ 1) e0
    linarith only [this, e1]
  obtain ⟨t2, -⟩ := Da.mulR b hD s2 (by positivity) (by positivity) (by linarith only [ρ1]) (by linarith only [w1]) (le_trans (by norm_num) G0)
    (G1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) (by linarith only [c0, V0, B0, (by norm_num : (1 : ℝ) / 2 ^ 840 ≤ 1 / 2 ^ 780 / 2 ^ 18)])
    (by linarith only [cF, V1, (by norm_num : (2 : ℝ) ^ 71 + 2 ^ 42 ≤ 2 ^ 440)])
  obtain ⟨t, n⟩ := Da.mulR b hD s' (by positivity) (by positivity) (by linarith only [ρ1]) (by linarith only [e1]) (le_trans (by norm_num) G0)
    (G1.trans (pow_le_pow_right₀ (by norm_num) (by norm_num))) (by linarith only [c0, V0, B0, (by norm_num : (1 : ℝ) / 2 ^ 840 ≤ 1 / 2 ^ 780 / 2 ^ 18)])
    (by linarith only [cF, V1, (by norm_num : (2 : ℝ) ^ 71 + 2 ^ 42 ≤ 2 ^ 440)])
  rw [← hc]
  refine ⟨t.mono (mul_le_mul_of_nonneg_right ?_ (mul_pos (lt_of_lt_of_le (by positivity) G0) (add_pos V' c0)).le), n, t2.mono ?_⟩
  swap
  · have g0 : 0 < G := lt_of_lt_of_le (by positivity) G0
    have m := mul_le_mul (by linarith only [ρ1] : ρ / 2 ^ 53 ≤ 1 / 2 ^ 52) (by linarith only [w1] : (e * (c / (V + c)) + 1 / 2 ^ 14) / 2 ^ 53 ≤ 1 / 2 ^ 49) (by positivity) (by positivity)
    have m2 := mul_le_mul_of_nonneg_right (by linarith only [m] : ρ / 2 ^ 53 + (e * (c / (V + c)) + 1 / 2 ^ 14) / 2 ^ 53 + ρ / 2 ^ 53 * ((e * (c / (V + c)) + 1 / 2 ^ 14) / 2 ^ 53) + 1 / 2 ^ 90 ≤
      (ρ + 1 / 2 ^ 10) / 2 ^ 53 + e * (c / (V + c)) / 2 ^ 53) (mul_pos g0 (add_pos V' c0)).le
    refine m2.trans (le_of_eq ?_)
    field_simp
  have := mul_le_mul (by linarith only [ρ1] : ρ / 2 ^ 53 ≤ 1 / 2 ^ 52) (by linarith only [e1] : (e + 1 / 2 ^ 14) / 2 ^ 53 ≤ 1 / 2 ^ 49) (by positivity) (by positivity)
  linarith only [this]

end Mathri.Special.BetaincReg.F64
