/-
The series of the logarithmic form (`serA_ok`, `serB_ok`): its partial sums and their error.
-/
module

public import Mathri.Special.BetaincInv.F64.SerStep
public import Mathri.Special.BetaincReg.Small
import Mathri.F64.Exact
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincInv.F64

set_option exponentiation.threshold 2000

open Mathri.F64 Mathri.Special.F64 FloatLib.Numerics FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.GammaInc.F64 Mathri.Special.BetaincReg

/-- The constants of the step `k`. -/
structure Ks (k : ℕ) (ku kv cr cs : Binary64) : Prop where
  fu : Fin64 ku
  fv : Fin64 kv
  fr : Fin64 cr
  fs : Fin64 cs
  u : val ku = k
  v : val kv = k + 1
  r : |val cr - 1 / ((k : ℝ) + 1)| ≤ 1 / ((k : ℝ) + 1) / 2 ^ 53
  s : |val cs - 1 / (k : ℝ)| ≤ 1 / (k : ℝ) / 2 ^ 53

/-- The word is the nearest double, or as good, to `1/k`. -/
def nearB (w k : ℕ) : Bool :=
  match ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary64) with
  | some q => decide (|q * k - 1| * 2 ^ 53 ≤ 1) && decodes w q
  | none => false

theorem near_ok {w k : ℕ} (k0 : 0 < k) (h : nearB w k = true) : Fin64 (d64 w) ∧ |val (d64 w) - 1 / (k : ℝ)| ≤ 1 / (k : ℝ) / 2 ^ 53 := by
  unfold nearB at h
  split at h
  · rename_i q _
    rw [Bool.and_eq_true] at h
    obtain ⟨f, v⟩ := of_decodes h.2
    have h1 : |q * k - 1| * 2 ^ 53 ≤ 1 := of_decide_eq_true h.1
    have h2 : |(q : ℝ) * k - 1| * 2 ^ 53 ≤ 1 := by exact_mod_cast h1
    refine ⟨f, ?_⟩
    have k0' : (0 : ℝ) < k := by exact_mod_cast k0
    rw [show val (d64 w) = q from v, show (q : ℝ) - 1 / k = (q * k - 1) / k by field_simp, abs_div, abs_of_pos k0', div_div, mul_comm (k : ℝ), ← div_div]
    gcongr
    rw [le_div_iff₀ (by positivity)]; exact h2
  · exact absurd h (by decide)

theorem ks_ok {k wu wv wr ws : ℕ} (h : (decide (2 ≤ k) && decodes wu k && decodes wv (k + 1) && nearB wr (k + 1) && nearB ws k) = true) : Ks k (d64 wu) (d64 wv) (d64 wr) (d64 ws) := by
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩ := h
  have k2 : 2 ≤ k := of_decide_eq_true h0
  obtain ⟨f1, v1⟩ := of_decodes h1
  obtain ⟨f2, v2⟩ := of_decodes h2
  obtain ⟨f3, v3⟩ := near_ok (by omega) h3
  obtain ⟨f4, v4⟩ := near_ok (by omega) h4
  push_cast at v1 v2 v3
  exact ⟨f1, f2, f3, f4, v1, v2, v3, v4⟩

/-- What the steps assume: the arguments, and a bound `S` of the coefficients that makes `η/k` one of the sums and `c/k` one of their errors. -/
structure SrOk (a b x : Binary64) (S η c : ℝ) : Prop where
  fa : Fin64 a
  fb : Fin64 b
  fx : Fin64 x
  a0 : 0 < val a
  a1 : val a ≤ 1
  b0 : 0 < val b
  b1 : val b ≤ 2 ^ 300
  x0 : 0 < val x
  x1 : val x ≤ 1
  hS : ∀ k : ℕ, 4 ≤ k → |((k : ℝ) - val b) * val x / k| ≤ S
  S1 : S ≤ 51 / 100
  η0 : 0 ≤ η
  η1 : η ≤ 102 / 100
  c0 : 0 ≤ c
  c1 : c ≤ 17
  hη : S * (1 + S * (1 + η)) ≤ η
  hc : S * (c * S + S * (1 + 702 / 100 * (1 + η) + 102 / 100 * η) + 1 + 8 * (1 + S * (1 + η))) + 1 / 2 ^ 19 ≤ c

/-- The state before the step `k - 2`: `H` is near a sum `Y` that completes the terms below `k` to `N` terms. -/
def St (a b x : Binary64) (S η c : ℝ) (N k : ℕ) (H : Binary64) : Prop :=
  Fin64 H ∧ ∃ Y : ℝ, |Y| ≤ η / k ∧ |val H - Y| ≤ c / k / 2 ^ 53 ∧ (S ≤ 26 / 100 → (k : ℝ) ≤ val b → Y ≤ 0) ∧
    ib (val a) (val b) (val x) k + cb (val b) (k - 1) * val x ^ (k - 1) * Y = ib (val a) (val b) (val x) N

/-- Two terms. -/
theorem ib_two {a b x Y : ℝ} {k : ℕ} (k1 : 1 ≤ k) : ib a b x k + cb b (k - 1) * x ^ (k - 1) * stR a b x k Y =
    ib a b x (k + 2) + cb b (k + 1) * x ^ (k + 1) * Y := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have e : ib a b x (n + 1 + 2) = ib a b x (n + 1) + cb b n * ((n + 1 - b) / (n + 1)) * x ^ (n + 1) / (a + (n + 1 : ℕ)) +
      cb b n * ((n + 1 - b) / (n + 1)) * (((n + 1 : ℕ) + 1 - b) / ((n + 1 : ℕ) + 1)) * x ^ (n + 1 + 1) / (a + (n + 1 + 1 : ℕ)) := rfl
  have e2 : cb b (n + 1 + 1) = cb b n * ((n + 1 - b) / (n + 1)) * (((n + 1 : ℕ) + 1 - b) / ((n + 1 : ℕ) + 1)) := rfl
  rw [Nat.add_sub_cancel, e, e2]
  unfold stR
  push_cast
  ring

/-- **A step of the chain**, `2 < k`. -/
theorem st_nx {a b x ku kv cr cs H : Binary64} {S η c : ℝ} {N k : ℕ} (f : Bool) (O : SrOk a b x S η c) (K : Ks k ku kv cr cs) (k4 : 4 ≤ k) (k6 : k ≤ 56)
    (h : St a b x S η c N (k + 2) H) : St a b x S η c N k (stF f a b x ku kv cr cs H) := by
  obtain ⟨fH, Y, h1, h2, -, h4⟩ := h
  have kr : (4 : ℝ) ≤ k := by exact_mod_cast k4
  have kr6 : (k : ℝ) ≤ 56 := by exact_mod_cast k6
  have k0 : (0 : ℝ) < k := by linarith only [kr]
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = 1 / (k : ℝ) := ⟨_, rfl⟩
  have κ0 : 0 < κ := by rw [hκ]; positivity
  have κ1 : κ ≤ 1 / 4 := by rw [hκ]; exact one_div_le_one_div_of_le (by norm_num) kr
  have κ2 : 1 / 56 ≤ κ := by rw [hκ]; exact one_div_le_one_div_of_le k0 kr6
  have S0 := (abs_nonneg _).trans (O.hS k k4)
  have r0 := O.hS k k4
  have r1 := O.hS (k + 1) (by omega)
  push_cast at r1 h1 h2
  have i1 : 1 / ((k : ℝ) + 1) ≤ κ := by rw [hκ]; exact one_div_le_one_div_of_le k0 (by linarith only)
  have i2 : 1 / ((k : ℝ) + 2) ≤ κ := by rw [hκ]; exact one_div_le_one_div_of_le k0 (by linarith only)
  have i3 : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have h1' : |Y| ≤ η * κ := h1.trans (by have := mul_le_mul_of_nonneg_left i2 O.η0; rw [mul_one_div] at this; exact this)
  have h2' : |val H - Y| ≤ c * κ / 2 ^ 53 := h2.trans (by
    have := mul_le_mul_of_nonneg_left i2 O.c0
    rw [mul_one_div] at this
    exact div_le_div_of_nonneg_right this (by positivity))
  have ηκ : η * κ ≤ 102 / 100 * (1 / 4) := mul_le_mul O.η1 κ1 κ0.le (by norm_num)
  have cκ : c * κ ≤ 17 * (1 / 4) := mul_le_mul O.c1 κ1 κ0.le (by norm_num)
  have j1 : 0 < 1 / (val a + val ku) := by rw [K.u]; have := O.a0; positivity
  have j2 : 1 / (val a + val ku) ≤ κ := by rw [K.u, hκ]; exact one_div_le_one_div_of_le k0 (by linarith only [O.a0])
  have j3 : 0 < 1 / (val a + val kv) := by rw [K.v]; have := O.a0; positivity
  have j4 : 1 / (val a + val kv) ≤ κ := by rw [K.v, hκ]; exact one_div_le_one_div_of_le k0 (by linarith only [O.a0])
  have Y' := abs_le.1 h1'
  have hA : |1 / (val a + val kv) + Y| ≤ (1 + η) * κ := abs_le.2 ⟨by linarith only [Y'.1, j3, κ0], by linarith only [Y'.2, j4]⟩
  have hR : |(val kv - val b) * val x / val kv| ≤ S := by rw [K.v]; exact r1
  have hS : |(val ku - val b) * val x / val ku| ≤ S := by rw [K.u]; exact r0
  have rA : |(val kv - val b) * val x / val kv * (1 / (val a + val kv) + Y)| ≤ S * ((1 + η) * κ) := by
    rw [abs_mul]; exact mul_le_mul hR hA (abs_nonneg _) S0
  have rA' := abs_le.1 rA
  have hQ : |1 / (val a + val ku) + (val kv - val b) * val x / val kv * (1 / (val a + val kv) + Y)| ≤ (1 + S * (1 + η)) * κ :=
    abs_le.2 ⟨by linarith only [rA'.1, j1, κ0], by linarith only [rA'.2, j2]⟩
  have Sη : S * (1 + η) ≤ 51 / 100 * (202 / 100) := mul_le_mul O.S1 (by linarith only [O.η1]) (by linarith only [O.η0]) (by norm_num)
  have Q1 : (1 + S * (1 + η)) * κ ≤ (1 + 51 / 100 * (202 / 100)) * (1 / 4) := mul_le_mul (by linarith only [Sη]) κ1 κ0.le (by norm_num)
  obtain ⟨g1, g2⟩ := st_ok f O.fa O.fb O.fx K.fu K.fv K.fr K.fs fH O.a0 O.a1 O.b0 O.b1 O.x0 O.x1 (by rw [K.u]; linarith only [kr])
    (by rw [K.u]; linarith only [kr6]) (by rw [K.v, K.u]) hR (by linarith only [O.S1]) (by rw [K.v]; exact K.r) hS (by linarith only [O.S1])
    (by rw [K.u]; exact K.s) h1' (by linarith only [ηκ]) h2' (mul_nonneg O.c0 κ0.le) (by linarith only [cκ]) hA (by linarith only [ηκ, κ1]) hQ
    (by linarith only [Q1])
  rw [K.u] at g2
  have eq : stR (val a) (val b) (val x) k Y = (val ku - val b) * val x / val ku *
      (1 / (val a + val ku) + (val kv - val b) * val x / val kv * (1 / (val a + val kv) + Y)) := by
    unfold stR; rw [K.u, K.v, add_assoc (val a)]
  refine ⟨g1, stR (val a) (val b) (val x) k Y, ?_, g2.trans ?_, fun s26 kb => ?_, ?_⟩
  · rw [eq, abs_mul]
    refine (mul_le_mul hS hQ (abs_nonneg _) S0).trans ?_
    have := mul_le_mul_of_nonneg_right O.hη κ0.le
    rw [show η / (k : ℝ) = η * κ by rw [hκ]; ring]
    linarith only [this]
  · rw [show c / (k : ℝ) = c * κ by rw [hκ]; ring, K.v, ← hκ]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have := mul_le_mul_of_nonneg_right O.hc κ0.le
    have m := mul_le_mul_of_nonneg_left i1 (mul_nonneg S0 S0)
    linarith only [this, κ2, m]
  · rw [eq]
    refine mul_nonpos_of_nonpos_of_nonneg ?_ ?_
    · rw [K.u]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith only [kb]) O.x0.le) k0.le
    · have l : 4 / 5 * κ ≤ 1 / (val a + val ku) := by
        rw [hκ, K.u, mul_one_div, div_le_div_iff₀ k0 (by linarith only [O.a0, k0])]
        linarith only [O.a1, kr]
      have : S * ((1 + η) * κ) ≤ 26 / 100 * (202 / 100 * κ) :=
        mul_le_mul s26 (mul_le_mul_of_nonneg_right (by linarith only [O.η1]) κ0.le) (mul_nonneg (by linarith only [O.η0]) κ0.le) (by norm_num)
      linarith only [l, this, rA'.1, κ0]
  · rw [ib_two (by omega)]; exact h4

/-- The steps in the program. -/
theorem nx {a b x H : Binary64} {S η c : ℝ} {N k wu wv wr ws : ℕ} {f : Bool} {P : Binary64 → Prop} {F : Binary64 → Binary64} (O : SrOk a b x S η c)
    (h : St a b x S η c N (k + 2) H) (K : Ks k (d64 wu) (d64 wv) (d64 wr) (d64 ws)) (k4 : 4 ≤ k) (k6 : k ≤ 56)
    (g : ∀ H', St a b x S η c N k H' → P (F H')) :
    P (bnd (a + d64 wu) fun u => bnd (a + d64 wv) fun v => bnd (((d64 wv - b) * x) * d64 wr) fun r => bnd (((d64 wu - b) * x) * d64 ws) fun s =>
      bnd (((ma f ((ma f H v (d64 0x3ff0000000000000)) * r) u v) / (u * v)) * s) F) :=
  g _ (st_nx f O K k4 k6 h)

end Mathri.Special.BetaincInv.F64
