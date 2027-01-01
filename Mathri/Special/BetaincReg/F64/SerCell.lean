/-
The error of the series of the binary64 `betainc_reg` where the program uses it, `1 ≤ B < 8`, `A ≥ 8`, `2·l·y/(2-y) ≤ B`: `srE`, the growth of rounding
errors in its steps, with the error of the factor in front and what `1 - I` loses, `S_0/W`, by intervals of `B` and `y` (`ser_cell`).
-/
module

public import Mathri.Special.BetaincReg.F64.SerReal
public import Mathri.Special.BetaincReg.F64.GGF
import Mathri.Real.PolyBound
import Mathlib.Tactic

@[expose] public section

namespace Mathri.Special.BetaincReg.F64

open Mathri.Poly (forceN forceN_eq)

/-- What a step adds before the product with the weight, in units of `2^-53`: `r_k` in doubles, the start in pairs, a step in pairs. -/
noncomputable def srC (j : ℕ) : ℝ := if j < 52 then 901 / 100 else if j = 52 then 102 / 100 else 1 / 2 ^ 20
/-- What a step adds after it. -/
noncomputable def srA (j : ℕ) : ℝ := if j < 52 then 101 / 100 else 1 / 2 ^ 20

/-- A relative error of `S_(60-j)` in units of `2^-53`: `2^40` at the start, 52 steps in doubles, 8 in pairs. -/
noncomputable def srE (A B y : ℝ) : ℕ → ℝ
  | 0 => 2 ^ 40
  | j + 1 => (1 - 1 / srS A B y (59 - j)) * (srE A B y j + srC j) + srA j

/-! ## For the kernel: `B` over `2^10`, `y` over `2^14`, `S` and `W` over `2^40`, errors over `2^20` -/

private def cdiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Above `2^15·B·(1 + 2^-40)`. -/
private def cX (b : ℕ) : ℕ := (b * 2 ^ 5) * (2 ^ 40 + 1) / 2 ^ 40 + 1

/-- Above `r_k`, for `B ≤ b/2^10`, `y ≤ z/2^14`. -/
private def cR (b z k : ℕ) : ℕ := cdiv ((cX b + (2 * k + 1) * z) * 2 ^ 40) ((b + (k + 1) * 2 ^ 10) * 2 ^ 5)

private def cE (j : ℕ) : ℕ := if j < 52 then 9447670 else if j = 52 then 1069548 else 1
private def cD (j : ℕ) : ℕ := if j < 52 then 1059062 else 1

private def stS (b z j S : ℕ) : ℕ := 2 ^ 40 + cdiv (cR b z (59 - j) * S) (2 ^ 40)
private def stE (j S e : ℕ) : ℕ := cdiv ((2 ^ 40 - 2 ^ 40 * 2 ^ 40 / S) * (e + cE j)) (2 ^ 40) + cD j

private def cF0 (b z : ℕ) (k : ℕ → ℕ → Bool) : Bool := forceN (cdiv (2 ^ 40 * 2 ^ 40) (2 ^ 40 - cR b z 60)) fun S => k S (2 ^ 60)
private def cF1 (b z j : ℕ) (k : ℕ → ℕ → Bool) (S e : ℕ) : Bool := forceN (stS b z j S) fun S => forceN (stE j S e) fun e => k S e

/-- `j` steps, the last one first. Apart from its use, or Lean counts to `2^40` when it unfolds a step. -/
private def loop (f : (ℕ → ℕ → Bool) → Bool) (g : ℕ → (ℕ → ℕ → Bool) → ℕ → ℕ → Bool) : ℕ → (ℕ → ℕ → Bool) → Bool
  | 0, k => f k
  | j + 1, k => loop f g j (g j k)

/-- `S_(60-j)` and its error from above. -/
private def cF (b z j : ℕ) (k : ℕ → ℕ → Bool) : Bool := loop (cF0 b z) (cF1 b z) j k

/-- `srW` from below, `m` steps from `B - i`. -/
private def cV (b z : ℕ) : ℕ → ℕ → ℕ
  | 0, i => (b - 2 ^ 10 * i) * 2 ^ 6 * 2 ^ 40 / (2 * cX b - (2 * b - 2 ^ 10) * z / 2 ^ 9)
  | m + 1, i => (b - 2 ^ 10 * i) * 2 ^ 5 * 2 ^ 40 / (cX b - (2 * i + 1) * z) * (2 ^ 40 + cV b z m (i + 1)) / 2 ^ 40

private def cW (b0 b1 z : ℕ) : ℕ → ℕ
  | 0 => cV b0 z 0 0
  | m + 1 => b1 * 2 ^ 5 * 2 ^ 40 / (cX b1 - z) * (2 ^ 40 + cV b0 z m 1) / 2 ^ 40

private def cOK (c b0 b1 z0 z1 : ℕ) : Bool :=
  decide (2 ^ 10 * c ≤ b0) && (decide (2 * b1 * 2 ^ 14 + 2 ^ 14 < z0 * (15 * 2 ^ 10 + 2 * b1)) ||
    (decide (cR b1 z1 60 < 2 ^ 40) && decide (z0 * 3 ≤ 2 ^ 15) && cF b1 z1 60 fun S e => forceN (cW b0 b1 z0 (c - 1)) fun w =>
      forceN (e + cdiv ((ggRho c + 60) * 2 ^ 20) 1000) fun t => decide (t * 10 ≤ 63 * 2 ^ 20) && (decide (t * S * 10 ≤ 63 * w * 2 ^ 20) && decide (t * S ≤ 4 * b0 * 2 ^ 50))))

private def cChk (c : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, b0, b1, z0, z1 => cOK c b0 b1 z0 z1
  | n + 1, b0, b1, z0, z1 => cOK c b0 b1 z0 z1 ||
    (if z1 - z0 < (b1 - b0) * 4 ∧ 8 < b1 - b0 then
      forceN ((b0 + b1) / 2) fun m => cChk c n b0 m z0 z1 && cChk c n m b1 z0 z1
    else forceN ((z0 + z1) / 2) fun m => cChk c n b0 b1 z0 m && cChk c n b0 b1 m z1)

private theorem cChk_ok : ∀ c < 8, 1 ≤ c → cChk c 14 (2 ^ 10 * c) (2 ^ 10 * c + 2 ^ 10) 0 8704 = true := by decide +kernel

/-! ## What the bounds mean -/

private theorem le_cdiv {a b : ℕ} (hb : 0 < b) : (a : ℝ) / b ≤ cdiv a b := by
  have h : a ≤ cdiv a b * b := by
    unfold cdiv
    have := Nat.div_add_mod (a + b - 1) b
    have m := Nat.mod_lt (a + b - 1) hb
    rw [mul_comm]; omega
  rw [div_le_iff₀ (by exact_mod_cast hb)]
  exact_mod_cast h

private theorem le_cdiv40 (a : ℕ) : (a : ℝ) / 2 ^ 40 ≤ cdiv a (2 ^ 40) := by
  have h := le_cdiv (a := a) (b := 2 ^ 40) (by positivity)
  rwa [Nat.cast_pow, Nat.cast_ofNat] at h

private theorem sub_le_cast (a b : ℕ) : (a : ℝ) - b ≤ ((a - b : ℕ) : ℝ) := by
  have h : a ≤ (a - b) + b := by omega
  have h' : (a : ℝ) ≤ ((a - b + b : ℕ) : ℝ) := by exact_mod_cast h
  rw [Nat.cast_add] at h'
  linarith only [h']

private theorem aux1 {P r : ℝ} (hP : 0 < P) (h : 0 < P - r) : 1 / (1 - r / P) * P = P * P / (P - r) := by
  rw [show 1 - r / P = (P - r) / P by field_simp]; field_simp

private theorem aux2 {P v w : ℝ} (hP : 0 < P) : v * (P + w) / P = v / P * (1 + w / P) * P := by field_simp

private theorem cX_le (b : ℕ) : (b : ℝ) / 2 ^ 10 * (1 + 1 / 2 ^ 40) * 2 ^ 15 ≤ cX b := by
  have h : b * 2 ^ 5 * (2 ^ 40 + 1) ≤ cX b * 2 ^ 40 := by unfold cX; omega
  have h' : (b : ℝ) * 2 ^ 5 * (2 ^ 40 + 1) ≤ cX b * 2 ^ 40 := by exact_mod_cast h
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 ^ 40)
  linarith only [h']

/-- The hypothesis on `A`, `B` and `y`, where only `A·y` counts. -/
private structure Hy (A B y : ℝ) : Prop where
  A8 : 8 ≤ A
  B1 : 1 ≤ B
  y0 : 0 < y
  y1 : y ≤ 13 / 25
  h : A * y ≤ B * (1 + 1 / 2 ^ 40) - B * y + y / 2

variable {A B y : ℝ}

private theorem srr_le (H : Hy A B y) {b z : ℕ} (hb : B ≤ b / 2 ^ 10) (hz : y ≤ z / 2 ^ 14) (k : ℕ) : srr A B y k ≤ cR b z k / 2 ^ 40 := by
  obtain ⟨A8, B1, y0, y1, h⟩ := H
  have k0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have c := cX_le b
  have d := le_cdiv (a := (cX b + (2 * k + 1) * z) * 2 ^ 40) (b := (b + (k + 1) * 2 ^ 10) * 2 ^ 5) (by positivity)
  change _ ≤ (cR b z k : ℝ) at d
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ d
  push_cast
  obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = b / 2 ^ 10 := ⟨_, rfl⟩
  obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = z / 2 ^ 14 := ⟨_, rfl⟩
  rw [← hβ] at c hb
  rw [← hζ] at hz
  rw [show (b : ℝ) = β * 2 ^ 10 by rw [hβ]; ring, show (z : ℝ) = ζ * 2 ^ 14 by rw [hζ]; ring]
  have n : (A + B + k) * y ≤ B * (1 + 1 / 2 ^ 40) + (k + 1 / 2) * ζ := by
    have := mul_le_mul_of_nonneg_left hz (by linarith only [k0] : 0 ≤ (k : ℝ) + 1 / 2)
    linarith only [h, this]
  have β0 : 0 < β := by linarith only [hb, B1]
  have n0 : 0 ≤ (A + B + k) * y := by positivity
  have m : (A + B + k) * y * (β + 1 + k) ≤ (β * (1 + 1 / 2 ^ 40) + (k + 1 / 2) * ζ) * (B + 1 + k) := by
    have q : (A + B + k) * y ≤ B * (1 + 1 / 2 ^ 40) + (k + 1 / 2) * y := by linarith only [h]
    have s1 := mul_le_mul_of_nonneg_right q (by linarith only [β0, k0] : 0 ≤ β + 1 + k)
    have s2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by linarith only [k0] : 0 ≤ (k : ℝ) + 1 / 2)) (by linarith only [B1, k0] : 0 ≤ B + 1 + k)
    have s3 : 0 ≤ (β - B) * ((1 + 1 / 2 ^ 40) * (1 + k) - (k + 1 / 2) * y) := by
      refine mul_nonneg (by linarith only [hb]) ?_
      have := mul_le_mul_of_nonneg_left (y1.trans (by norm_num : (13 / 25 : ℝ) ≤ 1)) (by linarith only [k0] : 0 ≤ (k : ℝ) + 1 / 2)
      linarith only [this, k0]
    linarith only [s1, s2, s3]
  unfold srr
  rw [div_mul_eq_mul_div, div_le_div_iff₀ (by linarith only [B1, k0]) (by positivity)]
  have m' := mul_le_mul_of_nonneg_right m (by positivity : (0 : ℝ) ≤ 2 ^ 55)
  have c' := mul_le_mul_of_nonneg_right c (by positivity : (0 : ℝ) ≤ 2 ^ 40 * (B + 1 + k))
  linarith only [m', c']

private theorem weight {s t : ℝ} (h1 : 1 ≤ s) (h : s ≤ t) : 0 ≤ 1 - 1 / s ∧ 1 - 1 / s ≤ 1 - 1 / t :=
  ⟨by linarith only [(div_le_one (by linarith only [h1])).2 h1], by linarith only [one_div_le_one_div_of_le (by linarith only [h1]) h]⟩

private theorem cE_le (j : ℕ) : srC j ≤ cE j / 2 ^ 20 ∧ srA j ≤ cD j / 2 ^ 20 ∧ 0 ≤ srC j ∧ 0 ≤ srA j := by
  unfold srC srA cE cD
  split_ifs <;> norm_num

private theorem cF_zero (b z : ℕ) (k : ℕ → ℕ → Bool) : cF b z 0 k = k (cdiv (2 ^ 40 * 2 ^ 40) (2 ^ 40 - cR b z 60)) (2 ^ 60) := by
  unfold cF loop cF0; exact forceN_eq _ _

private theorem loop_succ (f : (ℕ → ℕ → Bool) → Bool) (g : ℕ → (ℕ → ℕ → Bool) → ℕ → ℕ → Bool) (j : ℕ) (k : ℕ → ℕ → Bool) : loop f g (j + 1) k = loop f g j (g j k) := rfl

private theorem force2 (n : ℕ) (f : ℕ → ℕ) (k : ℕ → ℕ → Bool) : (forceN n fun S => forceN (f S) fun e => k S e) = k n (f n) := by
  rw [forceN_eq, forceN_eq]

private theorem cF1_eq (b z j : ℕ) (k : ℕ → ℕ → Bool) : cF1 b z j k = fun S e => k (stS b z j S) (stE j (stS b z j S) e) :=
  funext fun S => funext fun e => force2 (stS b z j S) (fun S => stE j S e) k

private theorem cF_succ (b z j : ℕ) (k : ℕ → ℕ → Bool) : cF b z (j + 1) k = cF b z j fun S e => k (stS b z j S) (stE j (stS b z j S) e) := by
  unfold cF
  rw [loop_succ, cF1_eq]

private theorem cF_spec (H : Hy A B y) {b z : ℕ} (hb : B ≤ b / 2 ^ 10) (hz : y ≤ z / 2 ^ 14) (h60 : cR b z 60 < 2 ^ 40) : ∀ j ≤ 60, ∃ S e : ℕ,
    (∀ k, cF b z j k = k S e) ∧ srS A B y (60 - j) ≤ S / 2 ^ 40 ∧ srE A B y j ≤ e / 2 ^ 20 ∧ 0 ≤ srE A B y j
  | 0, _ => by
    have A0 : 0 < A := by linarith only [H.A8]
    have B0 : 0 < B := by linarith only [H.B1]
    have y1 : y < 1 := by linarith only [H.y1]
    refine ⟨_, _, cF_zero b z, ?_, by norm_num [srE], by norm_num [srE]⟩
    have r1 : (cR b z 60 : ℝ) / 2 ^ 40 < 1 := by rw [div_lt_one (by positivity)]; exact_mod_cast h60
    have s := srS_le (k := 60) A0 B0 H.y0 y1 r1 fun j hj => by
      refine le_trans ?_ (srr_le H hb hz 60)
      have j60 : (60 : ℝ) ≤ j := by exact_mod_cast hj
      have := mul_nonneg (mul_nonneg (by linarith only [H.A8] : 0 ≤ A - 1) H.y0.le) (sub_nonneg.2 j60)
      unfold srr
      rw [div_le_div_iff₀ (by linarith only [H.B1, j60]) (by push_cast; linarith only [H.B1])]
      push_cast
      linarith only [this]
    refine s.trans ?_
    have d := le_cdiv (a := 2 ^ 40 * 2 ^ 40) (b := 2 ^ 40 - cR b z 60) (by omega)
    rw [Nat.cast_sub h60.le] at d
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) d
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact aux1 (by positivity) (sub_pos.2 (by exact_mod_cast h60))
  | j + 1, hj => by
    have A0 : 0 < A := by linarith only [H.A8]
    have B0 : 0 < B := by linarith only [H.B1]
    have y1 : y < 1 := by linarith only [H.y1]
    obtain ⟨S, e, k1, s1, e1, e0⟩ := cF_spec H hb hz h60 j (by omega)
    refine ⟨_, _, fun k => (cF_succ b z j k).trans (k1 _), ?_⟩
    have i1 : 60 - (j + 1) = 59 - j := by omega
    have i2 : 60 - j = 59 - j + 1 := by omega
    rw [i1]
    rw [i2] at s1
    have r := srr_le H hb hz (59 - j)
    have r0 := (srr_pos A0 B0 H.y0 (59 - j)).le
    have st := srS_step A0 B0 H.y0 y1 (59 - j)
    have o := srS_one A0 B0 H.y0 y1 (59 - j)
    have o' := srS_one A0 B0 H.y0 y1 (59 - j + 1)
    have d := le_cdiv40 (cR b z (59 - j) * S)
    obtain ⟨T, hT⟩ : ∃ T, T = stS b z j S := ⟨_, rfl⟩
    rw [← hT]
    have sT : srS A B y (59 - j) ≤ T / 2 ^ 40 := by
      have m := mul_le_mul r s1 (by linarith only [o']) (r0.trans r)
      rw [st, hT, le_div_iff₀ (by positivity), stS, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
      rw [Nat.cast_mul] at d
      have m' := mul_le_mul_of_nonneg_right m (by positivity : (0 : ℝ) ≤ 2 ^ 40)
      rw [show (cR b z (59 - j) : ℝ) / 2 ^ 40 * (S / 2 ^ 40) * 2 ^ 40 = cR b z (59 - j) * S / 2 ^ 40 by ring] at m'
      rw [add_mul, one_mul]
      exact add_le_add (le_refl _) (m'.trans d)
    obtain ⟨w0, w1⟩ := weight o sT
    have T1 : 2 ^ 40 ≤ T := by rw [hT, stS]; exact Nat.le_add_right _ _
    have Tp : 0 < T := lt_of_lt_of_le (by positivity) T1
    have Tq : 2 ^ 40 * 2 ^ 40 / T ≤ 2 ^ 40 := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ T1)
    have w2 : 1 - 1 / ((T : ℝ) / 2 ^ 40) ≤ (2 ^ 40 - 2 ^ 40 * 2 ^ 40 / T : ℕ) / 2 ^ 40 := by
      have q : ((2 ^ 40 * 2 ^ 40 / T : ℕ) : ℝ) ≤ ((2 ^ 40 * 2 ^ 40 : ℕ) : ℝ) / T := Nat.cast_div_le
      rw [Nat.cast_sub Tq, le_div_iff₀ (by positivity)]
      push_cast at q ⊢
      rw [show (1 - 1 / ((T : ℝ) / 2 ^ 40)) * 2 ^ 40 = 2 ^ 40 - 2 ^ 40 * 2 ^ 40 / T by field_simp]
      linarith only [q]
    obtain ⟨c1, c2, c3, c4⟩ := cE_le j
    have d2 := le_cdiv40 ((2 ^ 40 - 2 ^ 40 * 2 ^ 40 / T) * (e + cE j))
    refine ⟨sT, ?_, ?_⟩
    · rw [srE, stE]
      have m := mul_le_mul (w1.trans w2) (add_le_add e1 c1) (add_nonneg e0 c3) (by positivity)
      generalize 2 ^ 40 - 2 ^ 40 * 2 ^ 40 / T = w at *
      refine (add_le_add m c2).trans ?_
      rw [Nat.cast_mul, Nat.cast_add] at d2
      rw [Nat.cast_add, show (w : ℝ) / 2 ^ 40 * (e / 2 ^ 20 + cE j / 2 ^ 20) + cD j / 2 ^ 20 = (w * (e + cE j) / 2 ^ 40 + cD j) / 2 ^ 20 by ring]
      exact div_le_div_of_nonneg_right (add_le_add_left d2 _) (by positivity)
    · rw [srE]; exact add_nonneg (mul_nonneg w0 (add_nonneg e0 c3)) c4

/-- A quotient of naturals below one of reals. -/
private theorem quot {p n : ℕ} {x d s : ℝ} (hd : 0 < d) (hx : 0 ≤ x) (hs : 0 < s) (h : (p : ℝ) * d ≤ x * s * n) : ((p * 2 ^ 40 / n : ℕ) : ℝ) / 2 ^ 40 ≤ x / d * s := by
  have q : ((p * 2 ^ 40 / n : ℕ) : ℝ) ≤ ((p * 2 ^ 40 : ℕ) : ℝ) / n := Nat.cast_div_le
  rw [div_le_iff₀ (by positivity)]
  refine q.trans ?_
  rcases Nat.eq_zero_or_pos n with n0 | n0
  · rw [n0, Nat.cast_zero, div_zero]; positivity
  · have n0 : (0 : ℝ) < n := by exact_mod_cast n0
    rw [div_le_iff₀ n0, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hd]
    push_cast
    have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ 40)
    linarith only [this]

private theorem Hy.den (H : Hy A B y) (i : ℕ) : (A + (B - i) - 1) * y ≤ B * (1 + 1 / 2 ^ 40) - (i + 1 / 2) * y := by linarith only [H.h]

private theorem step_le {v w : ℕ} {q s : ℝ} (hq : (v : ℝ) / 2 ^ 40 ≤ q) (hs : (w : ℝ) / 2 ^ 40 ≤ s) :
    ((v * (2 ^ 40 + w) / 2 ^ 40 : ℕ) : ℝ) / 2 ^ 40 ≤ q * (1 + s) := by
  have h : ((v * (2 ^ 40 + w) / 2 ^ 40 : ℕ) : ℝ) ≤ ((v * (2 ^ 40 + w) : ℕ) : ℝ) / ((2 ^ 40 : ℕ) : ℝ) := Nat.cast_div_le
  have m := mul_le_mul hq (add_le_add_right hs 1) (by positivity) ((by positivity : (0 : ℝ) ≤ v / 2 ^ 40).trans hq)
  refine le_trans ?_ m
  rw [div_le_iff₀ (by positivity)]
  refine h.trans (le_of_eq ?_)
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  exact aux2 (by positivity)

private theorem cV_zero (b z i : ℕ) : cV b z 0 i = (b - 2 ^ 10 * i) * 2 ^ 6 * 2 ^ 40 / (2 * cX b - (2 * b - 2 ^ 10) * z / 2 ^ 9) := rfl
private theorem cV_succ (b z m i : ℕ) :
    cV b z (m + 1) i = (b - 2 ^ 10 * i) * 2 ^ 5 * 2 ^ 40 / (cX b - (2 * i + 1) * z) * (2 ^ 40 + cV b z m (i + 1)) / 2 ^ 40 := rfl

private theorem cV_spec (H : Hy A B y) {b z : ℕ} (hb : b / 2 ^ 10 ≤ B) (hz : z / 2 ^ 14 ≤ y) (z1 : z * 3 ≤ 2 ^ 15) : ∀ m i : ℕ, (m = 0 ∨ 1 ≤ i) → 2 ^ 10 *
    (i + m + 1) ≤ b →
    (cV b z m i : ℝ) / 2 ^ 40 ≤ srW A y m (B - i)
  | 0, i, _, hi => by
    have c := cX_le b
    have Ay : 0 < A * y := mul_pos (by linarith only [H.A8]) H.y0
    have i0 : (0 : ℝ) ≤ i := i.cast_nonneg
    have bi : (2 : ℝ) ^ 10 * (i + 1) ≤ b := by exact_mod_cast hi
    have z1' : (z : ℝ) * 3 ≤ 2 ^ 15 := by exact_mod_cast z1
    rw [srW, cV_zero]
    have n : (2 * (cX b : ℝ) - (2 * b - 2 ^ 10) * z / 2 ^ 9) ≤ ((2 * cX b - (2 * b - 2 ^ 10) * z / 2 ^ 9 : ℕ) : ℝ) := by
      have q : (((2 * b - 2 ^ 10) * z / 2 ^ 9 : ℕ) : ℝ) ≤ (((2 * b - 2 ^ 10) * z : ℕ) : ℝ) / ((2 ^ 9 : ℕ) : ℝ) := Nat.cast_div_le
      rw [Nat.cast_mul, Nat.cast_sub (by omega)] at q
      have s := sub_le_cast (2 * cX b) ((2 * b - 2 ^ 10) * z / 2 ^ 9)
      push_cast at q s ⊢
      linarith only [q, s]
    generalize 2 * cX b - (2 * b - 2 ^ 10) * z / 2 ^ 9 = N at *
    have g := quot (p := (b - 2 ^ 10 * i) * 2 ^ 6) (n := N) (x := B - i) (d := A * y) (s := 1) Ay (by linarith only [hb, bi]) one_pos (by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = b / 2 ^ 10 := ⟨_, rfl⟩
      obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = z / 2 ^ 14 := ⟨_, rfl⟩
      have eb : (b : ℝ) = β * 2 ^ 10 := by rw [hβ]; ring
      have ez : (z : ℝ) = ζ * 2 ^ 14 := by rw [hζ]; ring
      rw [← hβ] at c hb
      rw [← hζ] at hz
      rw [eb, ez] at n
      rw [eb] at bi ⊢
      rw [ez] at z1'
      have ζ0 : 0 ≤ ζ := by rw [hζ]; positivity
      have d1 : A * y ≤ B * (1 + 1 / 2 ^ 40) - (B - 1 / 2) * ζ := by
        have := mul_le_mul_of_nonneg_left hz (by linarith only [H.B1] : 0 ≤ B - 1 / 2)
        linarith only [this, H.h]
      have n' : (β * (1 + 1 / 2 ^ 40) - (β - 1 / 2) * ζ) * 2 ^ 16 ≤ N := by linarith only [n, c]
      have s1 := mul_le_mul_of_nonneg_left d1 (by linarith only [bi] : 0 ≤ β - i)
      have s2 := mul_le_mul_of_nonneg_left n' (by linarith only [hb, bi] : 0 ≤ B - i)
      have s3 : 0 ≤ (B - β) * (ζ / 2 + i * (1 + 1 / 2 ^ 40 - ζ)) := mul_nonneg (by linarith only [hb])
        (add_nonneg (by positivity) (mul_nonneg i0 (by linarith only [z1'])))
      linarith only [s1, s2, s3])
    rwa [mul_one] at g
  | m + 1, i, hi1, hi => by
    have hi1 : 1 ≤ i := by omega
    have ih := cV_spec H hb hz z1 m (i + 1) (Or.inr (by omega)) (by omega)
    have c := cX_le b
    have i0 : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
    have bi : (2 : ℝ) ^ 10 * (i + (m + 1) + 1) ≤ b := by exact_mod_cast hi
    have z1' : (z : ℝ) * 3 ≤ 2 ^ 15 := by exact_mod_cast z1
    have iB : (i : ℝ) + 1 ≤ B := by linarith only [hb, bi, m0]
    have d0 : 0 < (A + (B - i) - 1) * y := mul_pos (by linarith only [H.A8, iB]) H.y0
    rw [srW, cV_succ]
    push_cast at ih
    rw [show B - (i + 1) = B - i - 1 by ring] at ih
    refine step_le ?_ ih
    have n := sub_le_cast (cX b) ((2 * i + 1) * z)
    generalize cX b - (2 * i + 1) * z = N at *
    push_cast at n
    have g := quot (p := (b - 2 ^ 10 * i) * 2 ^ 5) (n := N) (x := B - i) (s := 1) d0 (by linarith only [iB]) one_pos (by
      rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = b / 2 ^ 10 := ⟨_, rfl⟩
      obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = z / 2 ^ 14 := ⟨_, rfl⟩
      have eb : (b : ℝ) = β * 2 ^ 10 := by rw [hβ]; ring
      have ez : (z : ℝ) = ζ * 2 ^ 14 := by rw [hζ]; ring
      rw [← hβ] at c hb
      rw [← hζ] at hz
      rw [ez] at n
      rw [eb] at bi ⊢
      rw [ez] at z1'
      have d1 : (A + (B - i) - 1) * y ≤ B * (1 + 1 / 2 ^ 40) - (i + 1 / 2) * ζ := by
        have := mul_le_mul_of_nonneg_left hz (by linarith only [i0] : 0 ≤ (i : ℝ) + 1 / 2)
        linarith only [this, H.den i]
      have n' : (β * (1 + 1 / 2 ^ 40) - (i + 1 / 2) * ζ) * 2 ^ 15 ≤ N := by linarith only [n, c]
      have s1 := mul_le_mul_of_nonneg_left d1 (by linarith only [bi, m0] : 0 ≤ β - i)
      have s2 := mul_le_mul_of_nonneg_left n' (by linarith only [iB] : 0 ≤ B - i)
      have s4 := mul_le_mul_of_nonneg_left (by linarith only [z1'] : ζ ≤ 2 / 3) (by linarith only [i0] : 0 ≤ (i : ℝ) + 1 / 2)
      have s3 : 0 ≤ (B - β) * (i * (1 + 1 / 2 ^ 40) - (i + 1 / 2) * ζ) := mul_nonneg (by linarith only [hb]) (by linarith only [s4, i0])
      linarith only [s1, s2, s3])
    rwa [mul_one] at g

private theorem cW_spec (H : Hy A B y) {b0 b1 z : ℕ} (hb : b0 / 2 ^ 10 ≤ B) (hb1 : B ≤ b1 / 2 ^ 10) (hz : z / 2 ^ 14 ≤ y) (z1 : z * 3 ≤ 2 ^ 15) :
    ∀ m : ℕ, 2 ^ 10 * (m + 1) ≤ b0 → (cW b0 b1 z m : ℝ) / 2 ^ 40 ≤ srW A y m B
  | 0, h => by
    have := cV_spec H hb hz z1 0 0 (Or.inl rfl) (by omega)
    rwa [Nat.cast_zero, sub_zero] at this
  | m + 1, h => by
    have ih := cV_spec H hb hz z1 m 1 (Or.inr le_rfl) (by omega)
    rw [Nat.cast_one] at ih
    have c := cX_le b1
    have B1 := H.B1
    have d0 : 0 < (A + B - 1) * y := mul_pos (by linarith only [H.A8, B1]) H.y0
    rw [srW, show cW b0 b1 z (m + 1) = b1 * 2 ^ 5 * 2 ^ 40 / (cX b1 - z) * (2 ^ 40 + cV b0 z m 1) / 2 ^ 40 from rfl]
    refine step_le ?_ ih
    have n := sub_le_cast (cX b1) z
    generalize cX b1 - z = N at *
    have g := quot (p := b1 * 2 ^ 5) (n := N) (x := B) (s := 1) d0 (by linarith only [B1]) one_pos (by
      push_cast
      obtain ⟨β, hβ⟩ : ∃ β : ℝ, β = b1 / 2 ^ 10 := ⟨_, rfl⟩
      obtain ⟨ζ, hζ⟩ : ∃ ζ : ℝ, ζ = z / 2 ^ 14 := ⟨_, rfl⟩
      have eb : (b1 : ℝ) = β * 2 ^ 10 := by rw [hβ]; ring
      have ez : (z : ℝ) = ζ * 2 ^ 14 := by rw [hζ]; ring
      rw [← hβ] at c hb1
      rw [← hζ] at hz
      rw [ez] at n
      rw [eb]
      have ζ0 : 0 ≤ ζ := by rw [hζ]; positivity
      have d1 : (A + B - 1) * y ≤ B * (1 + 1 / 2 ^ 40) - 1 / 2 * ζ := by linarith only [hz, H.h]
      have n' : (β * (1 + 1 / 2 ^ 40) - 1 / 2 * ζ) * 2 ^ 15 ≤ N := by linarith only [n, c]
      have s1 := mul_le_mul_of_nonneg_left d1 (by linarith only [hb1, B1] : 0 ≤ β)
      have s2 := mul_le_mul_of_nonneg_left n' (by linarith only [B1] : 0 ≤ B)
      have s3 := mul_nonneg (sub_nonneg.2 hb1) ζ0
      linarith only [s1, s2, s3])
    rwa [mul_one] at g

/-- What a cell shows. -/
private def Good (c : ℕ) (A B y : ℝ) : Prop :=
  srE A B y 60 + (ggRho c + 60) / 1000 ≤ 63 / 10 ∧ (srE A B y 60 + (ggRho c + 60) / 1000) * srS A B y 0 ≤ 63 / 10 * srW A y (c - 1) B ∧
    (srE A B y 60 + (ggRho c + 60) / 1000) * srS A B y 0 ≤ 4 * B

private theorem cOK_spec {c b0 b1 z0 z1 : ℕ} (c1 : 1 ≤ c) (h : cOK c b0 b1 z0 z1 = true) (H : Hy A B y) (B8 : B ≤ 8) (hY : y * (15 + 2 * B) ≤ 2 * B * (1 + 1 / 2 ^ 40))
    (hb0 : b0 / 2 ^ 10 ≤ B) (hb1 : B ≤ b1 / 2 ^ 10) (hz0 : z0 / 2 ^ 14 ≤ y) (hz1 : y ≤ z1 / 2 ^ 14) : Good c A B y := by
  unfold cOK at h
  rw [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at h
  obtain ⟨h0, h | h⟩ := h
  · exfalso
    have h' : 2 * (b1 : ℝ) * 2 ^ 14 + 2 ^ 14 < z0 * (15 * 2 ^ 10 + 2 * b1) := by exact_mod_cast h
    have B1 := H.B1
    have y0 := H.y0
    have a := mul_le_mul_of_nonneg_right hz0 (by positivity : (0 : ℝ) ≤ 15 * 2 ^ 10 + 2 * b1)
    have t := mul_nonneg (sub_nonneg.2 hb1) (by linarith only [H.y1] : 0 ≤ 1 - y)
    linarith only [h', a, t, hY, B8]
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  obtain ⟨S, e, k, s1, e1, e0⟩ := cF_spec H hb1 hz1 h1 60 le_rfl
  rw [k, forceN_eq, forceN_eq, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq] at h3
  obtain ⟨h3, h4, h5⟩ := h3
  have w := cW_spec H hb0 hb1 hz0 h2 (c - 1) (by omega)
  generalize cW b0 b1 z0 (c - 1) = W at *
  have d := le_cdiv (a := (ggRho c + 60) * 2 ^ 20) (b := 1000) (by norm_num)
  have t : srE A B y 60 + (ggRho c + 60) / 1000 ≤ (e + cdiv ((ggRho c + 60) * 2 ^ 20) 1000 : ℕ) / 2 ^ 20 := by
    push_cast at d ⊢; linarith only [d, e1]
  generalize e + cdiv ((ggRho c + 60) * 2 ^ 20) 1000 = t' at *
  have t0 : 0 ≤ srE A B y 60 + (ggRho c + 60 : ℝ) / 1000 := by positivity
  have h3' : (t' : ℝ) * 10 ≤ 63 * 2 ^ 20 := by exact_mod_cast h3
  have h4' : (t' : ℝ) * S * 10 ≤ 63 * W * 2 ^ 20 := by exact_mod_cast h4
  have h5' : (t' : ℝ) * S ≤ 4 * b0 * 2 ^ 50 := by exact_mod_cast h5
  have s0 : 1 ≤ srS A B y 0 := srS_one (by linarith only [H.A8]) (by linarith only [H.B1]) H.y0 (by linarith only [H.y1]) 0
  refine ⟨t.trans (by rw [div_le_iff₀ (by positivity)]; linarith only [h3']), ?_, ?_⟩ <;> have m := mul_le_mul t s1 (by linarith only [s0]) (t0.trans t)
  · refine m.trans (le_trans ?_ (mul_le_mul_of_nonneg_left w (by norm_num)))
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    linarith only [h4']
  · refine m.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hb0 (by norm_num)))
    rw [div_mul_div_comm, div_le_iff₀ (by positivity)]
    linarith only [h5']

private theorem cChk_spec {c : ℕ} (c1 : 1 ≤ c) (H : Hy A B y) (B8 : B ≤ 8) (hY : y * (15 + 2 * B) ≤ 2 * B * (1 + 1 / 2 ^ 40)) : ∀ {n b0 b1 z0 z1 : ℕ}, cChk c
    n b0 b1 z0 z1 = true →
    b0 / 2 ^ 10 ≤ B → B ≤ b1 / 2 ^ 10 → z0 / 2 ^ 14 ≤ y → y ≤ z1 / 2 ^ 14 → Good c A B y
  | 0, _, _, _, _, h, a1, a2, a3, a4 => cOK_spec c1 h H B8 hY a1 a2 a3 a4
  | n + 1, b0, b1, z0, z1, h, a1, a2, a3, a4 => by
    rcases Eq.mp (Bool.or_eq_true _ _) h with h | h
    · exact cOK_spec c1 h H B8 hY a1 a2 a3 a4
    split_ifs at h <;> rw [forceN_eq, Bool.and_eq_true] at h
    · rcases le_total B (((b0 + b1) / 2 : ℕ) / 2 ^ 10) with k | k
      · exact cChk_spec c1 H B8 hY h.1 a1 k a3 a4
      · exact cChk_spec c1 H B8 hY h.2 k a2 a3 a4
    · rcases le_total y (((z0 + z1) / 2 : ℕ) / 2 ^ 14) with k | k
      · exact cChk_spec c1 H B8 hY h.1 a1 a2 a3 k
      · exact cChk_spec c1 H B8 hY h.2 a1 a2 k a4

/-- **The series and the factor in front**: their errors, for `I_y(B, A)` and, with what it loses, for `1 - I_y(B, A)`. -/
theorem ser_cell {c : ℕ} (hA : 8 ≤ A) (h1 : 1 ≤ B) (hc : c < 8) (cB : c ≤ B) (Bc : B < c + 1) (h0 : 0 < y)
    (h : 2 * (A + (B - 1) / 2) * y ≤ B * (1 + 1 / 2 ^ 40) * (2 - y)) :
    y ≤ 13 / 25 ∧ srE A B y 60 + (ggRho c + 60) / 1000 ≤ 63 / 10 ∧ (srE A B y 60 + (ggRho c + 60) / 1000) * srS A B y 0 ≤ 63 / 10 * srW A y (c - 1) B ∧
      (srE A B y 60 + (ggRho c + 60) / 1000) * srS A B y 0 ≤ 4 * B := by
  have c1 : 1 ≤ c := by
    by_contra k
    have : c = 0 := by omega
    rw [this, Nat.cast_zero] at Bc; linarith only [Bc, h1]
  have c7 : (c : ℝ) ≤ 7 := by exact_mod_cast Nat.le_of_lt_succ hc
  have B8 : B ≤ 8 := by linarith only [Bc, c7]
  have By : 0 < B * y := by positivity
  have hY : y * (15 + 2 * B) ≤ 2 * B * (1 + 1 / 2 ^ 40) := by
    have := mul_le_mul_of_nonneg_right hA h0.le
    linarith only [this, h, By]
  have y1 : y ≤ 13 / 25 := by
    by_contra k
    have k := not_le.1 k
    have := mul_lt_mul_of_pos_right k (by linarith only [h1] : 0 < 15 + 2 * B)
    linarith only [this, hY, B8]
  have H : Hy A B y := ⟨hA, h1, h0, y1, by linarith only [h, By]⟩
  refine ⟨y1, cChk_spec c1 H B8 hY (cChk_ok c hc c1) ?_ ?_ ?_ ?_⟩
  · push_cast; linarith only [cB]
  · push_cast; linarith only [Bc]
  · rw [Nat.cast_zero, zero_div]; exact h0.le
  · exact y1.trans (by norm_num)

end Mathri.Special.BetaincReg.F64
