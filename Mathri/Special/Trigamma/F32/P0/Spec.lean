/-
The binary32 `trigamma` for `x > 0` is within one ulp, with no axiom (`fn_spec`): the binary64 value
is within `2^-27` of `ψ₁(x)`, relatively, `2^-28` of it from the truncated series (`psi1_large`) and
the rest from rounding (`Ap`), and it is rounded once.
-/
module

public import Mathri.Special.Trigamma.F32.P0.Fn
public import Mathri.Special.Trigamma.Spec
import Mathri.Special.Trigamma.Real
import Mathri.Special.Trigamma.F32.P0.Ap
import Mathri.F32.Cmp
import Mathri.F32.Ends
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Grid
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Special.Trigamma

set_option exponentiation.threshold 2000

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

private theorem one64 : Fin64 (c64 k1) ∧ val (c64 k1) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := k1) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem small600 : (1 : ℝ) / 2 ^ 600 ≤ 1 / 2 ^ 300 :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))

private theorem big600 : (2 : ℝ) ^ 300 ≤ 2 ^ 600 := pow_le_pow_right₀ (by norm_num) (by norm_num)

/-- **The series**, for `z` between `8` and `2^129`. -/
private theorem asy_ap {z : Binary64} {Z : ℝ} (h : Ap 2 z Z) (h8 : 8 ≤ Z) (hi : Z ≤ 2 ^ 129) :
    Ap 177 (asyF z) (G Z) := by
  obtain ⟨f1, v1⟩ := one64
  have hZ : 0 < Z := h.pos
  have hw := h.inv (by norm_num) f1 v1
  have w1 : 1 / Z ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
  have w0 : 1 / 2 ^ 129 ≤ 1 / Z := one_div_le_one_div_of_le hZ hi
  have eG : G Z = 1 / Z * (1 + 1 / Z * (1 / 2 + 1 / Z * (1 / 6 - 1 / Z * (1 / Z) *
      (1 / 30 - 1 / Z * (1 / Z) * (1 / 42))))) := by
    unfold G; field_simp; ring
  rw [eG]
  unfold asyF polF
  generalize 1 / Z = W at hw w1 w0 ⊢
  generalize c64 k1 / z = w at hw ⊢
  have hW : 0 < W := hw.pos
  have s6 := small600
  have b6 := big600
  have q1 : W * W ≤ 1 / 64 := by
    have := mul_le_mul w1 w1 hW.le (by norm_num); linarith only [this]
  have q0 : 1 / 2 ^ 258 ≤ W * W := by
    have := mul_le_mul w0 w0 (by positivity) hW.le
    rwa [one_div_mul_one_div, ← pow_add] at this
  have b300 : (2 : ℝ) ≤ 2 ^ 300 := by norm_num
  have hq := hw.mul hw (by norm_num) (by norm_num)
    (by linarith only [s6, q0, show (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 258 by norm_num])
    (by linarith only [b6, q1, b300])
  generalize W * W = Q at hq q1 q0 ⊢
  generalize w * w = q at hq ⊢
  have hQ : 0 < Q := hq.pos
  have lo0 : ∀ {r : ℝ}, 1 / 1000 ≤ r → 1 / 2 ^ 600 ≤ r := fun h =>
    s6.trans (le_trans (by norm_num) h)
  have hi0 : ∀ {r : ℝ}, r ≤ 2 → r ≤ 2 ^ 600 := fun h => h.trans (b300.trans b6)
  have c42 : Ap 1 (c64 k42) (1 / 42) := ap_const (q := 6862628003612184 / 2 ^ 58)
    (by decide +kernel) (by push_cast; rw [abs_le]; constructor <;> norm_num)
    (lo0 (by norm_num)) (hi0 (by norm_num))
  have c30 : Ap 1 (c64 k30) (1 / 30) := ap_const (q := 4803839602528529 / 2 ^ 57)
    (by decide +kernel) (by push_cast; rw [abs_le]; constructor <;> norm_num)
    (lo0 (by norm_num)) (hi0 (by norm_num))
  have c6 : Ap 1 (c64 k6) (1 / 6) := ap_const (q := 6004799503160661 / 2 ^ 55)
    (by decide +kernel) (by push_cast; rw [abs_le]; constructor <;> norm_num)
    (lo0 (by norm_num)) (hi0 (by norm_num))
  have c2 : Ap 1 (c64 k2) (1 / 2) := ap_const (q := 1 / 2)
    (by decide +kernel) (by push_cast; norm_num) (lo0 (by norm_num)) (hi0 (by norm_num))
  have c1 : Ap 1 (c64 k1) 1 := ap_const (q := 1)
    (by decide +kernel) (by push_cast; norm_num) (lo0 (by norm_num)) (hi0 (by norm_num))
  have t : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 258 * (1 / 42) := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 258 * (1 / 40) := by norm_num
  have t3 : (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 129 * (1 / 10) := by norm_num
  -- `Q/42 ≤ 1/2688`
  have a1 := hq.mul c42 (by norm_num) (by norm_num) (by linarith only [q0, s6, t])
    (hi0 (by linarith only [q1]))
  have a2 := (c30.mono (show 1 ≤ 13 by norm_num)).sub (a1.mono (by norm_num)) (by norm_num)
    (by linarith only [q1])
  have b2 : 1 / 40 ≤ 1 / 30 - Q * (1 / 42) ∧ 1 / 30 - Q * (1 / 42) ≤ 1 / 30 :=
    ⟨by linarith only [q1], by linarith only [hQ]⟩
  generalize 1 / 30 - Q * (1 / 42) = B at a2 b2 ⊢
  generalize c64 k30 - q * c64 k42 = b at a2 ⊢
  have m1 : 1 / 2 ^ 258 * (1 / 40) ≤ Q * B := mul_le_mul q0 b2.1 (by norm_num) hQ.le
  have m2 : Q * B ≤ 1 / 64 * (1 / 30) := mul_le_mul q1 b2.2 (by linarith only [b2.1]) (by norm_num)
  have a3 := hq.mul a2 (by norm_num) (by norm_num) (by linarith only [m1, s6, t2])
    (hi0 (by linarith only [m2]))
  have a4 := (c6.mono (show 1 ≤ 52 by norm_num)).sub (a3.mono (by norm_num)) (by norm_num)
    (by linarith only [m2])
  have b4 : 1 / 8 ≤ 1 / 6 - Q * B ∧ 1 / 6 - Q * B ≤ 1 / 6 := by
    have : 0 < Q * B := lt_of_lt_of_le (by positivity) m1
    exact ⟨by linarith only [m2], by linarith only [this]⟩
  generalize 1 / 6 - Q * B = C at a4 b4 ⊢
  generalize c64 k6 - q * b = c at a4 ⊢
  have n1 : 1 / 2 ^ 129 * (1 / 8) ≤ W * C := mul_le_mul w0 b4.1 (by norm_num) hW.le
  have n2 : W * C ≤ 1 / 8 * (1 / 6) := mul_le_mul w1 b4.2 (by linarith only [b4.1]) (by norm_num)
  have a5 := hw.mul a4 (by norm_num) (by norm_num) (by linarith only [n1, s6, t3]) (hi0 (by linarith only [n2]))
  have a6 := (c2.mono (show 1 ≤ 163 by norm_num)).add (a5.mono (by norm_num)) (by norm_num)
    (hi0 (by linarith only [n2]))
  have b6' : 1 / 2 ≤ 1 / 2 + W * C ∧ 1 / 2 + W * C ≤ 1 := by
    have : 0 < W * C := lt_of_lt_of_le (by positivity) n1
    exact ⟨by linarith only [this], by linarith only [n2]⟩
  generalize 1 / 2 + W * C = D at a6 b6' ⊢
  generalize c64 k2 + w * c = d at a6 ⊢
  have p1 : 1 / 2 ^ 129 * (1 / 2) ≤ W * D := mul_le_mul w0 b6'.1 (by norm_num) hW.le
  have p2 : W * D ≤ 1 / 8 * 1 := mul_le_mul w1 b6'.2 (by linarith only [b6'.1]) (by norm_num)
  have a7 := hw.mul a6 (by norm_num) (by norm_num) (by linarith only [p1, s6, t3]) (hi0 (by linarith only [p2]))
  have a8 := (c1.mono (show 1 ≤ 170 by norm_num)).add (a7.mono (by norm_num)) (by norm_num)
    (hi0 (by linarith only [p2]))
  have b8 : 1 ≤ 1 + W * D ∧ 1 + W * D ≤ 2 := by
    have : 0 < W * D := lt_of_lt_of_le (by positivity) p1
    exact ⟨by linarith only [this], by linarith only [p2]⟩
  generalize 1 + W * D = F at a8 b8 ⊢
  generalize c64 k1 + w * d = f at a8 ⊢
  have r1 : 1 / 2 ^ 129 * 1 ≤ W * F := mul_le_mul w0 b8.1 (by norm_num) hW.le
  have r2 : W * F ≤ 1 / 8 * 2 := mul_le_mul w1 b8.2 (by linarith only [b8.1]) (by norm_num)
  exact (hw.mul a8 (by norm_num) (by norm_num) (by linarith only [r1, s6, t3])
    (hi0 (by linarith only [r2]))).mono (by norm_num)

/-! ## The sum below `8` -/

private theorem shift_ap {x : Binary64} {X : ℝ} (hx : Ap 0 x X) (h8 : X ≤ 8) {w n : ℕ}
    (hw : decodes w n = true) (hn : n ≤ 8) : Ap 2 (x + c64 w) (X + n) := by
  obtain ⟨f, v⟩ := of_decodes hw
  have hX := hx.pos
  have hn' : (n : ℝ) ≤ 8 := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have b6 := big600
  have hi : X + n ≤ 2 ^ 600 := by linarith only [h8, hn', b6, show (16 : ℝ) ≤ 2 ^ 300 by norm_num]
  rcases Nat.eq_zero_or_pos n with rfl | h0
  · -- `x + 0`: the bound of one rounding, from the grid
    have hvx : val x = X := by have := hx.err; simp at this; linarith only [this]
    have v0 : val (c64 w) = 0 := by rw [v]; norm_num
    have hs : val x + val (c64 w) = val x := by rw [v0, add_zero]
    have fs := add_fin hx.fin f (by
      rw [hs, hvx, abs_of_pos hX]
      exact (h8.trans (by norm_num : (8 : ℝ) ≤ 2 ^ (3 : ℤ))).trans
        (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
    refine ⟨fs, by push_cast; linarith only [hx.lo], hi, ?_⟩
    have hv : val (x + c64 w) = X := by
      rw [add_val fs, hs, roundAt_of_onGrid (onGrid_val hx.fin), hvx]
    rw [hv]; push_cast; simp; positivity
  · have hc : Ap 0 (c64 w) (n : ℝ) := ap_exact f (by rw [v]; norm_num)
      (by have : (1 : ℝ) ≤ n := by exact_mod_cast h0
          exact le_trans (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)) this)
      (by linarith only [hi, hX])
    exact (hx.add hc (by norm_num) hi).mono (by norm_num)

/-- One term added to a sum. -/
private theorem step_ap {x t : Binary64} {X T U : ℝ} {k : ℕ} (hx : Ap 0 x X) (h8 : X ≤ 8)
    (hlo : 1 / 2 ^ 64 ≤ X) {w n : ℕ} (hw : decodes w n = true) (hn : n ≤ 8) (ht : Ap k t T)
    (hk : 8 ≤ k) (hk' : k ≤ 1000) (hT : T ≤ U) (hU : U ≤ 2 ^ 200) :
    Ap (k + 1) (termF x w + t) (1 / (X + n) ^ 2 + T) ∧ 1 / (X + n) ^ 2 + T ≤ 2 ^ 128 + U := by
  obtain ⟨f1, v1⟩ := one64
  have a := shift_ap hx h8 hw hn
  have s6 := small600
  have b6 := big600
  have hn' : (n : ℝ) ≤ 8 := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have l : 1 / 2 ^ 64 ≤ X + n := by linarith only [hlo, hn0]
  have u' : X + n ≤ 16 := by linarith only [h8, hn']
  have l2 : 1 / 2 ^ 128 ≤ (X + n) * (X + n) := by
    have := mul_le_mul l l (by positivity) a.pos.le
    linarith only [this, show (1 : ℝ) / 2 ^ 64 * (1 / 2 ^ 64) = 1 / 2 ^ 128 by norm_num]
  have u2 : (X + n) * (X + n) ≤ 16 * 16 := mul_le_mul u' u' a.pos.le (by norm_num)
  have m := a.mul a (by norm_num) (by norm_num)
    (by linarith only [l2, s6, show (1 : ℝ) / 2 ^ 300 ≤ 1 / 2 ^ 128 by norm_num])
    (by linarith only [u2, b6, show (256 : ℝ) ≤ 2 ^ 300 by norm_num])
  have i := m.inv (by norm_num) f1 v1
  have e : 1 / (X + n) ^ 2 = 1 / ((X + n) * (X + n)) := by rw [sq]
  have hb : 1 / ((X + n) * (X + n)) ≤ 2 ^ 128 := by
    rw [div_le_iff₀ m.pos]
    have := mul_le_mul_of_nonneg_left l2 (by positivity : (0 : ℝ) ≤ 2 ^ 128)
    linarith only [this, show (2 : ℝ) ^ 128 * (1 / 2 ^ 128) = 1 by norm_num]
  rw [e]
  have hs : 1 / ((X + n) * (X + n)) + T ≤ 2 ^ 128 + U := by linarith only [hb, hT]
  exact ⟨(i.mono (by omega)).add ht hk' (by
    linarith only [hs, hU, b6, show (2 : ℝ) ^ 128 + 2 ^ 200 ≤ 2 ^ 300 by norm_num]), hs⟩

/-- **The sum below `8`** and the bound of its truncation. -/
private theorem sum_ap {x : Binary64} {X : ℝ} (hx : Ap 0 x X) (h8 : X ≤ 8) (hlo : 1 / 2 ^ 64 ≤ X) :
    ∃ Y, Ap 185 (sumF x) Y ∧ psi1 X ≤ Y ∧ Y ≤ psi1 X + 1 / 2 ^ 28 * psi1 X := by
  have hX := hx.pos
  have hz := shift_ap hx h8 (w := k8) (n := 8) (by decide +kernel) le_rfl
  have hL := psi1_large (z := X + (8 : ℕ)) (by push_cast; linarith only [hX])
  have a0 := asy_ap hz (by push_cast; linarith only [hX])
    (by push_cast; linarith only [h8, show (16 : ℝ) ≤ 2 ^ 129 by norm_num])
  obtain ⟨a1, u1⟩ := step_ap hx h8 hlo (w := 0x401c000000000000) (n := 7) (by decide +kernel)
    (by norm_num) a0 (by norm_num) (by norm_num) hL.2.2.2 (by norm_num)
  obtain ⟨a2, u2⟩ := step_ap hx h8 hlo (w := 0x4018000000000000) (n := 6) (by decide +kernel)
    (by norm_num) a1 (by norm_num) (by norm_num) u1 (by norm_num)
  obtain ⟨a3, u3⟩ := step_ap hx h8 hlo (w := 0x4014000000000000) (n := 5) (by decide +kernel)
    (by norm_num) a2 (by norm_num) (by norm_num) u2 (by norm_num)
  obtain ⟨a4, u4⟩ := step_ap hx h8 hlo (w := 0x4010000000000000) (n := 4) (by decide +kernel)
    (by norm_num) a3 (by norm_num) (by norm_num) u3 (by norm_num)
  obtain ⟨a5, u5⟩ := step_ap hx h8 hlo (w := 0x4008000000000000) (n := 3) (by decide +kernel)
    (by norm_num) a4 (by norm_num) (by norm_num) u4 (by norm_num)
  obtain ⟨a6, u6⟩ := step_ap hx h8 hlo (w := 0x4000000000000000) (n := 2) (by decide +kernel)
    (by norm_num) a5 (by norm_num) (by norm_num) u5 (by norm_num)
  obtain ⟨a7, u7⟩ := step_ap hx h8 hlo (w := k1) (n := 1) (by decide +kernel)
    (by norm_num) a6 (by norm_num) (by norm_num) u6 (by norm_num)
  obtain ⟨a8, -⟩ := step_ap hx h8 hlo (w := 0) (n := 0) (by decide +kernel)
    (by norm_num) a7 (by norm_num) (by norm_num) u7 (by norm_num)
  refine ⟨_, a8, ?_⟩
  -- the recurrence, eight times
  have r0 := psi1_step hX
  have r1 := psi1_step (x := X + 1) (by linarith only [hX])
  have r2 := psi1_step (x := X + 2) (by linarith only [hX])
  have r3 := psi1_step (x := X + 3) (by linarith only [hX])
  have r4 := psi1_step (x := X + 4) (by linarith only [hX])
  have r5 := psi1_step (x := X + 5) (by linarith only [hX])
  have r6 := psi1_step (x := X + 6) (by linarith only [hX])
  have r7 := psi1_step (x := X + 7) (by linarith only [hX])
  rw [show X + 1 + 1 = X + 2 by ring] at r1
  rw [show X + 2 + 1 = X + 3 by ring] at r2
  rw [show X + 3 + 1 = X + 4 by ring] at r3
  rw [show X + 4 + 1 = X + 5 by ring] at r4
  rw [show X + 5 + 1 = X + 6 by ring] at r5
  rw [show X + 6 + 1 = X + 7 by ring] at r6
  rw [show X + 7 + 1 = X + 8 by ring] at r7
  have p : ∀ {y : ℝ}, 0 ≤ 1 / y ^ 2 := fun {y} => by positivity
  have g0 := p (y := X)
  have g1 := p (y := X + 1)
  have g2 := p (y := X + 2)
  have g3 := p (y := X + 3)
  have g4 := p (y := X + 4)
  have g5 := p (y := X + 5)
  have g6 := p (y := X + 6)
  have g7 := p (y := X + 7)
  push_cast at hL ⊢
  rw [add_zero]
  obtain ⟨l1, l2, l3, -⟩ := hL
  have hle : psi1 (X + 8) ≤ psi1 X := by
    linarith only [r0, r1, r2, r3, r4, r5, r6, r7, g0, g1, g2, g3, g4, g5, g6, g7]
  have h28 : 1 / 2 ^ 28 * (1 / (X + 8)) ≤ 1 / 2 ^ 28 * psi1 X :=
    mul_le_mul_of_nonneg_left (l1.trans hle) (by positivity)
  exact ⟨by linarith only [r0, r1, r2, r3, r4, r5, r6, r7, l2],
    by linarith only [r0, r1, r2, r3, r4, r5, r6, r7, l3, h28]⟩

/-! ## The function -/

/-- The last rounding. -/
private theorem last {y : Binary64} {Y v : ℝ} (hy : Ap 185 y Y) (h1 : v ≤ Y)
    (h2 : Y ≤ v + 1 / 2 ^ 28 * v) (hv : 0 < v) (hm : v ≤ 2 ^ 128 - 2 ^ 105) :
    F32.Fin32 (rndF y) ∧ |F32.val (rndF y) - v| ≤ F32.ulp v := by
  have he := hy.err
  push_cast at he
  have hd : |val y - v| ≤ 2 ^ (-25 : ℤ) * |v| := by
    rw [abs_of_pos hv, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    have := abs_add_le (val y - Y) (Y - v)
    rw [show val y - Y + (Y - v) = val y - v by ring, abs_of_nonneg (sub_nonneg.2 h1)] at this
    linarith only [this, he, h2, hv]
  have hd2 : |val y - v| ≤ 1 / 2 ^ 26 * v := by
    have := abs_add_le (val y - Y) (Y - v)
    rw [show val y - Y + (Y - v) = val y - v by ring, abs_of_nonneg (sub_nonneg.2 h1)] at this
    linarith only [this, he, h2, hv]
  have hr : |val y| ≤ (Model.posMaxFinite F32.fmt).toReal := by
    rw [F32.posMax_eq]
    have := abs_sub_abs_le_abs_sub (val y) v
    rw [abs_of_pos hv] at this
    linarith only [this, hd2, hm, show (2 : ℝ) ^ 128 - 2 ^ 105 + 1 / 2 ^ 26 * (2 ^ 128 - 2 ^ 105) ≤
      16777215 * 2 ^ 104 by norm_num]
  obtain ⟨f, e⟩ := rnd_spec_max hy.fin hr
  exact ⟨f, e ▸ F32.faithful (hd.trans (F32.half_ulp_rel v))⟩

private theorem word_nat (x : Binary32) :
    (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
  F32.word32_toNat x

private theorem test_nat {w : ℕ} (hw : w < 2 ^ 32) :
    (BitVec.ofNat 32 w - 1#32).toNat < (0x7f7fffff#32).toNat ↔ 1 ≤ w ∧ w < 0x7f800000 := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw,
    show (1 : ℕ) % 2 ^ 32 = 1 from rfl, show (0x7f7fffff#32).toNat = 0x7f7fffff from rfl]
  omega

private theorem not_pos_nan {x : Binary32} (h31 : 2 ^ 31 < ExecFloat.Binary.toNatBits x ∨
    2 ^ 31 - 2 ^ 23 < ExecFloat.Binary.toNatBits x ∧ ExecFloat.Binary.toNatBits x < 2 ^ 31) :
    ExecFloat.Binary.isNaN (triF x) = true := by
  have hw := F32.bits32_lt x
  unfold triF
  dsimp only
  rw [ite_eq_right (fun h => by have := (test_nat hw).1 h; omega),
    ite_eq_right (fun h => by
      have := congrArg BitVec.toNat h
      rw [F32.word_abs_toNat _ hw] at this
      simp at this; omega),
    ite_eq_right (fun h => by
      have := congrArg BitVec.toNat h
      rw [word_nat] at this
      simp at this; omega)]
  decide

/-- **`mathri_trigammaf_p0` keeps its promise.** -/
theorem fn_spec (name : String) : TrigammaSpec32 (fn name).run 0 := by
  rw [funext (fn_run name)]
  refine ⟨fun x hx h0 => ?_, by decide +kernel, by decide +kernel, by decide +kernel,
    fun x hx h0 => ?_, by decide +kernel, fun x hx => ?_⟩
  · have hw := F32.bits32_lt x
    obtain ⟨w1, w2⟩ := F32.word_pos hx h0
    have hfw := (F32.fin_iff_word x).1 hx
    have hm : ExecFloat.Binary.toNatBits x % 2 ^ 31 = ExecFloat.Binary.toNatBits x := by omega
    have ha : |F32.val x| = F32.val x := abs_of_pos h0
    have hpsi := psi1_pos h0
    have hv0 : 0 < psi1 (F32.val x) := lt_trans (by positivity) hpsi
    have hmax : F32.maxR = 2 ^ 128 - 2 ^ 104 := by rw [F32.maxR, F32.posMax_eq]; norm_num
    rw [abs_of_pos hv0, zpow_zero, one_mul]
    unfold triF
    dsimp only
    rw [ite_eq_left ((test_nat hw).2 (by omega)), word_nat,
      show (0x1f800001#32).toNat = 0x1f800001 from rfl, show (0x41000000#32).toNat = 0x41000000 from rfl]
    by_cases hs : ExecFloat.Binary.toNatBits x < 0x1f800001
    · -- the overflow
      rw [ite_eq_left hs]
      have hle : F32.val x ≤ 1 / 2 ^ 64 := by
        have hc := F32.word_cmp32 hx (c := 0x1f800000) (by norm_num)
        rw [show F32.wordAbs32 0x1f800000 = 1 / 2 ^ 64 by unfold F32.wordAbs32; norm_num, hm, ha] at hc
        rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) 0x1f800000 with h | h
        · exact (hc.1 h).le
        · exact (hc.2.1 (by omega)).le
      have hbig : 2 ^ 128 ≤ 1 / F32.val x ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        have := pow_le_pow_left₀ h0.le hle 2
        have h2 := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 ^ 128)
        linarith only [h2, show (2 : ℝ) ^ 128 * (1 / 2 ^ 64) ^ 2 = 1 by norm_num]
      refine ⟨fun h => ?_, fun _ => ?_⟩
      · exfalso; rw [hmax] at h; linarith only [h, hpsi, hbig, show (0 : ℝ) < 2 ^ 104 by norm_num]
      · unfold Mathri.Tgamma.Ovf
        rw [ite_eq_left hv0]
        exact Or.inl (by decide +kernel)
    rw [ite_eq_right hs]
    have hlo : (1 + 1 / 2 ^ 23) / 2 ^ 64 ≤ F32.val x := by
      have hc := F32.word_cmp32 hx (c := 0x1f800001) (by norm_num)
      rw [show F32.wordAbs32 0x1f800001 = (1 + 1 / 2 ^ 23) / 2 ^ 64 by unfold F32.wordAbs32; norm_num,
        hm, ha] at hc
      rcases Nat.lt_or_ge 0x1f800001 (ExecFloat.Binary.toNatBits x) with h | h
      · exact (hc.2.2 h).le
      · exact (hc.2.1 (by omega)).ge
    obtain ⟨fx, vx⟩ := ext_spec hx
    have hx128 : F32.val x ≤ 2 ^ 128 := by
      have := F32.abs_val_lt x hx; rw [ha] at this; exact_mod_cast this.le
    have hap : Ap 0 (extF x) (F32.val x) := ap_exact fx vx
      (small600.trans (le_trans (by norm_num) hlo))
      (hx128.trans ((by norm_num : (2 : ℝ) ^ 128 ≤ 2 ^ 300).trans big600))
    -- no overflow
    have hno : psi1 (F32.val x) ≤ 2 ^ 128 - 2 ^ 105 := by
      have h1 : 1 / F32.val x ^ 2 ≤ 2 ^ 128 / (1 + 1 / 2 ^ 23) ^ 2 := by
        have := one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlo 2)
        refine this.trans (le_of_eq ?_)
        field_simp
      have h2 : (2 : ℝ) ^ 128 / (1 + 1 / 2 ^ 23) ^ 2 ≤ 2 ^ 128 - 2 ^ 105 - 1000 := by
        rw [div_le_iff₀ (by positivity)]; norm_num
      have h3 : psi1 (F32.val x + 1) ≤ 1000 := by
        have h4 : 1 ≤ F32.val x + 1 := by linarith only [h0]
        have hp : ∀ n : ℕ, 1 / (F32.val x + 1) ^ n ≤ 1 := fun n =>
          (div_le_one (by positivity)).2 (one_le_pow₀ h4)
        have hG := psi1_le (z := F32.val x + 1) (by linarith only [h4])
        have e : G (F32.val x + 1) = 1 / (F32.val x + 1) ^ 1 + 1 / 2 * (1 / (F32.val x + 1) ^ 2) +
            1 / 6 * (1 / (F32.val x + 1) ^ 3) - 1 / 30 * (1 / (F32.val x + 1) ^ 5) +
              1 / 42 * (1 / (F32.val x + 1) ^ 7) := by unfold G; field_simp
        have h5 : 0 ≤ 1 / (F32.val x + 1) ^ 5 := by positivity
        rw [e] at hG
        linarith only [hG, hp 1, hp 2, hp 3, hp 7, h5]
      rw [psi1_step h0]
      linarith only [h1, h2, h3]
    have key : F32.Fin32 (if ExecFloat.Binary.toNatBits x < 0x41000000 then rndF (sumF (extF x))
          else rndF (asyF (extF x))) ∧
        |F32.val (if ExecFloat.Binary.toNatBits x < 0x41000000 then rndF (sumF (extF x))
          else rndF (asyF (extF x))) - psi1 (F32.val x)| ≤ F32.ulp (psi1 (F32.val x)) := by
      have hc := F32.word_cmp32 hx (c := 0x41000000) (by norm_num)
      rw [show F32.wordAbs32 0x41000000 = 8 by unfold F32.wordAbs32; norm_num, hm, ha] at hc
      by_cases h8 : ExecFloat.Binary.toNatBits x < 0x41000000
      · rw [ite_eq_left h8]
        obtain ⟨Y, y1, y2, y3⟩ := sum_ap hap (hc.1 h8).le (le_trans (by norm_num) hlo)
        exact last y1 y2 y3 hv0 hno
      · rw [ite_eq_right h8]
        have h8' : 8 ≤ F32.val x := by
          rcases (not_lt.1 h8).eq_or_lt with h | h
          · exact (hc.2.1 h.symm).ge
          · exact (hc.2.2 h).le
        obtain ⟨l1, l2, l3, -⟩ := psi1_large h8'
        have a := asy_ap (hap.mono (by norm_num)) h8' (hx128.trans (by norm_num))
        have := mul_le_mul_of_nonneg_left l1 (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 28)
        exact last (a.mono (by norm_num)) l2 (by linarith only [l3, this]) hv0 hno
    exact ⟨fun _ => key, fun h => absurd h (not_lt.2 (by
      rw [hmax]; linarith only [hno, show (2 : ℝ) ^ 104 ≤ 2 ^ 105 by norm_num]))⟩
  · refine not_pos_nan (Or.inl ?_)
    have h1 := F32.word_neg hx h0
    rcases h1.eq_or_lt with h | h
    · exact absurd ((F32.val_word_sign x hx).2.2.2 (by rw [← h]; rfl)) h0.ne
    · exact h
  · have hn := F32.nan_ax hx
    have hw := F32.bits32_lt x
    rw [F32.ax_toNat, show (0x7f800001#32).toNat = 0x7f800001 from rfl] at hn
    exact not_pos_nan (by omega)

end Mathri.Special.Trigamma
