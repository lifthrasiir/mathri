/-
The fast kernel of the binary32 `digamma` in every rounding mode (`Mathri.Special.Digamma.F32.P0.Ker`), argument by argument:

* `kerM_fin`: at a finite `x` that is no pole it returns `und`, or rounds a binary64 within `2^-26·|ψ(x)|` of `ψ(x)`;
* `kerM_pole`: at a negative integer it returns `pol`;
* `kerM_spe`: at `±0`, `±∞` and NaN it returns `spe`.
-/
module

public import Mathri.Special.Digamma.F32.P0.Ker
public import Mathri.Special.Digamma.Real
import Mathri.Special.Digamma.F32.P0.KerErr
import Mathri.Asinh.F32.AnyMode.Ops
import Mathri.F32.Cmp
import Mathri.F32.Ends
import Mathri.F32.Word
import Mathri.F32.Bits
import Mathri.F32.Sign
import Mathri.F32.Grid
import Mathri.F32.EFT
import Mathri.F32.Class
import Mathri.F64.Class
import Mathri.F64.Exact
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.Real.Log2
import Mathri.Special.F32.AnyLarge

@[expose] public section

namespace Mathri.Special.Digamma.F32.Fast

open Mathri.IR Mathri.F64 Mathri.Asinh Mathri.Special.Digamma FloatLib.Floats

set_option exponentiation.threshold 2000

private theorem one64 : Fin64 (d64 w1) ∧ val (d64 w1) = 1 := by
  have := of_decodes (w := w1) (q := 1) (by decide +kernel); push_cast at this; exact this

/-! ## Bounds of `ψ` -/

private theorem psi_by {b : ℝ} (hb : 0 < b) : Real.log (b + 8) - sR b - 8 / 100 ≤ psi b ∧ psi b ≤ Real.log (b + 8) - sR b + 1 / 100 := by
  have h := abs_le.1 (psi_ser8 (z := b + 8) (by linarith only [hb]))
  rw [psi_shift hb] at h
  have hA := aP_bd (v := 1 / (b + 8)) (by positivity) (one_div_le_one_div_of_le (by norm_num) (by linarith only [hb]))
  norm_num at h hA ⊢
  constructor
  · linarith only [h.1, hA.2]
  · linarith only [h.2, hA.1]

theorem psi_mid {b : ℝ} (h1 : 1 ≤ b) (h2 : b ≤ 2 ^ 25) : |psi b| ≤ 19 := by
  have hb : 0 < b := by linarith only [h1]
  have h := psi_by hb
  have hs := sR_le hb
  have e : 8 / b ≤ 8 := by rw [div_le_iff₀ hb]; linarith only [h1]
  have p : 0 < 1 / b := by positivity
  have l0 : 0 ≤ Real.log (b + 8) := Real.log_nonneg (by linarith only [h1])
  have l1 : Real.log (b + 8) ≤ 26 * Real.log 2 := by
    have := Real.log_le_log (show 0 < b + 8 by linarith only [hb]) (show b + 8 ≤ (2 : ℝ) ^ 26 by
      linarith only [h2, show (2 : ℝ) ^ 25 + 8 ≤ 2 ^ 26 by norm_num])
    rw [Real.log_pow] at this; push_cast at this; exact this
  have g2 := Mathri.Real.log2_lt
  rw [abs_le]; constructor <;> linarith only [h.1, h.2, hs.1, hs.2, e, p, l0, l1, g2]

theorem psi_one {b : ℝ} (h1 : 99 / 100 ≤ b) (h2 : b ≤ 101 / 100) : |psi b| ≤ 1 := by
  have hb : 0 < b := by linarith only [h1]
  have h := psi_by hb
  have k : ∀ n : ℝ, 0 ≤ n → 1 / (101 / 100 + n) ≤ 1 / (b + n) ∧ 1 / (b + n) ≤ 1 / (99 / 100 + n) := fun n hn =>
    ⟨one_div_le_one_div_of_le (by linarith only [hn, hb]) (by linarith only [h2]), one_div_le_one_div_of_le (by linarith only [hn]) (by linarith only [h1])⟩
  have k0 := k 0 le_rfl
  have k1 := k 1 (by norm_num); have k2 := k 2 (by norm_num); have k3 := k 3 (by norm_num); have k4 := k 4 (by norm_num)
  have k5 := k 5 (by norm_num); have k6 := k 6 (by norm_num); have k7 := k 7 (by norm_num)
  rw [add_zero] at k0
  rw [sR_eq hb] at h
  have l0 : 3 * Real.log 2 ≤ Real.log (b + 8) := by
    have := Real.log_le_log (show (0 : ℝ) < 2 ^ 3 by positivity) (show (2 : ℝ) ^ 3 ≤ b + 8 by linarith only [hb])
    rw [Real.log_pow] at this; push_cast at this; exact this
  have l1 : Real.log (b + 8) ≤ 4 * Real.log 2 := by
    have := Real.log_le_log (show 0 < b + 8 by linarith only [hb]) (show b + 8 ≤ (2 : ℝ) ^ 4 by linarith only [h2])
    rw [Real.log_pow] at this; push_cast at this; exact this
  have g1 := Mathri.Real.log2_gt
  have g2 := Mathri.Real.log2_lt
  norm_num at k0 k1 k2 k3 k4 k5 k6 k7 h ⊢
  rw [abs_le]
  constructor
  · linarith only [h.1, l0, g1, k0.2, k1.2, k2.2, k3.2, k4.2, k5.2, k6.2, k7.2]
  · linarith only [h.2, l1, g2, k0.1, k1.1, k2.1, k3.1, k4.1, k5.1, k6.1, k7.1]

/-! ## The ways to the last rounding, over the reals -/

private theorem pos_fin {y P U : ℝ} (h : |y - P| ≤ 10 / 2 ^ 39 + U / 2 ^ 41) (hy : 255 / 256 / 2 ^ 9 ≤ |y|) (hP : 4 ≤ U → U * (1 / 4) ≤ |P|) :
    |y - P| ≤ 1 / 2 ^ 26 * |P| := by
  rcases le_total U 4 with c | c
  · have h1 := abs_sub_abs_le_abs_sub y P
    norm_num at h hy ⊢
    linarith only [h, hy, h1, c]
  · have := hP c
    norm_num at h ⊢
    linarith only [h, this, c]

private theorem neg_fin' {y a c p C U : ℝ} (hU : 1 ≤ U) (h1 : |a - p| ≤ 10 / 2 ^ 39 + 1 / 2 ^ 41) (h2 : |c - C| ≤ 3 / 2 ^ 39 + U / 2 ^ 46)
    (h3 : |y - (a + c)| ≤ (24 + 3 * U) / 2 ^ 52 + 1 / 2 ^ 60) (hp : |p| ≤ 19) (hC : U - 3 ≤ |C|) (hy : 255 / 256 / 2 ^ 9 ≤ |y|) :
    |y - (p + C)| ≤ 1 / 2 ^ 26 * |p + C| := by
  have h : |y - (p + C)| ≤ 27 / 2 / 2 ^ 39 + U / 2 ^ 45 := by
    have t1 := abs_add_le (y - (a + c)) ((a - p) + (c - C))
    have t2 := abs_add_le (a - p) (c - C)
    rw [show y - (a + c) + ((a - p) + (c - C)) = y - (p + C) by ring] at t1
    norm_num at h1 h2 h3 ⊢
    linarith only [t1, t2, h1, h2, h3, hU]
  rcases le_total U 64 with c | c
  · have h1 := abs_sub_abs_le_abs_sub y (p + C)
    norm_num at h hy ⊢
    linarith only [h, hy, h1, c]
  · have t := abs_sub_abs_le_abs_sub C (-p)
    rw [abs_neg, sub_neg_eq_add, add_comm C p] at t
    norm_num at h ⊢
    linarith only [h, t, hC, hp, c]

/-! ## The reduction -/

private theorem q50 {z : ℝ} {j : ℤ} (hj : z = j * 2 ^ (-50 : ℤ)) (h : |z| < 2 ^ 3) : OnGrid z := by
  rw [hj]
  refine onGrid_of_int _ _ ?_ (by norm_num)
  rw [hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-50 : ℤ))] at h
  have : |(j : ℝ)| < 2 ^ 53 := by norm_num at h ⊢; linarith only [h]
  rw [← Int.cast_abs] at this; exact_mod_cast this

/-- **The reduction**, exact. -/
theorem frM_spec (m : Mode) {f : Binary64} (ff : Fin64 f) {j : ℤ} (hj : val f = j * 2 ^ (-50 : ℤ)) (h : |val f| ≤ 2 ^ 24) :
    ∃ K : ℤ, Fin64 (frM m f) ∧ val (frM m f) = val f - K ∧ |val f - K| ≤ 1 / 2 + 1 / 2 ^ 16 := by
  obtain ⟨fC, vC⟩ := wSh36_val
  obtain ⟨fs, vs⟩ := addM_spec m ff fC (by
    rw [vC]
    have := abs_add_le (val f) 103079215104
    rw [abs_of_pos (show (0 : ℝ) < 103079215104 by norm_num)] at this
    linarith only [this, h, show (2 : ℝ) ^ 24 + 103079215104 ≤ 2 ^ (1023 : ℤ) by norm_num])
  rw [vC] at vs
  obtain ⟨K, -, fK, vK, hK, -⟩ := near36_spec m fs (h.trans (by norm_num)) vs
  rw [abs_sub_comm] at hK
  have e : val f - K = ((j - K * 2 ^ 50 : ℤ) : ℝ) * 2 ^ (-50 : ℤ) := by rw [hj]; push_cast; norm_num; ring
  have g := q50 e (hK.trans_lt (by norm_num))
  obtain ⟨fr, vr⟩ := subM_spec m ff fK (by rw [vK]; exact hK.trans (by norm_num))
  rw [vK, roundAtM_of_onGrid m g] at vr
  exact ⟨K, fr, vr, hK⟩

private theorem word0 {v : Binary64} (fv : Fin64 v) :
    BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) <<< 1 = 0#64 ↔ val v = 0 := by
  have hw := toNatBits_lt64 v
  obtain ⟨-, -, h1, h2⟩ := F64.val_word_sign v fv
  have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits v) <<< 1 = 0#64) ↔ ExecFloat.Binary.toNatBits v % 2 ^ 63 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.shiftLeft_eq]
    simp only [BitVec.toNat_ofNat, Nat.zero_mod]
    omega
  rw [e]
  exact ⟨h2, fun h => by by_contra c; exact h1 c h⟩

/-! ## The arguments -/

private theorem wordNat {u : ℕ} (hu : u < 2 ^ 32) : (BitVec.ofNat 32 u).toNat = u := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu]

private theorem wordFin {u : ℕ} (hu : u < 2 ^ 32) :
    (BitVec.ofNat 32 u <<< 1 - 1#32).toNat < (0xfeffffff#32).toNat ↔ 0 < u % 2 ^ 31 ∧ u % 2 ^ 31 < 0x7f800000 := by
  rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, wordNat hu, Nat.shiftLeft_eq,
    show (1#32).toNat = 1 from rfl, show (0xfeffffff#32).toNat = 0xfeffffff from rfl]
  omega

private theorem wordAbs31 {u : ℕ} (hu : u < 2 ^ 32) : (BitVec.ofNat 32 u &&& 0x7fffffff#32).toNat = u % 2 ^ 31 := by
  rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hu, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- The multiples of `2^-50`. -/
private theorem grid50 {X : ℝ} (h : F32.OnGrid X) (h0 : 1 / 2 ^ 27 ≤ |X|) :
    (∃ j : ℤ, X = j * 2 ^ (-50 : ℤ)) ∧ (|X| ≤ 2 ^ 24 → OnGrid (1 + |X|)) := by
  obtain ⟨j, hj⟩ := F32.exists_int_of_le h (-27) (by norm_num at h0 ⊢; exact h0)
  rw [show ((-27 : ℤ) - 23) = -50 by norm_num] at hj
  refine ⟨⟨j, hj⟩, fun h1 => ?_⟩
  rcases lt_or_ge |X| 4 with h4 | h4
  · have e : 1 + |X| = ((2 ^ 50 + |j| : ℤ) : ℝ) * 2 ^ (-50 : ℤ) := by
      rw [hj, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-50 : ℤ))]; push_cast; norm_num; ring
    exact q50 e (by rw [abs_of_pos (by positivity)]; norm_num; linarith only [h4])
  · obtain ⟨i, hi⟩ := F32.exists_int_of_le h 2 (by norm_num; exact h4)
    rw [show ((2 : ℤ) - 23) = -21 by norm_num] at hi
    have e : 1 + |X| = ((2 ^ 21 + |i| : ℤ) : ℝ) * 2 ^ (-21 : ℤ) := by
      rw [hi, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-21 : ℤ))]; push_cast; norm_num; ring
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have h5 : |(i : ℝ)| * 2 ^ (-21 : ℤ) ≤ 2 ^ 24 := by
      rw [hi, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-21 : ℤ))] at h1; exact h1
    have h6 : |(i : ℝ)| ≤ 2 ^ 45 := by norm_num at h5 ⊢; linarith only [h5]
    rw [← Int.cast_abs] at h6
    have h7 : |i| ≤ 2 ^ 45 := by exact_mod_cast h6
    rw [abs_of_nonneg (by positivity)]; omega

section
variable (m : Mode) (last lastT : Binary64 → Binary32) (und pol spe : Binary32)

/-- At `±0`, `±∞` and NaN. -/
theorem kerM_spe {x : Binary32} (h : ¬ (0 < ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000)) :
    kerM m last lastT und pol spe x = spe := by
  unfold kerM
  dsimp only
  rw [ite_eq_right (fun c => h ((wordFin (F32.bits32_lt x)).1 c))]

/-- What is known of a finite `x ≠ 0` from `2^-27` on, and of what it is reduced from. -/
private theorem facts {x : Binary32} (fx : F32.Fin32 x) (h0 : 1 / 2 ^ 27 ≤ |F32.val x|) :
    Fin64 (extM m (ExecFloat.Binary.abs x)) ∧ val (extM m (ExecFloat.Binary.abs x)) = |F32.val x| ∧
      (|F32.val x| ≤ 2 ^ 24 → Fin64 (add64M m (extM m (ExecFloat.Binary.abs x)) (d64 w1)) ∧
        val (add64M m (extM m (ExecFloat.Binary.abs x)) (d64 w1)) = 1 + |F32.val x|) := by
  obtain ⟨fa, va⟩ := extM_spec m (F32.abs_fin fx)
  rw [F32.val_abs fx] at va
  refine ⟨fa, va, fun h1 => ?_⟩
  have g := (grid50 (F32.onGrid_val fx) h0).2 h1
  obtain ⟨f1, v1⟩ := addM_spec m fa one64.1 (by
    rw [va, one64.2, abs_of_pos (by positivity)]; linarith only [h1, show (2 : ℝ) ^ 24 + 1 ≤ 2 ^ (1023 : ℤ) by norm_num])
  rw [va, one64.2, add_comm |F32.val x| 1, roundAtM_of_onGrid m g] at v1
  exact ⟨f1, v1⟩

/-- At a negative integer. -/
theorem kerM_pole {x : Binary32} (fx : F32.Fin32 x) (hx : F32.val x < 0) (hn : ∃ n : ℤ, F32.val x = n) :
    kerM m last lastT und pol spe x = pol := by
  have hu := F32.bits32_lt x
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x fx
  have hf := (F32.fin_iff_word x).1 fx
  have u0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h => hx.ne (s4 h)
  have us : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by by_contra c; exact absurd (s1 (not_le.1 c)) (not_le.2 hx)
  obtain ⟨n, hn⟩ := hn
  have hX1 : 1 ≤ |F32.val x| := by
    have n0 : n ≠ 0 := by rintro rfl; rw [hn] at hx; simp at hx
    rw [hn, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs n0
  have hX0 : 1 / 2 ^ 27 ≤ |F32.val x| := le_trans (by norm_num) hX1
  have ut : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32000000 := fun h => by
    have := (F32.word_cmp32 fx (c := 0x32000000) (by norm_num)).1 h
    rw [show F32.wordAbs32 0x32000000 = 1 / 2 ^ 27 by unfold F32.wordAbs32; norm_num] at this
    linarith only [this, hX0]
  unfold kerM
  dsimp only
  rw [ite_eq_left ((wordFin hu).2 ⟨by omega, by omega⟩), wordAbs31 hu, wordNat hu,
    show (0x32000000#32).toNat = 0x32000000 from rfl, ite_eq_right ut, show (0xcb7fffff#32).toNat = 0xcb7fffff from rfl]
  by_cases big : 0xcb7fffff < ExecFloat.Binary.toNatBits x
  · rw [ite_eq_left big]
  rw [ite_eq_right big, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  have np : decide (ExecFloat.Binary.toNatBits x < 2 ^ 31) = false := decide_eq_false (not_lt.2 us)
  simp only [np, Bool.false_eq_true, ite_false]
  have hX2 : |F32.val x| ≤ 2 ^ 24 := by
    have := (F32.word_cmp32 fx (c := 0x4b800000) (by norm_num)).1 (by omega)
    rw [show F32.wordAbs32 0x4b800000 = 2 ^ 24 by unfold F32.wordAbs32; norm_num] at this
    exact this.le
  obtain ⟨fa, va, -⟩ := facts m fx hX0
  obtain ⟨j, hj⟩ := (grid50 (F32.onGrid_val fx) hX0).1
  have hj' : val (extM m (ExecFloat.Binary.abs x)) = ((-j : ℤ) : ℝ) * 2 ^ (-50 : ℤ) := by
    rw [va, abs_of_neg hx, hj]; push_cast; ring
  obtain ⟨K, fv, vv, hK⟩ := frM_spec m fa hj' (by rw [va, abs_abs]; exact hX2)
  rw [ite_eq_left]
  rw [word0 fv, vv, va, abs_of_neg hx, hn]
  rw [va, abs_of_neg hx, hn] at hK
  have : |((-n - K : ℤ) : ℝ)| < 1 := by push_cast; exact hK.trans_lt (by norm_num)
  rw [← Int.cast_abs] at this
  have h1 : |-n - K| < 1 := by exact_mod_cast this
  have h2 : -n - K = 0 := Int.abs_lt_one_iff.1 h1
  have h3 : ((-n - K : ℤ) : ℝ) = 0 := by rw [h2]; norm_num
  push_cast at h3; exact h3

private theorem reg_of {X : ℝ} (h0 : X ≠ 0) (hn : X < 0 → ∀ n : ℤ, X ≠ n) : Reg X := by
  rcases lt_or_gt_of_ne h0 with h | h
  · exact fun n e => hn h (-(n : ℤ)) (by push_cast; exact e)
  · exact reg_pos h

/-- `-1/x`. -/
private theorem tiny_spec {x : Binary32} (fx : F32.Fin32 x) (h0 : F32.val x ≠ 0) (hn : F32.val x < 0 → ∀ n : ℤ, F32.val x ≠ n)
    (h1 : |F32.val x| ≤ 1 / 2 ^ 27) : Fin64 (div64M m (d64 wM1) (extM m x)) ∧
      |val (div64M m (d64 wM1) (extM m x)) - psi (F32.val x)| ≤ 1 / 2 ^ 26 * |psi (F32.val x)| := by
  obtain ⟨fe, ve⟩ := extM_spec m fx
  have lo := Mathri.Special.AnyRel.abs_lo fx h0
  obtain ⟨fM, vM⟩ : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel); push_cast at this; exact this
  have hs := psi_step (reg_of h0 hn)
  have hx' := abs_le.1 h1
  norm_num at hx'
  have hp := psi_one (b := F32.val x + 1) (by linarith only [hx'.1]) (by linarith only [hx'.2])
  generalize F32.val x = X at *
  have X0 : 0 < |X| := abs_pos.2 h0
  have U1 : (2 : ℝ) ^ 27 ≤ 1 / |X| := by
    rw [le_div_iff₀ X0]; have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 ^ 27); norm_num at this ⊢; linarith only [this]
  have U2 : 1 / |X| ≤ 2 ^ 149 := by
    rw [div_le_iff₀ X0]; have := mul_le_mul_of_nonneg_left lo (by positivity : (0 : ℝ) ≤ 2 ^ 149); norm_num at this ⊢; linarith only [this]
  have e1 : |(-1 : ℝ) / X| = 1 / |X| := by rw [abs_div, abs_neg, abs_one]
  obtain ⟨fy, ey, -⟩ := divS m fM fe (by rw [ve]; exact h0) (S := 1 / |X|) (by rw [vM, ve, e1]) (U2.trans (by norm_num))
  rw [vM, ve] at ey
  refine ⟨fy, ?_⟩
  have eP : psi X = psi (X + 1) + -1 / X := by rw [hs, neg_div]; ring
  have t1 := abs_add_le (val (div64M m (d64 wM1) (extM m x)) - -1 / X) (-psi (X + 1))
  rw [show val (div64M m (d64 wM1) (extM m x)) - -1 / X + -psi (X + 1) = val (div64M m (d64 wM1) (extM m x)) - psi X by rw [eP]; ring,
    abs_neg] at t1
  have t2 := abs_sub_abs_le_abs_sub (-1 / X) (-psi (X + 1))
  rw [e1, abs_neg, sub_neg_eq_add, add_comm (-1 / X), ← eP] at t2
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 := by norm_num
  have ey' : |val (div64M m (d64 wM1) (extM m x)) - -1 / X| ≤ 1 / |X| / 2 ^ 52 + 1 / 2 := ey.trans (by linarith only [sm])
  generalize 1 / |X| = U at *
  norm_num at U1 ey' ⊢
  linarith only [t1, t2, ey', hp, U1]

private theorem cR_period {a : ℝ} (K : ℤ) : cR (a - K) = Real.pi * Real.tan (Real.pi * -a + Real.pi / 2) := by
  unfold cR
  rw [show Real.pi * -(a - K) + Real.pi / 2 = Real.pi * -a + Real.pi / 2 + K * Real.pi by ring, Real.tan_add_int_mul_pi]

/-- At `x < 0`. -/
private theorem neg_spec {x : Binary32} (fx : F32.Fin32 x) (hx : F32.val x < 0) (hn : ∀ n : ℤ, F32.val x ≠ n)
    (h0 : 1 / 2 ^ 27 ≤ |F32.val x|) (h1 : |F32.val x| ≤ 2 ^ 24) :
    val (frM m (extM m (ExecFloat.Binary.abs x))) ≠ 0 ∧ Fin64 (frM m (extM m (ExecFloat.Binary.abs x))) ∧
      Fin64 (add64M m (posM m (add64M m (extM m (ExecFloat.Binary.abs x)) (d64 w1))) (cotM m (frM m (extM m (ExecFloat.Binary.abs x))))) ∧
      |val (add64M m (posM m (add64M m (extM m (ExecFloat.Binary.abs x)) (d64 w1))) (cotM m (frM m (extM m (ExecFloat.Binary.abs x)))))| ≤ 2 ^ 60 ∧
      (255 / 256 / 2 ^ 9 ≤
          |val (add64M m (posM m (add64M m (extM m (ExecFloat.Binary.abs x)) (d64 w1))) (cotM m (frM m (extM m (ExecFloat.Binary.abs x)))))| →
        |val (add64M m (posM m (add64M m (extM m (ExecFloat.Binary.abs x)) (d64 w1))) (cotM m (frM m (extM m (ExecFloat.Binary.abs x))))) -
          psi (F32.val x)| ≤ 1 / 2 ^ 26 * |psi (F32.val x)|) := by
  obtain ⟨fa, va, g⟩ := facts m fx h0
  obtain ⟨f1, v1⟩ := g h1
  obtain ⟨j, hj⟩ := (grid50 (F32.onGrid_val fx) h0).1
  have hj' : val (extM m (ExecFloat.Binary.abs x)) = ((-j : ℤ) : ℝ) * 2 ^ (-50 : ℤ) := by
    rw [va, abs_of_neg hx, hj]; push_cast; ring
  obtain ⟨K, fv, vv, hK⟩ := frM_spec m fa hj' (by rw [va, abs_abs]; exact h1)
  have ha : |F32.val x| = -F32.val x := abs_of_neg hx
  have hna : ∀ n : ℤ, |F32.val x| ≠ n := fun n e => hn (-n) (by push_cast; rw [← e, ha, neg_neg])
  have hT := psi_neg hna
  rw [← cR_period K, show -|F32.val x| = F32.val x by rw [ha, neg_neg]] at hT
  have v0 : val (frM m (extM m (ExecFloat.Binary.abs x))) ≠ 0 := by
    rw [vv, va]; intro e; exact hna K (by linarith only [e])
  have vl : 1 / 2 ^ 50 ≤ |val (frM m (extM m (ExecFloat.Binary.abs x)))| := by
    have e : val (frM m (extM m (ExecFloat.Binary.abs x))) = ((-j - K * 2 ^ 50 : ℤ) : ℝ) * 2 ^ (-50 : ℤ) := by
      rw [vv, hj']; push_cast; norm_num; ring
    rw [e] at v0 ⊢
    have n0 : (-j - K * 2 ^ 50 : ℤ) ≠ 0 := by intro h; rw [h] at v0; simp at v0
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ (-50 : ℤ)), ← Int.cast_abs]
    have h3 : (1 : ℝ) ≤ ((|-j - K * 2 ^ 50| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs n0
    have := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 2 ^ (-50 : ℤ))
    norm_num at this ⊢; exact this
  rw [va] at vv hK
  set X := F32.val x
  obtain ⟨fc, ec, uc, lc⟩ := cotM_spec m fv vl (by rw [vv]; exact hK)
  have hb1 : 1 ≤ val (add64M m (extM m (ExecFloat.Binary.abs x)) (d64 w1)) := by rw [v1]; linarith only [abs_nonneg X]
  have hb2 : val (add64M m (extM m (ExecFloat.Binary.abs x)) (d64 w1)) ≤ 2 ^ 25 := by
    rw [v1]; linarith only [h1, show (1 : ℝ) + 2 ^ 24 ≤ 2 ^ 25 by norm_num]
  obtain ⟨fp, ep⟩ := posM_spec m f1 (le_trans (by norm_num) hb1) (hb2.trans (by norm_num))
  have mp := psi_mid hb1 hb2
  have hVu : |val (frM m (extM m (ExecFloat.Binary.abs x)))| ≤ 51 / 100 := by rw [vv]; exact hK.trans (by norm_num)
  have eC : cR (val (frM m (extM m (ExecFloat.Binary.abs x)))) = cR (|X| - K) := by rw [vv]
  rw [eC] at ec uc lc
  rw [v1] at ep mp
  have hB : 1 / (1 + |X|) ≤ 1 := by rw [div_le_iff₀ (by positivity)]; linarith only [abs_nonneg X]
  refine ⟨v0, fv, ?_⟩
  generalize frM m (extM m (ExecFloat.Binary.abs x)) = v at *
  generalize posM m (add64M m (extM m (ExecFloat.Binary.abs x)) (d64 w1)) = y0 at *
  generalize cotM m v = ct at *
  generalize cR (|X| - K) = C at *
  have V0 : 0 < |val v| := abs_pos.2 v0
  have U1 : 19 / 10 ≤ 1 / |val v| := by rw [le_div_iff₀ V0]; linarith only [hVu]
  have U2 : 1 / |val v| ≤ 2 ^ 50 := by
    rw [div_le_iff₀ V0]; have := mul_le_mul_of_nonneg_left vl (by positivity : (0 : ℝ) ≤ 2 ^ 50); norm_num at this ⊢; linarith only [this]
  rw [show 2 / |val v| = 2 * (1 / |val v|) by ring] at uc
  generalize 1 / |val v| = U at *
  have ep' : |val y0 - psi (1 + |X|)| ≤ 10 / 2 ^ 39 + 1 / 2 ^ 41 := ep.trans (by
    have := div_le_div_of_nonneg_right hB (show (0 : ℝ) ≤ 2 ^ 41 by positivity); linarith only [this])
  have b0 : |val y0| ≤ 20 := by
    have := abs_sub_abs_le_abs_sub (val y0) (psi (1 + |X|))
    linarith only [this, ep', mp, show (10 : ℝ) / 2 ^ 39 + 1 / 2 ^ 41 ≤ 1 by norm_num]
  have b1 : |val ct| ≤ 21 / 10 * U + 2 := by
    have := abs_sub_abs_le_abs_sub (val ct) C
    have h4 : U / 2 ^ 46 ≤ 1 / 10 * U := by rw [div_le_iff₀ (by positivity)]; linarith only [U1]
    linarith only [this, ec, uc, h4, show (3 : ℝ) / 2 ^ 39 ≤ 1 by norm_num]
  have sm : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
  obtain ⟨fy, ey, by_⟩ := addS m fp fc (S := 24 + 3 * U) ((abs_add_le _ _).trans (by linarith only [b0, b1, U1]))
    (by linarith only [U2, show (24 : ℝ) + 3 * 2 ^ 50 ≤ 2 ^ 1000 by norm_num])
  refine ⟨fy, by_.trans ?_, fun hy => ?_⟩
  · have : (24 + 3 * U) / 2 ^ 52 ≤ 24 + 3 * U := div_le_self (by linarith only [U1]) (by norm_num)
    linarith only [this, sm, U2, show 2 * (24 + 3 * (2 : ℝ) ^ 50) + 1 / 2 ^ 60 ≤ 2 ^ 60 by norm_num]
  · rw [hT]
    exact neg_fin' (by linarith only [U1]) ep' ec (ey.trans (by linarith only [sm])) mp lc hy

/-- At `x > 0`. -/
private theorem pos_spec {x : Binary32} (fx : F32.Fin32 x) (hx : 0 < F32.val x) (h0 : 1 / 2 ^ 27 ≤ |F32.val x|) :
    Fin64 (posM m (extM m (ExecFloat.Binary.abs x))) ∧ |val (posM m (extM m (ExecFloat.Binary.abs x)))| ≤ 2 ^ 60 ∧
      (255 / 256 / 2 ^ 9 ≤ |val (posM m (extM m (ExecFloat.Binary.abs x)))| →
        |val (posM m (extM m (ExecFloat.Binary.abs x))) - psi (F32.val x)| ≤ 1 / 2 ^ 26 * |psi (F32.val x)|) := by
  obtain ⟨fa, va, -⟩ := facts m fx h0
  have hu : |F32.val x| ≤ 2 ^ 128 := by have := F32.abs_val_lt x fx; exact_mod_cast this.le
  rw [abs_of_pos hx] at va h0 hu
  obtain ⟨fp, ep⟩ := posM_spec m fa (by rw [va]; exact h0) (by rw [va]; exact hu)
  rw [va] at ep
  generalize posM m (extM m (ExecFloat.Binary.abs x)) = y at *
  generalize F32.val x = X at *
  have hb := psi_by hx
  have hs := sR_le hx
  rw [show 8 / X = 8 * (1 / X) by ring] at hs
  have U0 : 0 < 1 / X := by positivity
  have U2 : 1 / X ≤ 2 ^ 27 := by
    rw [div_le_iff₀ hx]; have := mul_le_mul_of_nonneg_left h0 (by positivity : (0 : ℝ) ≤ 2 ^ 27); norm_num at this ⊢; linarith only [this]
  have l0 : 0 ≤ Real.log (X + 8) := Real.log_nonneg (by linarith only [hx])
  have g2 := Mathri.Real.log2_lt
  have lg : ∀ n : ℕ, X + 8 ≤ 2 ^ n → Real.log (X + 8) ≤ n * Real.log 2 := fun n h => by
    have := Real.log_le_log (show 0 < X + 8 by linarith only [hx]) h
    rwa [Real.log_pow] at this
  have l1 := lg 129 (by linarith only [hu, show (2 : ℝ) ^ 128 + 8 ≤ 2 ^ 129 by norm_num])
  push_cast at l1
  refine ⟨fp, ?_, fun hy => pos_fin ep hy fun hU => ?_⟩
  · have h1 := abs_sub_abs_le_abs_sub (val y) (psi X)
    have h2 : |psi X| ≤ 100 + 8 * (1 / X) := by
      rw [abs_le]; constructor <;> linarith only [hb.1, hb.2, hs.1, hs.2, U0, l0, l1, g2]
    have h3 : 1 / X / 2 ^ 41 ≤ 1 / X := div_le_self U0.le (by norm_num)
    linarith only [h1, h2, h3, ep, U2, show (10 : ℝ) / 2 ^ 39 + 100 + 9 * 2 ^ 27 ≤ 2 ^ 60 by norm_num]
  · have hX4 : X ≤ 1 / 4 := by rw [le_div_iff₀ hx] at hU; linarith only [hU]
    have l2 := lg 4 (by linarith only [hX4])
    push_cast at l2
    have h3 := neg_le_abs (psi X)
    linarith only [h3, hb.2, hs.2, l2, g2, hU]

/-- **At the other arguments.** -/
theorem kerM_fin {x : Binary32} (fx : F32.Fin32 x) (h0 : F32.val x ≠ 0) (hn : F32.val x < 0 → ∀ n : ℤ, F32.val x ≠ n) :
    kerM m last lastT und pol spe x = und ∨
      ∃ y : Binary64, Fin64 y ∧ |val y - psi (F32.val x)| ≤ 1 / 2 ^ 26 * |psi (F32.val x)| ∧
        (kerM m last lastT und pol spe x = lastT y ∨
          (0x3f5fffffffffffff < ExecFloat.Binary.toNatBits y % 2 ^ 63 ∧ |val y| ≤ 2 ^ 60 ∧ kerM m last lastT und pol spe x = last y)) := by
  have hu := F32.bits32_lt x
  obtain ⟨s1, s2, s3, s4⟩ := F32.val_word_sign x fx
  have hf := (F32.fin_iff_word x).1 fx
  have u0 : ExecFloat.Binary.toNatBits x % 2 ^ 31 ≠ 0 := fun h => h0 (s4 h)
  have c27 := F32.word_cmp32 fx (c := 0x32000000) (by norm_num)
  rw [show F32.wordAbs32 0x32000000 = 1 / 2 ^ 27 by unfold F32.wordAbs32; norm_num] at c27
  unfold kerM
  dsimp only
  rw [ite_eq_left ((wordFin hu).2 ⟨by omega, by omega⟩), wordAbs31 hu, wordNat hu,
    show (0x32000000#32).toNat = 0x32000000 from rfl]
  by_cases ut : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x32000000
  · rw [ite_eq_left ut]
    obtain ⟨f, e⟩ := tiny_spec m fx h0 hn (c27.1 ut).le
    exact .inr ⟨_, f, e, .inl rfl⟩
  have hX0 : 1 / 2 ^ 27 ≤ |F32.val x| := by
    rcases (not_lt.1 ut).eq_or_lt with h | h
    · exact (c27.2.1 h.symm).ge
    · exact (c27.2.2 h).le
  rw [ite_eq_right ut, show (0xcb7fffff#32).toNat = 0xcb7fffff from rfl, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  have wy : ∀ y : Binary64, (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits y % 2 ^ 63 := fun y => by
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 y),
      show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have ly : ∀ {y : Binary64}, Fin64 y → 0x3f5fffffffffffff < ExecFloat.Binary.toNatBits y % 2 ^ 63 → 255 / 256 / 2 ^ 9 ≤ |val y| := fun fy h => by
    have := (F64.word_cmp fy (c := 0x3f5fffffffffffff) (by norm_num)).2.2 h
    refine le_trans ?_ this.le
    unfold F64.wordAbs; norm_num
  have finish : ∀ {y : Binary64}, Fin64 y → |val y| ≤ 2 ^ 60 →
      (255 / 256 / 2 ^ 9 ≤ |val y| → |val y - psi (F32.val x)| ≤ 1 / 2 ^ 26 * |psi (F32.val x)|) →
      (if (0x3f5fffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat then last y
        else und) = und ∨ ∃ y' : Binary64, Fin64 y' ∧ |val y' - psi (F32.val x)| ≤ 1 / 2 ^ 26 * |psi (F32.val x)| ∧
          ((if (0x3f5fffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat then last y
            else und) = lastT y' ∨ (0x3f5fffffffffffff < ExecFloat.Binary.toNatBits y' % 2 ^ 63 ∧ |val y'| ≤ 2 ^ 60 ∧
              (if (0x3f5fffffffffffff#64).toNat < (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits y) &&& 0x7fffffffffffffff#64).toNat then last y
                else und) = last y')) := by
    intro y fy uy hy
    rw [wy, show (0x3f5fffffffffffff#64).toNat = 0x3f5fffffffffffff from rfl]
    by_cases h : 0x3f5fffffffffffff < ExecFloat.Binary.toNatBits y % 2 ^ 63
    · rw [ite_eq_left h]
      exact .inr ⟨y, fy, hy (ly fy h), .inr ⟨h, uy, rfl⟩⟩
    · rw [ite_eq_right h]; exact .inl rfl
  rcases lt_or_gt_of_ne h0 with hx | hx
  · have us : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by by_contra c; exact absurd (s1 (not_le.1 c)) (not_le.2 hx)
    have big : ¬ 0xcb7fffff < ExecFloat.Binary.toNatBits x := by
      intro h
      have hb := F32.word_cmp32 fx (c := 0x4b7fffff) (by norm_num)
      have h1 := hb.2.2 (by omega)
      have hc := F32.word_cmp32 fx (c := 0x4b800000) (by norm_num)
      rw [show F32.wordAbs32 0x4b800000 = 2 ^ 24 by unfold F32.wordAbs32; norm_num] at hc
      have h2 : (2 : ℝ) ^ (24 : ℤ) ≤ |F32.val x| := by
        rw [show (2 : ℝ) ^ (24 : ℤ) = 2 ^ 24 by norm_cast]
        rcases Nat.lt_or_ge 0x4b800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h | h
        · exact (hc.2.2 h).le
        · exact (hc.2.1 (by omega)).ge
      obtain ⟨n, e⟩ := F32.exists_int_of_le (F32.onGrid_val fx) 24 h2
      exact hn hx (n * 2) (by rw [e]; push_cast; norm_num)
    have hX2 : |F32.val x| ≤ 2 ^ 24 := by
      have := (F32.word_cmp32 fx (c := 0x4b800000) (by norm_num)).1 (by omega)
      rw [show F32.wordAbs32 0x4b800000 = 2 ^ 24 by unfold F32.wordAbs32; norm_num] at this
      exact this.le
    rw [ite_eq_right big]
    have np : decide (ExecFloat.Binary.toNatBits x < 2 ^ 31) = false := decide_eq_false (not_lt.2 us)
    simp only [np, Bool.false_eq_true, ite_false]
    obtain ⟨v0, fv, fy, uy, hy⟩ := neg_spec m fx hx (hn hx) hX0 hX2
    rw [ite_eq_right (fun h => v0 ((word0 fv).1 h))]
    exact finish fy uy hy
  · have us : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by by_contra c; exact absurd (s2 (not_lt.1 c)) (not_le.2 hx)
    rw [ite_eq_right (by omega)]
    have np : decide (ExecFloat.Binary.toNatBits x < 2 ^ 31) = true := decide_eq_true us
    simp only [np, ite_true]
    obtain ⟨fQ, vQ⟩ : Fin64 (d64 wQu) ∧ val (d64 wQu) = 1 / 4 := by
      have := of_decodes (w := wQu) (q := 1 / 4) (by decide +kernel); push_cast at this; exact this
    obtain ⟨K, fv, vv, -⟩ := frM_spec m fQ (j := 2 ^ 48) (by rw [vQ]; norm_num) (by rw [vQ, abs_of_pos (by norm_num)]; norm_num)
    rw [ite_eq_right (fun h => by
      have h1 := (word0 fv).1 h
      rw [vv, vQ] at h1
      have h2 : (4 * K : ℝ) = 1 := by linarith only [h1]
      have h3 : (4 * K : ℤ) = 1 := by exact_mod_cast h2
      omega)]
    obtain ⟨fy, uy, hy⟩ := pos_spec m fx hx hX0
    exact finish fy uy hy

end

end Mathri.Special.Digamma.F32.Fast
