/-
A scalar shortcut for the faithful directed programs of powf and powrf. On the ordinary
domain, 2^-24 ≤ |log2 |x|| ≤ 128. The exponent word alone can therefore put the result
next to 1, below half the smallest subnormal, or beyond the top of the format.
-/
module

public import Mathri.Pow.F32.AnyMode.Clamp
import Mathri.Pow.F32.AnyMode.ClampErr
import Mathri.Pow.F32.Shell
import Mathri.Pow.F32.FastFns
import Mathri.F32.Cmp
import Mathri.F32.Interval
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Pow.F32.Any.Scalar

open Mathri.IR Mathri.Pow Mathri.F64 Mathri.Pow.F32.Fast FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf)

set_option exponentiation.threshold 2000

private theorem scaled_ulp {p : ℤ} (hp : 0 ≤ p) (r : ℝ) :
    F32.ulp r ≤ 2 ^ p * F32.ulp r := by
  obtain ⟨_, _, h, _⟩ := F32.ulp_spec r
  rw [h]
  exact le_mul_of_one_le_left (by positivity) (one_le_zpow₀ (by norm_num) hp)

private theorem near_one {X : ℝ} {p : ℤ} (hp : 0 ≤ p) (h : |X| ≤ 1 / 2 ^ 27) :
    Close32 (w32 0x3f800000) ((2 : ℝ) ^ X) p := by
  obtain ⟨f, v⟩ := of_toRat32' (v := w32 0x3f800000) (q := 1) (by decide +kernel)
  have d := Fast.pow_near (d := X) (h.trans (by norm_num))
  have u := F32.ulp_ge_pow (v := (2 : ℝ) ^ X) (E := -1) (by
    rw [abs_of_pos (Mathri.Real.two_rpow_pos X)]
    have g := (abs_le.mp d).1
    norm_num
    linarith only [g, h])
  refine .inl ⟨f, le_trans ?_ (scaled_ulp hp _)⟩
  rw [v, Rat.cast_one, abs_sub_comm]
  refine d.trans (le_trans ?_ u)
  norm_num
  linarith only [h]

private theorem large {X : ℝ} {p : ℤ} (hp : 0 ≤ p) (h : 256 ≤ X) :
    Close32 (w32 0x7f800000) ((2 : ℝ) ^ X) p := by
  have r := Mathri.Real.two_rpow_pos X
  have e := Mathri.Real.two_rpow_le (x := ((128 : ℤ) : ℝ)) (y := X) (by norm_num; linarith only [h])
  rw [Mathri.Real.two_rpow_int] at e
  have u := scaled_ulp hp ((2 : ℝ) ^ X)
  obtain ⟨_, _, v, _⟩ := F32.ulp_spec ((2 : ℝ) ^ X)
  refine .inr ⟨?_, ?_⟩
  · unfold infOf32 w32
    rw [ite_eq_right (not_lt.mpr r.le)]
  rw [abs_of_pos r, max32_def]
  have pos : 0 < F32.ulp ((2 : ℝ) ^ X) := by rw [v]; positivity
  norm_num at e ⊢
  linarith only [u, e, pos]

private theorem small {X : ℝ} {p : ℤ} (hp : 0 ≤ p) (h : X ≤ -256) :
    Close32 (w32 0) ((2 : ℝ) ^ X) p := by
  obtain ⟨f, v⟩ := of_toRat32' (v := w32 0) (q := 0) (by decide +kernel)
  have e := Mathri.Real.two_rpow_le (x := X) (y := ((-149 : ℤ) : ℝ)) (by norm_num; linarith only [h])
  rw [Mathri.Real.two_rpow_int] at e
  refine .inl ⟨f, le_trans ?_ (scaled_ulp hp _)⟩
  rw [v, Rat.cast_zero, zero_sub, abs_neg, abs_of_pos (Mathri.Real.two_rpow_pos X)]
  obtain ⟨_, a, b, _⟩ := F32.ulp_spec ((2 : ℝ) ^ X)
  rw [b]
  exact e.trans (zpow_le_zpow_right₀ (by norm_num) a)

/-- The magnitude word. -/
def mag (u : BitVec 32) : BitVec 32 := u &&& 0x7fffffff#32

private theorem mag_word (x : Binary32) :
    (mag (wordOf x)).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 := by
  rw [mag, BitVec.toNat_and, F32.wordOf_toNat, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

/-- Exactly the exponents 2^-34 ≤ |y| < 2^32 need the log and exponential. -/
abbrev mid (u : BitVec 32) : Prop :=
  (mag u - 0x2e800000#32).toNat < (0x21000000#32).toNat

/-- A tiny exponent gives 1. For a huge exponent, the sign of y·log2 |x| chooses +∞ or +0. -/
def edge (ux uy : BitVec 32) : Binary32 :=
  let s := (uy >>> 31) ^^^ (if (mag ux).toNat < (0x3f800000#32).toNat then 1#32 else 0#32)
  let z := if (mag uy).toNat < (0x2e800000#32).toNat then 0x3f800000#32
    else 0x7f800000#32 + s * 0x80800000#32
  ExecFloat.Binary.ofNatBits z.toNat

private theorem limits {y : Binary32} (fy : F32.Fin32 y) (h : ¬ mid (wordOf y)) :
    (mag (wordOf y)).toNat < (0x2e800000#32).toNat ∧ |F32.val y| < 1 / 2 ^ 34 ∨
    (0x4f800000#32).toNat ≤ (mag (wordOf y)).toNat ∧ 2 ^ 32 ≤ |F32.val y| := by
  by_cases c : (mag (wordOf y)).toNat < (0x2e800000#32).toNat
  · refine .inl ⟨c, ?_⟩
    rw [mag_word] at c
    have a := (F32.word_cmp32 fy (c := 0x2e800000) (by decide)).1 c
    norm_num [F32.wordAbs32] at a ⊢
    exact a
  have a : (0x4f800000#32).toNat ≤ (mag (wordOf y)).toNat := by
    simp only [mid, BitVec.toNat_sub, show (0x2e800000#32).toNat = 0x2e800000 from rfl,
      show (0x21000000#32).toNat = 0x21000000 from rfl,
      show (0x4f800000#32).toNat = 0x4f800000 from rfl] at *
    omega
  refine .inr ⟨a, ?_⟩
  rw [mag_word] at a
  have q := F32.word_cmp32 fy (c := 0x4f800000) (by decide)
  have g : F32.wordAbs32 0x4f800000 ≤ |F32.val y| := by
    rcases eq_or_lt_of_le a with e | e
    · exact (q.2.1 e.symm).symm.le
    · exact (q.2.2 e).le
  norm_num [F32.wordAbs32] at g ⊢
  exact g

private theorem sign_hi {y : Binary32} (fy : F32.Fin32 y)
    (h : (0x4f800000#32).toNat ≤ (mag (wordOf y)).toNat) :
    ((wordOf y >>> 31) = 0#32 ∧ 0 < F32.val y) ∨
    ((wordOf y >>> 31) = 1#32 ∧ F32.val y < 0) := by
  rw [mag_word, show (0x4f800000#32).toNat = 0x4f800000 from rfl] at h
  have b := F32.bits32_lt y
  have e : ExecFloat.Binary.toNatBits y / 2 ^ 23 % 256 ≠ 0 := by omega
  have t : (wordOf y >>> 31).toNat = ExecFloat.Binary.toNatBits y / 2 ^ 31 := by
    rw [BitVec.toNat_ushiftRight, F32.wordOf_toNat, Nat.shiftRight_eq_div_pow]
  rw [F32.val_of_word y fy e]
  split_ifs with a
  · refine .inr ⟨BitVec.eq_of_toNat_eq (t.trans a), ?_⟩
    rw [neg_one_mul, neg_mul, neg_lt_zero]
    positivity
  · refine .inl ⟨BitVec.eq_of_toNat_eq ?_, by positivity⟩
    rw [t, show (0#32).toNat = 0 from rfl]
    omega

/-- The shortcut depends only on the domain facts and the range of the true logarithm. -/
theorem edge_spec {x y : Binary32} {p : ℤ} (hp : 0 ≤ p)
    (fx : F32.Fin32 x) (fy : F32.Fin32 y) (hx : 0 < |F32.val x|) (ne : |F32.val x| ≠ 1)
    (lo : 1 / 2 ^ 24 ≤ |Real.logb 2 (|F32.val x|)|) (hi : |Real.logb 2 (|F32.val x|)| ≤ 128)
    (h : ¬ mid (wordOf y)) :
    Close32 (edge (wordOf x) (wordOf y)) ((2 : ℝ) ^ (F32.val y * Real.logb 2 (|F32.val x|))) p := by
  simp only [edge]
  rcases limits fy h with ⟨c, a⟩ | ⟨c, a⟩
  · rw [ite_eq_left c]
    apply near_one hp
    rw [abs_mul]
    exact (mul_le_mul a.le hi (abs_nonneg _) (by positivity)).trans (by norm_num)
  rw [ite_eq_right (show ¬ (mag (wordOf y)).toNat < (0x2e800000#32).toNat from
    not_lt.mpr (le_trans (by decide : (0x2e800000#32).toNat ≤ (0x4f800000#32).toNat) c))]
  have t : 256 ≤ |F32.val y * Real.logb 2 (|F32.val x|)| := by
    rw [abs_mul]
    exact le_trans (by norm_num : (256 : ℝ) ≤ 2 ^ 32 * (1 / 2 ^ 24))
      (mul_le_mul a lo (by positivity) (abs_nonneg _))
  have w := F32.word_cmp32 fx (c := 0x3f800000) (by decide)
  have o : F32.wordAbs32 0x3f800000 = 1 := by norm_num [F32.wordAbs32]
  rw [o] at w
  by_cases cx : (mag (wordOf x)).toNat < (0x3f800000#32).toNat
  · rw [ite_eq_left cx]
    rw [mag_word] at cx
    have lx := Real.logb_neg (by norm_num : (1 : ℝ) < 2) hx (w.1 cx)
    rcases sign_hi fy c with ⟨b, d⟩ | ⟨b, d⟩
    · rw [b]
      rw [abs_of_neg (mul_neg_of_pos_of_neg d lx)] at t
      exact small hp (by linarith only [t])
    · rw [b]
      rw [abs_of_pos (mul_pos_of_neg_of_neg d lx)] at t
      exact large hp t
  · rw [ite_eq_right cx]
    rw [mag_word] at cx
    have lx := Real.logb_pos (by norm_num : (1 : ℝ) < 2)
      (w.2.2 (lt_of_le_of_ne (not_lt.mp cx) (fun e => ne (w.2.1 e.symm))))
    rcases sign_hi fy c with ⟨b, d⟩ | ⟨b, d⟩
    · rw [b]
      rw [abs_of_pos (mul_pos d lx)] at t
      exact large hp t
    · rw [b]
      rw [abs_of_neg (mul_neg_of_neg_of_pos d lx)] at t
      exact small hp (by linarith only [t])

/-- Keep the existing gate, including its NaN fallback. In the middle run exactly the
SPMD kernel. The outer intervals avoid both table lookups. -/
def shortcut (e : Exp [.f32, .f32] .f32) : Exp [.f32, .f32] .f32 :=
  let ay : Exp [.f32, .f32] .u32 := .and (.bits (v# 0)) (.word 0x7fffffff#32)
  let ax : Exp [.f32, .f32] .u32 := .and (.bits (v# 1)) (.word 0x7fffffff#32)
  let s := Exp.xor (.shr (.bits (v# 0)) 31)
    (.ite (.ult ax (.word 0x3f800000#32)) (.word 1#32) (.word 0#32))
  match e with
  | .ite g work other =>
    .ite g
      (.note (.rem "Only 2^-34 <= |y| < 2^32 needs the log and exponential.") <|
       .ite (.ult (.isub ay (.word 0x2e800000#32)) (.word 0x21000000#32)) work
        (.ofBits (.ite (.ult ay (.word 0x2e800000#32)) (.word 0x3f800000#32)
          (.iadd (.word 0x7f800000#32) (.imul s (.word 0x80800000#32))))))
      other
  | _ => e

theorem shortcut_evalM (m : Mode) (pool : Nat → Binary32) (x y : Binary32)
    (g : Exp [.f32, .f32] .bool) (work other : Exp [.f32, .f32] .f32) :
    (shortcut (.ite g work other)).evalM m pool (.cons y (.cons x .nil)) =
      if g.evalM m pool (.cons y (.cons x .nil)) = true ∧ ¬ mid (wordOf y) then
        edge (wordOf x) (wordOf y)
      else (Exp.ite g work other).evalM m pool (.cons y (.cons x .nil)) := by
  simp only [shortcut, Exp.evalM, Env.get, decide_eq_true_eq]
  let ρ : Env [.f32, .f32] := .cons y (.cons x .nil)
  change (if g.evalM m pool ρ = true then
      if mid (wordOf y) then work.evalM m pool ρ else edge (wordOf x) (wordOf y)
    else other.evalM m pool ρ) =
    if g.evalM m pool ρ = true ∧ ¬ mid (wordOf y) then edge (wordOf x) (wordOf y)
    else if g.evalM m pool ρ = true then work.evalM m pool ρ else other.evalM m pool ρ
  split_ifs <;> first | rfl | tauto

end Mathri.Pow.F32.Any.Scalar
