/-
The shell of the FMA-free binary32 `atan` programs of round-to-nearest: `x` itself below `2^-12`,
`±RN(π/2)` on `±∞`, the quiet NaN on NaN, and otherwise the binary64 kernel on `ax` rounded to
binary32 by `R` (the hardware's conversion, `.rnd`), made nonnegative and given the sign of `x`.

`atanfGW_spec`: around a kernel within `c·arctan |x|` of `arctan |x|` (for `|x| ≥ 2^-12`), with
`1/2 + 2^25·c ≤ 2^p`, the shell is within `2^p` ulp of `arctan x` (`Mathri.F32.NearLast.close`).
-/
module

public import Mathri.Atan.Spec
public import Mathri.Atan.F32.Fn
public import Mathri.F32.LastRnd
import Mathri.F32.NearClose
import Mathri.Atan.F32.Spec
import Mathri.Atan.F32.AnyMode.Tiny
import Mathri.F32.Grid
import Mathri.F32.Word
import Mathri.F32.EFT
import Mathri.F64.Err
import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Atan

set_option exponentiation.threshold 2000

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (ax_toNat fin_ax nan32 nan32_isNaN nan_ax sgnOr wordOf)

/-- `atanf` around a kernel on `ax`, its last rounding `R`. -/
def atanfGW (R : Binary64 → Binary32) (ker : BitVec 32 → Binary64) (x : Binary32) : Binary32 :=
  if (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat then x
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat then
    sgnOr (ExecFloat.Binary.abs (R (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x)
  else if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then
    ExecFloat.Binary.ofNatBits ((wPI2f ^^^ (wordOf x &&& 0x80000000#32)).toNat)
  else nan32

/-- `atanf` around a kernel on `[ax, ux, x]`, its last rounding `rd`. -/
def atanfIRN (ker : Exp [.u32, .u32, .f32] .f64)
    (rd : Exp [.u32, .u32, .f32] .f64 → Exp [.u32, .u32, .f32] .f32) : Exp [.f32] .f32 :=
  -- [ux, x], then [ax, ux, x]
  .note (.rem "atanf: |x| < 2^-12 returns x (underflow flag); finite x is the binary64 kernel on
      |x| rounded to binary32, made nonnegative and given the sign of x; +-inf gives +-pi/2,
      NaN gives NaN.") <|
  .let_ "ux" (.bits (v# 0))
  (.let_ "ax" (.and (v# 0) (.word 0x7fffffff#32))
  (.ite (.ult (v# 0) (.word 0x39800000#32))
    (.flag .underflow (v# 2) (v# 2))
    (.ite (.ult (v# 0) (.word 0x7f800000#32))
      (.ofBits (.xor (.bits (.abs (rd ker))) (.and (v# 1) (.word 0x80000000#32))))
      (.ite (.ult (v# 0) (.word 0x7f800001#32))
        (.ofBits (.xor (.word wPI2f) (.and (v# 1) (.word 0x80000000#32))))
        (.ofBits (.word 0x7fc00000#32))))))

/-! ## The shell keeps the promise -/

/-- The tiny branch: `x` itself, within `2^-24·g |x|` of `g |x|`. -/
private theorem oddN_tiny {g : ℝ → ℝ} (hodd : ∀ t, g (-t) = -g t) {x : Binary32}
    (hF0 : 0 ≤ g (|F32.val x|))
    (hb : |(|F32.val x|) - g (|F32.val x|)| ≤ 1 / 2 ^ 24 * g (|F32.val x|)) :
    |F32.val x - g (F32.val x)| ≤ F32.ulp (g (F32.val x)) := by
  have hu := F32.ulp_ge (g (F32.val x))
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  rcases le_total 0 (F32.val x) with h | h
  · rw [abs_of_nonneg h] at hb hF0
    rw [abs_of_nonneg hF0] at hu
    exact hb.trans hu
  · have ex : F32.val x = -|F32.val x| := by rw [abs_of_nonpos h, neg_neg]
    generalize |F32.val x| = a at ex hb hF0
    rw [ex, hodd, Mathri.Sin.ulp_neg, show -a - -g a = -(a - g a) by ring, abs_neg]
    rw [ex, hodd, abs_neg, abs_of_nonneg hF0, Mathri.Sin.ulp_neg] at hu
    exact hb.trans hu

/-- A zero `x` is in the tiny branch. -/
private theorem zeroN_tiny {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x = 0) :
    (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := by
  obtain ⟨-, -, hnz, -⟩ := F32.val_word_sign x hx
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 31 = 0 := by by_contra h; exact hnz h h0
  rw [ax_toNat, hw]; decide

/-- The odd functions off the tiny branch: the sign of `x` on `|R K|`, `K` within `c·g |x|` of
`g |x| ∈ [0, 4]`. -/
private theorem oddN_close {R : Binary64 → Binary32} (hR : F32.NearLast R) {g : ℝ → ℝ}
    (hodd : ∀ t, g (-t) = -g t) {x : Binary32} (hx : F32.Fin32 x)
    {K : Binary64} (hK : Fin64 K) (hF0 : 0 ≤ g (|F32.val x|)) (hF4 : g (|F32.val x|) ≤ 4)
    {c : ℝ} {p : ℤ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp : 1 / 2 + 2 ^ 25 * c ≤ 2 ^ p)
    (hb : |val K - g (|F32.val x|)| ≤ c * g (|F32.val x|)) :
    F32.Fin32 (sgnOr (ExecFloat.Binary.abs (R K)) (wordOf x)) ∧
      |F32.val (sgnOr (ExecFloat.Binary.abs (R K)) (wordOf x)) - g (F32.val x)| ≤
        2 ^ p * F32.ulp (g (F32.val x)) := by
  have hKa : |val K| ≤ 8 := by
    have := abs_le_of_sub hb
    have k := mul_le_mul hc1 hF4 hF0 zero_le_one
    rw [abs_of_nonneg hF0] at this; linarith only [this, hF4, k]
  have hb' : |val K - g (|F32.val x|)| ≤ c * |g (|F32.val x|)| := by rwa [abs_of_nonneg hF0]
  obtain ⟨f, e⟩ := hR.close hK (hKa.trans (by norm_num)) hb' hc0 hp
  have f1 := F32.abs_fin f
  obtain ⟨f', e'⟩ := odd_sign hodd hx f1
  refine ⟨f', ?_⟩
  rw [e', abs_mul]
  have hu : F32.ulp (g (F32.val x)) = F32.ulp (g (|F32.val x|)) := by
    obtain ⟨hs0, hs1, -, -⟩ := F32.val_word_sign x hx
    by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · rw [abs_of_nonneg (hs0 h)]
    · rw [abs_of_nonpos (hs1 (by omega)), hodd, Mathri.Sin.ulp_neg]
  rw [hu]
  have : |(if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by
    split_ifs <;> simp
  rw [this, one_mul, F32.val_abs f]
  refine le_trans ?_ e
  have := abs_abs_sub_abs_le (F32.val (R K)) (g (|F32.val x|))
  rwa [abs_of_nonneg (a := g (|F32.val x|)) hF0] at this

private theorem atanfGW_ends (R : Binary64 → Binary32) (ker : BitVec 32 → Binary64) :
    AtanEnds32 (atanfGW R ker) := by
  refine ⟨fun x hx => ?_, ?_, ?_, fun x hx h0 => ?_⟩
  · have h1 := nan_ax hx
    have h0 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    have h2 : ¬ (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat := fun h =>
      h1 (lt_of_lt_of_le h (by decide))
    unfold atanfGW
    rw [ite_eq_right_of_eq_false _ _ (eq_false h2), ite_eq_right_of_eq_false _ _ (eq_false h0),
      ite_eq_right_of_eq_false _ _ (eq_false h1)]
    exact nan32_isNaN
  · unfold atanfGW; simp +decide only [ite_true, ite_false]
  · unfold atanfGW; simp +decide only [ite_true, ite_false]
  · unfold atanfGW; rw [ite_eq_left_of_eq_true _ _ (eq_true (zeroN_tiny hx h0))]

/-- **`atanf` around a kernel within `c·arctan |x|`** of `arctan |x|` (for `|x| ≥ 2^-12`), its last
rounding `R` at least as close as `RN`, is within `2^p` ulp, `1/2 + 2^25·c ≤ 2^p`. -/
theorem atanfGW_spec {R : Binary64 → Binary32} (hR : F32.NearLast R)
    {ker : BitVec 32 → Binary64} {c : ℝ} {p : ℤ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hp0 : 0 ≤ p)
    (hp : 1 / 2 + 2 ^ 25 * c ≤ 2 ^ p)
    (hk : ∀ x : Binary32, F32.Fin32 x → 1 / 2 ^ 12 ≤ |F32.val x| →
      Fin64 (ker (wordOf x &&& 0x7fffffff#32)) ∧
        |val (ker (wordOf x &&& 0x7fffffff#32)) - Real.arctan (|F32.val x|)| ≤
          c * Real.arctan (|F32.val x|)) :
    AtanSpec32 (atanfGW R ker) p := by
  refine ⟨fun x hx => ?_, atanfGW_ends R ker⟩
  have hA0 := abs_nonneg (F32.val x)
  obtain ⟨h0, h2⟩ := atan_bnd _ hA0
  by_cases ht : (wordOf x &&& 0x7fffffff#32).toNat < (0x39800000#32).toNat
  · have e : atanfGW R ker x = x := by
      unfold atanfGW; rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
    rw [e]
    refine ⟨hx, (oddN_tiny Real.arctan_neg h0 (tiny_atan_real hA0 (tiny_lt hx ht))).trans ?_⟩
    have h1 : (1 : ℝ) ≤ 2 ^ p := one_le_zpow₀ (by norm_num) hp0
    obtain ⟨e, -, hu, -, -⟩ := F32.ulp_spec (Real.arctan (F32.val x))
    rw [hu]
    have := F32.two_zpow_pos e
    have k := mul_le_mul_of_nonneg_right h1 this.le
    linarith only [k]
  · have e : atanfGW R ker x = sgnOr (ExecFloat.Binary.abs (R
        (ker (wordOf x &&& 0x7fffffff#32)))) (wordOf x) := by
      unfold atanfGW
      rw [ite_eq_right_of_eq_false _ _ (eq_false ht),
        ite_eq_left_of_eq_true _ _ (eq_true (fin_ax hx))]
    rw [e]
    obtain ⟨hK, hb⟩ := hk x hx (tiny_ge hx ht)
    exact oddN_close hR Real.arctan_neg hx hK h0 h2 hc0 hc1 hp hb

end Mathri.Atan
