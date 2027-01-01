/-
The fast paths of the binary32 `log1pf_pN` (`Mathri.Log1p.F32.PnFn`), with FMA (`l1p32Fast_spec`)
and without (`l1pn32Fast_spec`): within `2^N` ulp of `log(1 + x)/L` on every `x` with
`2^-24 ≤ |x| < 2^23`, `-1 < x`, with no axiom; with FMA on `0 < |x| < 2^126` (`l1p32Fast_wide`).

With `u = RN(1 + x) = z·2^k`, `z ∈ [359/512, 359/256]` (`logf_pN`'s reduction of `u`),
`M = (1 + x)·2^-k` and `f = RN(M - 1)` (`l1p32_red`, `l1p32_f`, `l1pn32_f`):

* `k = 0`: `f = x` exactly and the result is `logf_pN`'s at `k = 0`, relative to
  `log(1 + x)/L` (`Mathri.Log2.lp32_zero_real`, `lpn32_zero_real`);
* `k ≠ 0`: `logf_pN`'s bound at `k ≠ 0` (`Mathri.Log2.lp32_k_real`, `lpn32_k_real`) holds for
  `Y' = k·λ + log(1 + f)/L`, which is within `|1 + f - M|/(0.7·L) ≤ 2^-24` of
  `Y = log(1 + x)/L = k·λ + log(M)/L`, `|Y| ≥ 0.336` (`l1p32_shift`): `2^-22` more, relatively.
* below `2^-24`, `k = 0`, and the last rounding may be that of a subnormal result, which costs half an ulp;
* from `2^23` on, `s - 1` rounds too (`l1p32_red_big`): `f` is within `2^-23` of `M - 1`, and `|Y| ≥ 15`.
-/
module

public import Mathri.Log1p.F32.PnFn
public import Mathri.Log1p.F32.PnKernel
public import Mathri.Log2.F32.PnCore
public import Mathri.Log2.F32.NoFma.PnKernel
public import Mathri.F32.Word
public import Mathri.F32.Cmp
public import Mathri.F32.Sign
import Mathri.Log2.F32.PnErr
import Mathri.Log2.F32.NoFma.PnErr
import Mathri.Log2.F32.P1.Core

@[expose] public section

namespace Mathri.Log1p

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (LP32Words lp32Horn lpn32Horn lp32Dec hornR baseL baseL_bounds wAdd32 wOne32
  w128f wOff32 d32)

set_option exponentiation.threshold 2000

/-! ## Real numbers -/

/-- `|log a - log b| ≤ |a - b|/0.7` on `a, b ≥ 0.7`. -/
theorem l1p32_log_lip {a b : ℝ} (ha : 7 / 10 ≤ a) (hb : 7 / 10 ≤ b) :
    |Real.log a - Real.log b| ≤ 10 / 7 * |a - b| := by
  have ha0 : 0 < a := by linarith only [ha]
  have hb0 : 0 < b := by linarith only [hb]
  have h1 := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
  have h2 := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div ha0.ne' hb0.ne'] at h1
  rw [Real.log_div hb0.ne' ha0.ne'] at h2
  have e1 : a / b - 1 = (a - b) / b := by field_simp
  have e2 : b / a - 1 = (b - a) / a := by field_simp
  rw [e1] at h1; rw [e2] at h2
  have k1 : (a - b) / b ≤ 10 / 7 * |a - b| := by
    rw [div_le_iff₀ hb0]
    have := le_abs_self (a - b)
    have := mul_le_mul_of_nonneg_left hb (abs_nonneg (a - b))
    nlinarith only [this, le_abs_self (a - b), abs_nonneg (a - b)]
  have k2 : (b - a) / a ≤ 10 / 7 * |a - b| := by
    rw [div_le_iff₀ ha0]
    have := neg_abs_le (a - b)
    have := mul_le_mul_of_nonneg_left ha (abs_nonneg (a - b))
    nlinarith only [this, neg_abs_le (a - b), abs_nonneg (a - b)]
  rw [abs_le]; constructor <;> linarith only [h1, h2, k1, k2]

/-- **The shift**: a bound relative to `Y'` holds relative to `Y` with `2^-22` more when `Y'` is
within `3·2^-24·|Y|` of `Y`. -/
theorem l1p32_shift {y Y Y' c : ℝ} (hc0 : 0 ≤ c) (hc : c ≤ 1 / 5) (h : |y - Y'| ≤ c * |Y'|)
    (hd : |Y' - Y| ≤ 3 / 2 ^ 24 * |Y|) : |y - Y| ≤ (c + 1 / 2 ^ 22) * |Y| := by
  have hY0 := abs_nonneg Y
  have h1 : |Y'| ≤ |Y| + 3 / 2 ^ 24 * |Y| := by
    have := abs_sub_abs_le_abs_sub Y' Y; linarith only [this, hd]
  have h2 : c * |Y'| ≤ c * (|Y| + 3 / 2 ^ 24 * |Y|) := mul_le_mul_of_nonneg_left h1 hc0
  have h3 : c * (3 / 2 ^ 24 * |Y|) ≤ 1 / 5 * (3 / 2 ^ 24 * |Y|) :=
    mul_le_mul_of_nonneg_right hc (by positivity)
  have := abs_sub_le y Y' Y
  nlinarith only [this, h, hd, h2, h3, hY0]

/-! ## The test -/

private theorem ifT {c : Prop} [Decidable c] (h : c) {α : Sort _} (a b : α) :
    (if c then a else b) = a := ite_eq_left_of_eq_true a b (eq_true h)

private theorem ifF {c : Prop} [Decidable c] (h : ¬ c) {α : Sort _} (a b : α) :
    (if c then a else b) = b := ite_eq_right_of_eq_false a b (eq_false h)

/-- The test holds iff `0x33800000 ≤ ax < 0x4b000000` and `ux < 0xbf800000`. -/
theorem l1p32Test_iff (x : Binary32) :
    l1p32Test x = 1#32 ↔
      (0x33800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 ∧
        ExecFloat.Binary.toNatBits x < 0xbf800000) := by
  have hax : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.ax_toNat x
  have hux : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := F32.wordOf_toNat x
  have hsub : ((wordOf x &&& 0x7fffffff#32) - 0x33800000#32).toNat < (0x17800000#32).toNat ↔
      0x33800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 := by
    rw [BitVec.toNat_sub, hax, show (0x33800000#32).toNat = 0x33800000 from rfl,
      show (0x17800000#32).toNat = 0x17800000 from rfl]
    have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
    omega
  have hux_lt : (wordOf x).toNat < (0xbf800000#32).toNat ↔
      ExecFloat.Binary.toNatBits x < 0xbf800000 := by
    rw [hux, show (0xbf800000#32).toNat = 0xbf800000 from rfl]
  unfold l1p32Test
  change ((if ((wordOf x &&& 0x7fffffff#32) - 0x33800000#32).toNat < (0x17800000#32).toNat then
      1#32 else 0#32) &&& (if (wordOf x).toNat < (0xbf800000#32).toNat then 1#32 else 0#32)) =
      1#32 ↔ _
  by_cases h1 : 0x33800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000
  · by_cases h2 : ExecFloat.Binary.toNatBits x < 0xbf800000
    · simp only [ifT (hsub.2 h1), ifT (hux_lt.2 h2), h1, h2, and_self, iff_true]; decide
    · simp only [ifT (hsub.2 h1), ifF (mt hux_lt.1 h2), h1, h2, and_false, iff_false]; decide
  · have hf : ¬ (0x33800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x4b000000 ∧
        ExecFloat.Binary.toNatBits x < 0xbf800000) := fun ⟨a, b, _⟩ => h1 ⟨a, b⟩
    simp only [ifF (mt hsub.1 h1), hf, iff_false]
    split_ifs <;> decide

/-- Where the test holds: `x` finite, `2^-24 ≤ |x| < 2^23`, `-1 < x`. -/
theorem l1p32_dom {x : Binary32} (h : l1p32Test x = 1#32) :
    Fin32 x ∧ 1 / 2 ^ 24 ≤ |val x| ∧ |val x| < 2 ^ 23 ∧ -1 < val x := by
  obtain ⟨h1, h2, h3⟩ := (l1p32Test_iff x).1 h
  have hb := F32.bits32_lt x
  have hx : Fin32 x := (fin_iff_word x).2 (by omega)
  have w1 : F32.wordAbs32 0x33800000 = 1 / 2 ^ 24 := by unfold F32.wordAbs32; norm_num
  have w2 : F32.wordAbs32 0x4b000000 = 2 ^ 23 := by unfold F32.wordAbs32; norm_num
  have w3 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
  have hlo : 1 / 2 ^ 24 ≤ |val x| := by
    rcases Nat.lt_or_ge 0x33800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with k | k
    · have := (word_cmp32 hx (c := 0x33800000) (by norm_num)).2.2 k; rw [w1] at this
      exact this.le
    · have := (word_cmp32 hx (c := 0x33800000) (by norm_num)).2.1 (by omega); rw [w1] at this
      exact this.ge
  have hhi : |val x| < 2 ^ 23 := by
    have := (word_cmp32 hx (c := 0x4b000000) (by norm_num)).1 h2; rwa [w2] at this
  refine ⟨hx, hlo, hhi, ?_⟩
  obtain ⟨hs0, -, -, -⟩ := val_word_sign x hx
  rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with k | k
  · linarith only [hs0 k]
  · have := (word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 (by omega)
    rw [w3] at this
    linarith only [(abs_lt.1 this).1]

/-- The wide test holds iff `1 ≤ ax < 0x7e800000` and `ux < 0xbf800000`. -/
theorem l1p32WTest_iff (x : Binary32) :
    l1p32WTest x = 1#32 ↔
      (1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7e800000 ∧
        ExecFloat.Binary.toNatBits x < 0xbf800000) := by
  have hax : (wordOf x &&& 0x7fffffff#32).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 31 :=
    F32.ax_toNat x
  have hux : (wordOf x).toNat = ExecFloat.Binary.toNatBits x := F32.wordOf_toNat x
  have hsub : ((wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x7e7fffff#32).toNat ↔
      1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7e800000 := by
    rw [BitVec.toNat_sub, hax, show (1#32).toNat = 1 from rfl,
      show (0x7e7fffff#32).toNat = 0x7e7fffff from rfl]
    have : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 2 ^ 31 := Nat.mod_lt _ (by norm_num)
    omega
  have hux_lt : (wordOf x).toNat < (0xbf800000#32).toNat ↔
      ExecFloat.Binary.toNatBits x < 0xbf800000 := by
    rw [hux, show (0xbf800000#32).toNat = 0xbf800000 from rfl]
  unfold l1p32WTest
  change ((if ((wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x7e7fffff#32).toNat then
      1#32 else 0#32) &&& (if (wordOf x).toNat < (0xbf800000#32).toNat then 1#32 else 0#32)) =
      1#32 ↔ _
  by_cases h1 : 1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7e800000
  · by_cases h2 : ExecFloat.Binary.toNatBits x < 0xbf800000
    · simp only [ifT (hsub.2 h1), ifT (hux_lt.2 h2), h1, h2, and_self, iff_true]; decide
    · simp only [ifT (hsub.2 h1), ifF (mt hux_lt.1 h2), h1, h2, and_false, iff_false]; decide
  · have hf : ¬ (1 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∧
        ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7e800000 ∧
        ExecFloat.Binary.toNatBits x < 0xbf800000) := fun ⟨a, b, _⟩ => h1 ⟨a, b⟩
    simp only [ifF (mt hsub.1 h1), hf, iff_false]
    split_ifs <;> decide

/-- What the two tests say of the size of `x`. -/
def L1PDom : Bool → ℝ → Prop
  | true, v => v ≠ 0 ∧ |v| < 2 ^ 126
  | false, v => 1 / 2 ^ 24 ≤ |v| ∧ |v| < 2 ^ 23

theorem L1PDom.pos {w : Bool} {v : ℝ} (h : L1PDom w v) : v ≠ 0 := by
  cases w
  · rintro rfl
    have := h.1
    rw [abs_zero] at this; norm_num at this
  · exact h.1

/-- Where the test holds: `x` finite, in the domain, `-1 < x`. -/
theorem l1p32T_dom {w : Bool} {x : Binary32} (h : l1p32T w x = 1#32) :
    Fin32 x ∧ L1PDom w (val x) ∧ -1 < val x := by
  cases w
  · obtain ⟨a, b, c, d⟩ := l1p32_dom (x := x) h
    exact ⟨a, ⟨b, c⟩, d⟩
  · obtain ⟨h1, h2, h3⟩ := (l1p32WTest_iff x).1 h
    have hb := F32.bits32_lt x
    have hx : Fin32 x := (fin_iff_word x).2 (by omega)
    have w2 : F32.wordAbs32 0x7e800000 = 2 ^ 126 := by unfold F32.wordAbs32; norm_num
    have w3 : F32.wordAbs32 0x3f800000 = 1 := by unfold F32.wordAbs32; norm_num
    obtain ⟨hs0, -, hs2, -⟩ := val_word_sign x hx
    have hhi : |val x| < 2 ^ 126 := by
      have := (word_cmp32 hx (c := 0x7e800000) (by norm_num)).1 h2; rwa [w2] at this
    refine ⟨hx, ⟨hs2 (by omega), hhi⟩, ?_⟩
    rcases Nat.lt_or_ge (ExecFloat.Binary.toNatBits x) (2 ^ 31) with k | k
    · linarith only [hs0 k]
    · have := (word_cmp32 hx (c := 0x3f800000) (by norm_num)).1 (by omega)
      rw [w3] at this
      linarith only [(abs_lt.1 this).1]

/-- Neither holds at the infinities and at `-1`. -/
theorem l1p32T_special (w : Bool) {x : Binary32} (h : 0x7f800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 ∨
    0xbf800000 ≤ ExecFloat.Binary.toNatBits x) : ¬ l1p32T w x = 1#32 := by
  cases w
  · exact fun k => by obtain ⟨a, b, c⟩ := (l1p32Test_iff x).1 k; omega
  · exact fun k => by obtain ⟨a, b, c⟩ := (l1p32WTest_iff x).1 k; omega

/-! ## The reduction -/

/-- `1 + x ≥ 2^-24` for a binary32 `x > -1`. -/
private theorem one_add_ge {x : Binary32} (hx : Fin32 x) (h1 : -1 < val x) :
    1 / 2 ^ 24 ≤ 1 + val x := by
  by_cases hh : -(1 / 2) ≤ val x
  · linarith only [hh]
  · push Not at hh
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hx) (-1) (by
      rw [abs_of_neg (by linarith only [hh])]; norm_num; linarith only [hh])
    rw [show (-1 : ℤ) - 23 = -24 by norm_num, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
      at hn
    have hp : (0 : ℝ) < 2 ^ 24 + n := by
      have : (0 : ℝ) < 1 + n * (1 / 2 ^ 24) := by rw [← hn]; linarith only [h1]
      nlinarith only [this]
    have hp' : (0 : ℤ) < 2 ^ 24 + n := by exact_mod_cast hp
    have : (1 : ℝ) ≤ 2 ^ 24 + n := by exact_mod_cast hp'
    rw [hn]; nlinarith only [this]

/-- The value of the word `(255 - q)·2^23`: `2^(128 - q)`. -/
private theorem wordS {q : ℕ} (h1 : 104 ≤ q) (h2 : q ≤ 254) :
    Fin32 (ExecFloat.Binary.ofNatBits ((255 - q) * 2 ^ 23) : Binary32) ∧
      val (ExecFloat.Binary.ofNatBits ((255 - q) * 2 ^ 23) : Binary32) = 2 ^ ((128 : ℤ) - q) := by
  obtain ⟨f, v⟩ := Log2.f32_word (a := (255 - q) * 2 ^ 23) (by omega) (by omega)
  refine ⟨f, ?_⟩
  rw [v, Log2.wordAbs32]
  have e1 : (255 - q) * 2 ^ 23 % 2 ^ 23 = 0 := by omega
  have e2 : (255 - q) * 2 ^ 23 / 2 ^ 23 = 255 - q := by omega
  rw [e1, e2, Nat.cast_sub (by omega : q ≤ 255), add_zero]
  push_cast
  rw [show (8388608 : ℝ) = (2 : ℝ) ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  congr 1; ring

/-- `2^(128 - q) - 1` is a binary32 for `104 ≤ q ≤ 152`. -/
private theorem onGrid_s1 {q : ℕ} (h1 : 104 ≤ q) (h2 : q ≤ 152) :
    OnGrid ((2 : ℝ) ^ ((128 : ℤ) - q) - 1) := by
  by_cases hq : q ≤ 128
  · have e : (2 : ℝ) ^ ((128 : ℤ) - q) - 1 = (((2 ^ (128 - q) - 1 : ℤ)) : ℝ) * 2 ^ (0 : ℤ) := by
      rw [show ((128 : ℤ) - q) = ((128 - q : ℕ) : ℤ) by push_cast [Nat.cast_sub hq]; ring,
        zpow_natCast]
      push_cast; ring
    rw [e]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have : (2 : ℤ) ^ (128 - q) ≤ 2 ^ 24 := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (1 : ℤ) ≤ 2 ^ (128 - q) := one_le_pow₀ (by norm_num)
    rw [abs_lt]; constructor <;> omega
  · push Not at hq
    have e : (2 : ℝ) ^ ((128 : ℤ) - q) - 1 =
        (((1 - 2 ^ (q - 128) : ℤ)) : ℝ) * 2 ^ (-((q - 128 : ℕ) : ℤ)) := by
      have hb : ((128 : ℤ) - q) = -((q - 128 : ℕ) : ℤ) := by
        rw [Nat.cast_sub hq.le]; ring
      rw [hb, zpow_neg, zpow_natCast]
      have h2 : (2 : ℝ) ^ (q - 128) ≠ 0 := pow_ne_zero _ (by norm_num)
      push_cast
      field_simp
    rw [e]
    refine onGrid_of_int _ _ ?_ (by
      have : q - 128 ≤ 24 := by omega
      have : ((q - 128 : ℕ) : ℤ) ≤ 24 := by exact_mod_cast this
      omega)
    have : (2 : ℤ) ^ (q - 128) ≤ 2 ^ 24 := pow_le_pow_right₀ (by norm_num) (by omega)
    have : (1 : ℤ) ≤ 2 ^ (q - 128) := one_le_pow₀ (by norm_num)
    rw [abs_lt]; constructor <;> omega

set_option maxHeartbeats 1000000 in
/-- **The reduction**: `kk = q`, `s = 2^(128 - q)`, `t = s - 1` exactly, and
`M = (1 + x)·2^(128 - q)` in `[359/512 - 2^-22, 359/256 + 2^-22]`. -/
theorem l1p32_red {x : Binary32} (hx : Fin32 x)
    (hhi : |val x| < 2 ^ 23) (h1 : -1 < val x) :
    ∃ q : ℕ, (l1p32KK x).toNat = q ∧ 104 ≤ q ∧ q ≤ 152 ∧
      Fin32 (l1p32S x) ∧ val (l1p32S x) = 2 ^ ((128 : ℤ) - q) ∧
      Fin32 (l1p32S x - d32 wOne32) ∧ val (l1p32S x - d32 wOne32) = 2 ^ ((128 : ℤ) - q) - 1 ∧
      359 / 512 - 1 / 2 ^ 22 ≤ (1 + val x) * 2 ^ ((128 : ℤ) - q) ∧
      (1 + val x) * 2 ^ ((128 : ℤ) - q) ≤ 359 / 256 + 1 / 2 ^ 22 := by
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := wOne32) (q := 1) (by decide +kernel)
  push_cast at v1
  have hX := abs_lt.1 hhi
  have hge := one_add_ge hx h1
  -- `u = RN(1 + x)`
  have hs : |val (d32 wOne32) + val x| ≤ 2 ^ (127 : ℤ) := by
    rw [v1, abs_le]; constructor <;> norm_num <;> linarith only [hX.1, hX.2]
  have fu := add_fin f1 hx hs
  set u := d32 wOne32 + x with hud
  have eu := (ExecFloat.Binary.abs_toReal_add_sub_le fu).trans (halfUlp_le _)
  rw [Log2.uη32] at eu
  change |val u - (val (d32 wOne32) + val x)| ≤
    1 / 2 ^ 24 * |val (d32 wOne32) + val x| + 1 / 2 ^ 150 at eu
  rw [v1, abs_of_pos (show (0 : ℝ) < 1 + val x by linarith only [hge])] at eu
  have hu1 := abs_le.1 eu
  have hulo' : (1 - 1 / 2 ^ 20) / 2 ^ 24 ≤ val u := by nlinarith only [hu1.1, hge]
  have hulo : 1 / 2 ^ 25 ≤ val u := by linarith only [hulo']
  have huhi : val u ≤ 2 ^ 24 := by nlinarith only [hu1.2, hX.2]
  -- the word of `u`
  have hb := F32.bits32_lt u
  obtain ⟨hs0, hs1, -, -⟩ := val_word_sign u fu
  have hwpos : ExecFloat.Binary.toNatBits u < 2 ^ 31 := by
    by_contra k; have := hs1 (by omega); linarith only [this, hulo]
  have hwm : ExecFloat.Binary.toNatBits u % 2 ^ 31 = ExecFloat.Binary.toNatBits u :=
    Nat.mod_eq_of_lt hwpos
  have hw1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits u := by
    by_contra k
    have w0 : F32.wordAbs32 (2 ^ 23) = 2 ^ (-126 : ℤ) := by unfold F32.wordAbs32; norm_num
    have := (word_cmp32 fu (c := 2 ^ 23) le_rfl).1 (by omega)
    rw [w0, abs_of_pos (by linarith only [hulo]), show (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 by norm_num]
      at this
    linarith only [this, hulo]
  have hw2 : ExecFloat.Binary.toNatBits u < 0x7f800000 := by
    have := F32.fin_ax fu; rw [F32.ax_toNat, hwm] at this; exact this
  obtain ⟨q, j, zw, -, hq3, hj, hz1, hz2, hkk, -, -, hzx⟩ :=
    Log2.lq32_red_word (ExecFloat.Binary.toNatBits u) hw1 hw2
  obtain ⟨-, huv⟩ := Log2.f32_self hw1 hw2
  rw [← huv] at hzx
  have hoff : wOff32 = 1060339712 := rfl
  obtain ⟨hzlo, hzhi⟩ := Log2.lp32_zrange (zw := zw) (by omega) (by omega)
  set z := Log2.wordAbs32 zw
  have hkk' : (l1p32KK x).toNat = q := hkk
  -- the range of `q`
  set P2 : ℝ := 2 ^ ((q : ℤ) - 128) with hP2
  have hP0 : 0 < P2 := zpow_pos (by norm_num) _
  have hq1 : 104 ≤ q := by
    by_contra k
    have hp : P2 ≤ 1 / 2 ^ 25 := by
      have : P2 ≤ 2 ^ (-25 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rwa [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at this
    have h2 : z * P2 ≤ 359 / 256 * (1 / 2 ^ 25) := mul_le_mul hzhi hp hP0.le (by norm_num)
    linarith only [hzx, h2, hulo']
  have hq2 : q ≤ 152 := by
    by_contra k
    have hp : (2 : ℝ) ^ 25 ≤ P2 := by
      have : (2 : ℝ) ^ (25 : ℤ) ≤ P2 := zpow_le_zpow_right₀ (by norm_num) (by omega)
      simpa using this
    have h2 : 359 / 512 * 2 ^ 25 ≤ z * P2 := mul_le_mul hzlo hp (by norm_num)
      (by linarith only [hzlo])
    linarith only [hzx, h2, huhi]
  refine ⟨q, hkk', hq1, hq2, ?_⟩
  -- `s` and `t`
  have hsw : (wInfW32 - (l1p32KK x <<< 23)).toNat = (255 - q) * 2 ^ 23 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, hkk', Nat.shiftLeft_eq,
      show wInfW32.toNat = 0x7f800000 from rfl]
    have : q * 2 ^ 23 % 2 ^ 32 = q * 2 ^ 23 := Nat.mod_eq_of_lt (by omega)
    rw [this]; omega
  have hsd : l1p32S x = ExecFloat.Binary.ofNatBits ((255 - q) * 2 ^ 23) := by
    unfold l1p32S; rw [hsw]
  obtain ⟨fS, vS⟩ := wordS hq1 (by omega)
  rw [← hsd] at fS vS
  have hSd : |val (l1p32S x) - val (d32 wOne32)| ≤ 2 ^ (127 : ℤ) := by
    rw [vS, v1]
    have a1 : (2 : ℝ) ^ ((128 : ℤ) - q) ≤ 2 ^ (24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have a2 : (0 : ℝ) < 2 ^ ((128 : ℤ) - q) := zpow_pos (by norm_num) _
    rw [abs_le]; constructor <;> norm_num at a1 ⊢ <;> linarith only [a1, a2]
  have fT := sub_fin fS f1 hSd
  have vT : val (l1p32S x - d32 wOne32) = 2 ^ ((128 : ℤ) - q) - 1 := by
    rw [sub_exact fT (by rw [vS, v1]; exact onGrid_s1 hq1 hq2), vS, v1]
  refine ⟨fS, vS, fT, vT, ?_⟩
  -- `M`
  set S : ℝ := 2 ^ ((128 : ℤ) - q) with hSdef
  have hS0 : 0 < S := zpow_pos (by norm_num) _
  have hPS : P2 * S = 1 := by
    rw [hP2, hSdef, ← zpow_add₀ (by norm_num)]; norm_num
  have hzM : z = val u * S := by rw [← hzx, mul_assoc, hPS, mul_one]
  have hS25 : S ≤ 2 ^ 24 := by
    have : S ≤ 2 ^ (24 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using this
  set M := (1 + val x) * S
  have hM0 : 0 ≤ M := mul_nonneg (by linarith only [hge]) hS0.le
  have hzd : |z - M| ≤ 1 / 2 ^ 24 * M + 1 / 2 ^ 126 := by
    rw [hzM, show val u * S - M = (val u - (1 + val x)) * S by ring, abs_mul, abs_of_pos hS0]
    have := mul_le_mul_of_nonneg_right eu hS0.le
    have h3 : 1 / 2 ^ 150 * S ≤ 1 / 2 ^ 150 * 2 ^ 24 :=
      mul_le_mul_of_nonneg_left hS25 (by norm_num)
    nlinarith only [this, h3]
  have hzd' := abs_le.1 hzd
  constructor <;> nlinarith only [hzd'.1, hzd'.2, hzlo, hzhi, hM0]

set_option maxHeartbeats 1000000 in
/-- **The reduction of the large inputs**: as `l1p32_red`, but `t` is rounded from `s - 1`. -/
theorem l1p32_red_big {x : Binary32} (hx : Fin32 x) (hlo : 2 ^ 23 ≤ val x) (hhi : val x < 2 ^ 126) :
    ∃ q : ℕ, (l1p32KK x).toNat = q ∧ 151 ≤ q ∧ q ≤ 254 ∧
      Fin32 (l1p32S x) ∧ val (l1p32S x) = 2 ^ ((128 : ℤ) - q) ∧
      Fin32 (l1p32S x - d32 wOne32) ∧
      |val (l1p32S x - d32 wOne32) - (2 ^ ((128 : ℤ) - q) - 1)| ≤ 1 / 2 ^ 24 + 1 / 2 ^ 150 ∧
      359 / 512 - 1 / 2 ^ 22 ≤ (1 + val x) * 2 ^ ((128 : ℤ) - q) ∧
      (1 + val x) * 2 ^ ((128 : ℤ) - q) ≤ 359 / 256 + 1 / 2 ^ 22 := by
  obtain ⟨f1, v1⟩ := F32.of_decodes (w := wOne32) (q := 1) (by decide +kernel)
  push_cast at v1
  have hs : |val (d32 wOne32) + val x| ≤ 2 ^ (127 : ℤ) := by
    rw [v1, abs_le]; constructor <;> norm_num at hlo hhi ⊢ <;> linarith only [hlo, hhi]
  have fu := add_fin f1 hx hs
  set u := d32 wOne32 + x with hud
  have eu := (ExecFloat.Binary.abs_toReal_add_sub_le fu).trans (halfUlp_le _)
  rw [Log2.uη32] at eu
  change |val u - (val (d32 wOne32) + val x)| ≤
    1 / 2 ^ 24 * |val (d32 wOne32) + val x| + 1 / 2 ^ 150 at eu
  have hge : (0 : ℝ) < 1 + val x := by linarith only [hlo]
  rw [v1, abs_of_pos hge] at eu
  have hu1 := abs_le.1 eu
  have hulo : 2 ^ 23 * (1 - 1 / 2 ^ 20) ≤ val u := by linarith only [hu1.1, hlo]
  have huhi : val u ≤ 2 ^ 126 * (1 + 1 / 2 ^ 20) := by linarith only [hu1.2, hhi]
  have hu0 : (1 : ℝ) ≤ val u := by linarith only [hulo]
  have hb := F32.bits32_lt u
  obtain ⟨-, hs1, -, -⟩ := val_word_sign u fu
  have hwpos : ExecFloat.Binary.toNatBits u < 2 ^ 31 := by
    by_contra k; have := hs1 (by omega); linarith only [this, hu0]
  have hwm : ExecFloat.Binary.toNatBits u % 2 ^ 31 = ExecFloat.Binary.toNatBits u :=
    Nat.mod_eq_of_lt hwpos
  have hw1 : 2 ^ 23 ≤ ExecFloat.Binary.toNatBits u := by
    by_contra k
    have w0 : F32.wordAbs32 (2 ^ 23) = 2 ^ (-126 : ℤ) := by unfold F32.wordAbs32; norm_num
    have := (word_cmp32 fu (c := 2 ^ 23) le_rfl).1 (by omega)
    rw [w0, abs_of_pos (by linarith only [hu0]), show (2 : ℝ) ^ (-126 : ℤ) = 1 / 2 ^ 126 by norm_num]
      at this
    linarith only [this, hu0]
  have hw2 : ExecFloat.Binary.toNatBits u < 0x7f800000 := by
    have := F32.fin_ax fu; rw [F32.ax_toNat, hwm] at this; exact this
  obtain ⟨q, j, zw, -, hq3, hj, hz1, hz2, hkk, -, -, hzx⟩ :=
    Log2.lq32_red_word (ExecFloat.Binary.toNatBits u) hw1 hw2
  obtain ⟨-, huv⟩ := Log2.f32_self hw1 hw2
  rw [← huv] at hzx
  have hoff : wOff32 = 1060339712 := rfl
  obtain ⟨hzlo, hzhi⟩ := Log2.lp32_zrange (zw := zw) (by omega) (by omega)
  set z := Log2.wordAbs32 zw
  have hkk' : (l1p32KK x).toNat = q := hkk
  set P2 : ℝ := 2 ^ ((q : ℤ) - 128) with hP2
  have hP0 : 0 < P2 := zpow_pos (by norm_num) _
  have hq1 : 151 ≤ q := by
    by_contra k
    have hp : P2 ≤ 2 ^ 22 := by
      have : P2 ≤ 2 ^ (22 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      simpa using this
    have h2 : z * P2 ≤ 359 / 256 * 2 ^ 22 := mul_le_mul hzhi hp hP0.le (by norm_num)
    linarith only [hzx, h2, hulo]
  have hq2 : q ≤ 254 := by
    by_contra k
    have hp : (2 : ℝ) ^ 127 ≤ P2 := by
      have : (2 : ℝ) ^ (127 : ℤ) ≤ P2 := zpow_le_zpow_right₀ (by norm_num) (by omega)
      simpa using this
    have h2 : 359 / 512 * 2 ^ 127 ≤ z * P2 := mul_le_mul hzlo hp (by norm_num)
      (by linarith only [hzlo])
    linarith only [hzx, h2, huhi]
  refine ⟨q, hkk', hq1, hq2, ?_⟩
  have hsw : (wInfW32 - (l1p32KK x <<< 23)).toNat = (255 - q) * 2 ^ 23 := by
    rw [BitVec.toNat_sub, BitVec.toNat_shiftLeft, hkk', Nat.shiftLeft_eq,
      show wInfW32.toNat = 0x7f800000 from rfl]
    have : q * 2 ^ 23 % 2 ^ 32 = q * 2 ^ 23 := Nat.mod_eq_of_lt (by omega)
    rw [this]; omega
  have hsd : l1p32S x = ExecFloat.Binary.ofNatBits ((255 - q) * 2 ^ 23) := by
    unfold l1p32S; rw [hsw]
  obtain ⟨fS, vS⟩ := wordS (by omega : 104 ≤ q) hq2
  rw [← hsd] at fS vS
  set S : ℝ := 2 ^ ((128 : ℤ) - q) with hSdef
  have hS0 : 0 < S := zpow_pos (by norm_num) _
  have hS1 : S ≤ 1 := by
    have : S ≤ 2 ^ (0 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using this
  have hSa : |S - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith only [hS0, hS1]
  have hSd : |val (l1p32S x) - val (d32 wOne32)| ≤ 2 ^ (127 : ℤ) := by
    rw [vS, v1]; exact hSa.trans (by norm_num)
  have fT := sub_fin fS f1 hSd
  have eT := (ExecFloat.Binary.abs_toReal_sub_sub_le fT).trans (halfUlp_le _)
  rw [Log2.uη32] at eT
  change |val (l1p32S x - d32 wOne32) - (val (l1p32S x) - val (d32 wOne32))| ≤
    1 / 2 ^ 24 * |val (l1p32S x) - val (d32 wOne32)| + 1 / 2 ^ 150 at eT
  rw [vS, v1] at eT
  refine ⟨fS, vS, fT, eT.trans (by linarith only [hSa]), ?_⟩
  have hPS : P2 * S = 1 := by
    rw [hP2, hSdef, ← zpow_add₀ (by norm_num)]; norm_num
  have hzM : z = val u * S := by rw [← hzx, mul_assoc, hPS, mul_one]
  set M := (1 + val x) * S
  have hM0 : 0 ≤ M := mul_nonneg hge.le hS0.le
  have hzd : |z - M| ≤ 1 / 2 ^ 24 * M + 1 / 2 ^ 126 := by
    rw [hzM, show val u * S - M = (val u - (1 + val x)) * S by ring, abs_mul, abs_of_pos hS0]
    have := mul_le_mul_of_nonneg_right eu hS0.le
    have h3 : 1 / 2 ^ 150 * S ≤ 1 / 2 ^ 150 * 1 := mul_le_mul_of_nonneg_left hS1 (by norm_num)
    have h4 : (1 / 2 ^ 24 * (1 + val x) + 1 / 2 ^ 150) * S = 1 / 2 ^ 24 * M + 1 / 2 ^ 150 * S := by ring
    linarith only [this, h3, h4]
  have hzd' := abs_le.1 hzd
  constructor <;> linarith only [hzd'.1, hzd'.2, hzlo, hzhi, hM0]

end Mathri.Log1p
