/-
The binary32 `dawson` below `2^-13`, in any rounding mode: `y = a·(1 - 2^-40)`, while
`F(a) = a·(1 - 2a²/3 + …)`, so that `y` is within `2^-26·F(a)` of `F(a)` (`near_spec`), and with
the kernel's bound elsewhere `y` is so close for every positive finite `a` (`kval_spec`).
-/
module

public import Mathri.Special.Dawson.F32.Kernel
import Mathri.F32.Cmp
import Mathri.F32.Bits
import Mathri.F32.Directed
import Mathri.F32.Dual

@[expose] public section

namespace Mathri.Special.Dawson

open Mathri.F64 Mathri.Real FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Special.Dawson.F32.Data (Q words)

set_option exponentiation.threshold 2000

/-- `F(x)` against `x - 2x³/3`, for `0 ≤ x ≤ X`. -/
theorem near_real {X : ℚ} {x : ℝ} (h0 : 0 ≤ x) (hx : x ≤ X) :
    |x * (1 - 2 / 3 * x ^ 2) - dawsonR x| ≤ 4 / 3 * (X : ℝ) ^ 4 * x := by
  have h := abs_small_sub_le 1 h0 hx
  have e : pv (smallL (1 + 1)) (x ^ 2) = 1 - 2 / 3 * x ^ 2 := by
    simp [smallL, List.range_succ, smallC]; ring
  have e2 : ((2 * |smallC 1| * X ^ (2 * 1 + 2) : ℚ) : ℝ) = 4 / 3 * (X : ℝ) ^ 4 := by
    have : |smallC 1| = 2 / 3 := by norm_num [smallC, abs_of_neg]
    rw [this]; push_cast; ring
  rwa [e, e2] at h

theorem below_spec : Fin64 (f64w wBelow) ∧ val (f64w wBelow) = 1 - 1 / 2 ^ 40 := by
  obtain ⟨f, v⟩ := of_decodes (w := wBelow) (q := 1 - 1 / 2 ^ 40) (by decide +kernel)
  exact ⟨f, by unfold f64w; rw [v]; push_cast; ring⟩

/-- **Below `2^-13`**: `y` within `2^-52·a` of `a·(1 - 2^-40)`, and `F(a)` close to `a`. -/
theorem near_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (hhi : F32.val a ≤ 1 / 2 ^ 13) :
    Fin64 (mul64M m (extM m a) (f64w wBelow)) ∧
      |val (mul64M m (extM m a) (f64w wBelow)) - F32.val a * (1 - 1 / 2 ^ 40)| ≤
        1 / 2 ^ 51 * F32.val a ∧
      |F32.val a - dawsonR (F32.val a)| ≤ 7 / 10 / 2 ^ 26 * F32.val a := by
  obtain ⟨zf, zv⟩ := extM_spec m ha
  obtain ⟨bf, bv⟩ := below_spec
  have hmin := F32.min_le_abs_val ha hp.ne'
  rw [abs_of_pos hp] at hmin
  set A := F32.val a
  have hB : 0 < A * (1 - 1 / 2 ^ 40) := mul_pos hp (by norm_num)
  have hB1 : A * (1 - 1 / 2 ^ 40) ≤ A := mul_le_of_le_one_right hp.le (by norm_num)
  have h1023 : (2 : ℝ) ^ (1023 : ℤ) = 2 ^ 1023 := by norm_cast
  obtain ⟨yf, ye⟩ := mulM_err (m := m) zf bf (by
    rw [zv, bv, abs_of_pos hB, h1023]
    have : (1 : ℝ) / 2 ^ 13 ≤ 2 ^ 1023 := by norm_num
    linarith only [hB1, hhi, this])
  have hu : u = 1 / 2 ^ 53 := by norm_num [u]
  have hη : 2 * η ≤ 1 / 2 ^ 60 * A := by
    have h1 : 2 * η ≤ 1 / 2 ^ 60 * 2 ^ (-149 : ℤ) := by norm_num [η]
    exact h1.trans (mul_le_mul_of_nonneg_left hmin (by positivity))
  rw [zv, bv, abs_of_pos hB, hu] at ye
  refine ⟨yf, by linarith only [ye, hη, hB1, hp], ?_⟩
  have h := near_real (X := 1 / 2 ^ 13) hp.le (by push_cast; exact hhi)
  push_cast at h
  have hsq : A ^ 2 ≤ 1 / 2 ^ 26 := by
    have := pow_le_pow_left₀ hp.le hhi 2; refine this.trans (by norm_num)
  have h3 : 2 / 3 * A ^ 2 * A ≤ 2 / 3 * (1 / 2 ^ 26) * A :=
    mul_le_mul_of_nonneg_right (by linarith only [hsq]) hp.le
  have h4 : 0 ≤ 2 / 3 * A ^ 2 * A := by positivity
  have h5 : 4 / 3 * (1 / 2 ^ 13 : ℝ) ^ 4 * A ≤ 1 / 100 / 2 ^ 26 * A :=
    mul_le_mul_of_nonneg_right (by norm_num) hp.le
  obtain ⟨h1, h2⟩ := abs_le.1 h
  rw [abs_le]
  constructor <;> nlinarith only [h1, h2, h3, h4, h5, hp]

/-- The kernel on the word of `a`, whatever `a`. -/
def kval (m : Mode) (a : Binary32) : Binary64 :=
  valM m Q words (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a))

/-- The kernel below `2^-13`. -/
theorem kval_near (m : Mode) (a : Binary32) (h : ExecFloat.Binary.toNatBits a < 0x39000000) :
    kval m a = mul64M m (extM m a) (f64w wBelow) := by
  unfold kval valM
  dsimp only
  have hA : Mathri.Erf.erfA (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits a)) = a := by
    unfold Mathri.Erf.erfA
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ExecFloat.Binary.ofNatBits_toNatBits]
  rw [hA, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : _ < 2 ^ 32),
    ite_eq_left (by unfold Erf.wSmall; omega), ite_eq_left (by unfold wNear; exact h)]

/-- `a ≤ 2^-13` from its word. -/
theorem le_near {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (h : ExecFloat.Binary.toNatBits a < 0x39000000) : F32.val a ≤ 1 / 2 ^ 13 := by
  have hc := (F32.word_cmp32 ha (c := 0x39000000) (by norm_num)).1
  have w1 : F32.wordAbs32 0x39000000 = 1 / 2 ^ 13 := by unfold F32.wordAbs32; norm_num
  rw [w1, Nat.mod_eq_of_lt (by omega), abs_of_pos hp] at hc
  exact (hc h).le

/-- **Every positive finite `a`**: the kernel within `2^-26·F(a)` of `F(a)`. -/
theorem kval_spec (m : Mode) {a : Binary32} (ha : F32.Fin32 a) (hp : 0 < F32.val a)
    (h31 : ExecFloat.Binary.toNatBits a < 2 ^ 31) :
    Fin64 (kval m a) ∧ |val (kval m a) - dawsonR (F32.val a)| ≤ 1 / 2 ^ 26 * dawsonR (F32.val a) := by
  have hF := dawsonR_pos hp
  by_cases h : ExecFloat.Binary.toNatBits a < 0x39000000
  · rw [kval_near m a h]
    obtain ⟨f, e1, e2⟩ := near_spec m ha hp (le_near ha hp h)
    refine ⟨f, ?_⟩
    have h1 := abs_sub_le (val (mul64M m (extM m a) (f64w wBelow)))
      (F32.val a * (1 - 1 / 2 ^ 40)) (dawsonR (F32.val a))
    have h2 := abs_sub_le (F32.val a * (1 - 1 / 2 ^ 40)) (F32.val a) (dawsonR (F32.val a))
    have h3 : |F32.val a * (1 - 1 / 2 ^ 40) - F32.val a| = 1 / 2 ^ 40 * F32.val a := by
      rw [show F32.val a * (1 - 1 / 2 ^ 40) - F32.val a = -(1 / 2 ^ 40 * F32.val a) by ring,
        abs_neg, abs_of_pos (by positivity)]
    have h4 := (abs_le.1 e2).2
    linarith only [h1, h2, h3, h4, e1, e2, hp]
  · obtain ⟨f, e⟩ := val_spec m ha hp (by omega) h31
    exact ⟨f, e.trans (mul_le_mul_of_nonneg_right (by norm_num) hF.le)⟩

end Mathri.Special.Dawson
