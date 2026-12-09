/-
`hypotf` within `2^20` ulp: `α·max(|x|, |y|) + β·min(|x|, |y|)` in binary64, rounded to binary32
(`abK_spec`, then `Mathri.Hypot.F32.coarse_spec`).

`α = 62943/65536` and `β = 3259/8192` round the minimax pair `2cos(π/8)/(1 + cos(π/8))`,
`2sin(π/8)/(1 + cos(π/8))`: for `0 ≤ b ≤ a`, `α·a + β·b` is within `h/25` of `h = √(a² + b²)`
(`ab_real`; the exact worst case is 3.957%), and `2^24/25 < 2^20 - 2`.
-/
import Mathri.Hypot.F32.Coarse
import Mathri.Hypot.F32.Dot

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `α = 62943/65536` in binary64. -/
def wAlpha : Nat := 0x3feebbe000000000

/-- `β = 3259/8192` in binary64. -/
def wBeta : Nat := 0x3fd9760000000000

/-- `α·a + β·b` is within `h/25` of `h = √(a² + b²)` for `0 ≤ b ≤ a`. -/
theorem ab_real {a b : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) :
    |62943 / 65536 * a + 3259 / 8192 * b - Real.sqrt (a ^ 2 + b ^ 2)| ≤
      Real.sqrt (a ^ 2 + b ^ 2) / 25 := by
  set h := Real.sqrt (a ^ 2 + b ^ 2) with hh
  have h0 : 0 ≤ h := Real.sqrt_nonneg _
  have h2 : h ^ 2 = a ^ 2 + b ^ 2 := Real.sq_sqrt (by positivity)
  set S := 62943 / 65536 * a + 3259 / 8192 * b with hS
  have hS0 : 0 ≤ S := by rw [hS]; nlinarith only [hb, hab]
  -- the squares
  have up : S ^ 2 ≤ (26 / 25 * h) ^ 2 := by
    rw [mul_pow, h2, hS]
    nlinarith only [sq_nonneg ((676 / 625 - (62943 / 65536) ^ 2) * a - 62943 / 65536 * (3259 / 8192) * b),
      sq_nonneg b]
  have lo : (24 / 25 * h) ^ 2 ≤ S ^ 2 := by
    rw [mul_pow, h2, hS]
    nlinarith only [mul_nonneg hb (sub_nonneg.2 hab), sq_nonneg (a - b), sq_nonneg b]
  have up' : S ≤ 26 / 25 * h := (pow_le_pow_iff_left₀ hS0 (by positivity) two_ne_zero).1 up
  have lo' : 24 / 25 * h ≤ S := (pow_le_pow_iff_left₀ (by positivity) hS0 two_ne_zero).1 lo
  rw [abs_le]; constructor <;> linarith only [up', lo']

/-- The kernel: `α·max + β·min` of `|x|` and `|y|`, in binary64. -/
def abK (x y : Binary32) : Binary64 :=
  (ExecFloat.Binary.ofNatBits wAlpha : Binary64) *
      extF (if decide (ExecFloat.Binary.abs x < ExecFloat.Binary.abs y) = true
        then ExecFloat.Binary.abs y else ExecFloat.Binary.abs x) +
    (ExecFloat.Binary.ofNatBits wBeta : Binary64) *
      extF (if decide (ExecFloat.Binary.abs x < ExecFloat.Binary.abs y) = true
        then ExecFloat.Binary.abs x else ExecFloat.Binary.abs y)

/-- `hypotf` within `2^20` ulp. -/
def hypotfP20 : Binary32 → Binary32 → Binary32 := hShell fun x y => rndF (abK x y)

/-- The kernel on `M ≥ m ≥ 0`: within `(1/25 + 2^-40)·h`. -/
theorem ab_core {M m : Binary32} (fM : F32.Fin32 M) (fm : F32.Fin32 m) (hm0 : 0 ≤ F32.val m)
    (hmM : F32.val m ≤ F32.val M) :
    Fin64 ((ExecFloat.Binary.ofNatBits wAlpha : Binary64) * extF M +
        (ExecFloat.Binary.ofNatBits wBeta : Binary64) * extF m) ∧
      0 ≤ val ((ExecFloat.Binary.ofNatBits wAlpha : Binary64) * extF M +
        (ExecFloat.Binary.ofNatBits wBeta : Binary64) * extF m) ∧
      |val ((ExecFloat.Binary.ofNatBits wAlpha : Binary64) * extF M +
          (ExecFloat.Binary.ofNatBits wBeta : Binary64) * extF m) -
          Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2)| ≤
        (1 / 25 + 1 / 2 ^ 40) * Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2) := by
  obtain ⟨fα, vα⟩ := of_decodes (w := wAlpha) (q := 62943 / 65536) (by decide +kernel)
  obtain ⟨fβ, vβ⟩ := of_decodes (w := wBeta) (q := 3259 / 8192) (by decide +kernel)
  push_cast at vα vβ
  obtain ⟨f, p, e⟩ := dot_spec fM fm hm0 hmM fα fβ (by rw [vα]; norm_num) (by rw [vα]; norm_num)
    (by rw [vβ]; norm_num) (by rw [vβ]; norm_num)
  refine ⟨f, p, ?_⟩
  rw [vα, vβ] at e
  have hab := abs_le.1 (ab_real hm0 hmM)
  have hMh := le_norm2 (m := F32.val m) (hm0.trans hmM)
  have e' := abs_le.1 e
  generalize Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2) = h at *
  generalize 62943 / 65536 * F32.val M + 3259 / 8192 * F32.val m = S at *
  generalize val ((ExecFloat.Binary.ofNatBits wAlpha : Binary64) * extF M +
    (ExecFloat.Binary.ofNatBits wBeta : Binary64) * extF m) = z at *
  have hh0 : 0 ≤ h := (hm0.trans hmM).trans hMh
  rw [abs_le]; constructor
  · linarith only [e'.1, hab.1, hab.2, hMh, hh0]
  · linarith only [e'.2, hab.2, hMh, hh0]

end Mathri.Hypot.F32
