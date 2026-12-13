/-
`hypotf` within `2^20` ulp: `α·max(|x|, |y|) + β·min(|x|, |y|)` in binary64, rounded to binary32
(`abK_spec`, then `Mathri.Hypot.F32.coarse_spec`).

The line is `Mathri.Hypot.ab_real`, within `h/25`; `2^24/25 < 2^20 - 2`.
-/
module

public import Mathri.Hypot.F32.Coarse
import Mathri.Hypot.F32.Dot
public import Mathri.Hypot.Lines

@[expose] public section

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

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
