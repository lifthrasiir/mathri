/-
`hypotf` within `2^16` ulp: the largest of four lines `αₖ·max(|x|, |y|) + βₖ·min(|x|, |y|)` in
binary64, rounded to binary32 (`k4K_spec`, then `Mathri.Hypot.F32.coarse_spec`).

The lines are `Mathri.Hypot.k4_real`, within `h/400`; `2^24/400 < 2^16 - 2`.
-/
import Mathri.Hypot.F32.Coarse
import Mathri.Hypot.F32.Dot

namespace Mathri.Hypot.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The kernel -/

/-- The line coefficients in binary64: `αₖ` (`wAₖ`) and `βₖ` (`wBₖ`). -/
def wA0 : Nat := 0x3fefec3a00000000
def wB0 : Nat := 0x3fb9272000000000
def wA1 : Nat := 0x3feeb22c00000000
def wB1 : Nat := 0x3fd29f8000000000
def wA2 : Nat := 0x3fec4a2200000000
def wB2 : Nat := 0x3fde3e0000000000
def wA3 : Nat := 0x3fe8cbc800000000
def wB3 : Nat := 0x3fe4597e00000000

/-- The largest of the four lines at `(M, m)`. -/
def k4Of (M m : Binary64) : Binary64 :=
  fmax (fmax (lineF wA0 wB0 M m) (lineF wA1 wB1 M m)) (fmax (lineF wA2 wB2 M m) (lineF wA3 wB3 M m))

/-- The kernel: the four lines at `max(|x|, |y|)`, `min(|x|, |y|)`. -/
def k4K (x y : Binary32) : Binary64 :=
  k4Of (extF (if decide (ExecFloat.Binary.abs x < ExecFloat.Binary.abs y) = true
      then ExecFloat.Binary.abs y else ExecFloat.Binary.abs x))
    (extF (if decide (ExecFloat.Binary.abs x < ExecFloat.Binary.abs y) = true
      then ExecFloat.Binary.abs x else ExecFloat.Binary.abs y))

/-- `hypotf` within `2^16` ulp. -/
def hypotfP16 : Binary32 → Binary32 → Binary32 := hShell fun x y => rndF (k4K x y)

/-- A line of decoded words. -/
theorem dot_words {M m : Binary32} {wa wb : Nat} {qa qb : ℚ} (fM : F32.Fin32 M) (fm : F32.Fin32 m)
    (hm0 : 0 ≤ F32.val m) (hmM : F32.val m ≤ F32.val M) (ha : decodes wa qa = true)
    (hb : decodes wb qb = true) (ha0 : (0 : ℝ) ≤ qa) (ha2 : (qa : ℝ) ≤ 2) (hb0 : (0 : ℝ) ≤ qb)
    (hb2 : (qb : ℝ) ≤ 2) :
    Fin64 (lineF wa wb (extF M) (extF m)) ∧ 0 ≤ val (lineF wa wb (extF M) (extF m)) ∧
      |val (lineF wa wb (extF M) (extF m)) - ((qa : ℝ) * F32.val M + (qb : ℝ) * F32.val m)| ≤
        ((qa : ℝ) * F32.val M + (qb : ℝ) * F32.val m) / 2 ^ 48 + F32.val M / 2 ^ 90 := by
  obtain ⟨fa, va⟩ := of_decodes ha
  obtain ⟨fb, vb⟩ := of_decodes hb
  have := dot_spec fM fm hm0 hmM fa fb (va ▸ ha0) (va ▸ ha2) (vb ▸ hb0) (vb ▸ hb2)
  rwa [va, vb] at this

/-- One line against `h`: above. -/
theorem k4_up {L S h M : ℝ} (e : |L - S| ≤ S / 2 ^ 48 + M / 2 ^ 90) (hS : S ≤ 401 / 400 * h)
    (hM : M ≤ h) (h0 : 0 ≤ h) : L - h ≤ (1 / 400 + 1 / 2 ^ 40) * h := by
  have := (abs_le.1 e).2
  linarith only [this, hS, hM, h0]

/-- One line against `h`: below. -/
theorem k4_lo {L S h M : ℝ} (e : |L - S| ≤ S / 2 ^ 48 + M / 2 ^ 90) (hS : S ≤ 401 / 400 * h)
    (hS' : 399 / 400 * h ≤ S) (hM : M ≤ h) : -((1 / 400 + 1 / 2 ^ 40) * h) ≤ L - h := by
  have := (abs_le.1 e).1
  linarith only [this, hS, hS', hM]

/-- The kernel on `M ≥ m ≥ 0`: within `(1/400 + 2^-40)·h`. -/
theorem k4_core {M m : Binary32} (fM : F32.Fin32 M) (fm : F32.Fin32 m) (hm0 : 0 ≤ F32.val m)
    (hmM : F32.val m ≤ F32.val M) :
    Fin64 (k4Of (extF M) (extF m)) ∧ 0 ≤ val (k4Of (extF M) (extF m)) ∧
      |val (k4Of (extF M) (extF m)) - Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2)| ≤
        (1 / 400 + 1 / 2 ^ 40) * Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2) := by
  obtain ⟨f0, p0, e0⟩ := dot_words (wa := wA0) (wb := wB0) (qa := 1046045 / 1048576)
    (qb := 51513 / 524288) fM fm hm0 hmM (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f1, p1, e1⟩ := dot_words (wa := wA1) (wb := wB1) (qa := 502923 / 524288)
    (qb := 9535 / 32768) fM fm hm0 hmM (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f2, p2, e2⟩ := dot_words (wa := wA2) (wb := wB2) (qa := 926993 / 1048576)
    (qb := 3871 / 8192) fM fm hm0 hmM (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f3, p3, e3⟩ := dot_words (wa := wA3) (wb := wB3) (qa := 203129 / 262144)
    (qb := 666815 / 1048576) fM fm hm0 hmM (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  push_cast at e0 e1 e2 e3
  obtain ⟨f01, v01⟩ := fmax_spec f0 f1
  obtain ⟨f23, v23⟩ := fmax_spec f2 f3
  obtain ⟨f, v⟩ := fmax_spec f01 f23
  unfold k4Of
  refine ⟨f, ?_, ?_⟩
  · rw [v, v01]; exact (p0.trans (le_max_left _ _)).trans (le_max_left _ _)
  obtain ⟨⟨u0, u1, u2, u3⟩, lo⟩ := k4_real hm0 hmM
  have hMh := le_norm2 (m := F32.val m) (hm0.trans hmM)
  have hh0 : 0 ≤ Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2) := Real.sqrt_nonneg _
  rw [v, v01, v23]
  generalize Real.sqrt (F32.val M ^ 2 + F32.val m ^ 2) = h at *
  generalize val (lineF wA0 wB0 (extF M) (extF m)) = L0 at *
  generalize val (lineF wA1 wB1 (extF M) (extF m)) = L1 at *
  generalize val (lineF wA2 wB2 (extF M) (extF m)) = L2 at *
  generalize val (lineF wA3 wB3 (extF M) (extF m)) = L3 at *
  have d0 := k4_up e0 u0 hMh hh0
  have d1 := k4_up e1 u1 hMh hh0
  have d2 := k4_up e2 u2 hMh hh0
  have d3 := k4_up e3 u3 hMh hh0
  rw [abs_le]; constructor
  · rcases lo with l | l | l | l
    · have := k4_lo e0 u0 l hMh
      linarith only [this, le_max_left L0 L1, le_max_left (max L0 L1) (max L2 L3)]
    · have := k4_lo e1 u1 l hMh
      linarith only [this, le_max_right L0 L1, le_max_left (max L0 L1) (max L2 L3)]
    · have := k4_lo e2 u2 l hMh
      linarith only [this, le_max_left L2 L3, le_max_right (max L0 L1) (max L2 L3)]
    · have := k4_lo e3 u3 l hMh
      linarith only [this, le_max_right L2 L3, le_max_right (max L0 L1) (max L2 L3)]
  · rw [sub_le_iff_le_add]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · linarith only [d0]
    · linarith only [d1]
    · linarith only [d2]
    · linarith only [d3]

end Mathri.Hypot.F32
