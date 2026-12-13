/-
`hypot` within `2^45` ulp: the largest of four lines `αₖ·max(|x|, |y|) + βₖ·min(|x|, |y|)`
(`hypotP45_spec`, in `Mathri.Hypot.F64.P45.Spec`).

The lines are `Mathri.Hypot.k4_real`, within `h/400`. They run at half their coefficients, so that
none overflows (`k4h_core`, within `h/800 + h/2^51 + 2^-1073` of `h/2`), and the largest is
doubled at the end, which alone may give `+∞`.
-/
module

public import Mathri.Hypot.F64.Coarse
public import Mathri.Hypot.F64.Dot
public import Mathri.Hypot.Lines

@[expose] public section

namespace Mathri.Hypot.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The halved line coefficients in binary64: `αₖ/2` (`wHAₖ`) and `βₖ/2` (`wHBₖ`). -/
def wHA0 : Nat := 0x3fdfec3a00000000
def wHB0 : Nat := 0x3fa9272000000000
def wHA1 : Nat := 0x3fdeb22c00000000
def wHB1 : Nat := 0x3fc29f8000000000
def wHA2 : Nat := 0x3fdc4a2200000000
def wHB2 : Nat := 0x3fce3e0000000000
def wHA3 : Nat := 0x3fd8cbc800000000
def wHB3 : Nat := 0x3fd4597e00000000

/-- The largest of the four halved lines at `(M, m)`. -/
def k4h (M m : Binary64) : Binary64 :=
  fmax (fmax (lineF wHA0 wHB0 M m) (lineF wHA1 wHB1 M m))
    (fmax (lineF wHA2 wHB2 M m) (lineF wHA3 wHB3 M m))

/-- The kernel: the four lines at `max(|x|, |y|)`, `min(|x|, |y|)`, doubled. -/
def k4K (x y : Binary64) : Binary64 :=
  k4h (if decide (absW x < absW y) = true then absW y else absW x)
      (if decide (absW x < absW y) = true then absW x else absW y) +
    k4h (if decide (absW x < absW y) = true then absW y else absW x)
      (if decide (absW x < absW y) = true then absW x else absW y)

/-- `hypot` within `2^45` ulp. -/
def hypotP45 : Binary64 → Binary64 → Binary64 := hShell k4K

set_option maxRecDepth 8000 in
/-- A halved line of decoded words, with `qa + qb ≤ 3/4`: it does not overflow. -/
private theorem line_words {M m : Binary64} {wa wb : Nat} {qa qb : ℚ} (fM : Fin64 M) (fm : Fin64 m)
    (hm0 : 0 ≤ val m) (hmM : val m ≤ val M) (ha : decodes wa qa = true)
    (hb : decodes wb qb = true) (ha0 : (0 : ℝ) ≤ qa) (hb0 : (0 : ℝ) ≤ qb)
    (hab : (qa : ℝ) + qb ≤ 3 / 4) :
    Fin64 (lineF wa wb M m) ∧ 0 ≤ val (lineF wa wb M m) ∧
      |val (lineF wa wb M m) - ((qa : ℝ) * val M + (qb : ℝ) * val m)| ≤
        ((qa : ℝ) * val M + (qb : ℝ) * val m) / 2 ^ 51 + 4 * η := by
  obtain ⟨fa, va⟩ := of_decodes ha
  obtain ⟨fb, vb⟩ := of_decodes hb
  have hd := dot_spec fM fm hm0 hmM fa fb (va ▸ ha0) (va ▸ (by linarith only [hab, hb0]))
    (vb ▸ hb0) (vb ▸ (by linarith only [hab, ha0]))
  rw [va, vb] at hd
  rcases hd with h | ⟨-, hgt⟩
  · exact h
  exfalso
  have hM0 : 0 ≤ val M := hm0.trans hmM
  have hMP := abs_val_le_max fM
  rw [abs_of_nonneg hM0] at hMP
  have hP1 : (1 : ℝ) ≤ (Model.posMaxFinite fmt).toReal :=
    (one_le_zpow₀ (by norm_num) (by norm_num)).trans big_le_posMax
  have hη : η ≤ 1 / 16 := by
    rw [show η = (2 : ℝ) ^ (-1075 : ℤ) from rfl,
      show (1 / 16 : ℝ) = 2 ^ (-4 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h1 : (qb : ℝ) * val m ≤ qb * val M := mul_le_mul_of_nonneg_left hmM hb0
  have h2 : ((qa : ℝ) + qb) * val M ≤ 3 / 4 * val M := mul_le_mul_of_nonneg_right hab hM0
  have h3 : (qa : ℝ) * val M + qb * val m ≤ 3 / 4 * val M := by linarith only [h1, h2]
  generalize (Model.posMaxFinite fmt).toReal = P at hgt hMP hP1
  generalize (qa : ℝ) * val M + qb * val m = S at hgt h3
  linarith only [hgt, hMP, hP1, hη, h3]

/-- One halved line against `h/2`: above. -/
private theorem k4_up {L S h : ℝ} (e : |L - S| ≤ S / 2 ^ 51 + 4 * η) (hS : S ≤ 401 / 800 * h)
    (h0 : 0 ≤ h) : L - h / 2 ≤ (1 / 800 + 1 / 2 ^ 51) * h + 4 * η := by
  have := (abs_le.1 e).2
  linarith only [this, hS, h0]

/-- One halved line against `h/2`: below. -/
private theorem k4_lo {L S h : ℝ} (e : |L - S| ≤ S / 2 ^ 51 + 4 * η) (hS : S ≤ 401 / 800 * h)
    (hS' : 399 / 800 * h ≤ S) :
    -((1 / 800 + 1 / 2 ^ 51) * h + 4 * η) ≤ L - h / 2 := by
  have := (abs_le.1 e).1
  linarith only [this, hS, hS']

/-- The halved lines on `M ≥ m ≥ 0`: within `(1/800 + 2^-51)·h + 4η` of `h/2`. -/
theorem k4h_core {M m : Binary64} (fM : Fin64 M) (fm : Fin64 m) (hm0 : 0 ≤ val m)
    (hmM : val m ≤ val M) :
    Fin64 (k4h M m) ∧ 0 ≤ val (k4h M m) ∧
      |val (k4h M m) - Real.sqrt (val M ^ 2 + val m ^ 2) / 2| ≤
        (1 / 800 + 1 / 2 ^ 51) * Real.sqrt (val M ^ 2 + val m ^ 2) + 4 * η := by
  obtain ⟨f0, p0, e0⟩ := line_words (wa := wHA0) (wb := wHB0) (qa := 1046045 / 2097152)
    (qb := 51513 / 1048576) fM fm hm0 hmM (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f1, p1, e1⟩ := line_words (wa := wHA1) (wb := wHB1) (qa := 502923 / 1048576)
    (qb := 9535 / 65536) fM fm hm0 hmM (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f2, p2, e2⟩ := line_words (wa := wHA2) (wb := wHB2) (qa := 926993 / 2097152)
    (qb := 3871 / 16384) fM fm hm0 hmM (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨f3, p3, e3⟩ := line_words (wa := wHA3) (wb := wHB3) (qa := 203129 / 524288)
    (qb := 666815 / 2097152) fM fm hm0 hmM (by decide +kernel) (by decide +kernel)
    (by norm_num) (by norm_num) (by norm_num)
  push_cast at e0 e1 e2 e3
  obtain ⟨f01, v01⟩ := fmax_spec f0 f1
  obtain ⟨f23, v23⟩ := fmax_spec f2 f3
  obtain ⟨f, v⟩ := fmax_spec f01 f23
  unfold k4h
  refine ⟨f, ?_, ?_⟩
  · rw [v, v01]; exact (p0.trans (le_max_left _ _)).trans (le_max_left _ _)
  obtain ⟨⟨u0, u1, u2, u3⟩, lo⟩ := k4_real hm0 hmM
  have hh0 : 0 ≤ Real.sqrt (val M ^ 2 + val m ^ 2) := Real.sqrt_nonneg _
  rw [v, v01, v23]
  generalize Real.sqrt (val M ^ 2 + val m ^ 2) = h at *
  generalize val (lineF wHA0 wHB0 M m) = L0 at *
  generalize val (lineF wHA1 wHB1 M m) = L1 at *
  generalize val (lineF wHA2 wHB2 M m) = L2 at *
  generalize val (lineF wHA3 wHB3 M m) = L3 at *
  have d0 := k4_up e0 (by linarith only [u0]) hh0
  have d1 := k4_up e1 (by linarith only [u1]) hh0
  have d2 := k4_up e2 (by linarith only [u2]) hh0
  have d3 := k4_up e3 (by linarith only [u3]) hh0
  rw [abs_le]; constructor
  · rcases lo with l | l | l | l
    · have := k4_lo (h := h) e0 (by linarith only [u0]) (by linarith only [l])
      linarith only [this, le_max_left L0 L1, le_max_left (max L0 L1) (max L2 L3)]
    · have := k4_lo (h := h) e1 (by linarith only [u1]) (by linarith only [l])
      linarith only [this, le_max_right L0 L1, le_max_left (max L0 L1) (max L2 L3)]
    · have := k4_lo (h := h) e2 (by linarith only [u2]) (by linarith only [l])
      linarith only [this, le_max_left L2 L3, le_max_right (max L0 L1) (max L2 L3)]
    · have := k4_lo (h := h) e3 (by linarith only [u3]) (by linarith only [l])
      linarith only [this, le_max_right L2 L3, le_max_right (max L0 L1) (max L2 L3)]
  · rw [sub_le_iff_le_add]
    refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · linarith only [d0]
    · linarith only [d1]
    · linarith only [d2]
    · linarith only [d3]

end Mathri.Hypot.F64
