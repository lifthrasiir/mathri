/-
**What the comparison decides** (`rtCmp_spec`): on binary64 `x`, `m` (normal, positive) and an
integer-valued `n` with `|log2 x| ≤ 1000` and `|n·log2 m| ≤ 2000`, the word program's `Y` are within
`2^8·1000 + 1` and `2^8·2000 + 1` of `(log2 x + 2048)·2^128` and `(n·log2 m + 2048)·2^128`
(`Mathri.Pow.pfY_specB`), far below the threshold `2^24`; so with `d = log2 x - n·log2 m`, the word
is `1` for `d ≤ -2^-100`, `2` for `d ≥ 2^-100` and `0` for `d = 0`.
-/
module

public import Mathri.Rootn.F32.CR.Cmp
public import Mathri.Pow.F32.CR.Acc
import Mathri.Pow.F32.CR.Spec
import Mathri.F64.Scale

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 Mathri.Log2 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- `1.0` in binary64. -/
theorem wOneD_spec : Fin64 (f64w wOneD) ∧ val (f64w wOneD) = 1 ∧
    ExecFloat.Binary.toNatBits (f64w wOneD) = wOneD := by
  obtain ⟨f, v⟩ := of_decodes (w := wOneD) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num, toNatBits_ofNatBits_lt _ (by unfold wOneD; norm_num)⟩

/-- `PfPre` and `Y` for a normal `x > 0` and `y`. -/
private theorem pf_both {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hD : L64AccOK W DL = true) {xd yd : Binary64} (hxf : Fin64 xd)
    (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ val xd) (hyf : Fin64 yd) (hy1 : 1 ≤ |val yd|)
    (hy2 : |val yd| ≤ 2 ^ (128 : ℤ)) {B : ℝ} (hB : B ≤ 2000)
    (ht : |Real.logb 2 (val xd) * val yd| ≤ B) :
    PfPre DL (ExecFloat.Binary.toNatBits xd) (ExecFloat.Binary.toNatBits yd) ∧
      |(pfY DL (ExecFloat.Binary.toNatBits xd) (ExecFloat.Binary.toNatBits yd) : ℝ) -
        (Real.logb 2 (val xd) * val yd + 2048) * 2 ^ 128| ≤ 2 ^ 8 * B + 1 := by
  have hx0 : 0 < val xd := lt_of_lt_of_le (by positivity) hx
  have hW := l64AccW_normal hxf hx
  have h149 : (2 : ℝ) ^ (-149 : ℤ) ≤ |val yd| := le_trans (by norm_num) hy1
  obtain ⟨q1, q2, q3⟩ := pf_preW hI hD hxf hx0 hyf h149 hy2 (ht.trans (by linarith only [hB]))
  have ha := (l64AccLin_pre hI hD hxf hx0).1
  rw [hW] at ha q3
  have hY := pfY_specB hI hD hxf hx0 hyf h149 hB ht
  rw [hW] at hY
  exact ⟨⟨ha, q1, q2, q3⟩, hY⟩

/-- **The comparison decides the sign of `d = log2 x - n·log2 m`** once `|d| ≥ 2^-100`, and gives
`0` at `d = 0`. -/
theorem rtCmp_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hD : L64AccOK W DL = true) {xd md nd : Binary64}
    (hxf : Fin64 xd) (hx : (2 : ℝ) ^ (-1022 : ℤ) ≤ val xd) (hxl : |Real.logb 2 (val xd)| ≤ 1000)
    (hmf : Fin64 md) (hm : (2 : ℝ) ^ (-1022 : ℤ) ≤ val md)
    (hnf : Fin64 nd) (hn1 : 1 ≤ |val nd|) (hn2 : |val nd| ≤ 2 ^ (128 : ℤ))
    (hB : |Real.logb 2 (val md) * val nd| ≤ 2000) :
    PfPre DL (ExecFloat.Binary.toNatBits xd) wOneD ∧
      PfPre DL (ExecFloat.Binary.toNatBits md) (ExecFloat.Binary.toNatBits nd) ∧
      (Real.logb 2 (val xd) - Real.logb 2 (val md) * val nd ≤ -(1 / 2 ^ 100) →
        rtCmp DL (ExecFloat.Binary.toNatBits xd) (ExecFloat.Binary.toNatBits md)
          (ExecFloat.Binary.toNatBits nd) = 1) ∧
      (1 / 2 ^ 100 ≤ Real.logb 2 (val xd) - Real.logb 2 (val md) * val nd →
        rtCmp DL (ExecFloat.Binary.toNatBits xd) (ExecFloat.Binary.toNatBits md)
          (ExecFloat.Binary.toNatBits nd) = 2) ∧
      (Real.logb 2 (val xd) - Real.logb 2 (val md) * val nd = 0 →
        rtCmp DL (ExecFloat.Binary.toNatBits xd) (ExecFloat.Binary.toNatBits md)
          (ExecFloat.Binary.toNatBits nd) = 0) := by
  obtain ⟨f1, v1, w1⟩ := wOneD_spec
  obtain ⟨pA, hA⟩ := pf_both hI hD hxf hx f1 (by rw [v1]; norm_num) (by rw [v1]; norm_num)
    (B := 1000) (by norm_num) (by rw [v1, mul_one]; exact hxl)
  obtain ⟨pB, hB'⟩ := pf_both hI hD hmf hm hnf hn1 hn2 le_rfl hB
  rw [w1, v1, mul_one] at hA
  rw [w1] at pA
  refine ⟨pA, pB, ?_⟩
  unfold rtCmp
  generalize pfY DL (ExecFloat.Binary.toNatBits xd) wOneD = A at hA
  generalize pfY DL (ExecFloat.Binary.toNatBits md) (ExecFloat.Binary.toNatBits nd) = B at hB'
  generalize Real.logb 2 (val xd) = lx at hA
  generalize Real.logb 2 (val md) * val nd = lm at hB'
  have hA' := abs_le.1 hA
  have hB'' := abs_le.1 hB'
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · have h1 : (A : ℝ) + 2 ^ 24 ≤ B := by linarith only [hA'.1, hA'.2, hB''.1, hB''.2, h]
    have h2 : ¬ ((B : ℝ) + 2 ^ 24 ≤ A) := by linarith only [hA'.1, hA'.2, hB''.1, hB''.2, h]
    rw [ite_eq_left (by exact_mod_cast h1), ite_eq_right (by exact_mod_cast h2)]
  · have h1 : ¬ ((A : ℝ) + 2 ^ 24 ≤ B) := by linarith only [hA'.1, hA'.2, hB''.1, hB''.2, h]
    have h2 : (B : ℝ) + 2 ^ 24 ≤ A := by linarith only [hA'.1, hA'.2, hB''.1, hB''.2, h]
    rw [ite_eq_right (by exact_mod_cast h1), ite_eq_left (by exact_mod_cast h2)]
  · have h1 : ¬ ((A : ℝ) + 2 ^ 24 ≤ B) := by linarith only [hA'.1, hA'.2, hB''.1, hB''.2, h]
    have h2 : ¬ ((B : ℝ) + 2 ^ 24 ≤ A) := by linarith only [hA'.1, hA'.2, hB''.1, hB''.2, h]
    rw [ite_eq_right (by exact_mod_cast h1), ite_eq_right (by exact_mod_cast h2)]

end Mathri.Rootn
