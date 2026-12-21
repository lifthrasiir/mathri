/-
The error of the logarithm of `powf`'s core with FMA (`Mathri.Pow.pgLog`): within
`7·2^-53·|log2 x| + 8η`, the bound of the FMA-free `Mathri.Pow.pwLog_spec`, so
`Mathri.Pow.PwLogSpec` holds.

Each Estrin step is one FMA, that is the rounding of the exact `c + w·b`: the lemma of the FMA-free
kernel (`pwLogInner_real`) applies with the products
`m = w·b` exact. The last product and the sum with `Ll` are one FMA, `RN(w·a1 + Ll)`, with
`p = w·a1` in the tail's promise (`Mathri.Log2.L2TailOK`).
-/
module

public import Mathri.Pow.F32.CR.Fma.Fn
public import Mathri.Pow.F32.Kernel
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- An exact product satisfies the rounding bound of a product. -/
private theorem exact_err (a b : ℝ) : |a * b - a * b| ≤ u * |a * b| + η := by
  rw [sub_self, abs_zero]; positivity

/-- **The FMA `log2` kernel** meets `PwLogSpec` (`7·u·|log2 x| + 8η`). -/
theorem pgLog_spec {W : Mathri.Log2.L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ}
    (hL : Mathri.Log2.L2Inst W a1 a2 a3 a4 a5 a6 a7) : PwLogSpec (pgLog W) := by
  have htl : Mathri.Log2.L2TailOK (pgLogTail W) (35 / 10 / 2 ^ 53) := by
    intro w ll hwf hw hllf hll
    obtain ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩ := hL.bnd
    have hdec := hL.dec
    simp only [Bool.and_eq_true] at hdec
    obtain ⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩ := hdec
    obtain ⟨f1, v1⟩ := of_decodes d1
    obtain ⟨f2, v2⟩ := of_decodes d2
    obtain ⟨f3, v3⟩ := of_decodes d3
    obtain ⟨f4, v4⟩ := of_decodes d4
    obtain ⟨f5, v5⟩ := of_decodes d5
    obtain ⟨f6, v6⟩ := of_decodes d6
    obtain ⟨f7, v7⟩ := of_decodes d7
    have cast_le : ∀ {q c : ℚ}, |q| ≤ c → |(q : ℝ)| ≤ c := fun h => by
      have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
    have r1 := cast_le hc1; have r2 := cast_le hc2; have r3 := cast_le hc3
    have r4 := cast_le hc4; have r5 := cast_le hc5; have r6 := cast_le hc6; have r7 := cast_le hc7
    push_cast at r1 r2 r3 r4 r5 r6 r7
    have b1 : |val (f64w W.wC1)| ≤ 1443 / 1000 := by rw [v1]; exact r1
    have b2 : |val (f64w W.wC2)| ≤ 73 / 100 := by rw [v2]; exact r2
    have b3 : |val (f64w W.wC3)| ≤ 49 / 100 := by rw [v3]; exact r3
    have b4 : |val (f64w W.wC4)| ≤ 37 / 100 := by rw [v4]; exact r4
    have b5 : |val (f64w W.wC5)| ≤ 29 / 100 := by rw [v5]; exact r5
    have b6 : |val (f64w W.wC6)| ≤ 1 / 4 := by rw [v6]; exact r6
    have b7 : |val (f64w W.wC7)| ≤ 21 / 100 := by rw [v7]; exact r7
    obtain ⟨fw2, ew2, aw2⟩ := rn_mul hwf hwf hw hw (by norm_num)
    obtain ⟨fp23, ep23, ap23⟩ := rn_fma hwf f3 f2 hw b3 b2 (by norm_num)
    obtain ⟨fp45, ep45, ap45⟩ := rn_fma hwf f5 f4 hw b5 b4 (by norm_num)
    obtain ⟨fp67, ep67, ap67⟩ := rn_fma hwf f7 f6 hw b7 b6 (by norm_num)
    obtain ⟨fq47, eq47, aq47⟩ := rn_fma fw2 fp67 fp45 aw2 ap67 ap45 (by norm_num)
    obtain ⟨fq27, eq27, aq27⟩ := rn_fma fw2 fq47 fp23 aw2 aq47 ap23 (by norm_num)
    obtain ⟨fa1, ea1, aa1⟩ := rn_fma hwf fq27 f1 hw aq27 b1 (by norm_num)
    have ep23' : |val (pgP23 W w) - (val (f64w W.wC2) + val w * val (f64w W.wC3))| ≤
        u * |val (f64w W.wC2) + val w * val (f64w W.wC3)| + η := by rw [add_comm]; exact ep23
    have ep45' : |val (pgP45 W w) - (val (f64w W.wC4) + val w * val (f64w W.wC5))| ≤
        u * |val (f64w W.wC4) + val w * val (f64w W.wC5)| + η := by rw [add_comm]; exact ep45
    have ep67' : |val (pgP67 W w) - (val (f64w W.wC6) + val w * val (f64w W.wC7))| ≤
        u * |val (f64w W.wC6) + val w * val (f64w W.wC7)| + η := by rw [add_comm]; exact ep67
    have eq47' : |val (pgQ47 W w) - (val (pgP45 W w) + val (w * w) * val (pgP67 W w))| ≤
        u * |val (pgP45 W w) + val (w * w) * val (pgP67 W w)| + η := by rw [add_comm]; exact eq47
    have eq27' : |val (pgQ27 W w) - (val (pgP23 W w) + val (w * w) * val (pgQ47 W w))| ≤
        u * |val (pgP23 W w) + val (w * w) * val (pgQ47 W w)| + η := by rw [add_comm]; exact eq27
    have ea1' : |val (pgA1 W w) - (val (f64w W.wC1) + val w * val (pgQ27 W w))| ≤
        u * |val (f64w W.wC1) + val w * val (pgQ27 W w)| + η := by rw [add_comm]; exact ea1
    obtain ⟨hi1, hi2⟩ := pwLogInner_real hw b1 b2 b3 b4 b5 b6 b7 ew2 (exact_err _ _) ep23'
      (exact_err _ _) ep45' (exact_err _ _) ep67' (exact_err _ _) eq47' (exact_err _ _) eq27'
      (exact_err _ _) ea1'
    rw [v1, v2, v3, v4, v5, v6, v7] at hi1
    have fa1' : Fin64 (pgA1 W w) := fa1
    obtain ⟨ft, et, -⟩ := rn_fma hwf fa1' hllf hw hi2 hll (by norm_num)
    have happ := Mathri.Log2.l2Approx (Mathri.Log2.l2PolyOK_spec hL.poly) hw
    refine ⟨ft, ?_, val w * val (pgA1 W w), ?_, et⟩
    · have hwA := pm hw hi2
      have h1 := abs_le_of_sub et
      have h2 := abs_add_le (val w * val (pgA1 W w)) (val ll)
      have hu : u = 1 / 2 ^ 53 := by norm_num
      have hη := η_le
      rw [hu] at h1
      change |val (ExecFloat.Binary.fma w (pgA1 W w) ll)| ≤ 1
      linarith only [h1, h2, hwA, hll, hη]
    · set I := Mathri.Log2.l2InnerR a1 a2 a3 a4 a5 a6 a7 (val w) with hI
      have hq : |val w * val (pgA1 W w) - val w * I| ≤
          |val w| * (147 / 100 / 2 ^ 53) := by
        rw [← mul_sub, abs_mul]
        exact mul_le_mul_of_nonneg_left hi1 (abs_nonneg _)
      have e : val w * val (pgA1 W w) - Real.logb 2 (1 + val w) =
          (val w * val (pgA1 W w) - val w * I) + (val w * I - Real.logb 2 (1 + val w)) := by
        ring
      rw [e]
      have := abs_add_le (val w * val (pgA1 W w) - val w * I)
        (val w * I - Real.logb 2 (1 + val w))
      have hη0 : (0 : ℝ) ≤ η := by positivity
      have hw0 := abs_nonneg (val w)
      have h3 : |val w| * (147 / 100 / 2 ^ 53) + |val w| / 2 ^ 54 ≤
          35 / 10 / 2 ^ 53 * |val w| := by
        have : |val w| * (147 / 100 / 2 ^ 53) + |val w| / 2 ^ 54 =
            (197 / 100 / 2 ^ 53) * |val w| := by ring
        rw [this]; exact mul_le_mul_of_nonneg_right (by norm_num) hw0
      linarith only [this, hq, happ, h3, hη0]
  intro x hxf hx0
  obtain ⟨hLf, hLb⟩ := Mathri.Log2.l2KerG_spec hL.tab (by norm_num) (by norm_num) htl hxf hx0
  refine ⟨hLf, hLb.trans ?_⟩
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have h1 : (if |F32.val x - 1| < 1 / 32 then 27 / 10 * u + 11 / 10 * (35 / 10 / 2 ^ 53)
      else 6 / 5 * u + 35 / 10 / 2 ^ 53 / 8) ≤ 7 * u := by
    rw [hu]; split_ifs <;> norm_num
  have := mul_le_mul_of_nonneg_right h1 (abs_nonneg (Real.logb 2 (F32.val x)))
  linarith only [this]

end Mathri.Pow
