/-
The polynomial of the binary64 `exp10` program of every rounding mode (`Mathri.Exp10.e10QF`,
`e10nQF`): for `|z| ≤ 1/1698` and `|tr| ≤ 2^-53`, `q`, every operation rounded in the mode `m`, is
within `3·2^-60` of `(10^z - 1) + tr` (`e10Q_spec`): the roundings `2·2^-60` (each within
`2u·|z|`), the coefficients (`Cᵢ ≈ (log 10)^i/i!`, the binary64 values nearest, within `2^-51`)
and the degree-6 remainder.
-/
module

public import Mathri.Exp10.F64.AnyMode.Fn
import Mathri.Exp10m1.Real
public import Mathri.F64.Mode
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp2 (weakM)

set_option exponentiation.threshold 2000

private theorem wT_spec : Fin64 (d64 wT1) ∧ val (d64 wT1) = 2592480341699211 / 2 ^ 50 ∧
    Fin64 (d64 wT2) ∧ val (d64 wT2) = 5969406588676713 / 2 ^ 51 ∧
    Fin64 (d64 wT3) ∧ val (d64 wT3) = 1145422218758953 / 2 ^ 49 ∧
    Fin64 (d64 wT4) ∧ val (d64 wT4) = 1318716063049265 / 2 ^ 50 ∧
    Fin64 (d64 wT5) ∧ val (d64 wT5) = 2429164758935227 / 2 ^ 52 := by
  obtain ⟨f1, v1⟩ := of_decodes (w := wT1) (q := 2592480341699211 / 2 ^ 50) (by decide +kernel)
  obtain ⟨f2, v2⟩ := of_decodes (w := wT2) (q := 5969406588676713 / 2 ^ 51) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := wT3) (q := 1145422218758953 / 2 ^ 49) (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := wT4) (q := 1318716063049265 / 2 ^ 50) (by decide +kernel)
  obtain ⟨f5, v5⟩ := of_decodes (w := wT5) (q := 2429164758935227 / 2 ^ 52) (by decide +kernel)
  refine ⟨f1, ?_, f2, ?_, f3, ?_, f4, ?_, f5, ?_⟩ <;> simp only [d64]
  · rw [v1]; push_cast; ring
  · rw [v2]; push_cast; ring
  · rw [v3]; push_cast; ring
  · rw [v4]; push_cast; ring
  · rw [v5]; push_cast; ring

/-- Abbreviation of a rounding's bound in any mode (`Mathri.Exp2.weakM`). -/
private abbrev Rd (a b : ℝ) : Prop := |a - b| ≤ 1 / 4503599627370496 * |b| + 1 / 2 ^ 199

private theorem rd_le {a b B : ℝ} (h : Rd a b) (hB : |b| ≤ B) :
    |a - b| ≤ 1 / 4503599627370496 * B + 1 / 2 ^ 199 ∧ |a| ≤ B + 1 / 4503599627370496 * B +
      1 / 2 ^ 199 := by
  have := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
  have h1 : |a - b| ≤ 1 / 4503599627370496 * B + 1 / 2 ^ 199 := by
    unfold Rd at h; linarith only [h, this]
  refine ⟨h1, ?_⟩
  have := abs_le_of_sub h1
  linarith only [this, hB]

private theorem e10Q_real {z tr c1 c2 c3 c4 c5 r2 a b p w q : ℝ} (hz : |z| ≤ 1 / 1698)
    (h1 : |c1| ≤ 231 / 100) (h2 : |c2| ≤ 266 / 100) (h3 : |c3| ≤ 204 / 100)
    (h4 : |c4| ≤ 118 / 100) (h5 : |c5| ≤ 54 / 100) (htr : |tr| ≤ 1 / 2 ^ 53)
    (er2 : Rd r2 (z * z)) (ea : Rd a (z * c5 + c4)) (eb : Rd b (z * c3 + c2))
    (ep : Rd p (r2 * a + b)) (ew : Rd w (z * c1 + tr)) (eq : Rd q (r2 * p + w)) :
    |q - (z * c1 + tr + z * z * (c2 + c3 * z + c4 * z ^ 2 + c5 * z ^ 3))| ≤ 2 / 2 ^ 60 := by
  have hzz : |z * z| ≤ 1 / 1698 * (1 / 1698) := pm hz hz
  obtain ⟨er2', hr2⟩ := rd_le er2 hzz
  have hr2' : |r2| ≤ 1 / 2800000 := hr2.trans (by norm_num)
  have hA : |z * c5 + c4| ≤ 1 / 1698 * (54 / 100) + 118 / 100 :=
    (abs_add_le _ _).trans (add_le_add (pm hz h5) h4)
  obtain ⟨ea', ha⟩ := rd_le ea hA
  have ha' : |a| ≤ 119 / 100 := ha.trans (by norm_num)
  have hB : |z * c3 + c2| ≤ 1 / 1698 * (204 / 100) + 266 / 100 :=
    (abs_add_le _ _).trans (add_le_add (pm hz h3) h2)
  obtain ⟨eb', hb⟩ := rd_le eb hB
  have hP : |r2 * a + b| ≤ 1 / 2800000 * (119 / 100) + 267 / 100 :=
    (abs_add_le _ _).trans (add_le_add (pm hr2' ha') (hb.trans (by norm_num)))
  obtain ⟨ep', hp⟩ := rd_le ep hP
  have hp' : |p| ≤ 268 / 100 := hp.trans (by norm_num)
  have hW : |z * c1 + tr| ≤ 1 / 1698 * (231 / 100) + 1 / 2 ^ 53 :=
    (abs_add_le _ _).trans (add_le_add (pm hz h1) htr)
  obtain ⟨ew', hw⟩ := rd_le ew hW
  have hw' : |w| ≤ 1 / 735 := hw.trans (by norm_num)
  have hQ : |r2 * p + w| ≤ 1 / 2800000 * (268 / 100) + 1 / 735 :=
    (abs_add_le _ _).trans (add_le_add (pm hr2' hp') hw')
  obtain ⟨eq', -⟩ := rd_le eq hQ
  have e : q - (z * c1 + tr + z * z * (c2 + c3 * z + c4 * z ^ 2 + c5 * z ^ 3)) =
      (q - (r2 * p + w)) + (w - (z * c1 + tr)) + (r2 - z * z) * p + z * z * (p - (r2 * a + b)) +
        z * z * (b - (z * c3 + c2)) + z * z * ((r2 - z * z) * a) +
        z * z * (z * z * (a - (z * c5 + c4))) := by ring
  rw [e]
  have m1 := pm er2' hp'
  have m2 := pm hzz ep'
  have m3 := pm hzz eb'
  have m4 := pm hzz (pm er2' ha')
  have m5 := pm hzz (pm hzz ea')
  set A1 := q - (r2 * p + w); set A2 := w - (z * c1 + tr); set A3 := (r2 - z * z) * p
  set A4 := z * z * (p - (r2 * a + b)); set A5 := z * z * (b - (z * c3 + c2))
  set A6 := z * z * ((r2 - z * z) * a); set A7 := z * z * (z * z * (a - (z * c5 + c4)))
  have s1 := abs_add_le (A1 + A2 + A3 + A4 + A5 + A6) A7
  have s2 := abs_add_le (A1 + A2 + A3 + A4 + A5) A6
  have s3 := abs_add_le (A1 + A2 + A3 + A4) A5
  have s4 := abs_add_le (A1 + A2 + A3) A4
  have s5 := abs_add_le (A1 + A2) A3
  have s6 := abs_add_le A1 A2
  linarith only [s1, s2, s3, s4, s5, s6, m1, m2, m3, m4, m5, eq', ew']

private theorem e10nQ_real {z tr c1 c2 c3 c4 c5 r2 m1 m3 b m5 a d p w e q : ℝ}
    (hz : |z| ≤ 1 / 1698)
    (h1 : |c1| ≤ 231 / 100) (h2 : |c2| ≤ 266 / 100) (h3 : |c3| ≤ 204 / 100)
    (h4 : |c4| ≤ 118 / 100) (h5 : |c5| ≤ 54 / 100) (htr : |tr| ≤ 1 / 2 ^ 53)
    (er2 : Rd r2 (z * z)) (em1 : Rd m1 (z * c1)) (em3 : Rd m3 (z * c3)) (eb : Rd b (c2 + m3))
    (em5 : Rd m5 (z * c5)) (ea : Rd a (c4 + m5)) (ed : Rd d (r2 * a)) (ep : Rd p (b + d))
    (ew : Rd w (m1 + tr)) (ee : Rd e (r2 * p)) (eq : Rd q (w + e)) :
    |q - (z * c1 + tr + z * z * (c2 + c3 * z + c4 * z ^ 2 + c5 * z ^ 3))| ≤ 2 / 2 ^ 60 := by
  have hzz : |z * z| ≤ 1 / 1698 * (1 / 1698) := pm hz hz
  obtain ⟨er2', hr2⟩ := rd_le er2 hzz
  have hr2' : |r2| ≤ 1 / 2800000 := hr2.trans (by norm_num)
  obtain ⟨em1', hm1⟩ := rd_le em1 (pm hz h1)
  obtain ⟨em3', hm3⟩ := rd_le em3 (pm hz h3)
  have hB : |c2 + m3| ≤ 266 / 100 + 1 / 800 :=
    (abs_add_le _ _).trans (add_le_add h2 (hm3.trans (by norm_num)))
  obtain ⟨eb', hb⟩ := rd_le eb hB
  obtain ⟨em5', hm5⟩ := rd_le em5 (pm hz h5)
  have hA : |c4 + m5| ≤ 118 / 100 + 1 / 3000 :=
    (abs_add_le _ _).trans (add_le_add h4 (hm5.trans (by norm_num)))
  obtain ⟨ea', ha⟩ := rd_le ea hA
  have ha' : |a| ≤ 119 / 100 := ha.trans (by norm_num)
  obtain ⟨ed', hd⟩ := rd_le ed (pm hr2' ha')
  have hP : |b + d| ≤ 267 / 100 := (abs_add_le _ _).trans (by
    have := hb.trans (by norm_num : _ ≤ (2663 / 1000 : ℝ))
    have := hd.trans (by norm_num : _ ≤ (1 / 1000000 : ℝ))
    linarith)
  obtain ⟨ep', hp⟩ := rd_le ep hP
  have hp' : |p| ≤ 268 / 100 := hp.trans (by norm_num)
  have hW : |m1 + tr| ≤ 1 / 735 := (abs_add_le _ _).trans (by
    have : |m1| ≤ 1 / 1698 * (231 / 100) * (1 + 1 / 4503599627370496) + 1 / 2 ^ 199 := by
      linarith only [hm1]
    linarith only [this, htr])
  obtain ⟨ew', hw⟩ := rd_le ew hW
  have hw' : |w| ≤ 1 / 734 := hw.trans (by norm_num)
  obtain ⟨ee', he⟩ := rd_le ee (pm hr2' hp')
  have hQ : |w + e| ≤ 1 / 734 + 1 / 300000 :=
    (abs_add_le _ _).trans (add_le_add hw' (he.trans (by norm_num)))
  obtain ⟨eq', -⟩ := rd_le eq hQ
  have E : q - (z * c1 + tr + z * z * (c2 + c3 * z + c4 * z ^ 2 + c5 * z ^ 3)) =
      (q - (w + e)) + (w - (m1 + tr)) + (m1 - z * c1) + (e - r2 * p) + (r2 - z * z) * p +
        z * z * (p - (b + d)) + z * z * (b - (c2 + m3)) + z * z * (m3 - z * c3) +
        z * z * (d - r2 * a) + z * z * ((r2 - z * z) * a) + z * z * (z * z * (a - (c4 + m5))) +
        z * z * (z * z * (m5 - z * c5)) := by ring
  rw [E]
  have n1 := pm er2' hp'
  have n2 := pm hzz ep'
  have n3 := pm hzz eb'
  have n4 := pm hzz em3'
  have n5 := pm hzz ed'
  have n6 := pm hzz (pm er2' ha')
  have n7 := pm hzz (pm hzz ea')
  have n8 := pm hzz (pm hzz em5')
  set A1 := q - (w + e); set A2 := w - (m1 + tr); set A0 := m1 - z * c1; set A3 := e - r2 * p
  set A4 := (r2 - z * z) * p; set A5 := z * z * (p - (b + d))
  set A6 := z * z * (b - (c2 + m3)); set A7 := z * z * (m3 - z * c3)
  set A8 := z * z * (d - r2 * a); set A9 := z * z * ((r2 - z * z) * a)
  set A10 := z * z * (z * z * (a - (c4 + m5))); set A11 := z * z * (z * z * (m5 - z * c5))
  have s1 := abs_add_le (A1 + A2 + A0 + A3 + A4 + A5 + A6 + A7 + A8 + A9 + A10) A11
  have s2 := abs_add_le (A1 + A2 + A0 + A3 + A4 + A5 + A6 + A7 + A8 + A9) A10
  have s3 := abs_add_le (A1 + A2 + A0 + A3 + A4 + A5 + A6 + A7 + A8) A9
  have s4 := abs_add_le (A1 + A2 + A0 + A3 + A4 + A5 + A6 + A7) A8
  have s5 := abs_add_le (A1 + A2 + A0 + A3 + A4 + A5 + A6) A7
  have s6 := abs_add_le (A1 + A2 + A0 + A3 + A4 + A5) A6
  have s7 := abs_add_le (A1 + A2 + A0 + A3 + A4) A5
  have s8 := abs_add_le (A1 + A2 + A0 + A3) A4
  have s9 := abs_add_le (A1 + A2 + A0) A3
  have s10 := abs_add_le (A1 + A2) A0
  have s11 := abs_add_le A1 A2
  linarith only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, s11, n1, n2, n3, n4, n5, n6, n7, n8,
    eq', ew', ee', em1']

/-- The coefficients against `(log 10)^i/i!`. -/
private theorem coef_err : |(2592480341699211 / 2 ^ 50 : ℝ) - Real.log 10| ≤ 1 / 2 ^ 51 ∧
    |(5969406588676713 / 2 ^ 51 : ℝ) - Real.log 10 ^ 2 / 2| ≤ 1 / 2 ^ 51 ∧
    |(1145422218758953 / 2 ^ 49 : ℝ) - Real.log 10 ^ 3 / 6| ≤ 1 / 2 ^ 51 ∧
    |(1318716063049265 / 2 ^ 50 : ℝ) - Real.log 10 ^ 4 / 24| ≤ 1 / 2 ^ 51 ∧
    |(2429164758935227 / 2 ^ 52 : ℝ) - Real.log 10 ^ 5 / 120| ≤ 1 / 2 ^ 51 := by
  obtain ⟨tlo, thi⟩ := Mathri.Exp10m1.ln10_mem
  set L := Real.log 10
  set lo : ℝ := (Mathri.Exp10m1.ln10Lo : ℝ)
  set hi : ℝ := (Mathri.Exp10m1.ln10Hi : ℝ)
  have hlo : lo = 3 * 80260960185991308862233904206310070533990667611589946606122867505419956976171 / 2 ^ 256 +
      25838258006506621635551746796252375827942222605749632217633140907385599018821 / 2 ^ 256 := by
    simp only [lo, Mathri.Exp10m1.ln10Lo, Mathri.Exp10m1.l10N, Mathri.Real.ln2N256,
      Mathri.Exp10m1.l54N]
    push_cast; ring
  have hhi : hi = lo + 8 / 2 ^ 256 := by
    simp only [hi, lo, Mathri.Exp10m1.ln10Lo, Mathri.Exp10m1.ln10Hi]; push_cast; ring
  have l0 : 0 ≤ lo := by rw [hlo]; norm_num
  have p : ∀ k : ℕ, lo ^ k ≤ L ^ k ∧ L ^ k ≤ hi ^ k := fun k =>
    ⟨pow_le_pow_left₀ l0 tlo k, pow_le_pow_left₀ (l0.trans tlo) thi k⟩
  obtain ⟨a2, b2⟩ := p 2
  obtain ⟨a3, b3⟩ := p 3
  obtain ⟨a4, b4⟩ := p 4
  obtain ⟨a5, b5⟩ := p 5
  rw [hhi] at thi b2 b3 b4 b5
  rw [hlo] at tlo thi a2 a3 a4 a5 b2 b3 b4 b5
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> norm_num at * <;> linarith

/-- The Taylor polynomial of degree 5 of `10^z - 1`, with the coefficients of the program. -/
private theorem e10Taylor {z : ℝ} (hz : |z| ≤ 1 / 1698) :
    |z * (2592480341699211 / 2 ^ 50) + z * z * (5969406588676713 / 2 ^ 51 +
      (1145422218758953 / 2 ^ 49) * z + (1318716063049265 / 2 ^ 50) * z ^ 2 +
      (2429164758935227 / 2 ^ 52) * z ^ 3) - (Real.exp (z * Real.log 10) - 1)| ≤ 1 / 2 ^ 60 := by
  obtain ⟨d1, d2, d3, d4, d5⟩ := coef_err
  have hL : Real.log 10 ≤ 2303 / 1000 := by
    have := Mathri.Exp10m1.ln10_mem.2
    unfold Mathri.Exp10m1.ln10Hi Mathri.Exp10m1.l10N Mathri.Real.ln2N256 Mathri.Exp10m1.l54N at this
    push_cast at this; linarith only [this]
  have hL0 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  set L := Real.log 10
  set y := z * L
  have hy : |y| ≤ 1 / 737 := by
    rw [abs_mul, abs_of_pos hL0]
    have := mul_le_mul hz hL (le_of_lt hL0) (by norm_num)
    linarith only [this]
  have hb := Real.exp_bound (x := y) (hy.trans (by norm_num)) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have hy6 : |y| ^ 6 ≤ (1 / 737) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hy 6
  have hb' : |Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120)| ≤
      (1 / 737) ^ 6 * (7 / 4320) := by
    have : |Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120)| ≤
        |y| ^ 6 * (7 / 4320) := by convert hb using 2
    nlinarith only [this, hy6]
  have z1 : |z| ≤ 1 / 1698 := hz
  have z2 : |z ^ 2| ≤ (1 / 1698) ^ 2 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 2
  have z3 : |z ^ 3| ≤ (1 / 1698) ^ 3 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 3
  have z4 : |z ^ 4| ≤ (1 / 1698) ^ 4 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 4
  have z5 : |z ^ 5| ≤ (1 / 1698) ^ 5 := by rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hz 5
  have e : z * (2592480341699211 / 2 ^ 50) + z * z * (5969406588676713 / 2 ^ 51 +
      (1145422218758953 / 2 ^ 49) * z + (1318716063049265 / 2 ^ 50) * z ^ 2 +
      (2429164758935227 / 2 ^ 52) * z ^ 3) - (Real.exp y - 1) =
      -(Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120)) +
        ((2592480341699211 / 2 ^ 50 - L) * z + (5969406588676713 / 2 ^ 51 - L ^ 2 / 2) * z ^ 2 +
        (1145422218758953 / 2 ^ 49 - L ^ 3 / 6) * z ^ 3 +
        (1318716063049265 / 2 ^ 50 - L ^ 4 / 24) * z ^ 4 +
        (2429164758935227 / 2 ^ 52 - L ^ 5 / 120) * z ^ 5) := by
    simp only [y]; ring
  rw [e]
  have m1 := pm d1 z1
  have m2 := pm d2 z2
  have m3 := pm d3 z3
  have m4 := pm d4 z4
  have m5 := pm d5 z5
  set B1 := (2592480341699211 / 2 ^ 50 - L) * z
  set B2 := (5969406588676713 / 2 ^ 51 - L ^ 2 / 2) * z ^ 2
  set B3 := (1145422218758953 / 2 ^ 49 - L ^ 3 / 6) * z ^ 3
  set B4 := (1318716063049265 / 2 ^ 50 - L ^ 4 / 24) * z ^ 4
  set B5 := (2429164758935227 / 2 ^ 52 - L ^ 5 / 120) * z ^ 5
  set R := Real.exp y - (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 + y ^ 5 / 120)
  have s0 := abs_add_le (-R) (B1 + B2 + B3 + B4 + B5)
  have s1 := abs_add_le (B1 + B2 + B3 + B4) B5
  have s2 := abs_add_le (B1 + B2 + B3) B4
  have s3 := abs_add_le (B1 + B2) B3
  have s4 := abs_add_le B1 B2
  rw [abs_neg] at s0
  norm_num at m1 m2 m3 m4 m5 hb' ⊢
  linarith only [s0, s1, s2, s3, s4, m1, m2, m3, m4, m5, hb']

/-- **The polynomial**, in any mode, with FMA (`nf = false`) or without: within `3·2^-60` of
`(10^z - 1) + tr`. -/
theorem e10Q_spec (nf : Bool) (m : Mode) {z tr : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ 1 / 1698) (ftr : Fin64 tr) (htr : |val tr| ≤ 1 / 2 ^ 53) :
    let q := if nf then e10nQF m z tr else e10QF m z tr
    Fin64 q ∧ |val q - ((Real.exp (val z * Real.log 10) - 1) + val tr)| ≤ 3 / 2 ^ 60 := by
  intro q
  obtain ⟨f1, v1, f2, v2, f3, v3, f4, v4, f5, v5⟩ := wT_spec
  have h1 : |val (d64 wT1)| ≤ 231 / 100 := by rw [v1]; norm_num
  have h2 : |val (d64 wT2)| ≤ 266 / 100 := by rw [v2]; norm_num
  have h3 : |val (d64 wT3)| ≤ 204 / 100 := by rw [v3]; norm_num
  have h4 : |val (d64 wT4)| ≤ 118 / 100 := by rw [v4]; norm_num
  have h5 : |val (d64 wT5)| ≤ 54 / 100 := by rw [v5]; norm_num
  have hz1 : |val z| ≤ 1 := hz.trans (by norm_num)
  have htr1 : |val tr| ≤ 1 := htr.trans (by norm_num)
  have hT := e10Taylor hz
  have fin : ∀ qv : ℝ, |qv - (val z * val (d64 wT1) + val tr + val z * val z * (val (d64 wT2) +
      val (d64 wT3) * val z + val (d64 wT4) * val z ^ 2 + val (d64 wT5) * val z ^ 3))| ≤
      2 / 2 ^ 60 →
      |qv - ((Real.exp (val z * Real.log 10) - 1) + val tr)| ≤ 3 / 2 ^ 60 := by
    intro qv hq
    rw [v1, v2, v3, v4, v5] at hq
    set P := val z * (2592480341699211 / 2 ^ 50) + val z * val z * (5969406588676713 / 2 ^ 51 +
      (1145422218758953 / 2 ^ 49) * val z + (1318716063049265 / 2 ^ 50) * val z ^ 2 +
      (2429164758935227 / 2 ^ 52) * val z ^ 3)
    have e := abs_add_le (qv - (P + val tr)) (P - (Real.exp (val z * Real.log 10) - 1))
    rw [show qv - (P + val tr) + (P - (Real.exp (val z * Real.log 10) - 1)) =
      qv - ((Real.exp (val z * Real.log 10) - 1) + val tr) by ring] at e
    have hq' : |qv - (P + val tr)| ≤ 2 / 2 ^ 60 := by
      rw [show P + val tr = val z * (2592480341699211 / 2 ^ 50) + val tr + val z * val z *
        (5969406588676713 / 2 ^ 51 + (1145422218758953 / 2 ^ 49) * val z +
        (1318716063049265 / 2 ^ 50) * val z ^ 2 + (2429164758935227 / 2 ^ 52) * val z ^ 3) by
          simp only [P]; ring]
      exact hq
    linarith only [e, hq', hT]
  obtain ⟨g2, e2, -⟩ := rm_mul m fz fz hz1 hz1 (by norm_num)
  have b2 : |val (ExecFloat.Binary.mul z z m)| ≤ 1 := by
    have := abs_le_of_sub (weakM e2); have := pm hz hz; linarith
  cases nf
  · obtain ⟨ga, ea, -⟩ := rm_fma m fz f5 f4 hz1 h5 h4 (by norm_num)
    obtain ⟨gb, eb, -⟩ := rm_fma m fz f3 f2 hz1 h3 h2 (by norm_num)
    obtain ⟨gw, ew, -⟩ := rm_fma m fz f1 ftr hz1 h1 htr1 (by norm_num)
    have ba : |val (ExecFloat.Binary.fma z (d64 wT5) (d64 wT4) m)| ≤ 2 := by
      have := abs_le_of_sub (weakM ea)
      have := (abs_add_le (val z * val (d64 wT5)) (val (d64 wT4))).trans
        (add_le_add (pm hz1 h5) h4)
      linarith
    have bb : |val (ExecFloat.Binary.fma z (d64 wT3) (d64 wT2) m)| ≤ 6 := by
      have := abs_le_of_sub (weakM eb)
      have := (abs_add_le (val z * val (d64 wT3)) (val (d64 wT2))).trans
        (add_le_add (pm hz1 h3) h2)
      linarith
    obtain ⟨gp, ep, -⟩ := rm_fma m g2 ga gb b2 ba bb (by norm_num)
    have bp : |val (ExecFloat.Binary.fma (ExecFloat.Binary.mul z z m)
        (ExecFloat.Binary.fma z (d64 wT5) (d64 wT4) m) (ExecFloat.Binary.fma z (d64 wT3) (d64 wT2) m)
        m)| ≤ 9 := by
      have := abs_le_of_sub (weakM ep)
      have := (abs_add_le _ _).trans (add_le_add (pm b2 ba) bb)
      linarith
    have bw : |val (ExecFloat.Binary.fma z (d64 wT1) tr m)| ≤ 4 := by
      have := abs_le_of_sub (weakM ew)
      have := (abs_add_le (val z * val (d64 wT1)) (val tr)).trans (add_le_add (pm hz1 h1) htr1)
      linarith
    obtain ⟨gq, eq, -⟩ := rm_fma m g2 gp gw b2 bp bw (by norm_num)
    refine ⟨gq, fin _ ?_⟩
    exact e10Q_real hz h1 h2 h3 h4 h5 htr (weakM e2) (weakM ea) (weakM eb) (weakM ep) (weakM ew)
      (weakM eq)
  · obtain ⟨g3, e3, -⟩ := rm_mul m fz f3 hz1 h3 (by norm_num)
    have b3 : |val (ExecFloat.Binary.mul z (d64 wT3) m)| ≤ 3 := by
      have := abs_le_of_sub (weakM e3); have := pm hz1 h3; linarith
    obtain ⟨gb, eb, -⟩ := rm_add m f2 g3 h2 b3 (by norm_num)
    obtain ⟨g5, e5, -⟩ := rm_mul m fz f5 hz1 h5 (by norm_num)
    have b5 : |val (ExecFloat.Binary.mul z (d64 wT5) m)| ≤ 1 := by
      have := abs_le_of_sub (weakM e5); have := pm hz1 h5; linarith
    obtain ⟨ga, ea, -⟩ := rm_add m f4 g5 h4 b5 (by norm_num)
    have ba : |val (ExecFloat.Binary.add (d64 wT4) (ExecFloat.Binary.mul z (d64 wT5) m) m)| ≤ 3 := by
      have := abs_le_of_sub (weakM ea)
      have := (abs_add_le _ _).trans (add_le_add h4 b5)
      linarith
    obtain ⟨gd, ed, -⟩ := rm_mul m g2 ga b2 ba (by norm_num)
    have bb : |val (ExecFloat.Binary.add (d64 wT2) (ExecFloat.Binary.mul z (d64 wT3) m) m)| ≤ 7 := by
      have := abs_le_of_sub (weakM eb)
      have := (abs_add_le _ _).trans (add_le_add h2 b3)
      linarith
    have bd : |val (ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m)
        (ExecFloat.Binary.add (d64 wT4) (ExecFloat.Binary.mul z (d64 wT5) m) m) m)| ≤ 7 := by
      have := abs_le_of_sub (weakM ed)
      have := pm b2 ba
      linarith
    obtain ⟨gp, ep, -⟩ := rm_add m gb gd bb bd (by norm_num)
    have bp : |val (ExecFloat.Binary.add (ExecFloat.Binary.add (d64 wT2)
        (ExecFloat.Binary.mul z (d64 wT3) m) m) (ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m)
        (ExecFloat.Binary.add (d64 wT4) (ExecFloat.Binary.mul z (d64 wT5) m) m) m) m)| ≤ 29 := by
      have := abs_le_of_sub (weakM ep)
      have := (abs_add_le _ _).trans (add_le_add bb bd)
      linarith
    obtain ⟨ge, ee, -⟩ := rm_mul m g2 gp b2 bp (by norm_num)
    obtain ⟨g1, e1, -⟩ := rm_mul m fz f1 hz1 h1 (by norm_num)
    have b1 : |val (ExecFloat.Binary.mul z (d64 wT1) m)| ≤ 3 := by
      have := abs_le_of_sub (weakM e1); have := pm hz1 h1; linarith
    obtain ⟨gw, ew, -⟩ := rm_add m g1 ftr b1 htr1 (by norm_num)
    have bw : |val (ExecFloat.Binary.add (ExecFloat.Binary.mul z (d64 wT1) m) tr m)| ≤ 9 := by
      have := abs_le_of_sub (weakM ew)
      have := (abs_add_le _ _).trans (add_le_add b1 htr1)
      linarith
    have be : |val (ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m)
        (ExecFloat.Binary.add (ExecFloat.Binary.add (d64 wT2) (ExecFloat.Binary.mul z (d64 wT3) m) m)
        (ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m) (ExecFloat.Binary.add (d64 wT4)
          (ExecFloat.Binary.mul z (d64 wT5) m) m) m) m) m)| ≤ 59 := by
      have := abs_le_of_sub (weakM ee)
      have := pm b2 bp
      linarith
    obtain ⟨gq, eq, -⟩ := rm_add m gw ge bw be (by norm_num)
    refine ⟨gq, fin _ ?_⟩
    exact e10nQ_real hz h1 h2 h3 h4 h5 htr (weakM e2) (weakM e1) (weakM e3) (weakM eb) (weakM e5)
      (weakM ea) (weakM ed) (weakM ep) (weakM ew) (weakM ee) (weakM eq)

end Mathri.Exp10
