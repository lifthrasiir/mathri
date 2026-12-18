/-
The polynomial of the binary64 `exp` program of every rounding mode (`Mathri.Exp.expQF`,
`expnQF`): for `|z| ≤ 1/736` and `|tr| ≤ 2^-53`, `q`, every operation rounded in the mode `m`, is
within `2·2^-60` of `(e^z - 1) + tr` (`expQ_spec`): the roundings `2^-60` (each within `2u·|z|`;
the last two, of `z + tr` and of `q`, about `0.35·2^-60` each), the coefficients
(`Cᵢ ≈ 1/i!`, the binary64 values nearest) and the degree-6 remainder `2^-66`.
-/
module

public import Mathri.Exp.F64.AnyMode.Fn
public import Mathri.F64.Mode
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp2 (weakM)

set_option exponentiation.threshold 2000

private theorem wE_spec : Fin64 (d64 wE2) ∧ val (d64 wE2) = 1 / 2 ∧
    Fin64 (d64 wE3) ∧ val (d64 wE3) = 6004799503160661 / 2 ^ 55 ∧
    Fin64 (d64 wE4) ∧ val (d64 wE4) = 6004799503160661 / 2 ^ 57 ∧
    Fin64 (d64 wE5) ∧ val (d64 wE5) = 4803839602528529 / 2 ^ 59 := by
  obtain ⟨f2, v2⟩ := of_decodes (w := wE2) (q := 1 / 2) (by decide +kernel)
  obtain ⟨f3, v3⟩ := of_decodes (w := wE3) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  obtain ⟨f4, v4⟩ := of_decodes (w := wE4) (q := 6004799503160661 / 2 ^ 57) (by decide +kernel)
  obtain ⟨f5, v5⟩ := of_decodes (w := wE5) (q := 4803839602528529 / 2 ^ 59) (by decide +kernel)
  refine ⟨f2, ?_, f3, ?_, f4, ?_, f5, ?_⟩ <;> simp only [d64]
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

private theorem expQ_real {z tr c3 c4 c5 r2 a b p w q : ℝ} (hz : |z| ≤ 1 / 736)
    (h3 : |c3| ≤ 17 / 100) (h4 : |c4| ≤ 1 / 20) (h5 : |c5| ≤ 1 / 100) (htr : |tr| ≤ 1 / 2 ^ 53)
    (er2 : Rd r2 (z * z)) (ea : Rd a (z * c5 + c4)) (eb : Rd b (z * c3 + 1 / 2))
    (ep : Rd p (r2 * a + b)) (ew : Rd w (z + tr)) (eq : Rd q (r2 * p + w)) :
    |q - (z + tr + z * z * (1 / 2 + c3 * z + c4 * z ^ 2 + c5 * z ^ 3))| ≤ 1 / 2 ^ 60 := by
  have hzz : |z * z| ≤ 1 / 736 * (1 / 736) := pm hz hz
  obtain ⟨er2', hr2⟩ := rd_le er2 hzz
  have hA : |z * c5 + c4| ≤ 1 / 736 * (1 / 100) + 1 / 20 :=
    (abs_add_le _ _).trans (add_le_add (pm hz h5) h4)
  obtain ⟨ea', ha⟩ := rd_le ea hA
  have hB : |z * c3 + 1 / 2| ≤ 1 / 736 * (17 / 100) + 1 / 2 :=
    (abs_add_le _ _).trans (add_le_add (pm hz h3) (by norm_num))
  obtain ⟨eb', hb⟩ := rd_le eb hB
  have hra : |r2 * a| ≤ 1 / 500000 * (1 / 19) := pm (hr2.trans (by norm_num)) (ha.trans (by norm_num))
  have hP : |r2 * a + b| ≤ 1 / 500000 * (1 / 19) + 51 / 100 :=
    (abs_add_le _ _).trans (add_le_add hra (hb.trans (by norm_num)))
  obtain ⟨ep', hp⟩ := rd_le ep hP
  have hW : |z + tr| ≤ 1 / 736 + 1 / 2 ^ 53 := (abs_add_le _ _).trans (add_le_add hz htr)
  obtain ⟨ew', -⟩ := rd_le ew hW
  have hw : |w| ≤ 1 / 735 := by have := abs_le_of_sub ew'; linarith only [this, hW]
  have hrp : |r2 * p| ≤ 1 / 500000 * (53 / 100) :=
    pm (hr2.trans (by norm_num)) (hp.trans (by norm_num))
  have hQ : |r2 * p + w| ≤ 1 / 500000 * (53 / 100) + 1 / 735 :=
    (abs_add_le _ _).trans (add_le_add hrp hw)
  obtain ⟨eq', -⟩ := rd_le eq hQ
  have e : q - (z + tr + z * z * (1 / 2 + c3 * z + c4 * z ^ 2 + c5 * z ^ 3)) =
      (q - (r2 * p + w)) + (w - (z + tr)) + (r2 - z * z) * p + z * z * (p - (r2 * a + b)) +
        z * z * (b - (z * c3 + 1 / 2)) + z * z * ((r2 - z * z) * a) +
        z * z * (z * z * (a - (z * c5 + c4))) := by ring
  rw [e]
  have m1 := pm er2' (hp.trans (by norm_num : _ ≤ (53 / 100 : ℝ)))
  have m2 := pm hzz ep'
  have m3 := pm hzz eb'
  have m4 := pm hzz (pm er2' (ha.trans (by norm_num : _ ≤ (1 / 19 : ℝ))))
  have m5 := pm hzz (pm hzz ea')
  have a1 := abs_add_le ((q - (r2 * p + w)) + (w - (z + tr)) + (r2 - z * z) * p +
    z * z * (p - (r2 * a + b)) + z * z * (b - (z * c3 + 1 / 2)) + z * z * ((r2 - z * z) * a))
    (z * z * (z * z * (a - (z * c5 + c4))))
  have a2 := abs_add_le ((q - (r2 * p + w)) + (w - (z + tr)) + (r2 - z * z) * p +
    z * z * (p - (r2 * a + b)) + z * z * (b - (z * c3 + 1 / 2))) (z * z * ((r2 - z * z) * a))
  have a3 := abs_add_le ((q - (r2 * p + w)) + (w - (z + tr)) + (r2 - z * z) * p +
    z * z * (p - (r2 * a + b))) (z * z * (b - (z * c3 + 1 / 2)))
  have a4 := abs_add_le ((q - (r2 * p + w)) + (w - (z + tr)) + (r2 - z * z) * p)
    (z * z * (p - (r2 * a + b)))
  have a5 := abs_add_le ((q - (r2 * p + w)) + (w - (z + tr))) ((r2 - z * z) * p)
  have a6 := abs_add_le (q - (r2 * p + w)) (w - (z + tr))
  linarith only [a1, a2, a3, a4, a5, a6, m1, m2, m3, m4, m5, eq', ew']

private theorem expnQ_real {z tr c3 c4 c5 r2 m3 b m5 a d p w e q : ℝ} (hz : |z| ≤ 1 / 736)
    (h3 : |c3| ≤ 17 / 100) (h4 : |c4| ≤ 1 / 20) (h5 : |c5| ≤ 1 / 100) (htr : |tr| ≤ 1 / 2 ^ 53)
    (er2 : Rd r2 (z * z)) (em3 : Rd m3 (z * c3)) (eb : Rd b (1 / 2 + m3)) (em5 : Rd m5 (z * c5))
    (ea : Rd a (c4 + m5)) (ed : Rd d (r2 * a)) (ep : Rd p (b + d)) (ew : Rd w (z + tr))
    (ee : Rd e (r2 * p)) (eq : Rd q (w + e)) :
    |q - (z + tr + z * z * (1 / 2 + c3 * z + c4 * z ^ 2 + c5 * z ^ 3))| ≤ 1 / 2 ^ 60 := by
  have hzz : |z * z| ≤ 1 / 736 * (1 / 736) := pm hz hz
  obtain ⟨er2', hr2⟩ := rd_le er2 hzz
  have hr2' : |r2| ≤ 1 / 500000 := hr2.trans (by norm_num)
  obtain ⟨em3', hm3⟩ := rd_le em3 (pm hz h3)
  have hB : |1 / 2 + m3| ≤ 1 / 2 + 1 / 4000 :=
    (abs_add_le _ _).trans (add_le_add (by norm_num) (hm3.trans (by norm_num)))
  obtain ⟨eb', hb⟩ := rd_le eb hB
  obtain ⟨em5', hm5⟩ := rd_le em5 (pm hz h5)
  have hA : |c4 + m5| ≤ 1 / 20 + 1 / 70000 :=
    (abs_add_le _ _).trans (add_le_add h4 (hm5.trans (by norm_num)))
  obtain ⟨ea', ha⟩ := rd_le ea hA
  have ha' : |a| ≤ 1 / 19 := ha.trans (by norm_num)
  obtain ⟨ed', hd⟩ := rd_le ed (pm hr2' ha')
  have hP : |b + d| ≤ 51 / 100 := (abs_add_le _ _).trans (by
    have := hb.trans (by norm_num : _ ≤ (5003 / 10000 : ℝ))
    have := hd.trans (by norm_num : _ ≤ (1 / 1000000 : ℝ))
    linarith)
  obtain ⟨ep', hp⟩ := rd_le ep hP
  have hp' : |p| ≤ 52 / 100 := hp.trans (by norm_num)
  have hW : |z + tr| ≤ 1 / 736 + 1 / 2 ^ 53 := (abs_add_le _ _).trans (add_le_add hz htr)
  obtain ⟨ew', -⟩ := rd_le ew hW
  have hw : |w| ≤ 1 / 735 := by have := abs_le_of_sub ew'; linarith only [this, hW]
  obtain ⟨ee', he⟩ := rd_le ee (pm hr2' hp')
  have hQ : |w + e| ≤ 1 / 735 + 1 / 900000 :=
    (abs_add_le _ _).trans (add_le_add hw (he.trans (by norm_num)))
  obtain ⟨eq', -⟩ := rd_le eq hQ
  have E : q - (z + tr + z * z * (1 / 2 + c3 * z + c4 * z ^ 2 + c5 * z ^ 3)) =
      (q - (w + e)) + (w - (z + tr)) + (e - r2 * p) + (r2 - z * z) * p +
        z * z * (p - (b + d)) + z * z * (b - (1 / 2 + m3)) + z * z * (m3 - z * c3) +
        z * z * (d - r2 * a) + z * z * ((r2 - z * z) * a) + z * z * (z * z * (a - (c4 + m5))) +
        z * z * (z * z * (m5 - z * c5)) := by ring
  rw [E]
  have m1 := pm er2' hp'
  have m2 := pm hzz ep'
  have m3' := pm hzz eb'
  have m4 := pm hzz em3'
  have m5' := pm hzz ed'
  have m6 := pm hzz (pm er2' ha')
  have m7 := pm hzz (pm hzz ea')
  have m8 := pm hzz (pm hzz em5')
  set A1 := q - (w + e); set A2 := w - (z + tr); set A3 := e - r2 * p
  set A4 := (r2 - z * z) * p; set A5 := z * z * (p - (b + d))
  set A6 := z * z * (b - (1 / 2 + m3)); set A7 := z * z * (m3 - z * c3)
  set A8 := z * z * (d - r2 * a); set A9 := z * z * ((r2 - z * z) * a)
  set A10 := z * z * (z * z * (a - (c4 + m5))); set A11 := z * z * (z * z * (m5 - z * c5))
  have s1 := abs_add_le (A1 + A2 + A3 + A4 + A5 + A6 + A7 + A8 + A9 + A10) A11
  have s2 := abs_add_le (A1 + A2 + A3 + A4 + A5 + A6 + A7 + A8 + A9) A10
  have s3 := abs_add_le (A1 + A2 + A3 + A4 + A5 + A6 + A7 + A8) A9
  have s4 := abs_add_le (A1 + A2 + A3 + A4 + A5 + A6 + A7) A8
  have s5 := abs_add_le (A1 + A2 + A3 + A4 + A5 + A6) A7
  have s6 := abs_add_le (A1 + A2 + A3 + A4 + A5) A6
  have s7 := abs_add_le (A1 + A2 + A3 + A4) A5
  have s8 := abs_add_le (A1 + A2 + A3) A4
  have s9 := abs_add_le (A1 + A2) A3
  have s10 := abs_add_le A1 A2
  linarith only [s1, s2, s3, s4, s5, s6, s7, s8, s9, s10, m1, m2, m3', m4, m5', m6, m7, m8, eq',
    ew', ee']

/-- The Taylor polynomial of degree 5 of `e^z - 1`, with the coefficients of the program. -/
private theorem expTaylor {z : ℝ} (hz : |z| ≤ 1 / 736) :
    |z + z * z * (1 / 2 + (6004799503160661 / 2 ^ 55) * z + (6004799503160661 / 2 ^ 57) * z ^ 2 +
      (4803839602528529 / 2 ^ 59) * z ^ 3) - (Real.exp z - 1)| ≤ 1 / 2 ^ 63 := by
  have hb := Real.exp_bound (x := z) (hz.trans (by norm_num)) (n := 6) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hb
  norm_num at hb
  have hz6 : |z| ^ 6 ≤ (1 / 736) ^ 6 := pow_le_pow_left₀ (abs_nonneg _) hz 6
  have hz3 : |z| ^ 3 ≤ (1 / 736) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hz 3
  have hz4 : |z| ^ 4 ≤ (1 / 736) ^ 4 := pow_le_pow_left₀ (abs_nonneg _) hz 4
  have hz5 : |z| ^ 5 ≤ (1 / 736) ^ 5 := pow_le_pow_left₀ (abs_nonneg _) hz 5
  have e : z + z * z * (1 / 2 + (6004799503160661 / 2 ^ 55) * z + (6004799503160661 / 2 ^ 57) *
      z ^ 2 + (4803839602528529 / 2 ^ 59) * z ^ 3) - (Real.exp z - 1) =
      -(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)) +
        (6004799503160661 / 2 ^ 55 - 1 / 6) * z ^ 3 + (6004799503160661 / 2 ^ 57 - 1 / 24) * z ^ 4 +
        (4803839602528529 / 2 ^ 59 - 1 / 120) * z ^ 5 := by ring
  rw [e]
  have a1 := abs_add_le (-(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)) +
    (6004799503160661 / 2 ^ 55 - 1 / 6) * z ^ 3 + (6004799503160661 / 2 ^ 57 - 1 / 24) * z ^ 4)
    ((4803839602528529 / 2 ^ 59 - 1 / 120) * z ^ 5)
  have a2 := abs_add_le (-(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)) +
    (6004799503160661 / 2 ^ 55 - 1 / 6) * z ^ 3) ((6004799503160661 / 2 ^ 57 - 1 / 24) * z ^ 4)
  have a3 := abs_add_le (-(Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)))
    ((6004799503160661 / 2 ^ 55 - 1 / 6) * z ^ 3)
  rw [abs_neg] at a3
  simp only [abs_mul, abs_pow] at a1 a2 a3
  have hb' : |Real.exp z - (1 + z + z ^ 2 / 2 + z ^ 3 / 6 + z ^ 4 / 24 + z ^ 5 / 120)| ≤
      |z| ^ 6 * (7 / 4320) := by
    convert hb using 2
  norm_num at a1 a2 a3 ⊢
  nlinarith only [a1, a2, a3, hb', hz6, hz3, hz4, hz5, abs_nonneg z]

/-- **The polynomial**, in any mode, with FMA (`nf = false`) or without: within `2·2^-60` of
`(e^z - 1) + tr`. -/
theorem expQ_spec (nf : Bool) (m : Mode) {z tr : Binary64} (fz : Fin64 z)
    (hz : |val z| ≤ 1 / 736) (ftr : Fin64 tr) (htr : |val tr| ≤ 1 / 2 ^ 53) :
    let q := if nf then expnQF m z tr else expQF m z tr
    Fin64 q ∧ |val q - ((Real.exp (val z) - 1) + val tr)| ≤ 2 / 2 ^ 60 := by
  intro q
  obtain ⟨f2, v2, f3, v3, f4, v4, f5, v5⟩ := wE_spec
  have h3 : |val (d64 wE3)| ≤ 17 / 100 := by rw [v3]; norm_num
  have h4 : |val (d64 wE4)| ≤ 1 / 20 := by rw [v4]; norm_num
  have h5 : |val (d64 wE5)| ≤ 1 / 100 := by rw [v5]; norm_num
  have h2 : |val (d64 wE2)| ≤ 1 / 2 := by rw [v2]; norm_num
  have hz1 : |val z| ≤ 1 := hz.trans (by norm_num)
  have htr1 : |val tr| ≤ 1 := htr.trans (by norm_num)
  have hT := expTaylor hz
  -- the polynomial with the program's coefficients, to `(e^z - 1) + tr`
  have fin : ∀ qv : ℝ, |qv - (val z + val tr + val z * val z * (1 / 2 + val (d64 wE3) * val z +
      val (d64 wE4) * val z ^ 2 + val (d64 wE5) * val z ^ 3))| ≤ 1 / 2 ^ 60 →
      |qv - ((Real.exp (val z) - 1) + val tr)| ≤ 2 / 2 ^ 60 := by
    intro qv hq
    rw [v3, v4, v5] at hq
    have e := abs_add_le (qv - (val z + val tr + val z * val z * (1 / 2 +
      6004799503160661 / 2 ^ 55 * val z + 6004799503160661 / 2 ^ 57 * val z ^ 2 +
      4803839602528529 / 2 ^ 59 * val z ^ 3)))
      (val z + val z * val z * (1 / 2 + 6004799503160661 / 2 ^ 55 * val z +
        6004799503160661 / 2 ^ 57 * val z ^ 2 + 4803839602528529 / 2 ^ 59 * val z ^ 3) -
        (Real.exp (val z) - 1))
    rw [show qv - (val z + val tr + val z * val z * (1 / 2 + 6004799503160661 / 2 ^ 55 * val z +
      6004799503160661 / 2 ^ 57 * val z ^ 2 + 4803839602528529 / 2 ^ 59 * val z ^ 3)) +
      (val z + val z * val z * (1 / 2 + 6004799503160661 / 2 ^ 55 * val z +
        6004799503160661 / 2 ^ 57 * val z ^ 2 + 4803839602528529 / 2 ^ 59 * val z ^ 3) -
        (Real.exp (val z) - 1)) = qv - ((Real.exp (val z) - 1) + val tr) by ring] at e
    linarith only [e, hq, hT]
  obtain ⟨g2, e2, -⟩ := rm_mul m fz fz hz1 hz1 (by norm_num)
  cases nf
  · obtain ⟨ga, ea, -⟩ := rm_fma m fz f5 f4 hz1 h5 h4 (by norm_num)
    obtain ⟨gb, eb, -⟩ := rm_fma m fz f3 f2 hz1 h3 h2 (by norm_num)
    obtain ⟨gw, ew, -⟩ := rm_add m fz ftr hz1 htr1 (by norm_num)
    have b2 : |val (ExecFloat.Binary.mul z z m)| ≤ 1 := by
      have := abs_le_of_sub (weakM e2); have := pm hz hz; linarith
    have ba : |val (ExecFloat.Binary.fma z (d64 wE5) (d64 wE4) m)| ≤ 1 := by
      have := abs_le_of_sub (weakM ea)
      have := (abs_add_le (val z * val (d64 wE5)) (val (d64 wE4))).trans
        (add_le_add (pm hz1 h5) h4)
      linarith
    have bb : |val (ExecFloat.Binary.fma z (d64 wE3) (d64 wE2) m)| ≤ 1 := by
      have := abs_le_of_sub (weakM eb)
      have := (abs_add_le (val z * val (d64 wE3)) (val (d64 wE2))).trans
        (add_le_add (pm hz1 h3) h2)
      linarith
    obtain ⟨gp, ep, -⟩ := rm_fma m g2 ga gb b2 ba bb (by norm_num)
    have bp : |val (ExecFloat.Binary.fma (ExecFloat.Binary.mul z z m)
        (ExecFloat.Binary.fma z (d64 wE5) (d64 wE4) m) (ExecFloat.Binary.fma z (d64 wE3) (d64 wE2) m)
        m)| ≤ 3 := by
      have := abs_le_of_sub (weakM ep)
      have := (abs_add_le _ _).trans (add_le_add (pm b2 ba) bb)
      linarith
    have bw : |val (ExecFloat.Binary.add z tr m)| ≤ 3 := by
      have := abs_le_of_sub (weakM ew)
      have := (abs_add_le (val z) (val tr)).trans (add_le_add hz1 htr1)
      linarith
    obtain ⟨gq, eq, -⟩ := rm_fma m g2 gp gw b2 bp bw (by norm_num)
    refine ⟨gq, fin _ ?_⟩
    rw [v2] at eb
    exact expQ_real hz h3 h4 h5 htr (weakM e2) (weakM ea) (weakM eb) (weakM ep) (weakM ew)
      (weakM eq)
  · obtain ⟨g3, e3, -⟩ := rm_mul m fz f3 hz1 h3 (by norm_num)
    have b3 : |val (ExecFloat.Binary.mul z (d64 wE3) m)| ≤ 1 := by
      have := abs_le_of_sub (weakM e3); have := pm hz1 h3; linarith
    obtain ⟨gb, eb, -⟩ := rm_add m f2 g3 h2 b3 (by norm_num)
    obtain ⟨g5, e5, -⟩ := rm_mul m fz f5 hz1 h5 (by norm_num)
    have b5 : |val (ExecFloat.Binary.mul z (d64 wE5) m)| ≤ 1 := by
      have := abs_le_of_sub (weakM e5); have := pm hz1 h5; linarith
    obtain ⟨ga, ea, -⟩ := rm_add m f4 g5 h4 b5 (by norm_num)
    have b2 : |val (ExecFloat.Binary.mul z z m)| ≤ 1 := by
      have := abs_le_of_sub (weakM e2); have := pm hz hz; linarith
    have ba : |val (ExecFloat.Binary.add (d64 wE4) (ExecFloat.Binary.mul z (d64 wE5) m) m)| ≤ 3 := by
      have := abs_le_of_sub (weakM ea)
      have := (abs_add_le _ _).trans (add_le_add h4 b5)
      linarith
    obtain ⟨gd, ed, -⟩ := rm_mul m g2 ga b2 ba (by norm_num)
    have bb : |val (ExecFloat.Binary.add (d64 wE2) (ExecFloat.Binary.mul z (d64 wE3) m) m)| ≤ 3 := by
      have := abs_le_of_sub (weakM eb)
      have := (abs_add_le _ _).trans (add_le_add h2 b3)
      linarith
    have bd : |val (ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m)
        (ExecFloat.Binary.add (d64 wE4) (ExecFloat.Binary.mul z (d64 wE5) m) m) m)| ≤ 7 := by
      have := abs_le_of_sub (weakM ed)
      have := pm b2 ba
      linarith
    obtain ⟨gp, ep, -⟩ := rm_add m gb gd bb bd (by norm_num)
    have bp : |val (ExecFloat.Binary.add (ExecFloat.Binary.add (d64 wE2)
        (ExecFloat.Binary.mul z (d64 wE3) m) m) (ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m)
        (ExecFloat.Binary.add (d64 wE4) (ExecFloat.Binary.mul z (d64 wE5) m) m) m) m)| ≤ 21 := by
      have := abs_le_of_sub (weakM ep)
      have := (abs_add_le _ _).trans (add_le_add bb bd)
      linarith
    obtain ⟨ge, ee, -⟩ := rm_mul m g2 gp b2 bp (by norm_num)
    obtain ⟨gw, ew, -⟩ := rm_add m fz ftr hz1 htr1 (by norm_num)
    have bw : |val (ExecFloat.Binary.add z tr m)| ≤ 3 := by
      have := abs_le_of_sub (weakM ew)
      have := (abs_add_le (val z) (val tr)).trans (add_le_add hz1 htr1)
      linarith
    have be : |val (ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m)
        (ExecFloat.Binary.add (ExecFloat.Binary.add (d64 wE2) (ExecFloat.Binary.mul z (d64 wE3) m) m)
        (ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m) (ExecFloat.Binary.add (d64 wE4)
          (ExecFloat.Binary.mul z (d64 wE5) m) m) m) m) m)| ≤ 43 := by
      have := abs_le_of_sub (weakM ee)
      have := pm b2 bp
      linarith
    obtain ⟨gq, eq, -⟩ := rm_add m gw ge bw be (by norm_num)
    refine ⟨gq, fin _ ?_⟩
    rw [v2] at eb
    exact expnQ_real hz h3 h4 h5 htr (weakM e2) (weakM e3) (weakM eb) (weakM e5) (weakM ea)
      (weakM ed) (weakM ep) (weakM ew) (weakM ee) (weakM eq)

end Mathri.Exp
