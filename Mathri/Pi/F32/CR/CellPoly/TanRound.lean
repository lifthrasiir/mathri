/-
The rounding of the CellPoly `tanpif`'s quotient (docs/pif.md, "CellPoly"): with each kernel
within `2^-49` of `sin(πr)` (`pcKer_rel`) and the division's error, `ks/kc` lies within `2^-47` of
`tan(π·)`'s magnitude `S/C`, the margin of `Mathri.TMD.tanpif_cell`; at the listed inputs it lies
within `ε = 75·2^-55` of the polynomials' quotient `Q` (`ptNearOK`). Either places it in the
cell of `|tan(πx)|` (`pt_kernel`). The exceptions' `z` lie there by their checks (`pt_exc`).
-/
module

public import Mathri.Pi.F32.CR.CellPoly.TanCheck
public import Mathri.Pi.F32.CR.CellPoly.TanFn
public import Mathri.Pi.F32.CR.CellPoly.TMD
public import Mathri.Pi.F32.CR.CellPoly.Kernel
public import Mathri.Pi.F32.CR.CellPoly.Path
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Pi

open Mathri.F64 Mathri.Kernel Mathri.CellPoly FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

/-- The checks of one `tanpif` instance, beside the axiom: the kernel is `sinpif`'s. -/
structure PTOK (P : PCPoly) (c : ℚ) (cs : List ℚ) (N : ℕ) (E near : List (ℕ × ℕ)) : Prop where
  ker : PCKerOK (f64w P.c) (P.cs.map f64w) N (2 ^ (-52 : ℤ)) ((33 / 36028797018963968 : ℚ) : ℝ)
  dec : val (f64w P.c) = (c : ℝ) ∧ (P.cs.map f64w).map val = cs.map (fun q : ℚ => (q : ℝ))
  nearOK : ptNearOK c cs (75 / 36028797018963968) near E = true
  excOK : ptExcOK near E = true
  pairsOK : ptPairsOK E = true
  tinyOK : ptTinyOK near = true

/-- The axiom at `|x|`, for the word of `x`. -/
theorem pt_axiom {near : List (ℕ × ℕ)}
    (hax : Mathri.TMD.PifCellT (fun v => Real.tan (Real.pi * v)) 0 (2 ^ 21) 4 near)
    {x : Binary32} (hx : F32.Fin32 x) (h0 : 0 < |F32.val x|) (hhi : |F32.val x| < 2 ^ 21)
    (hq : ∀ k : ℤ, ((4 : ℕ) : ℝ) * |F32.val x| ≠ k) :
    match near.lookup (ExecFloat.Binary.toNatBits x % 2 ^ 31) with
    | some n => F32.g25 n < |Real.tan (Real.pi * |F32.val x|)| ∧
        |Real.tan (Real.pi * |F32.val x|)| < F32.g25 (n + 1)
    | none => ∃ n : ℕ, F32.g25 n < |Real.tan (Real.pi * |F32.val x|)| -
          Mathri.TMD.pifCellBT (Real.tan (Real.pi * |F32.val x|)) ∧
        |Real.tan (Real.pi * |F32.val x|)| +
          Mathri.TMD.pifCellBT (Real.tan (Real.pi * |F32.val x|)) < F32.g25 (n + 1) := by
  have h := hax (ExecFloat.Binary.abs x) (F32.abs_fin hx)
  rw [F32.val_abs hx, F32.toNatBits_abs32] at h
  exact h h0 h0.le hhi hq

/-- `|tan(π|x|)| = |tan(πx)|`. -/
theorem pt_tan_abs (X : ℝ) : |Real.tan (Real.pi * |X|)| = |Real.tan (Real.pi * X)| := by
  rcases abs_choice X with e | e <;> rw [e]
  rw [mul_neg, Real.tan_neg, abs_neg]

/-- **A quotient of approximations**: within `e` of `S` and of `C`, their quotient within
`2^-52` (and `H`) gives `S/C` within `2e(1 + 2^-39) + 2^-52(1 + 4e)` (and `H`). -/
theorem pt_quot_rel {S C ks kc z e H : ℝ} (hS : 0 < S) (hC : 0 < C) (he0 : 0 ≤ e)
    (he : e ≤ 1 / 2 ^ 40) (hs : |ks - S| ≤ e * S) (hc : |kc - C| ≤ e * C)
    (hz : |z - ks / kc| ≤ 1 / 2 ^ 52 * |ks / kc| + H) :
    |z - S / C| ≤ (2 * e * (1 + 1 / 2 ^ 39) + 1 / 2 ^ 52 * (1 + 4 * e)) * (S / C) + H := by
  obtain ⟨c1, c2⟩ := abs_le.1 hc
  have hkc : (1 - e) * C ≤ kc := by linarith only [c1]
  have h1e : 0 < 1 - e := by linarith only [he]
  have hkc0 : 0 < kc := lt_of_lt_of_le (mul_pos h1e hC) hkc
  have hT0 : 0 < S / C := div_pos hS hC
  have p1 := mul_le_mul_of_nonneg_right he hC.le
  have hCk : C ≤ (1 + 1 / 2 ^ 39) * kc := by linarith only [hkc, p1, hC]
  have hnum : |(ks - S) * C - (kc - C) * S| ≤ 2 * e * S * C := by
    have t := abs_sub ((ks - S) * C) ((kc - C) * S)
    rw [abs_mul, abs_mul, abs_of_pos hC, abs_of_pos hS] at t
    have a1 := mul_le_mul_of_nonneg_right hs hC.le
    have a2 := mul_le_mul_of_nonneg_right hc hS.le
    linarith only [t, a1, a2]
  have hq : ks / kc - S / C = ((ks - S) * C - (kc - C) * S) / (kc * C) := by
    field_simp; ring
  have hqT : |ks / kc - S / C| ≤ 2 * e * (1 + 1 / 2 ^ 39) * (S / C) := by
    rw [hq, abs_div, abs_of_pos (mul_pos hkc0 hC), div_le_iff₀ (mul_pos hkc0 hC)]
    have a := mul_le_mul_of_nonneg_left hCk (by positivity : (0 : ℝ) ≤ 2 * e * S)
    have b : 2 * e * (1 + 1 / 2 ^ 39) * (S / C) * (kc * C) = 2 * e * S * ((1 + 1 / 2 ^ 39) * kc) := by
      field_simp
    rw [b]
    linarith only [hnum, a]
  have heT := mul_nonneg he0 hT0.le
  have hqa : |ks / kc| ≤ (1 + 4 * e) * (S / C) := by
    have t := abs_sub_abs_le_abs_sub (ks / kc) (S / C)
    rw [abs_of_pos hT0] at t
    have : 2 * e * (1 + 1 / 2 ^ 39) * (S / C) ≤ 4 * e * (S / C) := by
      linarith only [heT]
    linarith only [t, hqT, this]
  have t := abs_sub_le z (ks / kc) (S / C)
  linarith only [t, hz, hqT, hqa]

private theorem sin_pi_bounds {r : ℝ} (h0 : 2 ^ (-52 : ℤ) ≤ r) (h1 : r ≤ 1 / 2) :
    1 / 2 ^ 51 ≤ Real.sin (Real.pi * r) ∧ Real.sin (Real.pi * r) ≤ 1 := by
  have hp := Real.pi_pos
  have hr0 : (0 : ℝ) < r := lt_of_lt_of_le (by positivity) h0
  have h := Real.mul_le_sin (x := Real.pi * r) (by positivity) (by nlinarith)
  have e : 2 / Real.pi * (Real.pi * r) = 2 * r := by field_simp
  rw [e] at h
  have h0' : (1 : ℝ) / 2 ^ 52 ≤ r := by
    rw [show (1 : ℝ) / 2 ^ 52 = 2 ^ (-52 : ℤ) by norm_num]; exact h0
  exact ⟨by linarith only [h, h0'], Real.sin_le_one _⟩

set_option exponentiation.threshold 2000 in
set_option maxHeartbeats 1000000 in
/-- **The quotient's errors**: within `2^-47` of `S/C`, and within `75·2^-55` of the polynomials'
quotient. -/
theorem pt_quot (m : Mode) {c : Binary64} {cs : List Binary64} {N : ℕ}
    (hK : PCKerOK c cs N (2 ^ (-52 : ℤ)) ((33 / 36028797018963968 : ℚ) : ℝ))
    {rs rc : Binary64} (hsf : Fin64 rs) (hcf : Fin64 rc) (hs0 : 2 ^ (-52 : ℤ) ≤ val rs)
    (hs1 : val rs ≤ 1 / 2) (hc0 : 2 ^ (-52 : ℤ) ≤ val rc) (hc1 : val rc ≤ 1 / 2) :
    Fin64 (ExecFloat.Binary.div (pcKer m c cs rs) (pcKer m c cs rc) m) ∧
    0 < val (ExecFloat.Binary.div (pcKer m c cs rs) (pcKer m c cs rc) m) ∧
    val (ExecFloat.Binary.div (pcKer m c cs rs) (pcKer m c cs rc) m) ≤ 2 ^ 60 ∧
    |val (ExecFloat.Binary.div (pcKer m c cs rs) (pcKer m c cs rc) m) -
        Real.sin (Real.pi * val rs) / Real.sin (Real.pi * val rc)| ≤
      1 / 2 ^ 47 * (Real.sin (Real.pi * val rs) / Real.sin (Real.pi * val rc)) ∧
    |val (ExecFloat.Binary.div (pcKer m c cs rs) (pcKer m c cs rc) m) -
        val rs * hornerR (val rs ^ 2) (val c) (cs.map val) /
          (val rc * hornerR (val rc ^ 2) (val c) (cs.map val))| ≤
      (75 / 36028797018963968 : ℚ) * (val rs * hornerR (val rs ^ 2) (val c) (cs.map val) /
          (val rc * hornerR (val rc ^ 2) (val c) (cs.map val))) := by
  obtain ⟨ksf, ksq, kss⟩ := pcKer_rel m hK hsf hs0 hs1
  obtain ⟨kcf, kcq, kcs⟩ := pcKer_rel m hK hcf hc0 hc1
  obtain ⟨S1, S2⟩ := sin_pi_bounds hs0 hs1
  obtain ⟨C1, C2⟩ := sin_pi_bounds hc0 hc1
  generalize pcKer m c cs rs = ks at ksf ksq kss ⊢
  generalize pcKer m c cs rc = kc at kcf kcq kcs ⊢
  generalize Real.sin (Real.pi * val rs) = S at S1 S2 kss ⊢
  generalize Real.sin (Real.pi * val rc) = C at C1 C2 kcs ⊢
  generalize val rs * hornerR (val rs ^ 2) (val c) (cs.map val) = Qs at ksq ⊢
  generalize val rc * hornerR (val rc ^ 2) (val c) (cs.map val) = Qc at kcq ⊢
  push_cast at ksq kcq ⊢
  have hS0 : 0 < S := lt_of_lt_of_le (by norm_num) S1
  have hC0 : 0 < C := lt_of_lt_of_le (by norm_num) C1
  obtain ⟨a1, a2⟩ := abs_le.1 kss
  obtain ⟨b1, b2⟩ := abs_le.1 kcs
  obtain ⟨q1, q2⟩ := abs_le.1 ksq
  obtain ⟨r1, r2⟩ := abs_le.1 kcq
  have hks : 1 / 2 ^ 52 ≤ val ks := by linarith only [a1, S1]
  have hkc : 1 / 2 ^ 52 ≤ val kc := by linarith only [b1, C1]
  have hks2 : val ks ≤ 2 := by linarith only [a2, S2]
  have hkc2 : val kc ≤ 2 := by linarith only [b2, C2]
  have hQs : 1 / 2 ^ 53 ≤ Qs := by linarith only [q2, hks]
  have hQc0 : 0 < Qc := by linarith only [r2, hkc]
  have hQc : Qc ≤ 3 := by linarith only [r1, hkc2]
  have hkc0 : 0 < val kc := lt_of_lt_of_le (by norm_num) hkc
  have hq0 : 0 < val ks / val kc := div_pos (lt_of_lt_of_le (by norm_num) hks) hkc0
  have hq1 : val ks / val kc ≤ 2 ^ 53 := by
    rw [div_le_iff₀ hkc0]
    have : (2 : ℝ) ^ 53 * (1 / 2 ^ 52) ≤ 2 ^ 53 * val kc := by gcongr
    linarith only [this, hks2]
  have hb : |val ks / val kc| ≤ 2 ^ (1023 : ℤ) := by
    rw [abs_of_pos hq0]
    exact hq1.trans (by
      rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) from rfl, zpow_natCast]
      exact pow_le_pow_right₀ (by norm_num) (by norm_num))
  obtain ⟨zf, ze⟩ := divM_err m ksf kcf hkc0.ne' hb
  generalize ExecFloat.Binary.div ks kc m = z at zf ze ⊢
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  have hη : (2 : ℝ) * η ≤ 1 / 2 ^ 1074 := by
    rw [η, show (-1075 : ℤ) = -((1075 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]; norm_num
  have hη0 : (0 : ℝ) ≤ 2 * η := by positivity
  rw [hu] at ze
  generalize 2 * η = H at ze hη hη0
  have hT : 1 / 2 ^ 51 ≤ S / C := by
    rw [le_div_iff₀ hC0]; nlinarith
  have hQ : 1 / 2 ^ 55 ≤ Qs / Qc := by
    rw [le_div_iff₀ hQc0]; nlinarith
  have hz1 := pt_quot_rel hS0 hC0 (by norm_num) (by norm_num) kss kcs ze
  have hz2 := pt_quot_rel (lt_of_lt_of_le (by norm_num) hQs) hQc0 (by norm_num) (by norm_num)
    ksq kcq ze
  have hT0 : 0 ≤ S / C := le_trans (by norm_num) hT
  have hQ0 : 0 ≤ Qs / Qc := le_trans (by norm_num) hQ
  have k1 : (2 * (1 / 2 ^ 49) * (1 + 1 / 2 ^ 39) + 1 / 2 ^ 52 * (1 + 4 * (1 / 2 ^ 49)) : ℝ) ≤
      1 / 2 ^ 47 - 1 / 2 ^ 60 := by norm_num
  have k2 : (2 * (33 / 36028797018963968) * (1 + 1 / 2 ^ 39) +
      1 / 2 ^ 52 * (1 + 4 * (33 / 36028797018963968)) : ℝ) ≤
      75 / 36028797018963968 - 1 / 2 ^ 60 := by norm_num
  have m1 := mul_le_mul_of_nonneg_right k1 hT0
  have m2 := mul_le_mul_of_nonneg_right k2 hQ0
  have hzT : |val z - S / C| ≤ 1 / 2 ^ 47 * (S / C) := by
    linarith only [hz1, hT, m1, hη]
  refine ⟨zf, ?_, ?_, hzT, ?_⟩
  · obtain ⟨d1, -⟩ := abs_le.1 hzT
    linarith only [d1, hT]
  · obtain ⟨-, d2⟩ := abs_le.1 ze
    rw [abs_of_pos hq0] at d2
    linarith only [d2, hq1, hη]
  · linarith only [hz2, hQ, m2, hη]

end Mathri.Pi
