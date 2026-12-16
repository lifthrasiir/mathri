/-
The kernel of the binary32 `tanhf_p3`, in binary32 with FMA, on `r` (`|r| ≤ 1/2`) and `m = 2^-n`
from the reduction of `z = 2|x|` (`Mathri.Sinh.shRed`):

    s  = r·r
    q  = fma(s, fma(s, E6, fma(r, E5, E4)), fma(r, E3, E2))     -- (p(r) - 1 - r)/r²
    N  = fma(s, q, r + c)       -- c = 1 - m: N ≈ e^r - m;  c = 1 + m: D ≈ e^r + m

with `p` the polynomial of `mathri_expf_p1`; `tanh |x| = (e^ρ - m)/(e^ρ + m)` with
`ρ = 2|x| - n·log 2`. `thN_spec` keeps the errors of `N` and `D` apart: the product `s·q` they
share, the sum `r + c` and the last rounding, so that the shared error cancels in `N/D`.
-/
module

public import Mathri.Sinh.F32.P2.KerSpec

@[expose] public section

namespace Mathri.Sinh

open Mathri.F32 FloatLib.Floats

/-- `q` from `r` and `s = r·r`. -/
def thQf (r s : Binary32) : Binary32 :=
  ExecFloat.Binary.fma s (ExecFloat.Binary.fma s (k32 wE6) (ExecFloat.Binary.fma r (k32 wE5) (k32 wE4)))
    (ExecFloat.Binary.fma r (k32 wE3) (k32 wE2))

/-- `N` (`c = 1 - m`) or `D` (`c = 1 + m`). -/
def thN (r c : Binary32) : Binary32 :=
  ExecFloat.Binary.fma (r * r) (thQf r (r * r)) (r + c)

section
variable (R M : ℝ)

/-- `q` in exact arithmetic. -/
noncomputable def thQ : ℝ := R * R * (R * R * qE6 + (R * qE5 + qE4)) + (R * qE3 + qE2)
noncomputable def thE1 : ℝ := fe R 0 qE5 0 qE4 0
noncomputable def thE2 : ℝ := fe (R * R) (shES R) qE6 0 (R * qE5 + qE4) (thE1 R)
noncomputable def thE3 : ℝ := fe R 0 qE3 0 qE2 0
noncomputable def thEQ : ℝ :=
  fe (R * R) (shES R) (R * R * qE6 + (R * qE5 + qE4)) (thE2 R) (R * qE3 + qE2) (thE3 R)
/-- The error of the product `s·q`. -/
noncomputable def thEP : ℝ := fx (R * R) (shES R) (thQ R) (thEQ R) 0

/-- The error of `r + c`, with `c` within `ec` of `C`. -/
noncomputable def thEA (C ec : ℝ) : ℝ := fe R 0 1 0 C ec

/-- `N + m` and `D - m` less the Taylor polynomial of degree 9 of `e^R`. -/
noncomputable def thRes : ℝ :=
  R ^ 2 * ((qE2 - 1 / 2) + R * ((qE3 - 1 / 6) + R * ((qE4 - 1 / 24) + R * ((qE5 - 1 / 120) +
    R * ((qE6 - 1 / 720) - R * (1 / 5040 + R * (1 / 40320 + R / 362880)))))))

theorem thRes_eq : R * R * thQ R + R + 1 - eP10 R = thRes R := by
  simp only [thQ, thRes, eP10]; ring

end

private theorem abs_le_of' {x a : ℝ} (h1 : -a ≤ x) (h2 : x ≤ a) : |x| ≤ a := abs_le.2 ⟨h1, h2⟩

/-- **The errors of `N` and `D`**, on `|r| ≤ 1/2` and `c` within `ec ≤ 2^-16` of `|C| ≤ 2`. -/
theorem thN_spec {r c : Binary32} (hr : Fin32 r) (hR : |val r| ≤ 1 / 2) (hc : Fin32 c) {C ec : ℝ}
    (hC : |C| ≤ 2) (hec : |val c - C| ≤ ec) (hec1 : ec ≤ 1 / 2 ^ 16) :
    Fin32 (thN r c) ∧ |val (thN r c)| ≤ 5 ∧
      |val (thN r c) - (val (r * r) * val (thQf r (r * r)) + val (r + c))| ≤
        u * |val (r * r) * val (thQf r (r * r)) + val (r + c)| + η ∧
      |val (r * r) * val (thQf r (r * r)) - val r * val r * thQ (val r)| ≤ thEP (val r) ∧
      |val (r + c) - (val r + C)| ≤ thEA (val r) C ec := by
  obtain ⟨f2, v2⟩ := dE2; obtain ⟨f3, v3⟩ := dE3; obtain ⟨f4, v4⟩ := dE4
  obtain ⟨f5, v5⟩ := dE5; obtain ⟨f6, v6⟩ := dE6
  set R := val r with hRd
  have hR' := abs_le.1 hR
  have h0 : (0 : ℝ) ≤ 0 := le_rfl
  have mR : |R| ≤ 4 := hR.trans (by norm_num)
  have m0 : |(0 : ℝ)| ≤ 4 := by norm_num
  have m1 : |(1 : ℝ)| ≤ 4 := by norm_num
  have m2 : |qE2| ≤ 4 := by norm_num [abs_le]
  have m3 : |qE3| ≤ 4 := by norm_num [abs_le]
  have m4 : |qE4| ≤ 4 := by norm_num [abs_le]
  have m5 : |qE5| ≤ 4 := by norm_num [abs_le]
  have m6 : |qE6| ≤ 4 := by norm_num [abs_le]
  have hS0 : 0 ≤ R * R := mul_self_nonneg R
  have hS1 : R * R ≤ 1 / 4 := by nlinarith only [hR'.1, hR'.2]
  have mS : |R * R| ≤ 4 := by rw [abs_of_nonneg hS0]; linarith only [hS1]
  -- the inner values are at most `1` in magnitude
  have b1 : |R * qE5 + qE4| ≤ 1 := by
    have : |R * qE5| ≤ 1 / 2 * qE5 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < qE5)]
      exact mul_le_mul_of_nonneg_right hR (by norm_num)
    have c2 : |qE4| ≤ 1 / 16 := by norm_num [abs_le]
    calc |R * qE5 + qE4| ≤ |R * qE5| + |qE4| := abs_add_le _ _
      _ ≤ 1 / 2 * qE5 + 1 / 16 := add_le_add this c2
      _ ≤ 1 := by norm_num
  have b3 : |R * qE3 + qE2| ≤ 1 := by
    have : |R * qE3| ≤ 1 / 2 * qE3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < qE3)]
      exact mul_le_mul_of_nonneg_right hR (by norm_num)
    have c2 : |qE2| ≤ 1 / 2 := by norm_num [abs_le]
    calc |R * qE3 + qE2| ≤ |R * qE3| + |qE2| := abs_add_le _ _
      _ ≤ 1 / 2 * qE3 + 1 / 2 := add_le_add this c2
      _ ≤ 1 := by norm_num
  have b2 : |R * R * qE6 + (R * qE5 + qE4)| ≤ 2 := by
    have : |R * R * qE6| ≤ 1 / 4 * qE6 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < qE6), abs_of_nonneg hS0]
      exact mul_le_mul_of_nonneg_right hS1 (by norm_num)
    have := abs_add_le (R * R * qE6) (R * qE5 + qE4)
    have c : (1 / 4 : ℝ) * qE6 ≤ 1 := by norm_num
    linarith
  have bQ : |thQ R| ≤ 2 := by
    unfold thQ
    have : |R * R * (R * R * qE6 + (R * qE5 + qE4))| ≤ 1 / 4 * 2 := by
      rw [abs_mul, abs_of_nonneg hS0]; exact mul_le_mul hS1 b2 (abs_nonneg _) (by norm_num)
    have := abs_add_le (R * R * (R * R * qE6 + (R * qE5 + qE4))) (R * qE3 + qE2)
    linarith
  have mB1 : |R * qE5 + qE4| ≤ 4 := b1.trans (by norm_num)
  have mB3 : |R * qE3 + qE2| ≤ 4 := b3.trans (by norm_num)
  have mB2 : |R * R * qE6 + (R * qE5 + qE4)| ≤ 4 := b2.trans (by norm_num)
  have mQ : |thQ R| ≤ 4 := bQ.trans (by norm_num)
  have mC : |C| ≤ 4 := hC.trans (by norm_num)
  -- levels
  have L1a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 20 := le_rfl
  have L1b : (1 : ℝ) / 2 ^ 20 ≤ 1 / 16 := by norm_num
  have L2a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 16 := by norm_num
  have L2b : (1 : ℝ) / 2 ^ 16 ≤ 1 / 16 := by norm_num
  have L3a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 12 := by norm_num
  have L3b : (1 : ℝ) / 2 ^ 12 ≤ 1 / 16 := by norm_num
  have L4a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 8 := by norm_num
  have L4b : (1 : ℝ) / 2 ^ 8 ≤ 1 / 16 := by norm_num
  have L5a : (1 : ℝ) / 2 ^ 20 ≤ 1 / 2 ^ 4 := by norm_num
  have L5b : (1 : ℝ) / 2 ^ 4 ≤ 1 / 16 := by norm_num
  have z20 : (0 : ℝ) ≤ 1 / 2 ^ 20 := by norm_num
  have z16 : (0 : ℝ) ≤ 1 / 2 ^ 16 := by norm_num
  have z12 : (0 : ℝ) ≤ 1 / 2 ^ 12 := by norm_num
  have z8 : (0 : ℝ) ≤ 1 / 2 ^ 8 := by norm_num
  have q16 : (16 : ℝ) * (1 / 2 ^ 20) = 1 / 2 ^ 16 := by norm_num
  have q12 : (16 : ℝ) * (1 / 2 ^ 16) = 1 / 2 ^ 12 := by norm_num
  have q8 : (16 : ℝ) * (1 / 2 ^ 12) = 1 / 2 ^ 8 := by norm_num
  have q4 : (16 : ℝ) * (1 / 2 ^ 8) = 1 / 2 ^ 4 := by norm_num
  -- `s`
  obtain ⟨lS, sS⟩ := fe_lvl mR mR m0 z20 z20 z20 h0 h0 L1a L1b
  obtain ⟨fS, eS⟩ := mul_step hr hr (exact_le rfl) (exact_le rfl) sS
  have eS' : |val (r * r) - R * R| ≤ shES R := eS
  have pS : 0 ≤ shES R := fe_nonneg h0 h0 h0
  have lS' : shES R ≤ 1 / 2 ^ 16 := by rw [← q16]; exact lS
  -- `fma(r, E5, E4)`
  obtain ⟨l1, s1⟩ := fe_lvl mR m5 m4 z16 z16 z16 h0 h0 L2a L2b
  obtain ⟨f1, e1⟩ := fma_step hr f5 f4 (exact_le rfl) (exact_le v5) (exact_le v4) s1
  have e1' : |val _ - (R * qE5 + qE4)| ≤ thE1 R := e1
  have p1 : 0 ≤ thE1 R := fe_nonneg h0 h0 h0
  have l1' : thE1 R ≤ 1 / 2 ^ 12 := by rw [← q12]; exact l1
  -- `fma(s, E6, ·)`
  obtain ⟨l2, s2⟩ := fe_lvl mS m6 mB1 (lS'.trans (by norm_num)) z12 l1' pS h0 L3a L3b
  obtain ⟨f2', e2⟩ := fma_step fS f6 f1 eS' (exact_le v6) e1' s2
  have e2' : |val _ - (R * R * qE6 + (R * qE5 + qE4))| ≤ thE2 R := e2
  have p2 : 0 ≤ thE2 R := fe_nonneg pS h0 p1
  have l2' : thE2 R ≤ 1 / 2 ^ 8 := by rw [← q8]; exact l2
  -- `fma(r, E3, E2)`
  obtain ⟨l3, s3⟩ := fe_lvl mR m3 m2 z16 z16 z16 h0 h0 L2a L2b
  obtain ⟨f3', e3⟩ := fma_step hr f3 f2 (exact_le rfl) (exact_le v3) (exact_le v2) s3
  have e3' : |val _ - (R * qE3 + qE2)| ≤ thE3 R := e3
  have p3 : 0 ≤ thE3 R := fe_nonneg h0 h0 h0
  have l3' : thE3 R ≤ 1 / 2 ^ 12 := by rw [← q12]; exact l3
  -- `q`
  obtain ⟨lQ, sQ⟩ := fe_lvl mS mB2 mB3 (lS'.trans (by norm_num)) l2' (l3'.trans (by norm_num))
    pS p2 L4a L4b
  obtain ⟨fQ, eQ⟩ := fma_step fS f2' f3' eS' e2' e3' sQ
  have eQ' : |val (thQf r (r * r)) - thQ R| ≤ thEQ R := eQ
  have pQ : 0 ≤ thEQ R := fe_nonneg pS p2 p3
  have lQ' : thEQ R ≤ 1 / 2 ^ 4 := by rw [← q4]; exact lQ
  -- `r + c`
  obtain ⟨lV, sV⟩ := fe_lvl mR m1 mC z16 (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 16) hec1 h0 h0 L2a L2b
  obtain ⟨fV, eV⟩ := add_step hr hc (exact_le rfl) hec sV
  have eV' : |val (r + c) - (R + C)| ≤ thEA R C ec := eV
  -- the product
  have eP : |val (r * r) * val (thQf r (r * r)) - R * R * thQ R| ≤ thEP R := by
    have := fx_spec eS' eQ' (by rw [sub_self, abs_zero] : |(0 : ℝ) - 0| ≤ 0)
    simp only [add_zero] at this; exact this
  -- `N`
  have hV2 : |val (r + c)| ≤ 3 := by
    have k := abs_sub_abs_le_abs_sub (val (r + c)) (R + C)
    have k2 : |R + C| ≤ 5 / 2 := (abs_add_le R C).trans (by linarith only [hR, hC])
    have : thEA R C ec ≤ 1 / 2 ^ 12 := by rw [← q12]; exact lV
    linarith only [k, k2, eV', this]
  have hP2 : |val (r * r) * val (thQf r (r * r))| ≤ 1 := by
    have k := abs_sub_abs_le_abs_sub (val (r * r) * val (thQf r (r * r))) (R * R * thQ R)
    have k2 : |R * R * thQ R| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_nonneg hS0]
      calc R * R * |thQ R| ≤ 1 / 4 * 2 := mul_le_mul hS1 bQ (abs_nonneg _) (by norm_num)
        _ = 1 / 2 := by norm_num
    have k3 : thEP R ≤ 1 / 2 := by
      have := fx_mono (A := R * R) (ea := shES R) (B := thQ R) (eb := thEQ R) (ec := 0)
        (by rw [abs_of_nonneg hS0]) bQ
        (lS'.trans (by norm_num : (1 : ℝ) / 2 ^ 16 ≤ 1 / 2 ^ 4)) lQ' le_rfl pS pQ
      unfold thEP; nlinarith only [this, hS1]
    linarith only [k, k2, eP, k3]
  have hfN : Fin32 (thN r c) := by
    unfold thN
    refine fma_fin fS fQ fV ?_
    have := abs_add_le (val (r * r) * val (thQf r (r * r))) (val (r + c))
    have h4 : (4 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, hP2, hV2, h4]
  have hE : |val (thN r c) - (val (r * r) * val (thQf r (r * r)) + val (r + c))| ≤
      u * |val (r * r) * val (thQf r (r * r)) + val (r + c)| + η := fma_err hfN
  refine ⟨hfN, ?_, hE, eP, eV'⟩
  have k := abs_sub_abs_le_abs_sub (val (thN r c))
    (val (r * r) * val (thQf r (r * r)) + val (r + c))
  have k2 := abs_add_le (val (r * r) * val (thQf r (r * r))) (val (r + c))
  have h4 : |val (r * r) * val (thQf r (r * r)) + val (r + c)| ≤ 4 := by
    linarith only [k2, hP2, hV2]
  have k3 : u * |val (r * r) * val (thQf r (r * r)) + val (r + c)| + η ≤ 1 := by
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℝ) ≤ u)
    have hu4 : u * 4 + η ≤ 1 := by rw [u_eq, η_eq]; norm_num
    exact (add_le_add this (le_refl η)).trans hu4
  generalize u * |val (r * r) * val (thQf r (r * r)) + val (r + c)| + η = E at hE k3
  linarith only [k, h4, hE, k3]
end Mathri.Sinh
