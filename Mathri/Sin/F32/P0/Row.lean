/-
The row kernel of the scalar `sinf` and `cosf` at `p0` and below: `sin(π(j/64 + r))` by the first four
coefficients of the row `j` of `mathri_sinf_cr`'s table `TS` (`Mathri.Sin.F32.CR.Row`),

    (c0 + c1·r) + r²·(c2 + c3·r)         -- one multiplication and three FMAs

What the truncation leaves is `|S|·φ⁴/24 + |Cφ|·φ⁴/120`, `φ = πr`, `S = sin(πj/64)`, `C = cos(πj/64)`,
up to 0.45 binary32 ulp of the sine at `j = 1` (`kcub_err`); the roundings are nothing beside it.
-/
module

public import Mathri.Sin.F32.CR.Row
import Mathri.Sin.F32.CR.RowEnt
import Mathri.Sin.F32.CR.RowKernel
import Mathri.Sin.F32.CR.Table
import Mathri.Real.SinTaylor
import Mathri.Real.CosTaylor

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- The kernel at the row that starts at the entry `i8`. -/
def kcub (i8 : BitVec 32) (r : Binary64) : Binary64 :=
  let r2 := r * r
  let p01 := ExecFloat.Binary.fma (cf i8 1#32) r (cf i8 0#32)
  let p23 := ExecFloat.Binary.fma (cf i8 3#32) r (cf i8 2#32)
  ExecFloat.Binary.fma p23 r2 p01

/-- The kernel, with the row's first entry at variable 0 and `r` at variable 1. -/
def kcubIR {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .let_ (.mul64 (v# 1) (v# 1))
  (.let_ (.fma64 (cfIR (v# 1) 1#32) (v# 2) (cfIR (v# 1) 0#32))
  (.let_ (.fma64 (cfIR (v# 2) 3#32) (v# 3) (cfIR (v# 2) 2#32))
    (.fma64 (v# 0) (v# 2) (v# 1))))

theorem kcubIR_eval {Γ : List Ty} (pool : Nat → Binary32) (i8 : BitVec 32) (r : Binary64)
    (ρ : Env Γ) : kcubIR.evalP pool (.cons i8 (.cons r ρ)) = kcub i8 r := rfl

/-! ## The error -/

/-- The bound of `π|r|` below `2^15`: `|r| ≤ 2^-7 + 2^15/71680000`, and a little. -/
theorem phi_le15 {r : ℝ} (hr : |r| ≤ 1 / 2 ^ 7 + 1 / 2184) : |Real.pi * r| ≤ 0.02599 := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  exact (mul_le_mul Real.pi_lt_d6.le hr (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- The same below `2^14`. -/
theorem phi_le14 {r : ℝ} (hr : |r| ≤ 1 / 2 ^ 7 + 1 / 4350) : |Real.pi * r| ≤ 0.02527 := by
  rw [abs_mul, abs_of_pos Real.pi_pos]
  exact (mul_le_mul Real.pi_lt_d6.le hr (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- `|S|` and `|Cφ|` against `|sin(θ + φ)|` (`parts_le`), for such a `φ`. -/
theorem parts_le15 {S C φ : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (hS : S = 0 ∨ 0.04906 ≤ |S|)
    (hφ : |φ| ≤ 0.02599) :
    |S| ≤ 2.2 * |S * Real.cos φ + C * Real.sin φ| ∧
      |C * φ| ≤ 1.15 * |S * Real.cos φ + C * Real.sin φ| := by
  have hC1 : |C| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith only [h1, sq_nonneg S])
  have hφ0 := abs_nonneg φ
  have hCφ : |C * φ| ≤ |φ| := by rw [abs_mul]; exact mul_le_of_le_one_left hφ0 hC1
  have h2 : |φ| ^ 2 ≤ 6.76e-4 := (pow_le_pow_left₀ hφ0 hφ 2).trans (by norm_num)
  rcases hS with h0 | h0
  · have hC : |C| = 1 := by
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; rw [h0] at h1; linarith only [h1]
    have hs := Mathri.Real.abs_sin_sub_taylor_le φ 2
    simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient] at hs
    simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial] at hs
    have h3 : |φ| ^ 3 ≤ 6.76e-4 * |φ| := by
      rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 hφ0
    have h4 := abs_sub_abs_le_abs_sub φ (Real.sin φ)
    rw [abs_sub_comm φ] at h4
    rw [h0, zero_mul, zero_add, abs_mul C (Real.sin φ), hC, one_mul, abs_zero]
    exact ⟨by positivity, by linarith only [hs, h3, h4, hCφ, hφ0]⟩
  · have hc := Real.one_sub_sq_div_two_le_cos (x := φ)
    rw [← sq_abs] at hc
    have hc0 : 0 < Real.cos φ := by linarith only [hc, h2]
    have a : 0.9996 * |S| ≤ |S * Real.cos φ| := by
      rw [abs_mul, abs_of_pos hc0, mul_comm |S|]
      exact mul_le_mul_of_nonneg_right (by linarith only [hc, h2]) (abs_nonneg _)
    have b : |C * Real.sin φ| ≤ |φ| := by
      rw [abs_mul]
      exact (mul_le_mul hC1 Real.abs_sin_le_abs (abs_nonneg _) zero_le_one).trans (one_mul _).le
    have c := abs_sub_abs_le_abs_sub (S * Real.cos φ) (-(C * Real.sin φ))
    rw [abs_neg, sub_neg_eq_add] at c
    constructor <;> linarith only [a, b, c, h0, hφ, hCφ]

/-- The cubic with exact coefficients against `sin(θ + φ)`. -/
private theorem trunc_cub {S C φ : ℝ} (hφ : |φ| ≤ 0.02527) :
    |(S * (1 - φ ^ 2 / 2) + C * φ * (1 - φ ^ 2 / 6)) - (S * Real.cos φ + C * Real.sin φ)| ≤
      1.7e-8 * |S| + 3.4e-9 * |C * φ| := by
  have h4 : |φ| ^ 4 ≤ 4.0779e-7 :=
    (pow_le_pow_left₀ (abs_nonneg φ) hφ 4).trans (by norm_num)
  have hc := Mathri.Real.abs_cos_sub_taylor_le φ 3
  have hs := Mathri.Real.abs_sin_sub_taylor_le φ 4
  simp only [← FloatLib.Numerics.Enclosure.cast_cosCoefficient] at hc
  simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient] at hs
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.cosCoefficient, Nat.factorial] at hc
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial] at hs
  have e1 : |S| * |Real.cos φ - (1 - φ ^ 2 / 2)| ≤ |S| * 1.7e-8 := by
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq_of_le ?_ hc) (by linarith only [h4]))
      (abs_nonneg _)
    congr 1; ring
  have e2 : |C| * |Real.sin φ - φ * (1 - φ ^ 2 / 6)| ≤ 3.4e-9 * |C * φ| := by
    calc _ ≤ |C| * (|φ| ^ 5 / 120) := by
          refine mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_ hs) (abs_nonneg _)
          congr 1; ring
      _ = |C * φ| * (|φ| ^ 4 / 120) := by rw [abs_mul]; ring
      _ ≤ |C * φ| * 3.4e-9 := mul_le_mul_of_nonneg_left (by linarith only [h4]) (abs_nonneg _)
      _ = _ := mul_comm _ _
  have e3 := abs_add_le (S * ((1 - φ ^ 2 / 2) - Real.cos φ)) (C * (φ * (1 - φ ^ 2 / 6) - Real.sin φ))
  rw [abs_mul, abs_mul, abs_sub_comm _ (Real.cos φ), abs_sub_comm _ (Real.sin φ)] at e3
  refine le_trans (le_of_eq_of_le ?_ e3) (by linarith only [e1, e2])
  congr 1; ring

/-- **The error of the four operations** on real numbers (`row_err`). -/
private theorem cub_err {S C r η : ℝ} (h1 : S ^ 2 + C ^ 2 = 1) (hS : S = 0 ∨ 0.04906 ≤ |S|)
    (hr : |r| ≤ 1 / 2 ^ 7 + 1 / 4350) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) {c : ℕ → ℝ}
    (hc : ∀ i < 8, |c i - coef S C i| ≤ εc * |coef S C i|) {r2 p01 p23 y : ℝ}
    (k2 : |r2 - r * r| ≤ 1 / 2 ^ 53 * |r * r| + η)
    (k01 : |p01 - (c 1 * r + c 0)| ≤ 1 / 2 ^ 53 * |c 1 * r + c 0| + η)
    (k23 : |p23 - (c 3 * r + c 2)| ≤ 1 / 2 ^ 53 * |c 3 * r + c 2| + η)
    (ky : |y - (p23 * r2 + p01)| ≤ 1 / 2 ^ 53 * |p23 * r2 + p01| + η) :
    |y - (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))| ≤
      1 / 2 ^ 48 * |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| + 20 * η +
        1.7e-8 * |S| + 3.4e-9 * |C * (Real.pi * r)| := by
  have hφ := phi_le14 hr
  obtain ⟨hSf, hCf⟩ := parts_le15 h1 hS (hφ.trans (by norm_num))
  have hf1 : |S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)| ≤ 1 := by
    rw [abs_le_one_iff_mul_self_le_one]
    nlinarith only [h1, Real.sin_sq_add_cos_sq (Real.pi * r),
      sq_nonneg (S * Real.sin (Real.pi * r) - C * Real.cos (Real.pi * r))]
  have hT := trunc_cub (S := S) (C := C) hφ
  have hf0 := abs_nonneg (S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r))
  set F := S * Real.cos (Real.pi * r) + C * Real.sin (Real.pi * r)
  generalize hfF : |F| = f at *
  have hp2 := pi_sq_le
  have mul_f : ∀ {k K z m : ℝ}, 0 ≤ k → k ≤ K → |z| ≤ m * f → |k * z| ≤ K * (m * f) := by
    intro k K z m h0 hK hz
    rw [abs_mul, abs_of_nonneg h0]
    exact mul_le_mul hK hz (abs_nonneg _) (h0.trans hK)
  have m01 : |coef S C 0| + |coef S C 1 * r| ≤ 3.4 * f := by
    simp only [coef]; rw [show Real.pi * C * r = C * (Real.pi * r) by ring]
    linarith only [hSf, hCf, hf0]
  have m23 : |coef S C 2| + |coef S C 3 * r| ≤ 13 * f := by
    simp only [coef]
    rw [show -(Real.pi ^ 3 / 6 * C) * r = -(Real.pi ^ 2 / 6 * (C * (Real.pi * r))) by ring,
      abs_neg, abs_neg]
    linarith only [mul_f (by positivity) (by linarith only [hp2] : Real.pi ^ 2 / 2 ≤ 4.935) hSf,
      mul_f (by positivity) (by linarith only [hp2] : Real.pi ^ 2 / 6 ≤ 1.645) hCf, hf0]
  obtain ⟨M01, g01⟩ := pair' (hc 0 (by norm_num)) (hc 1 (by norm_num)) m01 k01
  obtain ⟨M23, g23⟩ := pair' (hc 2 (by norm_num)) (hc 3 (by norm_num)) m23 k23
  clear hc k01 k23 m01 m23 mul_f
  have R2 : |r * r| ≤ 6.5e-5 := by
    rw [abs_mul]
    calc |r| * |r| ≤ (1 / 2 ^ 7 + 1 / 4350) * (1 / 2 ^ 7 + 1 / 4350) :=
          mul_le_mul hr hr (abs_nonneg _) (by norm_num)
      _ ≤ _ := by norm_num
  have e2 : |r2 - r * r| ≤ 1 / 2 ^ 66 + 1 * η := by linarith only [k2, R2]
  have hF : (coef S C 3 * r + coef S C 2) * (r * r) + (coef S C 1 * r + coef S C 0) =
      S * (1 - (Real.pi * r) ^ 2 / 2) + C * (Real.pi * r) * (1 - (Real.pi * r) ^ 2 / 6) := by
    simp only [coef]; ring
  have ML : |(coef S C 3 * r + coef S C 2) * (r * r) + (coef S C 1 * r + coef S C 0)| ≤ 4 * f := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    linarith only [mul_le_mul M23 R2 (abs_nonneg _) (by positivity), M01, hf0]
  have gy := step hf0 hf1 hη0 hη1 (by norm_num) M23 g23 R2 e2 g01 ML ky
  have gy' := gy.trans (add_le_add (mul_le_mul_of_nonneg_right
    (by norm_num : _ ≤ (1 / 2 ^ 48 : ℝ)) hf0)
      (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (20 : ℝ)) hη0))
  have b := abs_sub_le y ((coef S C 3 * r + coef S C 2) * (r * r) + (coef S C 1 * r + coef S C 0)) F
  rw [← hF] at hT
  linarith only [b, gy', hT]

/-- **The kernel**: finite, its error against `sin(π(j/64 + r))`. -/
theorem kcub_err {i8 : BitVec 32} {j : ℕ} (hi8 : i8.toNat = 8 * j) (hj : j < 128) {r : Binary64}
    (hr : Fin64 r) (hrb : |val r| ≤ 1 / 2 ^ 7 + 1 / 4350) :
    Fin64 (kcub i8 r) ∧ |val (kcub i8 r) - Real.sin (Real.pi * (j / 64 + val r))| ≤
      1 / 2 ^ 48 * |Real.sin (Real.pi * (j / 64 + val r))| + 20 * η +
        1.7e-8 * |Real.sin (Real.pi * (j / 64))| +
        3.4e-9 * |Real.cos (Real.pi * (j / 64)) * (Real.pi * val r)| := by
  obtain ⟨hS, hT⟩ := row_spec hj
  have hc : ∀ (b : BitVec 32) (i : ℕ), b.toNat = i → i < 8 → Fin64 (cf i8 b) ∧
      |val (cf i8 b)| ≤ 2 ^ 10 ∧ val (cf i8 b) =
        val (ExecFloat.Binary.ofNatBits (TS.getD (8 * j + i) 0).toNat : Binary64) := by
    intro b i hb hi
    obtain ⟨f, e⟩ := hT i hi
    rw [cf_eq hi8 hb hj hi]
    refine ⟨f, ?_, rfl⟩
    have m := coef_le (Real.pi * (j / 64)) hi
    have hε : ((εc : ℚ) : ℝ) ≤ 1 / 10 := by norm_num [εc]
    have a := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.ofNatBits
      (TS.getD (8 * j + i) 0).toNat : Binary64)) (coef (Real.sin (Real.pi * (j / 64)))
        (Real.cos (Real.pi * (j / 64))) i)
    have b := mul_le_mul hε m (abs_nonneg _) (by norm_num)
    linarith only [a, b, e, m]
  obtain ⟨f0, m0, v0⟩ := hc 0#32 0 rfl (by norm_num)
  obtain ⟨f1, m1, v1⟩ := hc 1#32 1 rfl (by norm_num)
  obtain ⟨f2, m2, v2⟩ := hc 2#32 2 rfl (by norm_num)
  obtain ⟨f3, m3, v3⟩ := hc 3#32 3 rfl (by norm_num)
  have hr1 : |val r| ≤ 1 / 100 := hrb.trans (by norm_num)
  have hr1' : |val r| ≤ 1 := hr1.trans (by norm_num)
  obtain ⟨fr2, mr2, er2⟩ := mul_step hr hr hr1 hr1
  obtain ⟨g01, n01, e01⟩ := fma_step f1 hr f0 (k := 10) (by norm_num) m1 hr1' m0
  obtain ⟨g23, n23, e23⟩ := fma_step f3 hr f2 (k := 10) (by norm_num) m3 hr1' m2
  obtain ⟨gy, -, ey⟩ := fma_step g23 fr2 g01 (k := 12) (by norm_num) n23
    (mr2.trans (by norm_num)) n01
  refine ⟨gy, ?_⟩
  rw [mul_add, Real.sin_add]
  rw [v0, v1] at e01
  rw [v2, v3] at e23
  exact cub_err (Real.sin_sq_add_cos_sq _) hS hrb (by positivity)
    (zpow_le_one_of_nonpos₀ (by norm_num) (by norm_num))
    (c := fun i => val (ExecFloat.Binary.ofNatBits (TS.getD (8 * j + i) 0).toNat : Binary64))
    (fun i hi => (hT i hi).2) er2 e01 e23 ey

/-- The sines of the rows: 0 at `j = 0 mod 64`, `sin(π/64)`, or at least `sin(π/32)`. -/
theorem sin_rows {j : ℕ} (hj : j < 128) :
    (∃ m : ℤ, (j : ℤ) = 64 * m ∧ Real.sin (Real.pi * (j / 64)) = 0) ∨
      (0.04906 ≤ |Real.sin (Real.pi * (j / 64))| ∧ |Real.sin (Real.pi * (j / 64))| ≤ 0.04907) ∨
      0.098 ≤ |Real.sin (Real.pi * (j / 64))| := by
  obtain ⟨hk, hS, -⟩ := crRefl_spec (i := 2 * j) (by omega)
  have hkk : ((crRefl (2 * j)).1 = 0 ∧ j % 64 = 0) ∨ (crRefl (2 * j)).1 = 2 ∨
      4 ≤ (crRefl (2 * j)).1 := by
    unfold crRefl; split_ifs <;> simp only <;> omega
  have hσ : (crRefl (2 * j)).2.1 = 1 ∨ (crRefl (2 * j)).2.1 = -1 := by
    unfold crRefl; split_ifs <;> simp
  have hσa : |((crRefl (2 * j)).2.1 : ℝ)| = 1 := by rcases hσ with h | h <;> simp [h]
  rw [show ((2 * j : ℕ) : ℝ) * Real.pi / 128 = Real.pi * (j / 64) by push_cast; ring] at hS
  obtain ⟨b1, b2⟩ := sin_bounds (k := (crRefl (2 * j)).1) (by omega)
  have b0 : 0 ≤ Real.sin ((crRefl (2 * j)).1 * Real.pi / 128) := le_trans (by positivity) b1
  have ha : |Real.sin (Real.pi * (j / 64))| = Real.sin ((crRefl (2 * j)).1 * Real.pi / 128) := by
    rw [hS, abs_mul, hσa, one_mul, abs_of_nonneg b0]
  rcases hkk with ⟨h, h'⟩ | h | h
  · left
    refine ⟨(j / 64 : ℕ), by omega, ?_⟩
    rw [hS, h]; simp
  · right; left
    have c1 : 4906 * 2 ^ 80 ≤ sinLo.getD 2 0 * 100000 := by decide +kernel
    have c2 : sinHi.getD 2 0 * 100000 ≤ 4907 * 2 ^ 80 := by decide +kernel
    have c1' := (Nat.cast_le (α := ℝ)).2 c1
    have c2' := (Nat.cast_le (α := ℝ)).2 c2
    push_cast at c1' c2'
    rw [ha]
    rw [h] at b1 b2 ⊢
    rw [div_le_iff₀ (by positivity)] at b1
    rw [le_div_iff₀ (by positivity)] at b2
    constructor <;> linarith only [b1, b2, c1', c2']
  · right; right
    have b : ∀ k < 65, 4 ≤ k → 98 * 2 ^ 80 ≤ sinLo.getD k 0 * 1000 := by decide +kernel
    have b' := (Nat.cast_le (α := ℝ)).2 (b _ (by omega) h)
    push_cast at b'
    rw [ha]
    refine le_trans ?_ b1
    rw [le_div_iff₀ (by positivity)]
    linarith only [b']

end Mathri.Sin.Row
