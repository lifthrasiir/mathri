/-
The quadratic of the rows, `c0 + r·(c1 + r·c2)`, for the scalar `sinf` and `cosf` at `p12`, in the shell of
`Mathri.Sin.F32.RowShell`. The truncation leaves `|S|·φ⁴/24 + |Cφ|·φ²/6`, below `1.3e-4` of the sine: 2200 ulp
of the 4096 (`kqd_ok`). No axiom.
-/
module

public import Mathri.Sin.F32.RowShell
import Mathri.Sin.F32.P0.Row
import Mathri.Sin.F32.CR.RowEnt
import Mathri.Sin.F32.CR.RowKernel
import Mathri.Sin.F32.Fn
import Mathri.F64.Err
import Mathri.F32.EFT
import Mathri.Real.PiBounds
import Mathri.Real.SinTaylor
import Mathri.Real.CosTaylor

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program -/

/-- The kernel at the row that starts at the entry `i8`. -/
def kqd (i8 : BitVec 32) (r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.fma (cf i8 2#32) r (cf i8 1#32)) r (cf i8 0#32)

/-- The kernel, with the row's first entry at variable 0 and `r` at variable 1. -/
def kqdIR {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .fma64 (.fma64 (cfIR (v# 0) 2#32) (v# 1) (cfIR (v# 0) 1#32)) (v# 1) (cfIR (v# 0) 0#32)

theorem kqdIR_eval {Γ : List Ty} (pool : Nat → Binary32) (i8 : BitVec 32) (r : Binary64)
    (ρ : Env Γ) : kqdIR.evalP pool (.cons i8 (.cons r ρ)) = kqd i8 r := rfl

/-! ## The error -/

/-- The quadratic with exact coefficients against `f = sin(θ + φ)`. -/
private theorem trunc_quad {S C φ f : ℝ} (hφ : |φ| ≤ 0.02599) (hSf : |S| ≤ 2.2 * f)
    (hCf : |C * φ| ≤ 1.15 * f) :
    |(S * (1 - φ ^ 2 / 2) + C * φ) - (S * Real.cos φ + C * Real.sin φ)| ≤ 1.296e-4 * f := by
  have hf : 0 ≤ f := by linarith only [hSf, abs_nonneg S]
  have h2 : |φ| ^ 2 ≤ 6.755e-4 := (pow_le_pow_left₀ (abs_nonneg φ) hφ 2).trans (by norm_num)
  have h4 : |φ| ^ 4 ≤ 4.5629e-7 := (pow_le_pow_left₀ (abs_nonneg φ) hφ 4).trans (by norm_num)
  have hc := Mathri.Real.abs_cos_sub_taylor_le φ 3
  have hs := Mathri.Real.abs_sin_sub_taylor_le φ 2
  simp only [← FloatLib.Numerics.Enclosure.cast_cosCoefficient] at hc
  simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient] at hs
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.cosCoefficient, Nat.factorial] at hc
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial] at hs
  have e1 : |S| * |Real.cos φ - (1 - φ ^ 2 / 2)| ≤ 2.2 * f * 1.902e-8 := by
    refine mul_le_mul hSf (le_trans (le_of_eq_of_le ?_ hc) (by linarith only [h4]))
      (abs_nonneg _) (by positivity)
    congr 1; ring
  have e2 : |C| * |Real.sin φ - φ| ≤ 1.15 * f * 1.12584e-4 := by
    calc _ ≤ |C| * (|φ| ^ 3 / 6) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ = |C * φ| * (|φ| ^ 2 / 6) := by rw [abs_mul]; ring
      _ ≤ _ := mul_le_mul hCf (by linarith only [h2]) (by positivity) (by positivity)
  have e3 := abs_add_le (S * ((1 - φ ^ 2 / 2) - Real.cos φ)) (C * (φ - Real.sin φ))
  rw [abs_mul, abs_mul, abs_sub_comm _ (Real.cos φ), abs_sub_comm φ] at e3
  refine le_trans (le_of_eq_of_le ?_ e3) (by linarith only [e1, e2, hf])
  congr 1; ring

/-- **The kernel**: finite, and within `1.3e-4` relative (and `20η`) of `sin(π(j/64 + r))`. -/
theorem kqd_err {i8 : BitVec 32} {j : ℕ} (hi8 : i8.toNat = 8 * j) (hj : j < 128) {r : Binary64}
    (hr : Fin64 r) (hrb : |val r| ≤ 1 / 2 ^ 7 + 1 / 2184) :
    Fin64 (kqd i8 r) ∧ |val (kqd i8 r) - Real.sin (Real.pi * (j / 64 + val r))| ≤
      1.3e-4 * |Real.sin (Real.pi * (j / 64 + val r))| + 20 * η := by
  obtain ⟨hS, hT⟩ := row_spec hj
  have hc : ∀ (b : BitVec 32) (i : ℕ), b.toNat = i → i < 8 → Fin64 (cf i8 b) ∧
      |val (cf i8 b)| ≤ 2 ^ 10 ∧ |val (cf i8 b) -
        coef (Real.sin (Real.pi * (j / 64))) (Real.cos (Real.pi * (j / 64))) i| ≤
          1 / 2 ^ 52 * |coef (Real.sin (Real.pi * (j / 64))) (Real.cos (Real.pi * (j / 64))) i| := by
    intro b i hb hi
    obtain ⟨f, e⟩ := hT i hi
    rw [cf_eq hi8 hb hj hi]
    have m := coef_le (Real.pi * (j / 64)) hi
    have hε : ((εc : ℚ) : ℝ) ≤ 1 / 2 ^ 52 := by norm_num [εc]
    have e' := e.trans (mul_le_mul_of_nonneg_right hε (abs_nonneg _))
    refine ⟨f, ?_, e'⟩
    have a := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.ofNatBits
      (TS.getD (8 * j + i) 0).toNat : Binary64)) (coef (Real.sin (Real.pi * (j / 64)))
        (Real.cos (Real.pi * (j / 64))) i)
    linarith only [a, e', m]
  obtain ⟨f0, m0, v0⟩ := hc 0#32 0 rfl (by norm_num)
  obtain ⟨f1, m1, v1⟩ := hc 1#32 1 rfl (by norm_num)
  obtain ⟨f2, m2, v2⟩ := hc 2#32 2 rfl (by norm_num)
  have hr1 : |val r| ≤ 1 / 100 := hrb.trans (by norm_num)
  have hr1' : |val r| ≤ 1 := hr1.trans (by norm_num)
  obtain ⟨g12, n12, e12⟩ := fma_step f2 hr f1 (k := 10) (by norm_num) m2 hr1' m1
  obtain ⟨gy, -, ey⟩ := fma_step g12 hr f0 (k := 12) (by norm_num) n12 hr1' (m0.trans (by norm_num))
  refine ⟨gy, ?_⟩
  have hφ := phi_le15 hrb
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * (j / 64))
  obtain ⟨hSf, hCf⟩ := parts_le15 h1 hS hφ
  have hQ := trunc_quad hφ hSf hCf
  rw [mul_add, Real.sin_add]
  change |val (kqd i8 r) - (val _ * val r + val _)| ≤ _ at ey
  generalize val (kqd i8 r) = y at *
  generalize val (ExecFloat.Binary.fma (cf i8 2#32) r (cf i8 1#32)) = p at *
  generalize val (cf i8 0#32) = c0 at *
  generalize val (cf i8 1#32) = c1 at *
  generalize val (cf i8 2#32) = c2 at *
  generalize val r = R at *
  generalize Real.sin (Real.pi * (j / 64)) = S at *
  generalize Real.cos (Real.pi * (j / 64)) = C at *
  set f := |S * Real.cos (Real.pi * R) + C * Real.sin (Real.pi * R)|
  have hf0 : 0 ≤ f := abs_nonneg _
  have hη0 : 0 ≤ η := by positivity
  simp only [coef] at v0 v1 v2
  have hp0 := Real.pi_pos
  have hp2 := pi_sq_le
  -- the three terms of the quadratic, each against `f`
  have t1 : |Real.pi * C * R| ≤ 1.15 * f := by
    rwa [show Real.pi * C * R = C * (Real.pi * R) by ring]
  have t2 : |-(Real.pi ^ 2 / 2 * S)| ≤ 11 * f := by
    rw [abs_neg, abs_mul, abs_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_right (by linarith only [hp2] : Real.pi ^ 2 / 2 ≤ 4.94) (abs_nonneg S)
    linarith only [this, hSf, hf0]
  have scale : ∀ {a b e : ℝ}, |a - b| ≤ e * |b| → |a * R - b * R| ≤ e * |b * R| := by
    intro a b e h
    rw [← sub_mul, abs_mul, abs_mul, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have hR0 := abs_nonneg R
  have r1 : ∀ {z : ℝ}, 0 ≤ z → z * |R| ≤ z * (1 / 100) := fun h => mul_le_mul_of_nonneg_left hr1 h
  -- `c2·r`, `c1·r`, `p·r` and the sum
  have k2 := scale v2
  have k1 := scale v1
  have T2 : |-(Real.pi ^ 2 / 2 * S) * R| ≤ 0.11 * f := by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_right t2 hR0, r1 hf0]
  have k22 := scale k2
  have T22 : |-(Real.pi ^ 2 / 2 * S) * R * R| ≤ 0.0011 * f := by
    rw [abs_mul (_ * R)]
    linarith only [mul_le_mul_of_nonneg_right T2 hR0, r1 hf0]
  have k12 : |p * R - (c2 * R + c1) * R| ≤ 1 / 2 ^ 53 * |(c2 * R + c1) * R| + η * |R| := by
    rw [← sub_mul, abs_mul, abs_mul (c2 * R + c1)]
    linarith only [mul_le_mul_of_nonneg_right e12 hR0]
  have w1 := abs_add_le (c2 * R * R) (c1 * R)
  have e : |(c2 * R + c1) * R| ≤ |c2 * R * R| + |c1 * R| := by
    rw [show (c2 * R + c1) * R = c2 * R * R + c1 * R by ring]; exact w1
  have a1 := abs_sub_abs_le_abs_sub (c1 * R) (Real.pi * C * R)
  have a2 := abs_sub_abs_le_abs_sub (c2 * R * R) (-(Real.pi ^ 2 / 2 * S) * R * R)
  have a0 := abs_sub_abs_le_abs_sub c0 S
  have k22' : |c2 * R * R - -(Real.pi ^ 2 / 2 * S) * R * R| ≤ 1 / 2 ^ 52 * (0.0011 * f) := by
    linarith only [k22, T22]
  have hηR := r1 hη0
  have d1 : |p * R - (-(Real.pi ^ 2 / 2 * S) * R * R + Real.pi * C * R)| ≤ 1 / 2 ^ 49 * f + η := by
    have q1 := abs_sub_le (p * R) ((c2 * R + c1) * R) (-(Real.pi ^ 2 / 2 * S) * R * R + Real.pi * C * R)
    have q2 := abs_add_le (c2 * R * R - -(Real.pi ^ 2 / 2 * S) * R * R) (c1 * R - Real.pi * C * R)
    rw [show c2 * R * R - -(Real.pi ^ 2 / 2 * S) * R * R + (c1 * R - Real.pi * C * R) =
      (c2 * R + c1) * R - (-(Real.pi ^ 2 / 2 * S) * R * R + Real.pi * C * R) by ring] at q2
    linarith only [q1, q2, k12, k22', k1, e, a1, a2, t1, T22, hf0, hηR, hη0]
  have hsum := abs_add_le (p * R) c0
  have b1 := abs_sub_abs_le_abs_sub (p * R) (-(Real.pi ^ 2 / 2 * S) * R * R + Real.pi * C * R)
  have b2 := abs_add_le (-(Real.pi ^ 2 / 2 * S) * R * R) (Real.pi * C * R)
  have z1 := abs_sub_le y (p * R + c0) (S * (1 - (Real.pi * R) ^ 2 / 2) + C * (Real.pi * R))
  have z2 := abs_add_le (p * R - (-(Real.pi ^ 2 / 2 * S) * R * R + Real.pi * C * R)) (c0 - S)
  rw [show p * R - (-(Real.pi ^ 2 / 2 * S) * R * R + Real.pi * C * R) + (c0 - S) =
    p * R + c0 - (S * (1 - (Real.pi * R) ^ 2 / 2) + C * (Real.pi * R)) by ring] at z2
  have z3 := abs_sub_le y (S * (1 - (Real.pi * R) ^ 2 / 2) + C * (Real.pi * R))
    (S * Real.cos (Real.pi * R) + C * Real.sin (Real.pi * R))
  linarith only [z1, z2, z3, ey, hQ, d1, v0, hsum, b1, b2, a0, t1, T22, hSf, hf0, hη0]

/-- **The quadratic** is within `2^12` ulp. -/
theorem kqd_ok : RowKerOK kqd 12 := by
  intro i j R ρ V hj hi hR hRb _ _ hWV hl h1
  obtain ⟨kf, ke⟩ := kqd_err hi hj hR (hRb.trans (by norm_num))
  have hη : 20 * η ≤ 1 / 2 ^ 190 := by have := η_le; linarith only [this]
  have t := abs_sub_le (val (kqd i R)) (Real.sin (Real.pi * (j / 64 + val R))) V
  have w := abs_sub_abs_le_abs_sub (Real.sin (Real.pi * (j / 64 + val R))) V
  have a := abs_sub_abs_le_abs_sub (val (kqd i R)) V
  have hy : |val (kqd i R) - V| ≤ 1.31e-4 * |V| := by linarith only [t, w, ke, hWV, hl, hη]
  have hv : |val (kqd i R)| ≤ 2 ^ (127 : ℤ) := by
    refine le_trans ?_ (by norm_num : (3 : ℝ) ≤ 2 ^ (127 : ℤ))
    linarith only [a, hy, h1]
  obtain ⟨f, v⟩ := rnd_spec kf hv
  refine ⟨f, ulp_of_rel ?_⟩
  have hre := F32.round_err (val (kqd i R))
  rw [← v] at hre
  have t' := abs_sub_le (F32.val (rndF (kqd i R))) (val (kqd i R)) V
  have hu : F32.u = 1 / 2 ^ 24 := by norm_num
  have hη' : F32.η ≤ 1 / 2 ^ 149 := by norm_num
  rw [hu] at hre
  rw [show (2 : ℝ) ^ (((12 : ℕ) : ℤ) - 24) = 1 / 2 ^ 12 by norm_num]
  linarith only [hre, hη', t', hy, a, hl]

end Mathri.Sin.Row
