/-
The scalar `sinf` and `cosf` at `p12`, for `2^-12 ≤ |x| < 2^7`: the program of `p0`
(`Mathri.Sin.F32.P0.RowFn`) with the quadratic of the row, `c0 + r·(c1 + r·c2)`, in two FMAs. The
truncation leaves `|S|·φ⁴/24 + |Cφ|·φ²/6`, below `1.04e-4` of the sine: about 1750 ulp of the 4096. Any
other input goes to the slow path of `p0`. No axiom.
-/
module

public import Mathri.Sin.F32.P0.RowFn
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

/-! ## The program (`c`: the cosine) -/

/-- The kernel at the row that starts at the entry `i8`. -/
def kqd (i8 : BitVec 32) (r : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.fma (cf i8 2#32) r (cf i8 1#32)) r (cf i8 0#32)

/-- The kernel, with the row's first entry at variable 0 and `r` at variable 1. -/
def kqdIR {Γ : List Ty} : Exp (.u32 :: .f64 :: Γ) .f64 :=
  .fma64 (.fma64 (cfIR (v# 0) 2#32) (v# 1) (cfIR (v# 0) 1#32)) (v# 1) (cfIR (v# 0) 0#32)

theorem kqdIR_eval {Γ : List Ty} (pool : Nat → Binary32) (i8 : BitVec 32) (r : Binary64)
    (ρ : Env Γ) : kqdIR.evalP pool (.cons i8 (.cons r ρ)) = kqd i8 r := rfl

/-- The fast path. -/
def sc2F (c : Bool) (x : Binary32) : Binary32 := rndF (kqd (scI c x) (redR1 (scC c) x))

/-- The whole function in round-to-nearest, with `g` as its slow path. -/
def sc2Fn (c : Bool) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if inRange7 x then sc2F c x else g x

/-- The program in round-to-nearest. -/
def sc2IR (c : Bool) (g : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .ite (.expect (inRange7IR (v# 0)) true)
    (.let_ (.fma (v# 0) (.f32 0x3ea2f983) (.f32 (scC c)))
    (.let_ (red1IR (scC c))
    (.let_ (.shl (.and (.bits (v# 1)) (.word 127#32)) 3)
    (.rnd kqdIR))))
    (g.cold cold (v# 0))

theorem sc2IR_eval (c : Bool) (g : Fn1) (cold : String) (x : Binary32) :
    (sc2IR c g cold).eval (.cons x .nil) = sc2Fn c g.run x := by
  unfold Exp.eval sc2IR sc2Fn
  simp only [Exp.evalP, Env.get, kqdIR_eval, inRange7IR, red1IR]
  rfl

/-! ## The error -/

/-- The quadratic with exact coefficients against `f = sin(θ + φ)`. -/
private theorem trunc_quad {S C φ f : ℝ} (hφ : |φ| ≤ 0.024593) (hSf : |S| ≤ 2.02 * f)
    (hCf : |C * φ| ≤ 1.02 * f) :
    |(S * (1 - φ ^ 2 / 2) + C * φ) - (S * Real.cos φ + C * Real.sin φ)| ≤ 1.03e-4 * f := by
  have hf : 0 ≤ f := by linarith only [hSf, abs_nonneg S]
  have h2 : |φ| ^ 2 ≤ 6.0482e-4 := (pow_le_pow_left₀ (abs_nonneg φ) hφ 2).trans (by norm_num)
  have h4 : |φ| ^ 4 ≤ 3.6581e-7 := (pow_le_pow_left₀ (abs_nonneg φ) hφ 4).trans (by norm_num)
  have hc := Mathri.Real.abs_cos_sub_taylor_le φ 3
  have hs := Mathri.Real.abs_sin_sub_taylor_le φ 2
  simp only [← FloatLib.Numerics.Enclosure.cast_cosCoefficient] at hc
  simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient] at hs
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.cosCoefficient, Nat.factorial] at hc
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial] at hs
  have e1 : |S| * |Real.cos φ - (1 - φ ^ 2 / 2)| ≤ 2.02 * f * 1.525e-8 := by
    refine mul_le_mul hSf (le_trans (le_of_eq_of_le ?_ hc) (by linarith only [h4]))
      (abs_nonneg _) (by positivity)
    congr 1; ring
  have e2 : |C| * |Real.sin φ - φ| ≤ 1.02 * f * 1.00804e-4 := by
    calc _ ≤ |C| * (|φ| ^ 3 / 6) := mul_le_mul_of_nonneg_left hs (abs_nonneg _)
      _ = |C * φ| * (|φ| ^ 2 / 6) := by rw [abs_mul]; ring
      _ ≤ _ := mul_le_mul hCf (by linarith only [h2]) (by positivity) (by positivity)
  have e3 := abs_add_le (S * ((1 - φ ^ 2 / 2) - Real.cos φ)) (C * (φ - Real.sin φ))
  rw [abs_mul, abs_mul, abs_sub_comm _ (Real.cos φ), abs_sub_comm φ] at e3
  refine le_trans (le_of_eq_of_le ?_ e3) (by linarith only [e1, e2, hf])
  congr 1; ring

/-- **The kernel**: finite, and within `1.04e-4` relative (and `20η`) of `sin(π(j/64 + r))`. -/
theorem kqd_err {i8 : BitVec 32} {j : ℕ} (hi8 : i8.toNat = 8 * j) (hj : j < 128) {r : Binary64}
    (hr : Fin64 r) (hrb : |val r| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16) :
    Fin64 (kqd i8 r) ∧ |val (kqd i8 r) - Real.sin (Real.pi * (j / 64 + val r))| ≤
      1.04e-4 * |Real.sin (Real.pi * (j / 64 + val r))| + 20 * η := by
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
  have hφ := phi_le hrb
  have h1 := Real.sin_sq_add_cos_sq (Real.pi * (j / 64))
  obtain ⟨hSf, hCf⟩ := parts_le h1 hS hφ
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
  have t1 : |Real.pi * C * R| ≤ 1.02 * f := by
    rwa [show Real.pi * C * R = C * (Real.pi * R) by ring]
  have t2 : |-(Real.pi ^ 2 / 2 * S)| ≤ 10 * f := by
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
  have T2 : |-(Real.pi ^ 2 / 2 * S) * R| ≤ 0.1 * f := by
    rw [abs_mul]
    linarith only [mul_le_mul_of_nonneg_right t2 hR0, r1 hf0]
  have k22 := scale k2
  have T22 : |-(Real.pi ^ 2 / 2 * S) * R * R| ≤ 0.001 * f := by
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
  have k22' : |c2 * R * R - -(Real.pi ^ 2 / 2 * S) * R * R| ≤ 1 / 2 ^ 52 * (0.001 * f) := by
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

/-- **The fast path** is within `2^12` ulp. -/
theorem sc2F_spec {c : Bool} {x : Binary32} (h : inRange7 x = true) :
    F32.Fin32 (sc2F c x) ∧
      |F32.val (sc2F c x) - scR c (F32.val x)| ≤ 2 ^ (12 : ℤ) * F32.ulp (scR c (F32.val x)) := by
  obtain ⟨-, hlo, hhi⟩ := inRange7_spec h
  obtain ⟨j, ρ, hj128, hi, hR, hRb, hρ', hV, hLip, hRρ, hcl⟩ := red1_row (c := c) h
  obtain ⟨kf, ke⟩ := kqd_err hi hj128 hR hRb
  have hφρ := phi_le_sin hj128 (hρ'.trans (by norm_num))
  rw [hV] at hφρ
  have hp0 := Real.pi_pos
  have hp := Real.pi_lt_d4
  have hη : 20 * η ≤ 1 / 2 ^ 190 := by have := η_le; linarith only [this]
  have hφ : Real.pi * |ρ| ≤ 0.0246 := by
    exact (mul_le_mul hp.le hρ' (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hC := Real.abs_cos_le_one (Real.pi * (j / 64))
  have hd := mul_le_mul_of_nonneg_left hRρ hp0.le
  have hπX := mul_le_mul_of_nonneg_right hp.le (abs_nonneg (F32.val x))
  have hV0 := abs_nonneg (scR c (F32.val x))
  have hrel : Real.pi * |val (redR1 (scC c) x) - ρ| ≤ 1e-7 * |scR c (F32.val x)| ∧
      1 / 2 ^ 60 ≤ |scR c (F32.val x)| := by
    have hl : 0.98 * |Real.sin (Real.pi * (j / 64))| - 0.0246 ≤ |scR c (F32.val x)| := by
      have a := Real.abs_sin_sub_sin_le (Real.pi * (j / 64)) (Real.pi * (j / 64 + ρ))
      rw [hV, show Real.pi * (j / 64) - Real.pi * (j / 64 + ρ) = -(Real.pi * ρ) by ring, abs_neg,
        abs_mul, abs_of_pos hp0] at a
      have b := abs_sub_abs_le_abs_sub (Real.sin (Real.pi * (j / 64))) (scR c (F32.val x))
      linarith only [a, b, hφ, abs_nonneg (Real.sin (Real.pi * (j / 64)))]
    rcases hcl with ⟨-, hX⟩ | ⟨hS, -⟩ | hS
    · have a := mul_le_mul_of_nonneg_left hX hp0.le
      have b : 3 * |ρ| ≤ Real.pi * |ρ| :=
        mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg _)
      constructor <;> linarith only [a, b, hd, hφρ, hX, hlo]
    · constructor <;> linarith only [hl, hS, hd, hφ, hπX, hhi]
    · constructor <;> linarith only [hl, hS, hd, hφ, hπX, hhi]
  obtain ⟨hr1, hr2⟩ := hrel
  have h1 : |scR c (F32.val x)| ≤ 1 := by
    cases c
    exacts [Real.abs_sin_le_one _, Real.abs_cos_le_one _]
  have t := abs_sub_le (val (kqd (scI c x) (redR1 (scC c) x)))
    (Real.sin (Real.pi * (j / 64 + val (redR1 (scC c) x)))) (scR c (F32.val x))
  have w := abs_sub_abs_le_abs_sub (Real.sin (Real.pi * (j / 64 + val (redR1 (scC c) x))))
    (scR c (F32.val x))
  have a := abs_sub_abs_le_abs_sub (val (kqd (scI c x) (redR1 (scC c) x))) (scR c (F32.val x))
  have hy : |val (kqd (scI c x) (redR1 (scC c) x)) - scR c (F32.val x)| ≤
      1.05e-4 * |scR c (F32.val x)| := by
    linarith only [t, w, ke, hLip, hr1, hr2, hη, hV0]
  have hv : |val (kqd (scI c x) (redR1 (scC c) x))| ≤ 2 ^ (127 : ℤ) := by
    refine le_trans ?_ (by norm_num : (3 : ℝ) ≤ 2 ^ (127 : ℤ))
    linarith only [a, hy, h1]
  obtain ⟨f, v⟩ := rnd_spec kf hv
  refine ⟨f, ulp_of_rel ?_⟩
  have hre := F32.round_err (val (kqd (scI c x) (redR1 (scC c) x)))
  rw [← v] at hre
  have t' := abs_sub_le (F32.val (sc2F c x)) (val (kqd (scI c x) (redR1 (scC c) x)))
    (scR c (F32.val x))
  have hu : F32.u = 1 / 2 ^ 24 := by norm_num
  have hη' : F32.η ≤ 1 / 2 ^ 149 := by norm_num
  rw [hu] at hre
  change |F32.val (sc2F c x) - _| ≤ _ at hre
  rw [show (2 : ℝ) ^ ((12 : ℤ) - 24) = 1 / 2 ^ 12 by norm_num]
  linarith only [hre, hη', t', hy, a, hr2, hV0]

/-! ## The promises -/

private theorem range_not_nan {x : Binary32} (hx : ¬ F32.Fin32 x) : inRange7 x = false :=
  Bool.eq_false_iff.2 fun h => hx (inRange7_spec h).1

/-- **`sinf`**, on a slow path at least as accurate. -/
theorem sc2Fn_sin {g : Binary32 → Binary32} (hg : Mathri.Sin.SinSpecFull g 12) :
    Mathri.Sin.SinSpecFull (sc2Fn false g) 12 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> unfold sc2Fn
  · split_ifs with h
    · exact sc2F_spec (c := false) h
    · exact hg.1 x hx
  · rw [range_not_nan hx]; exact hg.2.1 x hx
  · split_ifs with h
    · have := (inRange7_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this
    · exact hg.2.2 x hx h0

/-- **`cosf`**, on a slow path at least as accurate. -/
theorem sc2Fn_cos {g : Binary32 → Binary32} (hg : Mathri.Cos.CosSpecFull g 12) :
    Mathri.Cos.CosSpecFull (sc2Fn true g) 12 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> unfold sc2Fn
  · split_ifs with h
    · exact sc2F_spec (c := true) h
    · exact hg.1 x hx
  · rw [range_not_nan hx]; exact hg.2 x hx

end Mathri.Sin.Row
