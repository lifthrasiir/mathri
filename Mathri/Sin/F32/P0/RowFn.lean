/-
The scalar `sinf` and `cosf` at `p0` and below, for `2^-12 ≤ |x| < 2^7`:

    kf = fma(x, RN32(1/π), C)                -- as in `mathri_sinf_cr` (`Mathri.Sin.F32.CR.RowFn`)
    r  = fma(x, RN64(1/π), (double)(C - kf))  -- one FMA (`Mathri.Sin.Row.red1_err`)
    (float)kcub(bits(kf) mod 128, r)         -- the cubic of the row (`Mathri.Sin.Row.kcub`)

The reduction leaves `1.97e-17·|x|`. Next to a multiple of `π`, where the result is small, that is up
to 0.41 ulp of it (`Mathri.F32.half_pi_dist`), and the kernel's truncation is small there; elsewhere
it is nothing, and the truncation is up to 0.41 ulp. Either is below half an ulp, so the result is
faithful (`sc1F_faithful`), with no axiom.

Everything else runs another program `g`: `scSlow`, the row kernel of `_cr` up to `2^10` and the binary32
program of `mathri_sinf_p0` beyond.
-/
module

public import Mathri.Sin.F32.CR.RowFn
public import Mathri.Sin.F32.P0.Row
import Mathri.F32.HalfPiDist
import Mathri.F32.EFT
import Mathri.F32.LastRnd
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F64.Err
import Mathri.Real.PiBounds
import Mathri.Real.SinTaylor
import Mathri.Sin.F32.CR.RowKernel

@[expose] public section

namespace Mathri.Sin.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-! ## The program (`c`: the cosine) -/

/-- The fast path. -/
def sc1F (c : Bool) (x : Binary32) : Binary32 := rndF (kcub (scI c x) (redR1 (scC c) x))

/-- `2^-12 ≤ |x| < 2^7`, on the word. -/
def inRange7 (x : Binary32) : Bool :=
  ((BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffff#32) - 0x39800000#32).ult 0x09800000#32

/-- The whole function in round-to-nearest, with `g` as its slow path. -/
def sc1Fn (c : Bool) (g : Binary32 → Binary32) (x : Binary32) : Binary32 :=
  if inRange7 x then sc1F c x else g x

/-- `inRange7` of variable `x`. -/
def inRange7IR {Γ : List Ty} (x : Exp Γ .f32) : Exp Γ .bool :=
  .ult (.isub (.and (.bits x) (.word 0x7fffffff#32)) (.word 0x39800000#32)) (.word 0x09800000#32)

/-- `redR1` in the context `[kf, x]`. -/
def red1IR {Γ : List Ty} (w : Nat) : Exp (.f32 :: .f32 :: Γ) .f64 :=
  .fma64 (.ext (v# 1)) (.f64 0x3fd45f306dc9c883) (.ext (.sub (.f32 w) (v# 0)))

/-- The program in round-to-nearest. -/
def sc1IR (c : Bool) (g : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .ite (.expect (inRange7IR (v# 0)) true)
    (.let_ (.fma (v# 0) (.f32 0x3ea2f983) (.f32 (scC c)))
    (.let_ (red1IR (scC c))
    (.let_ (.shl (.and (.bits (v# 1)) (.word 127#32)) 3)
    (.rnd kcubIR))))
    (g.cold cold (v# 0))

theorem sc1IR_eval (c : Bool) (g : Fn1) (cold : String) (x : Binary32) :
    (sc1IR c g cold).eval (.cons x .nil) = sc1Fn c g.run x := by
  unfold Exp.eval sc1IR sc1Fn
  simp only [Exp.evalP, Env.get, kcubIR_eval, inRange7IR, red1IR]
  rfl

/-- The slow path: the row kernel of `_cr` for `2^-12 ≤ |x| < 2^10`, `g` elsewhere. -/
def scSlow (c : Bool) (g : Fn1) (name cold : String) : Fn1 := ⟨name, scIR c g cold⟩

theorem scSlow_run (c : Bool) (g : Fn1) (name cold : String) :
    (scSlow c g name cold).run = scFn c g.run := funext fun x => scIR_eval c g cold x

/-! ## The value -/

theorem inRange7_spec {x : Binary32} (h : inRange7 x = true) :
    F32.Fin32 x ∧ 1 / 4096 ≤ |F32.val x| ∧ |F32.val x| < 128 := by
  have hw := F32.bits32_lt x
  have h' : (ExecFloat.Binary.toNatBits x % 2 ^ 31 + (2 ^ 32 - 0x39800000)) % 2 ^ 32 < 0x09800000 := by
    unfold inRange7 at h
    have e : (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
    rw [BitVec.ult, decide_eq_true_eq, BitVec.toNat_sub, BitVec.toNat_and, e, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at h
    simpa [Nat.add_comm] using h
  have h1 : 0x39800000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 31 := by omega
  have h2 : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x43000000 := by omega
  have hx : F32.Fin32 x := F32.fin_of_magword (by omega)
  have a := F32.word_cmp32 hx (c := 0x39800000) (by norm_num)
  have b := F32.word_cmp32 hx (c := 0x43000000) (by norm_num)
  have e1 : F32.wordAbs32 0x39800000 = 1 / 4096 := by norm_num [F32.wordAbs32]
  have e2 : F32.wordAbs32 0x43000000 = 128 := by norm_num [F32.wordAbs32]
  rw [e1] at a; rw [e2] at b
  refine ⟨hx, ?_, b.1 h2⟩
  rcases h1.lt_or_eq with h | h
  · exact (a.2.2 h).le
  · exact (a.2.1 h.symm).ge

/-- `|sin φ|` from below for a small `φ`. -/
theorem sin_ge {φ : ℝ} (hφ : |φ| ≤ 0.0246) : 0.9998 * |φ| ≤ |Real.sin φ| := by
  have h := Mathri.Real.abs_sin_sub_taylor_le φ 2
  simp only [← FloatLib.Numerics.Enclosure.cast_sinCoefficient] at h
  simp [Finset.sum_range_succ, FloatLib.Numerics.Enclosure.sinCoefficient, Nat.factorial] at h
  have h2 : |φ| ^ 2 ≤ 0.00061 := (pow_le_pow_left₀ (abs_nonneg _) hφ 2).trans (by norm_num)
  have h3 : |φ| ^ 3 ≤ 0.00061 * |φ| := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
  have h4 := abs_sub_abs_le_abs_sub φ (Real.sin φ)
  rw [abs_sub_comm φ] at h4
  linarith only [h, h3, h4, abs_nonneg φ]

/-- `|S·cos φ + C·sin φ|` from below. -/
private theorem val_ge {S C φ : ℝ} (hC : |C| ≤ 1) (hφ : |φ| ≤ 0.0246) :
    0.9996 * |S| - |φ| ≤ |S * Real.cos φ + C * Real.sin φ| := by
  have hc := Real.one_sub_sq_div_two_le_cos (x := φ)
  have h2 : φ ^ 2 ≤ 0.00061 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hφ 2).trans (by norm_num)
  have hc0 : 0 < Real.cos φ := by linarith only [hc, h2]
  have a : 0.9996 * |S| ≤ |S * Real.cos φ| := by
    rw [abs_mul, abs_of_pos hc0, mul_comm |S|]
    exact mul_le_mul_of_nonneg_right (by linarith only [hc, h2]) (abs_nonneg _)
  have b : |C * Real.sin φ| ≤ |φ| := by
    rw [abs_mul]
    exact (mul_le_mul hC Real.abs_sin_le_abs (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have c := abs_sub_abs_le_abs_sub (S * Real.cos φ) (-(C * Real.sin φ))
  rw [abs_neg, sub_neg_eq_add] at c
  linarith only [a, b, c]

/-- The errors added up: `V` the function, `W` the sine at the rounded `R`, `y` the kernel's value. -/
private theorem budget1 {y W V S C ρ R X e : ℝ} (hC : |C| ≤ 1) (hV : V = S * Real.cos (Real.pi * ρ) +
      C * Real.sin (Real.pi * ρ)) (hS0 : S = 0 → |C| = 1)
    (h1 : |y - W| ≤ 1 / 2 ^ 49 * |W| + e + 1.525e-8 * |S| + 3.05e-9 * |C * (Real.pi * R)|)
    (h2 : |W - V| ≤ Real.pi * |R - ρ|) (h3 : |R - ρ| ≤ 1 / 2 ^ 53 * |ρ| + 1.97e-17 * |X|)
    (hρ : |ρ| ≤ 1 / 2 ^ 7 + 1 / 70000) (hX : 1 / 4096 ≤ |X|) (hX' : |X| < 128) (he : e ≤ 1 / 2 ^ 190)
    (hS : (S = 0 ∧ |X| ≤ 1.25e9 * |ρ|) ∨ (0.04906 ≤ |S| ∧ |S| ≤ 0.04907) ∨ 0.098 ≤ |S|) :
    |y - V| ≤ F32.ulp V / 2 := by
  have hp0 := Real.pi_pos
  have hp := Real.pi_lt_d4
  have hφ : |Real.pi * ρ| ≤ 0.02459 := by
    rw [abs_mul, abs_of_pos hp0]
    exact (mul_le_mul hp.le hρ (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hπd : Real.pi * |R - ρ| ≤ 1 / 2 ^ 53 * |Real.pi * ρ| + 1.97e-17 * (Real.pi * |X|) := by
    rw [abs_mul, abs_of_pos hp0]
    linarith only [mul_le_mul_of_nonneg_left h3 hp0.le]
  have hR : |C * (Real.pi * R)| ≤ |Real.pi * ρ| + Real.pi * |R - ρ| := by
    have a : |Real.pi * R| ≤ |Real.pi * ρ| + Real.pi * |R - ρ| := by
      have := abs_add_le (Real.pi * ρ) (Real.pi * (R - ρ))
      rwa [← mul_add, add_sub_cancel, abs_mul Real.pi (R - ρ), abs_of_pos hp0] at this
    rw [abs_mul]
    exact (mul_le_mul hC a (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have t := abs_sub_le y W V
  have w := abs_sub_abs_le_abs_sub W V
  have hπX : Real.pi * |X| ≤ 403 := by
    refine (mul_le_mul hp.le hX'.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hV0 := abs_nonneg V
  rcases hS with ⟨hS, hd⟩ | ⟨hS, hS'⟩ | hS
  · refine le_trans ?_ (F32.half_ulp_rel V)
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    have hVa : 0.9998 * |Real.pi * ρ| ≤ |V| := by
      rw [hV, hS, zero_mul, zero_add, abs_mul C, hS0 hS, one_mul]
      exact sin_ge (hφ.trans (by norm_num))
    have hπX' : Real.pi * |X| ≤ 1.25e9 * |Real.pi * ρ| := by
      rw [abs_mul, abs_of_pos hp0]
      linarith only [mul_le_mul_of_nonneg_left hd hp0.le]
    have hXp : 3 * |X| ≤ Real.pi * |X| :=
      mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg _)
    rw [hS, abs_zero] at h1
    linarith only [h1, h2, hπd, hR, t, w, hVa, hπX', hXp, hX, he]
  · have hV1 := val_ge (S := S) hC (hφ.trans (by norm_num))
    rw [← hV] at hV1
    have hV2 : |V| ≤ 0.1 := by
      have a : |S * Real.cos (Real.pi * ρ)| ≤ |S| := by
        rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
      have b : |C * Real.sin (Real.pi * ρ)| ≤ |Real.pi * ρ| := by
        rw [abs_mul]
        exact (mul_le_mul hC Real.abs_sin_le_abs (abs_nonneg _) zero_le_one).trans (one_mul _).le
      have c := abs_add_le (S * Real.cos (Real.pi * ρ)) (C * Real.sin (Real.pi * ρ))
      rw [← hV] at c
      linarith only [a, b, c, hS', hφ]
    have hu := F32.ulp_ge_pow (v := V) (E := -6) (by
      rw [show (2 : ℝ) ^ (-6 : ℤ) = 1 / 64 by norm_num]; linarith only [hV1, hS, hφ])
    rw [show (2 : ℝ) ^ ((-6 : ℤ) - 23) = 1 / 2 ^ 29 by norm_num] at hu
    linarith only [h1, h2, hπd, hR, t, w, hS', hφ, hπX, hV2, he, hu]
  · refine le_trans ?_ (F32.half_ulp_rel V)
    rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
    have hV1 := val_ge (S := S) hC (hφ.trans (by norm_num))
    rw [← hV] at hV1
    linarith only [h1, h2, hπd, hR, t, w, hS, hφ, hπX, hV1, he]

/-- **The reduction**, for any kernel on the rows: the row `j`, and `ρ` with `x` (or `x + π/2`) at
`π(j/64 + ρ)`, up to turns. -/
theorem red1_row {c : Bool} {x : Binary32} (h : inRange7 x = true) :
    ∃ (j : ℕ) (ρ : ℝ), j < 128 ∧ (scI c x).toNat = 8 * j ∧ Fin64 (redR1 (scC c) x) ∧
      |val (redR1 (scC c) x)| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 ∧ |ρ| ≤ 1 / 2 ^ 7 + 1 / 70000 ∧
      Real.sin (Real.pi * (j / 64 + ρ)) = scR c (F32.val x) ∧
      |Real.sin (Real.pi * (j / 64 + val (redR1 (scC c) x))) - scR c (F32.val x)| ≤
        Real.pi * |val (redR1 (scC c) x) - ρ| ∧
      |val (redR1 (scC c) x) - ρ| ≤ 1 / 2 ^ 53 * |ρ| + 1.97e-17 * |F32.val x| ∧
      ((Real.sin (Real.pi * (j / 64)) = 0 ∧ |F32.val x| ≤ 1.25e9 * |ρ|) ∨
        (0.04906 ≤ |Real.sin (Real.pi * (j / 64))| ∧ |Real.sin (Real.pi * (j / 64))| ≤ 0.04907) ∨
        0.098 ≤ |Real.sin (Real.pi * (j / 64))|) := by
  obtain ⟨hx, hlo, hhi⟩ := inRange7_spec h
  obtain ⟨hC, vC⟩ := scC_dec c
  obtain ⟨K, hw, hR, hρ, hRρ⟩ := red1_err (.inl rfl) hC vC (by split_ifs <;> norm_num)
    (by split_ifs <;> norm_num) hx hlo (hhi.trans (by norm_num))
  have hdist := fun m => F32.half_pi_dist (F32.onGrid_val hx) hhi m
  set X := F32.val x
  set ρ := X / Real.pi - K * 2 ^ (-((6 : ℕ) : ℤ)) with hρd
  set j := ExecFloat.Binary.toNatBits (redK (scC c) x) % 128 with hj
  have hp := Real.pi_pos
  have hj128 : j < 128 := Nat.mod_lt _ (by norm_num)
  have hi : (scI c x).toNat = 8 * j := by
    have hw32 := F32.bits32_lt (redK (scC c) x)
    rw [scI, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw32,
      show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  have hρ' : |ρ| ≤ 1 / 2 ^ 7 + 1 / 70000 := hρ.trans (by norm_num)
  have hRb : |val (redR1 (scC c) x)| ≤ 1 / 2 ^ 7 + 1 / 2 ^ 16 := by
    have a := abs_sub_abs_le_abs_sub (val (redR1 (scC c) x)) ρ
    linarith only [a, hRρ, hρ', hhi]
  obtain ⟨t, ht⟩ : ∃ t : ℤ, (j : ℤ) = K + (if c then 32 else 0) - 128 * t :=
    ⟨(K + (if c then 32 else 0)) / 128, by
      rw [hj]; push_cast; rw [hw]; cases c <;> simp <;> omega⟩
  have hV : Real.sin (Real.pi * (j / 64 + ρ)) = scR c X := by
    have hjr : (j : ℝ) = K + (if c then 32 else 0 : ℤ) - 128 * t := by exact_mod_cast ht
    have e : Real.pi * (j / 64 + ρ) =
        X + (if c then Real.pi / 2 else 0) - t * (2 * Real.pi) := by
      rw [hjr, hρd]
      cases c <;> norm_num <;> field_simp <;> ring
    rw [e, Real.sin_sub_int_mul_two_pi, scR]
    cases c
    · simp
    · simp [Real.sin_add_pi_div_two]
  have hLip := Real.abs_sin_sub_sin_le (Real.pi * (j / 64 + val (redR1 (scC c) x)))
    (Real.pi * (j / 64 + ρ))
  rw [hV, ← mul_sub, add_sub_add_left_eq_sub, abs_mul, abs_of_pos hp] at hLip
  have hcl := (sin_rows hj128).imp_left (b := _ ∧ |X| ≤ 1.25e9 * |ρ|) (by
    rintro ⟨m, hm, h0⟩
    refine ⟨h0, ?_⟩
    obtain ⟨n, hn⟩ : ∃ n : ℤ, K = 32 * n :=
      ⟨2 * m + 4 * t - (if c then 1 else 0), by cases c <;> simp at ht ⊢ <;> omega⟩
    have := hdist n
    rwa [show X / Real.pi - n / 2 = ρ by rw [hρd, hn]; push_cast; norm_num; ring] at this)
  exact ⟨j, ρ, hj128, hi, hR, hRb, hρ', hV, hLip, hRρ, hcl⟩

/-- **Faithful rounding** of the fast path. -/
theorem sc1F_faithful {c : Bool} {x : Binary32} (h : inRange7 x = true) :
    F32.Fin32 (sc1F c x) ∧
      |F32.val (sc1F c x) - scR c (F32.val x)| ≤ F32.ulp (scR c (F32.val x)) := by
  obtain ⟨-, hlo, hhi⟩ := inRange7_spec h
  obtain ⟨j, ρ, hj128, hi, hR, hRb, hρ', hV, hLip, hRρ, hcl⟩ := red1_row (c := c) h
  obtain ⟨kf, ke⟩ := kcub_err hi hj128 hR hRb
  have hη : 20 * η ≤ 1 / 2 ^ 190 := by have := η_le; linarith only [this]
  have hsq := Real.sin_sq_add_cos_sq (Real.pi * (j / 64))
  have hb := budget1 (Real.abs_cos_le_one _) (by rw [← hV, mul_add, Real.sin_add])
    (fun h0 => by
      rw [h0] at hsq
      rw [← sq_eq_sq₀ (abs_nonneg _) zero_le_one, sq_abs]; linarith only [hsq])
    ke hLip hRρ hρ' hlo hhi hη hcl
  have hv : |val (kcub (scI c x) (redR1 (scC c) x))| ≤ 2 ^ (127 : ℤ) := by
    have a := abs_sub_abs_le_abs_sub (val (kcub (scI c x) (redR1 (scC c) x)))
      (Real.sin (Real.pi * (j / 64 + val (redR1 (scC c) x))))
    have b := Real.abs_sin_le_one (Real.pi * (j / 64 + val (redR1 (scC c) x)))
    have d := Real.abs_sin_le_one (Real.pi * (j / 64))
    have e : |Real.cos (Real.pi * (j / 64)) * (Real.pi * val (redR1 (scC c) x))| ≤ 1 := by
      rw [abs_mul]
      refine (mul_le_mul (Real.abs_cos_le_one _) (phi_le hRb) (abs_nonneg _) zero_le_one).trans
        (by norm_num)
    refine le_trans ?_ (by norm_num : (3 : ℝ) ≤ 2 ^ (127 : ℤ))
    linarith only [a, b, d, e, ke, hη]
  obtain ⟨f, v⟩ := rnd_spec kf hv
  exact ⟨f, F32.faithful_of_le (by rw [sc1F, v]) hb⟩

/-! ## The promises -/

private theorem range_not_nan {x : Binary32} (hx : ¬ F32.Fin32 x) :
    inRange x = false ∧ inRange7 x = false :=
  ⟨Bool.eq_false_iff.2 fun h => hx (inRange_spec h).1,
    Bool.eq_false_iff.2 fun h => hx (inRange7_spec h).1⟩

/-- **`sinf`** on the slow path `scSlow false g`. -/
theorem scFn_sin0 {g : Binary32 → Binary32} (hg : Mathri.Sin.SinSpecFull g 0) :
    Mathri.Sin.SinSpecFull (scFn false g) 0 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> unfold scFn
  · split_ifs with h
    · rw [zpow_zero, one_mul]; exact scF_faithful (c := false) h
    · exact hg.1 x hx
  · rw [(range_not_nan hx).1]; exact hg.2.1 x hx
  · split_ifs with h
    · have := (inRange_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this
    · exact hg.2.2 x hx h0

/-- **`cosf`** on the slow path `scSlow true g`. -/
theorem scFn_cos0 {g : Binary32 → Binary32} (hg : Mathri.Cos.CosSpecFull g 0) :
    Mathri.Cos.CosSpecFull (scFn true g) 0 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> unfold scFn
  · split_ifs with h
    · rw [zpow_zero, one_mul]; exact scF_faithful (c := true) h
    · exact hg.1 x hx
  · rw [(range_not_nan hx).1]; exact hg.2 x hx

/-- **`sinf`.** -/
theorem sc1Fn_sin {g : Binary32 → Binary32} (hg : Mathri.Sin.SinSpecFull g 0) :
    Mathri.Sin.SinSpecFull (sc1Fn false g) 0 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> unfold sc1Fn
  · split_ifs with h
    · rw [zpow_zero, one_mul]; exact sc1F_faithful (c := false) h
    · exact hg.1 x hx
  · rw [(range_not_nan hx).2]; exact hg.2.1 x hx
  · split_ifs with h
    · have := (inRange7_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this
    · exact hg.2.2 x hx h0

/-- **`cosf`.** -/
theorem sc1Fn_cos {g : Binary32 → Binary32} (hg : Mathri.Cos.CosSpecFull g 0) :
    Mathri.Cos.CosSpecFull (sc1Fn true g) 0 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩ <;> unfold sc1Fn
  · split_ifs with h
    · rw [zpow_zero, one_mul]; exact sc1F_faithful (c := true) h
    · exact hg.1 x hx
  · rw [(range_not_nan hx).2]; exact hg.2 x hx

end Mathri.Sin.Row
