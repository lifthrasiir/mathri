/-
The scalar `tanf` at `p0` and below, for `2^-12 ≤ |x| < 2^7`: the row kernel of `mathri_tanf_cr`
(`Mathri.Tan.F32.CR.RowFn`) after a reduction with one FMA in binary64 (`Mathri.Sin.Row.redR1`), whose
error `1.97e-17·|x|` is up to 0.41 ulp of the result next to a multiple of `π/2`
(`Mathri.F32.half_pi_dist`), and nothing elsewhere. Faithful (`tn1F_faithful`), with no axiom.

Everything else runs another program `g`: `tnSlow`, the row kernel of `_cr` up to `2^10` and the binary64
program of `mathri_tanf_p0` beyond.
-/
module

public import Mathri.Tan.F32.CR.RowFn
public import Mathri.Sin.F32.P0.RowFn
import Mathri.F32.HalfPiDist
import Mathri.F32.EFT
import Mathri.F32.Decode
import Mathri.F64.Err
import Mathri.Tan.F32.Lower
import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Tan.Row

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin.Row (redK redR1 red1_err inRange inRange_spec inRange7 inRange7IR inRange7_spec red1IR
  sin_ge)

/-! ## The program -/

/-- The fast path. -/
def tn1F (x : Binary32) : Binary32 := rndF (ktan (tnI x) (redR1 0x47c00000 x))

/-- The whole function in round-to-nearest, with `g` as its slow path. -/
def tn1Fn (g : Binary32 → Binary32) (x : Binary32) : Binary32 := if inRange7 x then tn1F x else g x

/-- The program in round-to-nearest. -/
def tn1IR (g : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .ite (.expect (inRange7IR (v# 0)) true)
    (.let_ (.fma (v# 0) (.f32 0x3ea2f983) (.f32 0x47c00000))
    (.let_ (red1IR 0x47c00000)
    (.let_ (.shl (.and (.bits (v# 1)) (.word 127#32)) 2)
    (.rnd ktanIR))))
    (g.cold cold (v# 0))

theorem tn1IR_eval (g : Fn1) (cold : String) (x : Binary32) :
    (tn1IR g cold).eval (.cons x .nil) = tn1Fn g.run x := by
  unfold Exp.eval tn1IR tn1Fn
  simp only [Exp.evalP, Env.get, ktanIR_eval, inRange7IR, red1IR]
  rfl

/-- The slow path: the row kernel of `_cr` for `2^-12 ≤ |x| < 2^10`, `g` elsewhere. -/
def tnSlow (g : Fn1) (name cold : String) : Fn1 := ⟨name, tnIR g cold⟩

theorem tnSlow_run (g : Fn1) (name cold : String) : (tnSlow g name cold).run = tnFn g.run :=
  funext fun x => tnIR_eval g cold x

/-! ## The value -/

/-- What the reduction leaves, against `sin x·cos x`. -/
private theorem red_rel {X : ℝ} (hX : F32.OnGrid X) (h1 : 1 / 4096 ≤ |X|) (h2 : |X| < 128) :
    1.97e-17 * (Real.pi * |X|) ≤ 2.464e-8 * (|Real.sin X| * |Real.cos X|) := by
  have hp0 := Real.pi_pos
  have hp := Real.pi_lt_d4
  set m := round (X / Real.pi * 2) with hm
  have hd := F32.half_pi_dist hX h2 m
  have hr : |X / Real.pi - m / 2| ≤ 1 / 4 := by
    have h := abs_sub_round (X / Real.pi * 2)
    rw [← hm, show X / Real.pi * 2 - m = 2 * (X / Real.pi - m / 2) by ring, abs_mul, abs_two] at h
    linarith only [h]
  set ρ := X / Real.pi - m / 2 with hρ
  have e : 2 * (|Real.sin X| * |Real.cos X|) = |Real.sin (2 * (Real.pi * ρ))| := by
    rw [show 2 * (Real.pi * ρ) = 2 * X - m * Real.pi by rw [hρ]; field_simp, Real.sin_sub_int_mul_pi,
      abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul, Real.sin_two_mul, abs_mul, abs_mul,
      abs_two, mul_assoc]
  have ha : |2 * (Real.pi * ρ)| = 2 * (Real.pi * |ρ|) := by
    rw [abs_mul, abs_mul, abs_two, abs_of_pos hp0]
  have hπ := mul_le_mul_of_nonneg_left hd hp0.le
  have hXp : 3 * |X| ≤ Real.pi * |X| :=
    mul_le_mul_of_nonneg_right Real.pi_gt_three.le (abs_nonneg _)
  rcases le_or_gt (2 * (Real.pi * |ρ|)) 0.0246 with h | h
  · have g := sin_ge (φ := 2 * (Real.pi * ρ)) (by rw [ha]; exact h)
    rw [ha, ← e] at g
    linarith only [g, hπ, hXp, h1]
  · have g := Real.mul_abs_le_abs_sin (x := 2 * (Real.pi * ρ)) (by
      rw [ha]
      linarith only [mul_le_mul_of_nonneg_left hr hp0.le])
    rw [ha, ← e] at g
    have k : 2 / Real.pi * (2 * (Real.pi * |ρ|)) = 4 * |ρ| := by field_simp; ring
    rw [k] at g
    have q : Real.pi * |ρ| ≤ 3.1416 * |ρ| := mul_le_mul_of_nonneg_right hp.le (abs_nonneg _)
    have hπX : Real.pi * |X| ≤ 403 :=
      (mul_le_mul hp.le h2.le (abs_nonneg _) (by norm_num)).trans (by norm_num)
    linarith only [g, q, h, hπX]

/-- `tan` at an argument off by `δ ≤ 2.465e-8·|sin a·cos a|`. -/
private theorem tan_move {a b : ℝ} (ha : Real.cos a ≠ 0)
    (h : |b - a| ≤ 2.465e-8 * (|Real.sin a| * |Real.cos a|)) :
    0.9 * |Real.cos a| ≤ |Real.cos b| ∧ |Real.tan b - Real.tan a| ≤ 2.4651e-8 * |Real.tan a| := by
  have hp : 0 < |Real.cos a| := abs_pos.2 ha
  have h0 : |b - a| ≤ 2.465e-8 * |Real.cos a| := by
    have := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one a) hp.le
    linarith only [h, this]
  have h1 : (1 - 2.465e-8) * |Real.cos a| ≤ |Real.cos b| := by
    have a1 := Real.abs_cos_sub_cos_le b a
    have a2 := abs_sub_abs_le_abs_sub (Real.cos a) (Real.cos b)
    rw [abs_sub_comm] at a2
    linarith only [a1, a2, h0]
  refine ⟨by linarith only [h1, hp], ?_⟩
  have hq : 0 < |Real.cos b| := by linarith only [h1, hp]
  have hb : Real.cos b ≠ 0 := abs_pos.1 hq
  have e : Real.tan b - Real.tan a = Real.sin (b - a) / (Real.cos b * Real.cos a) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]; field_simp
  have hs : |Real.sin (b - a)| ≤ |b - a| := Real.abs_sin_le_abs
  have hT : |Real.sin a| = |Real.tan a| * |Real.cos a| := by
    rw [← abs_mul, Real.tan_mul_cos ha]
  rw [e, abs_div, abs_mul, div_le_iff₀ (mul_pos hq hp)]
  rw [hT] at h
  have g := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ |Real.tan a| * |Real.cos a|)
  have g0 : 0 ≤ |Real.tan a| * |Real.cos a| * |Real.cos a| := by positivity
  linarith only [g, g0, hs, h]

/-- **Faithful rounding** of the fast path. -/
theorem tn1F_faithful {x : Binary32} (h : inRange7 x = true) :
    F32.Fin32 (tn1F x) ∧
      |F32.val (tn1F x) - Real.tan (F32.val x)| ≤ F32.ulp (Real.tan (F32.val x)) := by
  obtain ⟨hx, hlo, hhi⟩ := inRange7_spec h
  obtain ⟨hC, vC⟩ : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x47c00000 : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits 0x47c00000 : Binary32) =
        ((12582912 : ℤ) : ℝ) * 2 ^ (-((7 : ℕ) : ℤ)) := by
    obtain ⟨a, b⟩ := F32.of_decodes (w := 0x47c00000) (q := 98304) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩
  obtain ⟨K, hw, hR, hρ, hRρ⟩ := red1_err (.inr rfl) hC vC le_rfl (by norm_num) hx hlo
    (hhi.trans (by norm_num))
  obtain ⟨-, hc32, hsc⟩ := f32_sincos_lower (F32.onGrid_val hx) (by norm_num; exact hlo)
    (hhi.trans (by norm_num))
  have hrel := red_rel (F32.onGrid_val hx) hlo hhi
  rw [show (2 : ℝ) ^ (-((7 : ℕ) : ℤ)) = 1 / 128 by norm_num] at hρ hRρ
  have hp := Real.pi_pos
  have hj128 : ExecFloat.Binary.toNatBits (redK 0x47c00000 x) % 128 < 128 :=
    Nat.mod_lt _ (by norm_num)
  have hi : (tnI x).toNat = 4 * (ExecFloat.Binary.toNatBits (redK 0x47c00000 x) % 128) := by
    have hw32 := F32.bits32_lt (redK 0x47c00000 x)
    rw [tnI, BitVec.toNat_shiftLeft, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw32,
      show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftLeft_eq]
    omega
  obtain ⟨t, ht⟩ : ∃ t : ℤ,
      ((ExecFloat.Binary.toNatBits (redK 0x47c00000 x) % 128 : ℕ) : ℤ) = K - 128 * t :=
    ⟨K / 128, by push_cast; rw [hw]; omega⟩
  generalize ExecFloat.Binary.toNatBits (redK 0x47c00000 x) % 128 = j at hj128 hi ht
  have hjr : (j : ℝ) = K - 128 * t := by exact_mod_cast ht
  set X := F32.val x
  set R := val (redR1 0x47c00000 x)
  set ρ := X / Real.pi - K * (1 / 128) with hρd
  have hρ' : |ρ| ≤ 1 / 2 ^ 8 + 1 / 70000 := hρ.trans (by norm_num)
  have hRb : |R| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16 := by
    have a := abs_sub_abs_le_abs_sub R ρ
    linarith only [a, hRρ, hρ', hhi]
  have eX : Real.pi * (X / Real.pi) = X := by field_simp
  obtain ⟨-, eC0⟩ := tan_shift (A := j / 128 + ρ) (B := X / Real.pi) (t := t)
    (by rw [hjr, hρd]; ring)
  obtain ⟨eT1, eC1⟩ := tan_shift (A := j / 128 + R) (B := X / Real.pi + (R - ρ)) (t := t)
    (by rw [hjr, hρd]; ring)
  rw [mul_add Real.pi (X / Real.pi), eX] at eT1 eC1
  rw [eX] at eC0
  have hφs := phi_le_sin (by omega : j < 192) (hρ'.trans (by norm_num))
  have hφc := phi_le_sin (by omega : j + 64 < 192) (hρ'.trans (by norm_num))
  rw [sin_row64, eC0] at hφc
  have hc0 : 0 < |Real.cos X| := lt_of_lt_of_le (by positivity) hc32
  have hcn : Real.cos X ≠ 0 := abs_pos.1 hc0
  have hTs : |Real.sin X| = |Real.tan X| * |Real.cos X| := by
    rw [← abs_mul, Real.tan_mul_cos hcn]
  have hSs : |Real.sin (Real.pi * (j / 128 + ρ))| = |Real.sin X| := by
    have h1 := Real.sin_sq_add_cos_sq (Real.pi * (j / 128 + ρ))
    have h2 := Real.sin_sq_add_cos_sq X
    rw [← sq_abs (Real.cos _), eC0, sq_abs] at h1
    rw [← sq_eq_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs]
    linarith only [h1, h2]
  rw [hSs] at hφs
  have hone : 1 ≤ |Real.sin X| + |Real.cos X| := by
    have h2 := Real.sin_sq_add_cos_sq X
    have a := mul_le_of_le_one_right (abs_nonneg (Real.sin X)) (Real.abs_sin_le_one X)
    have b := mul_le_of_le_one_right (abs_nonneg (Real.cos X)) (Real.abs_cos_le_one X)
    rw [← sq, sq_abs] at a b
    linarith only [h2, a, b]
  have hπρ : Real.pi * |ρ| ≤ 4 * (|Real.sin X| * |Real.cos X|) := by
    have s0 := abs_nonneg (Real.sin X)
    have a := mul_le_mul_of_nonneg_right hφs hc0.le
    have b := mul_le_mul_of_nonneg_right hφc s0
    have c := mul_le_mul_of_nonneg_left hone (by positivity : 0 ≤ Real.pi * |ρ|)
    linarith only [a, b, c]
  have hδ : |X + Real.pi * (R - ρ) - X| ≤ 2.465e-8 * (|Real.sin X| * |Real.cos X|) := by
    rw [add_sub_cancel_left, abs_mul, abs_of_pos hp]
    have a := mul_le_mul_of_nonneg_left hRρ hp.le
    linarith only [a, hπρ, hrel, hsc]
  obtain ⟨m1, m2⟩ := tan_move hcn hδ
  have hT0 := abs_nonneg (Real.tan X)
  have hT32 : |Real.tan X| ≤ 2 ^ 32 := by
    have a := mul_le_mul_of_nonneg_left hc32 hT0
    rw [← hTs] at a
    linarith only [a, Real.abs_sin_le_one X]
  have hTl : 1 / 2 ^ 32 ≤ |Real.tan X| := by
    have a : |Real.sin X| * |Real.cos X| ≤ |Real.sin X| :=
      mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)
    have b : |Real.sin X| ≤ |Real.tan X| := by
      rw [hTs]; exact mul_le_of_le_one_right hT0 (Real.abs_cos_le_one _)
    linarith only [a, b, hsc]
  have t1 := abs_sub_abs_le_abs_sub (Real.tan (X + Real.pi * (R - ρ))) (Real.tan X)
  obtain ⟨kf, ke⟩ := ktan_err hi hj128 hR hRb rfl rfl
    (by rw [eC1]; linarith only [m1, hc32])
    (by rw [eT1]; linarith only [t1, m2, hT32])
  rw [eT1, eC1] at ke
  have hq : (1 + |Real.tan (X + Real.pi * (R - ρ))|) / |Real.cos (X + Real.pi * (R - ρ))| ≤
      2 ^ 70 := by
    rw [div_le_iff₀ (by linarith only [m1, hc0])]
    linarith only [m1, hc32, t1, m2, hT32]
  have tri := abs_sub_le (val (ktan (tnI x) (redR1 0x47c00000 x)))
    (Real.tan (X + Real.pi * (R - ρ))) (Real.tan X)
  have hb : |val (ktan (tnI x) (redR1 0x47c00000 x)) - Real.tan X| ≤
      1 / 2 ^ 25 * |Real.tan X| := by
    linarith only [tri, ke, m2, t1, hq, hTl]
  have hv : |val (ktan (tnI x) (redR1 0x47c00000 x))| ≤ 2 ^ (127 : ℤ) := by
    have a := abs_sub_abs_le_abs_sub (val (ktan (tnI x) (redR1 0x47c00000 x))) (Real.tan X)
    rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ (127 : ℕ) by norm_num]
    linarith only [a, hb, hT32]
  obtain ⟨f, v⟩ := rnd_spec kf hv
  refine ⟨f, F32.faithful_of_le (by rw [tn1F, v]) (le_trans ?_ (F32.half_ulp_rel _))⟩
  rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
  exact hb

/-! ## The promise -/

/-- **`tanf`**, on the slow path `tnSlow g`. -/
theorem tn1Fn_tan {g : Binary32 → Binary32} (hg : TanSpecFull g 0) :
    TanSpecFull (tn1Fn (tnFn g)) 0 := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> unfold tn1Fn tnFn
  · split_ifs with h h'
    · rw [zpow_zero, one_mul]; exact tn1F_faithful h
    · rw [zpow_zero, one_mul]; exact tnF_faithful h'
    · exact hg.1 x hx
  · split_ifs with h h'
    · exact absurd (inRange7_spec h).1 hx
    · exact absurd (inRange_spec h').1 hx
    · exact hg.2.1 x hx
  · split_ifs with h h'
    · have := (inRange7_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this
    · have := (inRange_spec h').2.1; rw [h0, abs_zero] at this; norm_num at this
    · exact hg.2.2 x hx h0

end Mathri.Tan.Row
