/-
`tanf` in round-to-nearest on the row kernel (`Mathri.Tan.Row`), for `2^-12 ≤ |x| < 2^10`:

    kf = fma(x, RN32(1/π), C)       -- C = 1.5·2^16, in binary32
    r  = x/π - (kf - C)             -- in binary64 (`Mathri.Sin.Row.red_err`)
    RN32(ktan(bits(kf) mod 128, r))

Everything else runs another program `g` (`Fn1.cold`), as do the other rounding modes.

The value before the last rounding is within `27·2^-53` of `tan x`, relative, and
`|x|·2^-81·(1 + |tan x|)/|cos x|`, inside the axiom `tanf_tmd` (`32·2^-53`, and `2^-79` in the place of
`2^-81`). Its hard cases are not in the program: it is evaluated at each of them in its range
(`tnHardOK`).
-/
module

public import Mathri.IR.Cold
public import Mathri.Tan.Spec
public import Mathri.Tan.F32.CR.TMD
public import Mathri.Tan.F32.CR.Row
public import Mathri.Sin.F32.CR.RowFn
import Mathri.F32.Hard
import Mathri.F32.Decode
import Mathri.F32.Class
import Mathri.F32.Cmp
import Mathri.F64.Err
import Mathri.Pi.F32.Spec
import Mathri.Tan.F32.Lower
import Mathri.F32.EFT

@[expose] public section

namespace Mathri.Tan.Row

open Mathri.IR Mathri.TMD Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Sin.Row (redK redR red_err inRange inRangeIR inRange_spec redIR)

/-! ## The program -/

/-- The first entry of the row, `4j`. -/
def tnI (x : Binary32) : BitVec 32 :=
  (BitVec.ofNat 32 (ExecFloat.Binary.toNatBits (redK 0x47c00000 x)) &&& 127#32) <<< 2

/-- The fast path. -/
def tnF (x : Binary32) : Binary32 := rndF (ktan (tnI x) (redR 0x47c00000 x))

/-- The whole function in round-to-nearest, with `g` as its slow path. -/
def tnFn (g : Binary32 → Binary32) (x : Binary32) : Binary32 := if inRange x then tnF x else g x

/-- The program in round-to-nearest. -/
def tnIR (g : Fn1) (cold : String) : Exp [.f32] .f32 :=
  .ite (.expect (inRangeIR (v# 0)) true)
    (.let_ (.fma (v# 0) (.f32 0x3ea2f983) (.f32 0x47c00000))
    (.let_ (redIR 0x47c00000)
    (.let_ (.shl (.and (.bits (v# 1)) (.word 127#32)) 2)
    (.rnd ktanIR))))
    (g.cold cold (v# 0))

theorem tnIR_eval (g : Fn1) (cold : String) (x : Binary32) :
    (tnIR g cold).eval (.cons x .nil) = tnFn g.run x := by
  unfold Exp.eval tnIR tnFn
  simp only [Exp.evalP, Env.get, ktanIR_eval, inRangeIR, redIR]
  rfl

/-! ## The value -/

/-- What the axiom allows below `2^20`. -/
noncomputable def tnB (X : ℝ) : ℝ :=
  1 / 2 ^ 48 * |Real.tan X| + 2 * (|X| / 2 ^ 80 * (1 + |Real.tan X|) / |Real.cos X|)

/-- `tan` and `cos` at an argument off by `δ`, small against `cos`. -/
private theorem tan_move {a b : ℝ} (ha : Real.cos a ≠ 0) (h : |b - a| ≤ 1 / 2 ^ 38 * |Real.cos a|) :
    (1 - 1 / 2 ^ 38) * |Real.cos a| ≤ |Real.cos b| ∧
      |Real.tan b - Real.tan a| ≤ (1 + 1 / 2 ^ 37) * (|b - a| / |Real.cos a| ^ 2) := by
  have hp : 0 < |Real.cos a| := abs_pos.2 ha
  have h1 : (1 - 1 / 2 ^ 38) * |Real.cos a| ≤ |Real.cos b| := by
    have a1 := Real.abs_cos_sub_cos_le b a
    have a2 := abs_sub_abs_le_abs_sub (Real.cos a) (Real.cos b)
    rw [abs_sub_comm] at a2
    linarith only [a1, a2, h]
  refine ⟨h1, ?_⟩
  have hq : 0 < |Real.cos b| := by linarith only [h1, hp]
  have hb : Real.cos b ≠ 0 := abs_pos.1 hq
  have e : Real.tan b - Real.tan a = Real.sin (b - a) / (Real.cos b * Real.cos a) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.sin_sub]; field_simp
  have hs : |Real.sin (b - a)| ≤ |b - a| := Real.abs_sin_le_abs
  rw [e, abs_div, abs_mul, div_le_iff₀ (mul_pos hq hp)]
  generalize |b - a| = d at *
  have hd0 : 0 ≤ d := (abs_nonneg _).trans hs
  have g := mul_le_mul_of_nonneg_left h1 (div_nonneg hd0 hp.le)
  rw [show d / |Real.cos a| * ((1 - 1 / 2 ^ 38) * |Real.cos a|) = (1 - 1 / 2 ^ 38) * d by
    field_simp] at g
  rw [show (1 + 1 / 2 ^ 37) * (d / |Real.cos a| ^ 2) * (|Real.cos b| * |Real.cos a|) =
    (1 + 1 / 2 ^ 37) * (d / |Real.cos a| * |Real.cos b|) by field_simp]
  linarith only [g, hs, hd0]

/-- The errors added up, on the magnitudes: `C = |cos x|`, `T = |tan x|`, `W = (1 + T)/C`; the
kernel's tangent `T1` and cosine `C1`, at an argument off by `δ`. -/
private theorem budget {C T W T1 C1 X δ d e : ℝ} (hC : 1 / 2 ^ 32 ≤ C) (hT0 : 0 ≤ T)
    (hW : W = (1 + T) / C) (hWC : 1 ≤ C * (1 + T)) (hX : 1 / 4096 ≤ X) (hX1 : X < 1024)
    (hδ : δ ≤ 4 / 2 ^ 53 * (T * C * C) + X / 2 ^ 82)
    (hC1 : (1 - 1 / 2 ^ 38) * C ≤ C1) (hd : d ≤ (1 + 1 / 2 ^ 37) * (δ / C ^ 2)) (hT1 : T1 ≤ T + d)
    (he : e ≤ 22.1 / 2 ^ 53 * T1 + 1 / 2 ^ 200 * ((1 + T1) / C1)) :
    e + d ≤ 1 / 2 ^ 48 * T + 2 * (X / 2 ^ 80 * (1 + T) / C) := by
  have hC0 : 0 < C := lt_of_lt_of_le (by positivity) hC
  have hC10 : 0 < C1 := by linarith only [hC1, hC0]
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  have h1 : δ / C ^ 2 ≤ 4 / 2 ^ 53 * T + X / 2 ^ 82 * W := by
    rw [div_le_iff₀ (by positivity), hW]
    have a : (4 / 2 ^ 53 * T + X / 2 ^ 82 * ((1 + T) / C)) * C ^ 2 =
        4 / 2 ^ 53 * (T * C * C) + X / 2 ^ 82 * (C * (1 + T)) := by field_simp
    have b := mul_le_mul_of_nonneg_left hWC (by linarith only [hX] : 0 ≤ X / 2 ^ 82)
    rw [a]; linarith only [hδ, b]
  have h2 : W ≤ 2 ^ 32 * (1 + T) := by
    rw [hW, div_le_iff₀ hC0]
    have b := mul_le_mul_of_nonneg_left hC (by linarith only [hT0] : 0 ≤ 2 ^ 32 * (1 + T))
    linarith only [b]
  have hXW : X * W ≤ 1024 * W := mul_le_mul_of_nonneg_right hX1.le hW0
  have hXW' : 1 / 4096 * W ≤ X * W := mul_le_mul_of_nonneg_right hX hW0
  have hd1 : d ≤ 4.001 / 2 ^ 53 * T + 1.001 / 2 ^ 82 * (X * W) := by
    linarith only [hd, h1, hT0, hXW', hW0]
  have h3 : 1 + T1 ≤ 2 * (1 + T) := by linarith only [hT1, hd1, hXW, h2, hT0]
  have h4 : (1 + T1) / C1 ≤ 3 * W := by
    rw [div_le_iff₀ hC10]
    have b := mul_le_mul_of_nonneg_left hC1 hW0
    have c : W * ((1 - 1 / 2 ^ 38) * C) = (1 - 1 / 2 ^ 38) * (1 + T) := by rw [hW]; field_simp
    rw [c] at b
    linarith only [b, h3, hT0]
  rw [show X / 2 ^ 80 * (1 + T) / C = 1 / 2 ^ 80 * (X * W) by rw [hW]; ring]
  linarith only [he, hT1, hd1, h4, hXW', hT0, hW0]

/-- **The value before the last rounding.** -/
theorem ktan_tn {x : Binary32} (h : inRange x = true) :
    Fin64 (ktan (tnI x) (redR 0x47c00000 x)) ∧
      |val (ktan (tnI x) (redR 0x47c00000 x)) - Real.tan (F32.val x)| ≤ tnB (F32.val x) := by
  obtain ⟨hx, hlo, hhi⟩ := inRange_spec h
  obtain ⟨hC, vC⟩ : F32.Fin32 (ExecFloat.Binary.ofNatBits 0x47c00000 : Binary32) ∧
      F32.val (ExecFloat.Binary.ofNatBits 0x47c00000 : Binary32) =
        ((12582912 : ℤ) : ℝ) * 2 ^ (-((7 : ℕ) : ℤ)) := by
    obtain ⟨a, b⟩ := F32.of_decodes (w := 0x47c00000) (q := 98304) (by decide +kernel)
    exact ⟨a, b.trans (by norm_num)⟩
  obtain ⟨K, hw, hR, hρ, hRρ⟩ := red_err (.inr rfl) hC vC le_rfl (by norm_num) hx hlo hhi
  obtain ⟨-, hc32, -⟩ := f32_sincos_lower (F32.onGrid_val hx) (by norm_num; exact hlo)
    (hhi.trans (by norm_num))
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
  set R := val (redR 0x47c00000 x)
  set ρ := X / Real.pi - K * (1 / 128) with hρd
  have hρ' : |ρ| ≤ 1 / 2 ^ 8 + 1 / 70000 := hρ.trans (by norm_num)
  have hRb : |R| ≤ 1 / 2 ^ 8 + 1 / 2 ^ 16 := by
    have a := abs_sub_abs_le_abs_sub R ρ
    linarith only [a, hRρ, hρ', hhi]
  -- the angles: `x` and `x + π(R - ρ)`, and the rows'
  have eX : Real.pi * (X / Real.pi) = X := by field_simp
  obtain ⟨eT0, eC0⟩ := tan_shift (A := j / 128 + ρ) (B := X / Real.pi) (t := t)
    (by rw [hjr, hρd]; ring)
  obtain ⟨eT1, eC1⟩ := tan_shift (A := j / 128 + R) (B := X / Real.pi + (R - ρ)) (t := t)
    (by rw [hjr, hρd]; ring)
  rw [mul_add Real.pi (X / Real.pi), eX] at eT1 eC1
  rw [eX] at eT0 eC0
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
  have hδ : |Real.pi * (R - ρ)| ≤ 4 / 2 ^ 53 * (|Real.tan X| * |Real.cos X| * |Real.cos X|) +
      |X| / 2 ^ 82 := by
    rw [abs_mul, abs_of_pos hp, ← hTs]
    have a := mul_le_mul_of_nonneg_left hRρ hp.le
    have b := mul_le_mul_of_nonneg_right Real.pi_le_four (by positivity : 0 ≤ |X| / 2 ^ 84)
    linarith only [a, b, hπρ]
  have hsm : |X + Real.pi * (R - ρ) - X| ≤ 1 / 2 ^ 38 * |Real.cos X| := by
    rw [add_sub_cancel_left]
    refine hδ.trans ?_
    rw [← hTs]
    have a := mul_le_mul_of_nonneg_right (Real.abs_sin_le_one X) hc0.le
    linarith only [a, hhi, hc32]
  obtain ⟨m1, m2⟩ := tan_move hcn hsm
  rw [add_sub_cancel_left] at m2
  have hT0 := abs_nonneg (Real.tan X)
  have hWC : 1 ≤ |Real.cos X| * (1 + |Real.tan X|) := by rw [hTs] at hone; linarith only [hone]
  have hT32 : |Real.tan X| ≤ 2 ^ 32 := by
    have a := mul_le_mul_of_nonneg_left hc32 hT0
    rw [← hTs] at a
    linarith only [a, Real.abs_sin_le_one X]
  have t1 := abs_sub_abs_le_abs_sub (Real.tan (X + Real.pi * (R - ρ))) (Real.tan X)
  have hT1 : |Real.tan (X + Real.pi * (R - ρ))| ≤ 2 ^ 62 := by
    have a : |Real.pi * (R - ρ)| / |Real.cos X| ^ 2 ≤ 2 ^ 38 := by
      rw [div_le_iff₀ (by positivity)]
      have b := mul_le_mul hc32 hc32 (by positivity) hc0.le
      rw [add_sub_cancel_left] at hsm
      have c : 1 / 2 ^ 38 * |Real.cos X| ≤ 2 ^ 38 * |Real.cos X| ^ 2 := by
        have := mul_le_mul_of_nonneg_right hc32 hc0.le
        rw [sq]; linarith only [this, hc0]
      exact hsm.trans c
    linarith only [t1, m2, a, hT32]
  obtain ⟨kf, ke⟩ := ktan_err hi hj128 hR hRb rfl rfl
    (by rw [eC1]; linarith only [m1, hc32]) (by rw [eT1]; exact hT1)
  rw [eT1, eC1] at ke
  have hb := budget hc32 hT0 rfl hWC hlo hhi hδ m1 m2 (by linarith only [t1]) ke
  exact ⟨kf, (abs_sub_le _ _ _).trans hb⟩

/-- The error against `|tan x|`, which is between `2^-32` and `2^32`. -/
theorem tnB_rel {x : Binary32} (h : inRange x = true) :
    1 / 2 ^ 32 ≤ |Real.tan (F32.val x)| ∧ |Real.tan (F32.val x)| ≤ 2 ^ 32 ∧
      tnB (F32.val x) ≤ 1 / 2 ^ 34 * |Real.tan (F32.val x)| := by
  obtain ⟨hx, hlo, hhi⟩ := inRange_spec h
  obtain ⟨-, l2, l3⟩ := f32_sincos_lower (F32.onGrid_val hx) (by norm_num; exact hlo)
    (hhi.trans (by norm_num))
  set X := F32.val x
  have hc0 : 0 < |Real.cos X| := lt_of_lt_of_le (by positivity) l2
  have hTs : |Real.sin X| = |Real.tan X| * |Real.cos X| := by
    rw [← abs_mul, Real.tan_mul_cos (abs_pos.1 hc0)]
  have hT0 := abs_nonneg (Real.tan X)
  have b : 1 / 2 ^ 32 ≤ |Real.sin X| :=
    l3.trans (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
  have c : 1 / 2 ^ 32 * |Real.tan X| ≤ |Real.sin X| := by
    rw [hTs, mul_comm |Real.tan X|]; exact mul_le_mul_of_nonneg_right l2 hT0
  refine ⟨b.trans (by rw [hTs]; exact mul_le_of_le_one_right hT0 (Real.abs_cos_le_one _)),
    by linarith only [c, Real.abs_sin_le_one X], ?_⟩
  unfold tnB
  have a : |X| / 2 ^ 80 * (1 + |Real.tan X|) / |Real.cos X| ≤ 1 / 2 ^ 36 * |Real.tan X| := by
    rw [div_le_iff₀ hc0, mul_assoc (1 / 2 ^ 36 : ℝ), ← hTs]
    have d := mul_le_mul_of_nonneg_right hhi.le (by positivity : 0 ≤ 1 + |Real.tan X|)
    linarith only [b, c, d]
  linarith only [a, hT0]

private theorem tnF_val {x : Binary32} (h : inRange x = true) :
    ∃ v : ℝ, F32.Fin32 (tnF x) ∧ F32.val (tnF x) = Model.roundAt F32.fmt v ∧
      |v - Real.tan (F32.val x)| ≤ tnB (F32.val x) := by
  obtain ⟨kf, hb⟩ := ktan_tn h
  obtain ⟨-, hT, hB⟩ := tnB_rel h
  have hv : |val (ktan (tnI x) (redR 0x47c00000 x))| ≤ 2 ^ (127 : ℤ) := by
    have a := abs_sub_abs_le_abs_sub (val (ktan (tnI x) (redR 0x47c00000 x))) (Real.tan (F32.val x))
    rw [show (2 : ℝ) ^ (127 : ℤ) = 2 ^ (127 : ℕ) by norm_num]
    linarith only [a, hb, hB, hT]
  obtain ⟨f, v⟩ := rnd_spec kf hv
  exact ⟨_, f, v, hb⟩

/-- **Faithful rounding** of the fast path, without the axiom. -/
theorem tnF_faithful {x : Binary32} (h : inRange x = true) :
    F32.Fin32 (tnF x) ∧
      |F32.val (tnF x) - Real.tan (F32.val x)| ≤ F32.ulp (Real.tan (F32.val x)) := by
  obtain ⟨v, hf, hv, he⟩ := tnF_val h
  refine ⟨hf, F32.faithful_of_le (z := v) (by rw [hv]) (le_trans ?_ (F32.half_ulp_rel _))⟩
  exact (he.trans (tnB_rel h).2.2).trans
    (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))

/-! ## The hard cases -/

/-- The fast path at the hard cases in its range, and at their negatives. -/
def tnHardOK (hard : List (ℕ × ℕ)) : Bool :=
  hard.all fun p => decide (0x44800000 ≤ p.1 % 2 ^ 31) ||
    (ExecFloat.Binary.toNatBits (tnF (ExecFloat.Binary.ofNatBits p.1)) == p.2 &&
    ExecFloat.Binary.toNatBits (-(tnF (-ExecFloat.Binary.ofNatBits p.1))) == p.2)

private theorem tnB_nonneg (X : ℝ) : 0 ≤ tnB X := by unfold tnB; positivity

private theorem tnB_neg (X : ℝ) : tnB (-X) = tnB X := by
  unfold tnB; rw [Real.tan_neg, Real.cos_neg, abs_neg, abs_neg]

/-- **Correct rounding** of the fast path. -/
theorem tnF_cr {hard : List (ℕ × ℕ)} (hT : TanfTMD hard) (hH : tnHardOK hard = true) {x : Binary32}
    (h : inRange x = true) :
    F32.Fin32 (tnF x) ∧ F32.val (tnF x) = Model.roundAt F32.fmt (Real.tan (F32.val x)) := by
  obtain ⟨hx, hlo, hhi⟩ := inRange_spec h
  obtain ⟨v, hf, hv, he⟩ := tnF_val h
  refine ⟨hf, ?_⟩
  have av := F32.val_abs hx
  have hA := hT _ (F32.abs_fin hx) (by rwa [av])
  have hB : tanfB |F32.val x| = tnB |F32.val x| := by
    unfold tanfB tnB tanfH; rw [ite_eq_left (hhi.trans (by norm_num)), abs_abs]
  rw [av, hB] at hA
  cases hl : hard.lookup (ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x)) with
  | none =>
    rw [hl] at hA
    rw [hv]
    refine F32.round_eq_of_tmd32 (tnB_nonneg _) ?_ he
    rcases abs_choice (F32.val x) with e | e <;> rw [e] at hA
    · exact hA
    · simp only [Real.tan_neg, tnB_neg] at hA
      rw [show -Real.tan (F32.val x) - tnB (F32.val x) =
          -(Real.tan (F32.val x) + tnB (F32.val x)) by ring,
        show -Real.tan (F32.val x) + tnB (F32.val x) =
          -(Real.tan (F32.val x) - tnB (F32.val x)) by ring,
        Model.roundAt_neg_nearest, Model.roundAt_neg_nearest] at hA
      exact (neg_injective hA).symm
  | some y =>
    rw [hl] at hA
    simp only at hA
    have hm := List.all_eq_true.1 hH _ (F32.lookup_mem hl)
    have hw : ¬ 0x44800000 ≤ ExecFloat.Binary.toNatBits (ExecFloat.Binary.abs x) % 2 ^ 31 := by
      intro hge
      rw [F32.toNatBits_abs32, Nat.mod_mod] at hge
      have b := F32.word_cmp32 hx (c := 0x44800000) (by norm_num)
      have e2 : F32.wordAbs32 0x44800000 = 1024 := by norm_num [F32.wordAbs32]
      rw [e2] at b
      rcases hge.lt_or_eq with q | q
      · linarith only [b.2.2 q, hhi]
      · linarith only [b.2.1 q.symm, hhi]
    simp only [hw, decide_false, Bool.false_or, Bool.and_eq_true, beq_iff_eq] at hm
    have e1 : tnF (ExecFloat.Binary.abs x) = ExecFloat.Binary.ofNatBits y := by
      rw [← hm.1, ExecFloat.Binary.ofNatBits_toNatBits, ExecFloat.Binary.ofNatBits_toNatBits]
    have e2 : -(tnF (-ExecFloat.Binary.abs x)) = ExecFloat.Binary.ofNatBits y := by
      rw [← hm.2, ExecFloat.Binary.ofNatBits_toNatBits, ExecFloat.Binary.ofNatBits_toNatBits]
    rcases Mathri.Pi.sign_facts hx with ⟨-, hax, -, hs⟩ | ⟨-, hax, -, hs⟩
    · rw [hax] at e1
      rw [abs_of_nonneg hs] at hA
      rw [e1, hA]
    · rw [← hax] at e2
      rw [abs_of_nonpos hs, Real.tan_neg, Model.roundAt_neg_nearest, ← e2, F32.val_neg hf] at hA
      exact (neg_injective hA).symm

/-! ## The promise -/

/-- **`tanf`.** -/
theorem tnFn_tan {g : Binary32 → Binary32} (hg : TanSpecCR g) {hard : List (ℕ × ℕ)}
    (hT : TanfTMD hard) (hH : tnHardOK hard = true) : TanSpecCR (tnFn g) := by
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x hx h0 => ?_⟩ <;> unfold tnFn
  · split_ifs with h
    · exact tnF_cr hT hH h
    · exact hg.1 x hx
  · split_ifs with h
    · exact absurd (inRange_spec h).1 hx
    · exact hg.2.1 x hx
  · split_ifs with h
    · have := (inRange_spec h).2.1; rw [h0, abs_zero] at this; norm_num at this
    · exact hg.2.2 x hx h0

end Mathri.Tan.Row
