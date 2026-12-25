/-
The higher terms of the fast `p0` and `p2` kernels of the binary64 `sin`, `cos` and `tan`
(`Mathri.Sin.F64.Short`), on a reduced argument `r` one rounding away from `ρ`:

    z = r·r;  p = fma(z, S5, S3);  q = fma(z, fma(z, C6, C4), -1/2)

`(r·z)·p` is `sin ρ - ρ` within `2^-55.05·|ρ|` (`shHi_sin`), and `RN(s·z)·q` is `s·(cos ρ - 1)` within
`2^-64·|s|` (`shHi_cos`). `S3` and `S5` are the minimax coefficients on `|ρ| ≤ 0.012273`, which spare the
term in `ρ⁷`.

Also: roundings by the grid, absolutely (`rn_grid`), and the reduction of `p0`, whose second part of
`π/128` has 27 bits, so that `k·P2H` is exact (`shRH_spec`).
-/
module

public import Mathri.Sin.F64.Short
public import Mathri.Sin.F64.CR.QuickKernel
import Mathri.Sin.F64.CR.QuickReal
import Mathri.Sin.F64.CW
import Mathri.F64.Exact
import Mathri.F64.MagExact

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## Roundings by the grid -/

theorem onGrid_le {n e : ℤ} (hn : |n| ≤ 2 ^ 53) (he : -1074 ≤ e) : OnGrid ((n : ℝ) * 2 ^ e) := by
  rcases hn.lt_or_eq with h | h
  · exact onGrid_of_int n e h he
  · rcases abs_eq (by norm_num : (0 : ℤ) ≤ 2 ^ 53) |>.1 h with h | h
    · have := onGrid_of_int 1 (e + 53) (by norm_num) (by omega)
      rw [zpow_add₀ (by norm_num)] at this
      rw [h]; convert this using 1; push_cast; ring
    · have := onGrid_of_int (-1) (e + 53) (by norm_num) (by omega)
      rw [zpow_add₀ (by norm_num)] at this
      rw [h]; convert this using 1; push_cast; ring

/-- Below `2^(e+53)`, a rounding errs by at most `2^(e-1)`. -/
theorem rn_grid {v : ℝ} {e : ℤ} (he : -1074 ≤ e) (hv : |v| ≤ 2 ^ (e + 53)) :
    |Model.roundAt fmt v - v| ≤ 2 ^ e / 2 := by
  have h0 : (0 : ℝ) < 2 ^ e := two_zpow_pos e
  set n := round (v / 2 ^ e) with hn
  have hd : |(n : ℝ) * 2 ^ e - v| ≤ 2 ^ e / 2 := by
    have h := abs_sub_round (v / 2 ^ e)
    rw [← hn, abs_sub_comm] at h
    have e1 : (n : ℝ) * 2 ^ e - v = (n - v / 2 ^ e) * 2 ^ e := by field_simp
    rw [e1, abs_mul, abs_of_pos h0]
    linarith only [mul_le_mul_of_nonneg_right h h0.le]
  have hb : |n| ≤ 2 ^ 53 := by
    have h1 : |v / 2 ^ e| ≤ 2 ^ 53 := by
      rw [abs_div, abs_of_pos h0, div_le_iff₀ h0]
      rw [zpow_add₀ (by norm_num)] at hv
      exact hv.trans (le_of_eq (by norm_cast; ring))
    have h2 := abs_sub_round (v / 2 ^ e)
    rw [← hn, abs_sub_comm] at h2
    have h3 := abs_le_of_sub h2
    have h4 : ((|n| : ℤ) : ℝ) < ((2 ^ 53 + 1 : ℤ) : ℝ) := by push_cast; linarith only [h1, h3]
    have h5 : |n| < 2 ^ 53 + 1 := by exact_mod_cast h4
    omega
  exact (round_nearest (onGrid_le hb he) v).trans hd

/-- The same at `2^-6` and at `2^-7`. -/
theorem rn_6 {v : ℝ} (hv : |v| ≤ 1 / 2 ^ 6) : |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 60 := by
  have := rn_grid (e := -59) (by norm_num) (hv.trans (by norm_num))
  exact this.trans (by norm_num)
theorem rn_7 {v : ℝ} (hv : |v| ≤ 1 / 2 ^ 7) : |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 61 := by
  have := rn_grid (e := -60) (by norm_num) (hv.trans (by norm_num))
  exact this.trans (by norm_num)

/-! ## The polynomials -/

def wsS3 : Nat := 0xbfc5555555544373
def wsS5 : Nat := 0x3f81110b78cfdf20
def shS3 : ℚ := -6004799503090547 / 2 ^ 55
def shS5 : ℚ := 150119236665081 / 2 ^ 54

theorem shS_vals :
    (Fin64 (ExecFloat.Binary.ofNatBits wsS3 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wsS3 : Binary64) = (shS3 : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wsS5 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wsS5 : Binary64) = (shS5 : ℝ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel)⟩

private theorem sh_cubic {X : ℝ} (h0 : 0 ≤ X) (h1 : X ≤ 15063 / 10 ^ 8) :
    |X * (((qkS3 : ℝ) - shS3) + X * (((qkS5 : ℝ) - shS5) + X * qkS7))| ≤ 27 / 10 ^ 18 := by
  unfold qkS3 qkS5 qkS7 shS3 shS5
  push_cast
  rw [abs_le]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.2 h1) (sq_nonneg (X - 296 / 10 ^ 7)), h0, h1,
      sq_nonneg (X - 296 / 10 ^ 7)]
  · nlinarith only [mul_nonneg h0 (sq_nonneg (X - 11046 / 10 ^ 8)), h0, h1,
      sq_nonneg (X - 11046 / 10 ^ 8)]

private theorem sh_X {ρ : ℝ} (hρ : |ρ| ≤ 12273 / 1000000) :
    0 ≤ ρ * ρ ∧ ρ * ρ ≤ 15063 / 10 ^ 8 ∧ ρ * ρ ≤ 12273 / 1000000 * |ρ| ∧ |ρ * ρ| = ρ * ρ := by
  have ha := abs_nonneg ρ
  refine ⟨mul_self_nonneg ρ, ?_, ?_, abs_of_nonneg (mul_self_nonneg ρ)⟩
  · rw [← abs_mul_abs_self]; exact (mul_le_mul hρ hρ ha (by norm_num)).trans (by norm_num)
  · rw [← abs_mul_abs_self]; exact mul_le_mul_of_nonneg_right hρ ha

private theorem sh_polys {ρ : ℝ} (hρ : |ρ| ≤ 12273 / 1000000) :
    |Real.sin ρ - ρ - ρ * (ρ * ρ) * (shS3 + ρ * ρ * shS5)| ≤ 275 / 10 ^ 19 * |ρ| := by
  obtain ⟨h0, h1, -, -⟩ := sh_X hρ
  have ha := abs_nonneg ρ
  have hs := qk_polys (X := ρ * ρ) rfl (h1.trans (by norm_num))
  have hc := pm (le_refl |ρ|) (sh_cubic h0 h1)
  have hX := mul_le_mul_of_nonneg_left h1 ha
  generalize ρ * ρ = X at *
  have e : Real.sin ρ - ρ - ρ * X * (shS3 + X * shS5) =
      (Real.sin ρ - ρ - ρ * X * (qkS3 + X * (qkS5 + X * qkS7))) +
        ρ * (X * (((qkS3 : ℝ) - shS3) + X * (((qkS5 : ℝ) - shS5) + X * qkS7))) := by ring
  rw [e]; refine (abs_add_le _ _).trans ?_
  linarith only [hs, hc, hX, ha]

/-- What the polynomials ask of `r`: one rounding of `ρ`, and an absolute part. -/
def ShNear (r ρ : ℝ) : Prop :=
  |r - ρ| ≤ 1001 / 1000 * (1 / 9007199254740992) * |ρ| + 14 / 10 ^ 20

/-- `z` and `r·z`. -/
private theorem shHi_z {r ρ z r3 : ℝ} (hρ : |ρ| ≤ 12273 / 1000000) (hr : ShNear r ρ)
    (ez : |z - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200)
    (e3 : |r3 - r * z| ≤ 1 / 9007199254740992 * |r * z| + 1 / 2 ^ 200) :
    |z - ρ * ρ| ≤ 55 / 10 ^ 21 ∧ |z| ≤ 15064 / 10 ^ 8 ∧
      |r3 - ρ * (ρ * ρ)| ≤ 92 / 10 ^ 21 * |ρ| + 2 / 10 ^ 38 := by
  obtain ⟨h0, h1, h2, h3⟩ := sh_X hρ
  have ha := abs_nonneg ρ
  unfold ShNear at hr
  have hr' : |r - ρ| ≤ 1 / 10 ^ 17 := by linarith only [hr, hρ]
  have hd : |r * r - ρ * ρ| ≤ 2224 / 10 ^ 19 * (ρ * ρ) + 29 / 10 ^ 20 * |ρ| + 2 / 10 ^ 36 := by
    have e : r * r - ρ * ρ = (r - ρ) * (r - ρ) + 2 * (ρ * (r - ρ)) := by ring
    have a := pm hr' hr
    have b := pm (le_refl |ρ|) hr
    have c : |ρ| * |ρ| = ρ * ρ := abs_mul_abs_self ρ
    rw [e]; refine (abs_add_le _ _).trans ?_
    rw [abs_mul 2, abs_two]
    have d : |ρ| * (1001 / 1000 * (1 / 9007199254740992) * |ρ| + 14 / 10 ^ 20) =
      1001 / 1000 * (1 / 9007199254740992) * (ρ * ρ) + 14 / 10 ^ 20 * |ρ| := by rw [← c]; ring
    rw [d] at b
    linarith only [a, b, ha, h0]
  have hrr : |r * r| ≤ ρ * ρ + 1 / 10 ^ 15 * (ρ * ρ) + 3 / 10 ^ 19 * |ρ| + 2 / 10 ^ 36 := by
    have := abs_le_of_sub hd; rw [h3] at this; linarith only [this, h0, ha]
  have hz : |z - ρ * ρ| ≤ 334 / 10 ^ 18 * (ρ * ρ) + 30 / 10 ^ 20 * |ρ| + 3 / 10 ^ 36 := by
    rw [show z - ρ * ρ = (z - r * r) + (r * r - ρ * ρ) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [ez, hd, hrr, h0, ha]
  have hz' : |z - ρ * ρ| ≤ 55 / 10 ^ 21 := by linarith only [hz, h1, hρ]
  have hzb : |z| ≤ 15064 / 10 ^ 8 := by
    have := abs_le_of_sub hz'; rw [h3] at this; linarith only [this, h1]
  refine ⟨hz', hzb, ?_⟩
  have a := pm (le_refl |ρ|) hz'
  have b := pm hr hz'
  have c := pm hr (h3.le.trans h1)
  have c' := pm hr' (h3.le.trans h2)
  have hrz : |r * z - ρ * (ρ * ρ)| ≤ 74 / 10 ^ 21 * |ρ| + 1 / 10 ^ 38 := by
    have e : r * z - ρ * (ρ * ρ) = ρ * (z - ρ * ρ) + (r - ρ) * (z - ρ * ρ) + (r - ρ) * (ρ * ρ) := by ring
    -- `(r - ρ)·ρ²`, with `ρ² ≤ 0.0123·|ρ|` for the absolute part
    have c2 : |(r - ρ) * (ρ * ρ)| ≤ 186 / 10 ^ 22 * |ρ| := by
      rw [abs_mul, h3]
      have u1 := mul_le_mul_of_nonneg_right hr h0
      have u2 := mul_le_mul_of_nonneg_left h1 ha
      linarith only [u1, u2, h2, ha]
    rw [e]; refine (abs_add_three _ _ _).trans ?_
    linarith only [a, b, c2, ha]
  have hρ3 : |ρ * (ρ * ρ)| ≤ 15063 / 10 ^ 8 * |ρ| := by
    rw [mul_comm]; exact pm (h3.le.trans h1) le_rfl
  have hrzb := abs_le_of_sub hrz
  rw [show r3 - ρ * (ρ * ρ) = (r3 - r * z) + (r * z - ρ * (ρ * ρ)) by ring]
  refine (abs_add_le _ _).trans ?_; linarith only [e3, hrz, hrzb, hρ3, ha]

/-- What `p`, `c` and `q` may err by: one rounding, and a little for a product rounded on its own. -/
theorem weaken_21 {x z : ℝ} (h : |x - z| ≤ u * |z| + η) :
    |x - z| ≤ 1 / 9007199254740992 * |z| + 1 / 10 ^ 21 := by
  have := weaken_η h; linarith only [this]

/-- **`sin ρ - ρ`** as `r3·p`. -/
theorem shHi_sin {r ρ z r3 p : ℝ} (hρ : |ρ| ≤ 12273 / 1000000) (hr : ShNear r ρ)
    (ez : |z - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200)
    (e3 : |r3 - r * z| ≤ 1 / 9007199254740992 * |r * z| + 1 / 2 ^ 200)
    (ep : |p - (z * shS5 + shS3)| ≤ 1 / 9007199254740992 * |z * shS5 + shS3| + 1 / 10 ^ 21) :
    |r3 * p - (Real.sin ρ - ρ)| ≤ 2754 / 10 ^ 20 * |ρ| + 1 / 10 ^ 38 ∧
      |r3 * p| ≤ 252 / 10 ^ 7 * |ρ| + 1 / 10 ^ 38 := by
  obtain ⟨hz, hzb, h3⟩ := shHi_z hρ hr ez e3
  have ht := sh_polys hρ
  obtain ⟨h0, h1, h2, h3'⟩ := sh_X hρ
  have ha := abs_nonneg ρ
  have s3 : |(shS3 : ℝ)| ≤ 16667 / 100000 := by unfold shS3; push_cast; norm_num [abs_le]
  have s5 : |(shS5 : ℝ)| ≤ 84 / 10000 := by unfold shS5; push_cast; norm_num [abs_le]
  have hX : |ρ * ρ| ≤ 15063 / 10 ^ 8 := h3'.le.trans h1
  generalize ρ * ρ = X at *
  generalize (shS3 : ℝ) = S3 at *
  generalize (shS5 : ℝ) = S5 at *
  have a1 := pm hzb s5
  have a2 := pm hz s5
  have a3 := pm hX s5
  have p1 : |p - (S3 + X * S5)| ≤ 19 / 10 ^ 18 := by
    have m := abs_add_le (z * S5) S3
    rw [show p - (S3 + X * S5) = (p - (z * S5 + S3)) + (z - X) * S5 by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [ep, m, a1, a2, s3]
  have hP : |S3 + X * S5| ≤ 16668 / 100000 := by
    have m := abs_add_le S3 (X * S5); linarith only [m, a3, s3]
  have hp : |p| ≤ 16669 / 100000 := by have := abs_le_of_sub p1; linarith only [this, hP]
  have hρX : |ρ * X| ≤ 15063 / 10 ^ 8 * |ρ| := by rw [mul_comm ρ X]; exact pm hX le_rfl
  have b2 := pm h3 hp
  have b3 := pm hρX p1
  have b4 := pm hρX hP
  have d : |r3 * p - ρ * X * (S3 + X * S5)| ≤ 19 / 10 ^ 21 * |ρ| + 1 / 10 ^ 38 := by
    rw [show r3 * p - ρ * X * (S3 + X * S5) = (r3 - ρ * X) * p + ρ * X * (p - (S3 + X * S5)) by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [b2, b3, ha]
  constructor
  · rw [show r3 * p - (Real.sin ρ - ρ) =
      (r3 * p - ρ * X * (S3 + X * S5)) - (Real.sin ρ - ρ - ρ * X * (S3 + X * S5)) by ring]
    refine (abs_sub _ _).trans ?_; linarith only [d, ht, ha]
  · have := abs_le_of_sub d; linarith only [this, b4, ha]

/-- **`s·(cos ρ - 1)`** as `RN(s·z)·q`. -/
theorem shHi_cos {r ρ z r3 c q s sz : ℝ} (hρ : |ρ| ≤ 12273 / 1000000) (hr : ShNear r ρ)
    (ez : |z - r * r| ≤ 1 / 9007199254740992 * |r * r| + 1 / 2 ^ 200)
    (e3 : |r3 - r * z| ≤ 1 / 9007199254740992 * |r * z| + 1 / 2 ^ 200)
    (ec : |c - (z * qkC6 + qkC4)| ≤ 1 / 9007199254740992 * |z * qkC6 + qkC4| + 1 / 10 ^ 21)
    (eq : |q - (z * c + -1 / 2)| ≤ 1 / 9007199254740992 * |z * c + -1 / 2| + 1 / 10 ^ 21)
    (es : |sz - s * z| ≤ 1 / 9007199254740992 * |s * z| + 1 / 2 ^ 200) :
    |sz * q - s * (Real.cos ρ - 1)| ≤ 5 / 10 ^ 20 * |s| + 1 / 2 ^ 200 ∧
      |sz * q| ≤ 76 / 10 ^ 6 * |s| + 1 / 2 ^ 200 := by
  obtain ⟨hz, hzb, -⟩ := shHi_z hρ hr ez e3
  obtain ⟨h0, h1, h2, h3'⟩ := sh_X hρ
  have ht := qk_polyc (X := ρ * ρ) rfl (h1.trans (by norm_num))
  have hs := abs_nonneg s
  have c4 : |(qkC4 : ℝ)| ≤ 42 / 1000 := by unfold qkC4; push_cast; norm_num [abs_le]
  have c6 : |(qkC6 : ℝ)| ≤ 14 / 10000 := by unfold qkC6; push_cast; norm_num [abs_le]
  have hX : |ρ * ρ| ≤ 15063 / 10 ^ 8 := h3'.le.trans h1
  generalize ρ * ρ = X at *
  generalize (qkC4 : ℝ) = C4 at *
  generalize (qkC6 : ℝ) = C6 at *
  have a1 := pm hzb c6
  have a2 := pm hz c6
  have a3 := pm hX c6
  have c1 : |c - (X * C6 + C4)| ≤ 5 / 10 ^ 18 := by
    have m := abs_add_le (z * C6) C4
    rw [show c - (X * C6 + C4) = (c - (z * C6 + C4)) + (z - X) * C6 by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [ec, m, a1, a2, c4]
  have hc : |c| ≤ 43 / 1000 := by
    have := abs_le_of_sub c1
    have m := abs_add_le (X * C6) C4; linarith only [this, m, a3, c4]
  have b1 := pm hzb hc
  have b2 := pm hz hc
  have b3 := pm hX c1
  have hzc : |z * c + -1 / 2| ≤ 50001 / 100000 := (abs_add_le _ _).trans (by
    rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num [abs_of_neg]]; linarith only [b1])
  have q1 : |q - (X * (X * C6 + C4) + -1 / 2)| ≤ 56 / 10 ^ 18 := by
    rw [show q - (X * (X * C6 + C4) + -1 / 2) =
      (q - (z * c + -1 / 2)) + (z - X) * c + X * (c - (X * C6 + C4)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [eq, hzc, b2, b3]
  have hq : |q| ≤ 50002 / 100000 := by
    have := abs_le_of_sub eq; linarith only [this, hzc, eq]
  have d1 := pm hz hq
  have d2 := pm hX q1
  have hzq : |z * q - (Real.cos ρ - 1)| ≤ 38 / 10 ^ 21 := by
    rw [show z * q - (Real.cos ρ - 1) = (z - X) * q + X * (q - (X * (X * C6 + C4) + -1 / 2)) -
      (Real.cos ρ - 1 - X * (-1 / 2 + X * C4 + X * X * C6)) by ring]
    refine (abs_sub _ _).trans ?_
    have := abs_add_le ((z - X) * q) (X * (q - (X * (X * C6 + C4) + -1 / 2)))
    linarith only [this, d1, d2, ht, h1]
  have hzq' := pm hzb hq
  have f1 := pm (le_refl |s|) hzb
  have f2 := pm es hq
  have f3 := pm (le_refl |s|) hzq
  have f4 := pm (le_refl |s|) hzq'
  constructor
  · rw [show sz * q - s * (Real.cos ρ - 1) = (sz - s * z) * q + s * (z * q - (Real.cos ρ - 1)) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [f1, f2, f3, hs]
  · rw [show sz * q = (sz - s * z) * q + s * (z * q) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [f1, f2, f4, hs]

/-! ## The reduction of `p0` -/

def wP2H : Nat := 0x3c31a62634000000
def wNP3H : Nat := 0x3a6d747f23e32ed7
def shP2H : ℚ := 74025357 / 2 ^ 86
def shP3H : ℚ := -8290863736368855 / 2 ^ 141

theorem shPH_vals :
    (Fin64 (ExecFloat.Binary.ofNatBits wP2H : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wP2H : Binary64) = (shP2H : ℝ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wNP3H : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wNP3H : Binary64) = -(shP3H : ℝ)) := by
  have h2 := of_decodes (w := wP2H) (q := shP2H) (by decide +kernel)
  have h3 := of_decodes (w := wNP3H) (q := -shP3H) (by decide +kernel)
  push_cast at h3; exact ⟨h2, h3⟩

/-- `(r, rl)`. -/
def shRH (kf rh : Binary64) : Binary64 × Binary64 :=
  let p2 := kf * ExecFloat.Binary.ofNatBits wP2H
  let r := rh - p2
  (r, ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wNP3H) ((rh - r) - p2))

private theorem shP3H_err : |Real.pi / 128 - qP1 - shP2H - shP3H| ≤ 1 / 2 ^ 147 ∧
    |(shP3H : ℝ)| ≤ 299 / 10 ^ 29 := by
  have h3 := d1_P123
  constructor
  · have e : Real.pi / 128 - qP1 - shP2H - shP3H = (Real.pi / 128 - (qP1 + qP2 + qP3)) +
        ((qP2 : ℝ) + qP3 - shP2H - shP3H) := by ring
    have h : |(qP2 : ℝ) + qP3 - shP2H - shP3H| ≤ 4 / 10 ^ 45 := by
      unfold qP2 qP3 shP2H shP3H; push_cast; norm_num [abs_le]
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [h3, h]
  · unfold shP3H; push_cast; norm_num [abs_le]

/-- **The reduction of `p0`**: `r` one rounding from `ρ`, and `r + rl` within `1.5e-18·|ρ|`. -/
theorem shRH_spec {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShIn i kf rh K k ρ) :
    Fin64 (shRH kf rh).1 ∧ Fin64 (shRH kf rh).2 ∧ ShNear (val (shRH kf rh).1) ρ ∧
      |val (shRH kf rh).1 + val (shRH kf rh).2 - ρ| ≤ 15 / 10 ^ 19 * |ρ| + 7 / 10 ^ 37 +
        1 / 10 ^ 42 * |(k : ℝ)| ∧
      |val (shRH kf rh).2| ≤ 113 / 10 ^ 18 * |ρ| + 3 / 10 ^ 27 * |(k : ℝ)| + 1 / 10 ^ 30 := by
  obtain ⟨⟨f2, v2⟩, ⟨f3, v3⟩⟩ := shPH_vals
  obtain ⟨hP3, bP3⟩ := shP3H_err
  have hρ := h.bρ
  have ha := abs_nonneg ρ
  have hn := h.rh_near
  have brh := abs_le_of_sub hn
  have bk := h.bk
  have bP2 : |(shP2H : ℝ)| ≤ 957 / 10 ^ 21 := by unfold shP2H; push_cast; norm_num [abs_le]
  have hkZ : |k| ≤ 42800000 := by exact_mod_cast bk
  have hkm : |k * 74025357| < 2 ^ 53 := by rw [abs_mul]; norm_num; omega
  have ep : (k : ℝ) * shP2H = ((k * 74025357 : ℤ) : ℝ) * 2 ^ (-86 : ℤ) := by
    unfold shP2H; push_cast; norm_num; ring
  have bkP := pm bk bP2
  unfold shRH
  dsimp only
  set p2 := kf * (ExecFloat.Binary.ofNatBits wP2H : Binary64) with hp2
  have fp : Fin64 p2 := mul_fin h.fk f2 (fin_le (by rw [h.vk, v2]; linarith only [bkP]))
  have vp : val p2 = k * shP2H := by
    rw [hp2, mul_exact fp (by rw [h.vk, v2, ep]; exact onGrid_of_int _ _ hkm (by norm_num)), h.vk, v2]
  have bp : |val p2| ≤ 41 / 10 ^ 12 := by rw [vp]; linarith only [bkP]
  obtain ⟨V, hV⟩ : ∃ V, V = val rh - val p2 := ⟨_, rfl⟩
  have hVρ : V - ρ = k * (Real.pi / 128 - qP1 - shP2H - shP3H) + k * shP3H := by
    rw [hV, h.vr, vp]; ring
  have k1 := pm bk hP3
  have k2 := pm bk bP3
  have hVd : |V - ρ| ≤ 13 / 10 ^ 20 := by
    rw [hVρ]; refine (abs_add_le _ _).trans ?_; linarith only [k1, k2]
  have bV := abs_le_of_sub hVd
  have fr : Fin64 (rh - p2) := sub_fin h.fr fp (fin_le (by rw [← hV]; linarith only [bV, hρ]))
  have vr : val (rh - p2) = Model.roundAt fmt V := by rw [sub_val fr, ← hV]
  set r := rh - p2 with hr
  have er : |val r - V| ≤ 1 / 9007199254740992 * |V| + 1 / 2 ^ 200 := by
    rw [vr]; exact weaken_η (roundAt_err V)
  have br := abs_le_of_sub er
  have b1 : |val rh - val r| ≤ 42 / 10 ^ 12 := by
    rw [show val rh - val r = val p2 - (val r - V) by rw [hV]; ring]
    refine (abs_sub _ _).trans ?_; linarith only [bp, er, bV, hρ]
  have fd1 : Fin64 (rh - r) := sub_fin h.fr fr (fin_le (by linarith only [b1]))
  have ed1 := weaken_η (roundAt_err (val rh - val r))
  rw [← sub_val fd1] at ed1
  have bd1 := abs_le_of_sub ed1
  have b2 : |val (rh - r) - val p2| ≤ 1 := by
    refine (abs_sub _ _).trans ?_; linarith only [bd1, b1, bp]
  have fd : Fin64 (rh - r - p2) := sub_fin fd1 fp (fin_le (b2.trans (by norm_num)))
  -- `d` is the rounding error of `r`
  have hd : |val (rh - r - p2) - (V - val r)| ≤ 13 / 10 ^ 19 * |V| + 1 / 10 ^ 58 := by
    by_cases hc : |V| < 1 / 2 ^ 33
    · have hVg : OnGrid V := by
        rcases h.gr with ⟨j, hj⟩ | h0
        · have e : V = ((j * 2 ^ 27 - k * 74025357 : ℤ) : ℝ) * 2 ^ (-86 : ℤ) := by
            rw [hV, hj, vp, ep]; push_cast; norm_num; ring
          have hb : |j * 2 ^ 27 - k * 74025357| < 2 ^ 53 := by
            have h1 : |((j * 2 ^ 27 - k * 74025357 : ℤ) : ℝ)| < 2 ^ 53 := by
              rw [e, abs_mul, abs_of_pos (two_zpow_pos _)] at hc
              norm_num at hc ⊢; linarith only [hc]
            exact_mod_cast h1
          rw [e]; exact onGrid_of_int _ _ hb (by norm_num)
        · have : val p2 = 0 := by rw [vp, h0]; simp
          rw [hV, this, sub_zero]; exact onGrid_val h.fr
      have vr' : val r = V := by rw [vr, roundAt_of_onGrid hVg]
      have e1 : val rh - val r = val p2 := by rw [vr', hV]; ring
      have vd1 : val (rh - r) = val p2 := by
        rw [sub_exact fd1 (by rw [e1]; exact onGrid_val fp), e1]
      have vd : val (rh - r - p2) = 0 := by
        rw [sub_exact fd (by rw [vd1, sub_self]; simpa using onGrid_int 0 (by norm_num)), vd1, sub_self]
      rw [vd, vr', sub_self, sub_self, abs_zero]; positivity
    · rw [not_lt] at hc
      -- `rh` and `r` are close, against `r`: their difference is exact
      have vd1 : val (rh - r) = val rh - val r := by
        have b0 : |val rh - val r| ≤ |val r| / 2 := by
          have g := abs_sub_abs_le_abs_sub V (val r)
          rw [abs_sub_comm V] at g
          linarith only [b1, hc, g, er]
        have hpos : 0 < val rh * val r := by
          have hr0 : 0 < |val r| := by
            have g := abs_sub_abs_le_abs_sub V (val r)
            rw [abs_sub_comm V] at g
            linarith only [hc, g, er]
          have e : val rh * val r = val r * val r + (val rh - val r) * val r := by ring
          have g := neg_abs_le ((val rh - val r) * val r)
          rw [abs_mul] at g
          have g2 := mul_le_mul_of_nonneg_right b0 (abs_nonneg (val r))
          have g3 : |val r| * |val r| = val r * val r := abs_mul_abs_self _
          have g4 := mul_pos hr0 hr0
          rw [e]; linarith only [g, g2, g3, g4]
        have g := abs_sub_abs_le_abs_sub (val r) (val rh)
        have g' := abs_sub_abs_le_abs_sub (val rh) (val r)
        rw [abs_sub_comm (val r)] at g
        exact (sub_val fd1).trans (sterbenz_of_mul_pos (onGrid_val h.fr) (onGrid_val fr) hpos
          (by linarith only [g', b0, abs_nonneg (val r)]) (by linarith only [g, b0, abs_nonneg (val r)]))
      have z0 : |val (rh - r) - (val rh - val r)| = 0 := by rw [vd1, sub_self, abs_zero]
      have ed := weaken_η (roundAt_err (val (rh - r) - val p2))
      rw [← sub_val fd] at ed
      have e1 : val (rh - r) - val p2 = (val (rh - r) - (val rh - val r)) - (val r - V) := by
        rw [hV]; ring
      have b3 := abs_sub (val (rh - r) - (val rh - val r)) (val r - V)
      rw [← e1] at b3
      have e2 : val (rh - r - p2) - (V - val r) = (val (rh - r - p2) - (val (rh - r) - val p2)) +
        (val (rh - r) - (val rh - val r)) := by rw [hV]; ring
      rw [e2]; refine (abs_add_le _ _).trans ?_
      linarith only [ed, z0, b3, er, hc]
  generalize rh - r - p2 = d at hd fd ⊢
  have hVr : |V - val r| ≤ 1 / 9007199254740992 * |V| + 1 / 2 ^ 200 := by rw [abs_sub_comm]; exact er
  have bd := abs_le_of_sub hd
  have fl : Fin64 (ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wNP3H) d) :=
    fma_fin h.fk f3 fd (fin_le (by
      rw [h.vk, v3]; refine (abs_add_le _ _).trans ?_
      rw [mul_neg, abs_neg]; linarith only [k2, bd, hVr, bV, hρ]))
  have el := weaken_η (roundAt_err (val kf * val (ExecFloat.Binary.ofNatBits wNP3H : Binary64) + val d))
  rw [← fma_val fl, h.vk, v3] at el
  generalize val (ExecFloat.Binary.fma kf (ExecFloat.Binary.ofNatBits wNP3H) d) = L at el ⊢
  have m := abs_add_le ((k : ℝ) * -shP3H) (val d)
  have k3 := pm (le_refl |(k : ℝ)|) bP3
  rw [show |(k : ℝ) * -shP3H| = |(k : ℝ) * shP3H| by rw [mul_neg, abs_neg]] at m
  refine ⟨fr, fl, ?_, ?_, ?_⟩
  · unfold ShNear
    rw [show val r - ρ = (val r - V) + (V - ρ) by ring]
    refine (abs_add_le _ _).trans ?_; linarith only [er, hVd, bV, ha]
  · have e : val r + L - ρ = (L - (k * -shP3H + val d)) + (val d - (V - val r)) +
        k * (Real.pi / 128 - qP1 - shP2H - shP3H) := by
      have := hVρ; linear_combination this
    rw [e]; refine (abs_add_three _ _ _).trans ?_
    linarith only [el, m, hd, k1, k3, bd, hVr, bV, ha, abs_nonneg (k : ℝ)]
  · have := abs_le_of_sub el
    linarith only [this, m, k3, bd, hVr, bV, ha, abs_nonneg (k : ℝ)]

end Mathri.Sin
