/-
The accuracy of the positive path of `Mathri.Pi.F32.Mod1.Fn` for `sinpi` and `cospi`, on
`0 ≤ a < 2^24` off the special points:

* `sinpi`: `sin(πa) = ±sin(πr)` and the result is `±K(r)`: within `ε·2^24 + 1/2` ulp, the half
  ulp from the kernel's underflow;
* `cospi`: `cos(πa) = sin(π(1/2 - a))`, and `w = 1/2 - a1` is exact but below `a = 1/4`, where it
  is within `2^-26` of `1/2 - a` in `[1/4, 1/2]`. There `sin` moves by at most
  `cos(π/4)·π·2^-26 < 0.556·2^-24`, and `cos(πa) ≥ 1/2` has an ulp of `2^-24`: within
  `ε·2^24 + 9/16` ulp.
-/
module

public import Mathri.Pi.F32.Mod1.Core

@[expose] public section

namespace Mathri.Pi.Mod1

open Mathri.F32 Mathri.Kernel Mathri.Pi FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

variable {nf : Bool} {c : Binary32} {cs : List Binary32} {ε : ℝ}

/-- `K(r)` is at most `2` in magnitude. -/
theorem k_le2 (hK : KOK nf c cs ε) {r : Binary32} (hr : Fin32 r) (h2 : |val r| ≤ 1 / 2) :
    |val (kK nf c cs r)| ≤ 2 := by
  obtain ⟨-, ke⟩ := hK.k r hr h2
  have hs := Real.abs_sin_le_one (Real.pi * val r)
  have hε := hK.ε1
  rw [show (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 by norm_num] at hε
  have hη : η ≤ 1 / 2 := by rw [η_eq]; norm_num
  have h1 := abs_sub_abs_le_abs_sub (val (kK nf c cs r)) (Real.sin (Real.pi * val r))
  have h2 := mul_le_mul hε hs (abs_nonneg _) (by norm_num)
  generalize η = Y at *
  linarith only [h1, ke, h2, hη, hs]

/-- The common tail: `flip(K(r)) + 0` from `w = n + r`. -/
theorem tail_spec (hK : KOK nf c cs ε) {w : Binary32} (hw : Fin32 w) (h5 : |val w| ≤ 5 / 2) :
    ∃ n : ℤ, val w = n + val (mR w) ∧
      Fin32 (flip (kK nf c cs (mR w)) (mT w) + ExecFloat.Binary.ofNatBits 0) ∧
      |val (flip (kK nf c cs (mR w)) (mT w) + ExecFloat.Binary.ofNatBits 0) -
          sgn n * Real.sin (Real.pi * val (mR w))| ≤
        ε * |sgn n * Real.sin (Real.pi * val (mR w))| + η := by
  obtain ⟨rf, -, r2, n, hwn, hpar, -, -⟩ := mR_spec hw h5
  obtain ⟨kf, ke⟩ := hK.k _ rf r2
  obtain ⟨ff, fv⟩ := flip_spec kf (mT w) hpar
  obtain ⟨yf, yv⟩ := add_zero_val ff (by
    rw [fv, abs_mul, sgn_abs, one_mul]; exact k_le2 hK rf r2)
  refine ⟨n, hwn, yf, ?_⟩
  rw [yv, fv, ← mul_sub, abs_mul, abs_mul, sgn_abs, one_mul, one_mul]
  exact ke

/-- **`sinpi`** on the positive path. -/
theorem pos_sin (hK : KOK nf c cs ε) {p : ℤ} (hp : ε * 2 ^ 24 + 1 / 2 ≤ 2 ^ p) {a : Binary32}
    (ha : Fin32 a) (h0 : 0 ≤ val a) (h24 : val a < 2 ^ 24) (hns : ∀ n : ℤ, val a ≠ n) :
    Acc32 (some p) (mPos nf c cs .sin a) (Real.sin (Real.pi * val a)) := by
  obtain ⟨M, hA⟩ := mA_A1 ha h0 h24
  obtain ⟨n, hwn, yf, ye⟩ := tail_spec hK hA.fin (hA.le2.trans (by norm_num))
  have hv : Real.sin (Real.pi * val a) = sgn n * Real.sin (Real.pi * val (mR (mA a))) := by
    rw [← sin_shift M n, ← hwn, hA.val_eq]; ring_nf
  rw [hv]
  exact acc_of_err yf (hv ▸ sin_pi_ne_zero hns) hK.ε0 ye hp

/-- `|sin x - sin y| ≤ cos(π/4)·|x - y|` for `x, y ∈ [π/4, π/2]`. -/
theorem sin_sub_le {x y : ℝ} (hx1 : Real.pi / 4 ≤ x) (hx2 : x ≤ Real.pi / 2)
    (hy1 : Real.pi / 4 ≤ y) (hy2 : y ≤ Real.pi / 2) :
    |Real.sin x - Real.sin y| ≤ Real.sqrt 2 / 2 * |x - y| := by
  rw [Real.sin_sub_sin, abs_mul, abs_mul, abs_two]
  have hc0 : 0 ≤ Real.cos ((x + y) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith only [hx1, hy1, Real.pi_pos],
      by linarith only [hx2, hy2]⟩
  have hc : Real.cos ((x + y) / 2) ≤ Real.sqrt 2 / 2 := by
    rw [← Real.cos_pi_div_four]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith only [Real.pi_pos])
      (by linarith only [hx2, hy2, Real.pi_pos]) (by linarith only [hx1, hy1])
  have hs : |Real.sin ((x - y) / 2)| ≤ |x - y| / 2 := by
    have := Real.abs_sin_le_abs (x := (x - y) / 2)
    rw [abs_div, abs_two] at this; exact this
  rw [abs_of_nonneg hc0]
  have := mul_le_mul hs hc hc0 (by positivity)
  nlinarith only [this]

/-- `cos(π/4)·π/4 < 0.5554`. -/
theorem sqrt2_pi_le : Real.sqrt 2 / 2 * Real.pi / 4 ≤ 5554 / 10000 := by
  have h2 : Real.sqrt 2 ≤ 14143 / 10000 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hp := Real.pi_lt_d4
  have h0 := Real.sqrt_nonneg 2
  have := mul_le_mul h2 hp.le Real.pi_pos.le (by norm_num)
  norm_num at this ⊢
  linarith only [this]

/-- **`cospi`** on the positive path. -/
theorem pos_cos (hK : KOK nf c cs ε) {p : ℤ} (hp : ε * 2 ^ 24 + 9 / 16 ≤ 2 ^ p) {a : Binary32}
    (ha : Fin32 a) (h0 : 0 ≤ val a) (h24 : val a < 2 ^ 24) (hns : ∀ n : ℤ, val a ≠ n + 1 / 2) :
    Acc32 (some p) (mPos nf c cs .cos a) (Real.cos (Real.pi * val a)) := by
  obtain ⟨M, hA⟩ := mA_A1 ha h0 h24
  obtain ⟨wf, w5, -, hcase⟩ := mWcos_spec ha h0 hA
  obtain ⟨n, hwn, yf, ye⟩ := tail_spec hK wf w5
  show Acc32 _ (flip (kK nf c cs (mR (chalf - mA a))) (mT (chalf - mA a)) +
    ExecFloat.Binary.ofNatBits 0) _
  have hsw : Real.sin (Real.pi * val (chalf - mA a)) =
      sgn n * Real.sin (Real.pi * val (mR (chalf - mA a))) := by
    rw [← sin_shift 0 n, ← hwn]; ring_nf
  rw [← hsw] at ye
  have hcv : Real.cos (Real.pi * val a) = Real.sin (Real.pi * (1 / 2 - val a)) := by
    rw [← Real.sin_pi_div_two_sub]; ring_nf
  have hv0 := cos_pi_ne_zero hns
  rcases hcase with hex | ⟨hA4, ha1, hlo, hhi, hd⟩
  · -- exact: `cos(πa) = sin(π(w - 4M)) = sin(πw)`
    have hv : Real.cos (Real.pi * val a) = Real.sin (Real.pi * val (chalf - mA a)) := by
      rw [hcv, hex, hA.val_eq]
      have := sin_shift (-M) 0 (1 / 2 - (val a - 4 * M))
      rw [sgn, ite_eq_right (by decide), one_mul] at this
      rw [← this]; push_cast; ring_nf
    rw [hv]
    exact acc_of_err yf (hv ▸ hv0) hK.ε0 ye (by linarith only [hp])
  · -- below `1/4`
    have hx : 1 / 4 ≤ 1 / 2 - val a := by linarith only [hA4]
    have hx' : 1 / 2 - val a ≤ 1 / 2 := by linarith only [h0]
    have hD : |Real.sin (Real.pi * val (chalf - mA a)) - Real.sin (Real.pi * (1 / 2 - val a))| ≤
        5554 / 10000 * 2 ^ (-24 : ℤ) := by
      have hpi := Real.pi_pos
      refine (sin_sub_le (by nlinarith only [hlo, hpi]) (by nlinarith only [hhi, hpi])
        (by nlinarith only [hx, hpi]) (by nlinarith only [hx', hpi])).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos hpi, ← ha1]
      have := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2 * Real.pi)
      have e : (2 : ℝ) ^ (-26 : ℤ) = 2 ^ (-24 : ℤ) / 4 := by norm_num
      rw [e] at this
      have h2 := mul_le_mul_of_nonneg_right sqrt2_pi_le (by positivity : (0 : ℝ) ≤ 2 ^ (-24 : ℤ))
      nlinarith only [this, h2]
    rw [hcv]
    set v := Real.sin (Real.pi * (1 / 2 - val a))
    set s := Real.sin (Real.pi * val (chalf - mA a))
    have hv2 : 1 / 2 ≤ v := by
      have : Real.cos (Real.pi * val a) ≥ 1 / 2 := by
        rw [← Real.cos_pi_div_three]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
          (by linarith only [Real.pi_pos]) (by nlinarith only [hA4, Real.pi_pos])
      rw [← hcv]; exact this
    have hv1 : v ≤ 1 := Real.sin_le_one _
    have hU := ulp_ge_pow (v := v) (E := -1) (by rw [abs_of_pos (by linarith only [hv2])]; norm_num; exact hv2)
    rw [show (-1 : ℤ) - 23 = -24 by norm_num] at hU
    have hU1 := ulp_ge v
    refine ⟨yf, ?_⟩
    have hs : |s| ≤ |v| + 5554 / 10000 * 2 ^ (-24 : ℤ) := by
      have := abs_sub_abs_le_abs_sub s v; linarith only [this, hD]
    have hε := hK.ε0
    have hε1 := hK.ε1
    have hεs := mul_le_mul_of_nonneg_left hs hε
    have hεv : ε * |v| ≤ ε * 2 ^ 24 * ulp v := by
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hU1
      have := mul_le_mul_of_nonneg_left hU1 hε
      nlinarith only [this]
    have hpU := mul_le_mul_of_nonneg_right hp (le_trans (by positivity) hU)
    have hη : η ≤ 2 ^ (-24 : ℤ) / 2 ^ 100 := by rw [η_eq]; norm_num
    have h12 : ε * (5554 / 10000 * 2 ^ (-24 : ℤ)) ≤ 2 ^ (-24 : ℤ) / 1000 := by
      have : ε ≤ 1 / 4096 := by rw [show (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 by norm_num] at hε1; exact hε1
      have h24 : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
      nlinarith only [this, hε, h24]
    have t := abs_sub_le (val (flip (kK nf c cs (mR (chalf - mA a))) (mT (chalf - mA a)) +
      ExecFloat.Binary.ofNatBits 0)) s v
    generalize ulp v = U at *
    generalize (2 : ℝ) ^ (-24 : ℤ) = q at *
    generalize η = Y at *
    have k1 : ε * |s| ≤ ε * |v| + ε * (5554 / 10000 * q) := by rw [← mul_add]; exact hεs
    have k2 : (5554 / 10000 + 1 / 1000 + 1 / 2 ^ 100 : ℝ) * q ≤ 9 / 16 * U := by
      have : (0 : ℝ) ≤ q := by
        have h1 := abs_nonneg v
        have := abs_sub_abs_le_abs_sub s v
        linarith only [hD, this, abs_nonneg s, abs_nonneg (s - v)]
      nlinarith only [hU, this]
    have k3 : (ε * 2 ^ 24 + 9 / 16) * U = ε * 2 ^ 24 * U + 9 / 16 * U := by ring
    linarith only [t, ye, hD, k1, hεv, hpU, hη, h12, k2, k3]

end Mathri.Pi.Mod1
