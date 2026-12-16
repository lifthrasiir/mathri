/-
The accuracy of the positive path of `Mathri.Pi.F32.Mod1.Fn` for `tanpi`, on `0 ≤ a < 2^24` off the
zeros and poles: `tan(πa) = sin(πr)/cos(πr)`, the numerator `±K(r)` and the denominator
`±K(h)` with the same sign, `h = 1/2 - |r|`.

* `h` is exact for `|r| ≥ 1/4`, where `sin(πh) = cos(πr)`; below, it is within `2^-26` and
  `cos(πr) ≥ cos(π/4)`, so `K(h)` is within `ε + 0.8·2^-24` of `cos(πr)`, relative.
* The quotient (`Mathri.Pi.F32.Mod1.Quot`) adds the kernel's `η` of the numerator, at most one
  ulp, and the rounding of the division.
-/
module

public import Mathri.Pi.F32.Mod1.Acc
public import Mathri.Pi.F32.Mod1.Quot
public import Mathri.Pi.F32.Red

@[expose] public section

namespace Mathri.Pi.Mod1

open Mathri.F32 Mathri.Kernel Mathri.Pi FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

variable {nf : Bool} {c : Binary32} {cs : List Binary32} {ε : ℝ}

/-- `chalf - |r|` against `cos(πr)`: `K(h)` within `ε + 0.8·2^-24` relative, for `|r| < 1/2`
a multiple of `2^-25` from `1/4` on. -/
theorem den_err (hK : KOK nf c cs ε) {r : Binary32} (hr : Fin32 r) (h2 : |val r| < 1 / 2) :
    Fin32 (kK nf c cs (chalf - ExecFloat.Binary.abs r)) ∧
      |val (kK nf c cs (chalf - ExecFloat.Binary.abs r)) - Real.cos (Real.pi * val r)| ≤
        (ε + 8 / 10 * 2 ^ (-24 : ℤ)) * |Real.cos (Real.pi * val r)| ∧
      (2 : ℝ) ^ (-24 : ℤ) ≤ |Real.cos (Real.pi * val r)| := by
  obtain ⟨hf, hv⟩ := chalf_dec
  push_cast at hv
  have arf := abs_fin hr
  have arv := val_abs hr
  have hpi := Real.pi_pos
  have hε := hK.ε0
  have hε1 := hK.ε1
  rw [show (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 by norm_num] at hε1
  have hcos : Real.sin (Real.pi * (1 / 2 - |val r|)) = Real.cos (Real.pi * val r) := by
    rw [show Real.pi * (1 / 2 - |val r|) = Real.pi / 2 - |Real.pi * val r| by
      rw [abs_mul, abs_of_pos hpi]; ring, Real.sin_pi_div_two_sub, Real.cos_abs]
  have hq : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
  by_cases h4 : 1 / 4 ≤ |val r|
  · -- exact
    obtain ⟨k, hk⟩ := mult_of_ge arf (-2) (by rw [arv, abs_abs]; norm_num; exact h4)
    rw [arv, show (-2 : ℤ) - 23 = -25 by norm_num] at hk
    have e : val chalf - val (ExecFloat.Binary.abs r) = ((2 ^ 24 - k : ℤ) : ℝ) * 2 ^ (-25 : ℤ) := by
      rw [hv, arv, hk]; push_cast; norm_num; ring
    have hb : |val chalf - val (ExecFloat.Binary.abs r)| ≤ 1 / 4 := by
      rw [hv, arv, abs_le]; constructor <;> linarith only [h4, h2]
    have hhf : Fin32 (chalf - ExecFloat.Binary.abs r) := sub_fin hf arf (hb.trans (by norm_num))
    have hg : OnGrid (val chalf - val (ExecFloat.Binary.abs r)) := by
      rw [e]
      refine onGrid_mul_le _ _ (by norm_num) ?_
      rw [← e]; exact hb.trans (by norm_num)
    have hhv : val (chalf - ExecFloat.Binary.abs r) = 1 / 2 - |val r| := by
      rw [sub_exact hhf hg, hv, arv]
    have hpos : (1 : ℝ) ≤ 2 ^ 24 - k := by
      have h1 : (k : ℝ) * 2 ^ (-25 : ℤ) < 1 / 2 := by rw [← hk]; exact h2
      have h1' : (k : ℝ) < 2 ^ 24 := by
        rw [show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num] at h1; linarith only [h1]
      have : k < 2 ^ 24 := by exact_mod_cast h1'
      have : k ≤ 2 ^ 24 - 1 := by omega
      have : (k : ℝ) ≤ 2 ^ 24 - 1 := by exact_mod_cast this
      linarith only [this]
    have hh25 : (2 : ℝ) ^ (-25 : ℤ) ≤ 1 / 2 - |val r| := by
      rw [hk, show (2 : ℝ) ^ (-25 : ℤ) = 1 / 2 ^ 25 by norm_num]
      linarith only [hpos]
    have hh2 : |val (chalf - ExecFloat.Binary.abs r)| ≤ 1 / 2 := by
      rw [hhv, abs_le]; constructor <;> linarith only [h2, abs_nonneg (val r)]
    obtain ⟨kf, ke⟩ := hK.k _ hhf hh2
    rw [hhv, hcos] at ke
    have hge : (2 : ℝ) ^ (-24 : ℤ) ≤ |Real.cos (Real.pi * val r)| := by
      have := sin_pi_ge (r := 1 / 2 - |val r|) (by
        rw [abs_le]; constructor <;> linarith only [h2, abs_nonneg (val r)])
      rw [hcos, abs_of_pos (by linarith only [hh25, two_zpow_pos (-25)])] at this
      have e2 : (2 : ℝ) ^ (-24 : ℤ) = 2 * 2 ^ (-25 : ℤ) := by norm_num
      rw [e2]
      generalize (2 : ℝ) ^ (-25 : ℤ) = q at *
      linarith only [this, hh25]
    refine ⟨kf, ?_, hge⟩
    have hη : η ≤ 8 / 10 * 2 ^ (-24 : ℤ) * |Real.cos (Real.pi * val r)| := by
      have : η ≤ 8 / 10 * 2 ^ (-24 : ℤ) * 2 ^ (-24 : ℤ) := by rw [η_eq]; norm_num
      have h' := mul_le_mul_of_nonneg_left hge (by positivity : (0 : ℝ) ≤ 8 / 10 * 2 ^ (-24 : ℤ))
      linarith only [this, h']
    rw [add_mul]
    generalize η = Y at *
    linarith only [ke, hη]
  · -- within `2^-26`, `cos(πr) ≥ cos(π/4)`
    push Not at h4
    obtain ⟨hhf, hlo, hhi, hd⟩ := half_sub arf (by rw [arv]; exact abs_nonneg _)
      (by rw [arv]; exact h4.le)
    rw [arv] at hd
    have hh2 : |val (chalf - ExecFloat.Binary.abs r)| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith only [hlo, hhi]
    obtain ⟨kf, ke⟩ := hK.k _ hhf hh2
    have hC : 7071 / 10000 ≤ Real.cos (Real.pi * val r) := by
      have hs2 : (7071 / 10000 : ℝ) ≤ Real.sqrt 2 / 2 := by
        have : (14142 / 10000 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
        linarith only [this]
      refine hs2.trans ?_
      rw [← Real.cos_pi_div_four, ← Real.cos_abs (Real.pi * val r), abs_mul, abs_of_pos hpi]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity)
        (by linarith only [hpi]) (by nlinarith only [h4.le, hpi])
    set C := Real.cos (Real.pi * val r)
    set s := Real.sin (Real.pi * val (chalf - ExecFloat.Binary.abs r))
    have hx : 1 / 4 ≤ 1 / 2 - |val r| := by linarith only [h4]
    have hx' : 1 / 2 - |val r| ≤ 1 / 2 := by linarith only [abs_nonneg (val r)]
    have hD : |s - C| ≤ 5554 / 10000 * 2 ^ (-24 : ℤ) := by
      rw [← hcos]
      refine (sin_sub_le (by nlinarith only [hlo, hpi]) (by nlinarith only [hhi, hpi])
        (by nlinarith only [hx, hpi]) (by nlinarith only [hx', hpi])).trans ?_
      rw [← mul_sub, abs_mul, abs_of_pos hpi]
      have := mul_le_mul_of_nonneg_left hd (by positivity : (0 : ℝ) ≤ Real.sqrt 2 / 2 * Real.pi)
      have e : (2 : ℝ) ^ (-26 : ℤ) = 2 ^ (-24 : ℤ) / 4 := by norm_num
      rw [e] at this
      have h2' := mul_le_mul_of_nonneg_right sqrt2_pi_le hq.le
      nlinarith only [this, h2']
    have hCa : |C| = C := abs_of_pos (by linarith only [hC])
    refine ⟨kf, ?_, by rw [hCa]; refine le_trans ?_ hC; norm_num⟩
    have hs : |s| ≤ C + 5554 / 10000 * 2 ^ (-24 : ℤ) := by
      have := abs_sub_abs_le_abs_sub s C; rw [hCa] at this; linarith only [this, hD]
    have hη : η ≤ 2 ^ (-24 : ℤ) / 2 ^ 100 := by rw [η_eq]; norm_num
    have k1 := mul_le_mul_of_nonneg_left hs hε
    have k2 : ε * (5554 / 10000 * 2 ^ (-24 : ℤ)) ≤ 2 ^ (-24 : ℤ) / 1000 := by
      nlinarith only [hε1, hε, hq]
    have k3 : 8 / 10 * 2 ^ (-24 : ℤ) * (7071 / 10000) ≤ 8 / 10 * 2 ^ (-24 : ℤ) * C :=
      mul_le_mul_of_nonneg_left hC (by positivity)
    have t := abs_sub_le (val (kK nf c cs (chalf - ExecFloat.Binary.abs r))) s C
    rw [hCa, add_mul]
    generalize (2 : ℝ) ^ (-24 : ℤ) = q at *
    generalize η = Y at *
    nlinarith only [t, ke, hD, k1, k2, k3, hη, hq]

/-- The accuracy `tanpi` reaches from a kernel within `ε`. -/
noncomputable def tanB (ε : ℝ) : ℝ :=
  (2 * ε + 8 / 10 * 2 ^ (-24 : ℤ)) * (1 + 2 * (ε + 8 / 10 * 2 ^ (-24 : ℤ))) * 2 ^ 24 + 3

/-- **`tanpi`** on the positive path. -/
theorem pos_tan (hK : KOK nf c cs ε) {p : ℤ} (hp : tanB ε ≤ 2 ^ p) {a : Binary32}
    (ha : Fin32 a) (h0 : 0 ≤ val a) (h24 : val a < 2 ^ 24) (hns : ∀ n : ℤ, 2 * val a ≠ n) :
    Acc32 (some p) (mPos nf c cs .tan a) (Real.tan (Real.pi * val a)) := by
  obtain ⟨M, hA⟩ := mA_A1 ha h0 h24
  obtain ⟨rf, -, r2, n, hwn, hpar, -, -⟩ := mR_spec hA.fin (hA.le2.trans (by norm_num))
  set r := mR (mA a)
  have hav : val a = 4 * M + (n + val r) := by rw [← hwn, hA.val_eq]; ring
  have hr0 : val r ≠ 0 := fun h => hns (2 * (4 * M + n)) (by rw [hav, h]; push_cast; ring)
  have hr2 : |val r| < 1 / 2 := by
    rcases lt_or_eq_of_le r2 with h | h
    · exact h
    · exfalso
      rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1 / 2) |>.1 h with e | e
      · exact hns (8 * M + 2 * n + 1) (by rw [hav, e]; push_cast; ring)
      · exact hns (8 * M + 2 * n - 1) (by rw [hav, e]; push_cast; ring)
  -- the numerator
  obtain ⟨kf, ke⟩ := hK.k _ rf r2
  obtain ⟨ff, fv⟩ := flip_spec kf (mT (mA a)) hpar
  obtain ⟨yf, yv⟩ := add_zero_val ff (by
    rw [fv, abs_mul, sgn_abs, one_mul]; exact k_le2 hK rf r2)
  -- the denominator
  obtain ⟨df, de, dge⟩ := den_err hK rf hr2
  obtain ⟨gf, gv⟩ := flip_spec df (mT (mA a)) hpar
  show Acc32 _ ((flip (kK nf c cs r) (mT (mA a)) + ExecFloat.Binary.ofNatBits 0) /
    flip (kK nf c cs (chalf - ExecFloat.Binary.abs r)) (mT (mA a))) _
  have hS := sin_pi_ge (r := val r) r2
  have hS0 : 0 < |Real.sin (Real.pi * val r)| := lt_of_lt_of_le (by positivity) hS
  have htan : Real.tan (Real.pi * val a) =
      (sgn n * Real.sin (Real.pi * val r)) / (sgn n * Real.cos (Real.pi * val r)) := by
    rw [Real.tan_eq_sin_div_cos, hav, sin_shift, cos_shift]
  rw [htan]
  have hε := hK.ε0
  have hε1 := hK.ε1
  have hq : (0 : ℝ) < 2 ^ (-24 : ℤ) := by positivity
  have hε1' : ε ≤ 2 ^ (-11 : ℤ) := hε1.trans (by norm_num)
  have he2 : ε + 8 / 10 * 2 ^ (-24 : ℤ) ≤ 2 ^ (-11 : ℤ) := by
    rw [show (2 : ℝ) ^ (-12 : ℤ) = 1 / 4096 by norm_num] at hε1
    rw [show (2 : ℝ) ^ (-11 : ℤ) = 1 / 2048 by norm_num, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num]
    linarith only [hε1]
  have hY1 : sgn n * Real.sin (Real.pi * val r) ≠ 0 := by
    rw [← abs_pos, abs_mul, sgn_abs, one_mul]; exact hS0
  refine quot_acc yf gf (e1 := ε) (e2 := ε + 8 / 10 * 2 ^ (-24 : ℤ)) (η1 := η) ?_ ?_ hε hε1'
    (by positivity) he2 (by rw [η_eq]; norm_num) hY1 ?_ ?_ ?_ (by
      unfold tanB at hp; convert hp using 3; ring)
  · rw [yv, fv, ← mul_sub, abs_mul, abs_mul, sgn_abs, one_mul, one_mul]; exact ke
  · rw [gv, ← mul_sub, abs_mul, abs_mul, sgn_abs, one_mul, one_mul]; exact de
  · rw [abs_mul, sgn_abs, one_mul]; exact Real.abs_sin_le_one _
  · rw [abs_mul, sgn_abs, one_mul]; exact le_trans (by norm_num) dge
  · -- `η ≤ |Y2|·ulp(Y1/Y2)`
    rw [abs_mul, sgn_abs, one_mul]
    set Z := sgn n * Real.sin (Real.pi * val r) / (sgn n * Real.cos (Real.pi * val r))
    have hC0 : 0 < |Real.cos (Real.pi * val r)| := lt_of_lt_of_le hq dge
    have hZ0 : Z ≠ 0 := div_ne_zero hY1 (by
      rw [← abs_pos, abs_mul, sgn_abs, one_mul]; exact hC0)
    have hU2 := ulp_ge_min hZ0
    have hU1 := ulp_ge Z
    have hZa : |Z| * |Real.cos (Real.pi * val r)| = |Real.sin (Real.pi * val r)| := by
      have hs0 : sgn n ≠ 0 := by rw [← abs_pos, sgn_abs]; norm_num
      have hc0 : Real.cos (Real.pi * val r) ≠ 0 := abs_pos.1 hC0
      simp only [Z]; rw [← abs_mul]; congr 1; field_simp
    have hη : η = 2 ^ (-149 : ℤ) / 2 := by rw [η_eq]; norm_num
    by_cases hc : 1 / 2 ≤ |Real.cos (Real.pi * val r)|
    · have := mul_le_mul hc hU2 (by positivity) (abs_nonneg _)
      rw [hη]
      generalize (2 : ℝ) ^ (-149 : ℤ) = A at *
      linarith only [this]
    · push Not at hc
      have hsq := Real.sin_sq_add_cos_sq (Real.pi * val r)
      have hs2 : 1 / 2 ≤ |Real.sin (Real.pi * val r)| := by
        rw [← sq_abs (Real.sin _), ← sq_abs (Real.cos _)] at hsq
        nlinarith only [hsq, hc, abs_nonneg (Real.sin (Real.pi * val r)),
          abs_nonneg (Real.cos (Real.pi * val r))]
      have h1 := mul_le_mul_of_nonneg_left hU1 (abs_nonneg (Real.cos (Real.pi * val r)))
      have h3 : 2 ^ (-24 : ℤ) * (1 / 2) ≤ |Real.cos (Real.pi * val r)| * (2 ^ (-24 : ℤ) * |Z|) := by
        rw [mul_left_comm, mul_comm (|Real.cos _|), hZa]
        exact mul_le_mul_of_nonneg_left hs2 hq.le
      have h4 : 2 ^ (-149 : ℤ) / 2 ≤ (2 : ℝ) ^ (-24 : ℤ) * (1 / 2) := by norm_num
      rw [hη]
      generalize (2 : ℝ) ^ (-149 : ℤ) = A at *
      generalize (2 : ℝ) ^ (-24 : ℤ) = B at *
      linarith only [h1, h3, h4]

end Mathri.Pi.Mod1
