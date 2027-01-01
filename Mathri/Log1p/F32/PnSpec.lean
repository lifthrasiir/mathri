/-
The binary32 `log1pf_pN` (`Mathri.Log1p.F32.PnFn`) against their promise: within `2^N` ulp, with
no axiom. The fast paths, with FMA (`l1p32Fast_wide`) and without (`l1pn32Fast_spec`), are
base-generic (`log_b(1 + x)`); the whole function, the fast path where the test holds and the
faithful `slow` (`log1pf_p0`) elsewhere, is `Log1pSpec32` (`l1p32Fn_log1p`, `l1pn32Fn_log1p`).

The error of `f` enters only at `k ≠ 0` (`Mathri.Log1p.l1p32_finish`): `2^-22` relatively.
-/
module

public import Mathri.Log1p.F32.PnCore
public import Mathri.Log1p.Spec
public import Mathri.Promise
import Mathri.Log2.F32.PnErr
import Mathri.Log2.F32.NoFma.PnErr
import Mathri.Log2.F32.NoFma.Step
import Mathri.Log1p.F32.Word

@[expose] public section

namespace Mathri.Log1p

open Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (LP32Words lp32Horn lpn32Horn lp32Dec hornR baseL baseL_bounds wAdd32 wOne32
  w128f d32)

set_option exponentiation.threshold 2000

/-! ## The error on real numbers -/

/-- **The last step**: with `1 + x = M·2^k`, `f` within a rounding of `M - 1` (and `f = x` at
`k = 0`), a bound `c` relative to `log(1 + f)/L` at `k = 0` and to `k·λ + log(1 + f)/L` elsewhere
gives `c + 2^-22` relative to `log(1 + x)/L`. -/
theorem l1p32_finish {X M f L y c : ℝ} {k : ℤ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 1)
    (hM : 1 + X = M * 2 ^ k) (hM1 : 359 / 512 - 1 / 2 ^ 22 ≤ M)
    (hM2 : M ≤ 359 / 256 + 1 / 2 ^ 22) (hf : |f - (M - 1)| ≤ 1 / 2 ^ 24 * |M - 1| + 1 / 2 ^ 150)
    (hk0f : k = 0 → f = X) (hc0 : 0 ≤ c) (hc : c ≤ 1 / 5)
    (h0 : k = 0 → |y - Real.log (1 + f) / L| ≤ c * |Real.log (1 + f) / L|)
    (hk : k ≠ 0 → |y - (k * (Real.log 2 / L) + Real.log (1 + f) / L)| ≤
      c * |k * (Real.log 2 / L) + Real.log (1 + f) / L|) :
    |y - Real.log (1 + X) / L| ≤ (c + 1 / 2 ^ 22) * |Real.log (1 + X) / L| := by
  by_cases hk0 : k = 0
  · rw [← hk0f hk0]
    have := h0 hk0
    have h2 : c * |Real.log (1 + f) / L| ≤ (c + 1 / 2 ^ 22) * |Real.log (1 + f) / L| :=
      mul_le_mul_of_nonneg_right (by linarith only) (abs_nonneg _)
    linarith only [this, h2]
  · have hL0 : 0 < L := by linarith only [hL1]
    have hM0 : 0 < M := by linarith only [hM1]
    have hl2 := Real.log_two_gt_d9
    have hl2' := Real.log_two_lt_d9
    set lam := Real.log 2 / L with hlamd
    have hlam : 69 / 100 ≤ lam := by
      rw [hlamd, le_div_iff₀ hL0]; nlinarith only [hl2, hL2]
    -- `Y = k·λ + log(M)/L`
    have hY : Real.log (1 + X) / L = k * lam + Real.log M / L := by
      rw [hM, Real.log_mul hM0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow, hlamd]
      ring
    have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
    have hlM := l1p32_abs_log_le (z := M) (by linarith only [hM1]) (by linarith only [hM2])
    have hgM : |Real.log M / L| ≤ 5131 / 10000 * lam := by
      rw [abs_div, abs_of_pos hL0, hlamd, ← mul_div_assoc, div_le_div_iff_of_pos_right hL0]
      exact hlM
    have hkl : lam ≤ |(k : ℝ) * lam| := by
      rw [abs_mul, abs_of_pos (show (0 : ℝ) < lam by linarith only [hlam])]
      nlinarith only [hk1, hlam]
    have hYb : 4869 / 10000 * (69 / 100) ≤ |Real.log (1 + X) / L| := by
      rw [hY]
      have := abs_sub_abs_le_abs_sub ((k : ℝ) * lam) (-(Real.log M / L))
      rw [abs_neg, sub_neg_eq_add] at this
      linarith only [this, hkl, hgM, hlam]
    -- `Y'` against `Y`
    have hfM := abs_le.1 hf
    have hM1' : |M - 1| ≤ 41 / 100 := abs_le.2 ⟨by linarith only [hM1], by linarith only [hM2]⟩
    have hd0 : |(1 + f) - M| ≤ 1 / 2 ^ 24 * (41 / 100) + 1 / 2 ^ 150 := by
      rw [show (1 + f) - M = f - (M - 1) by ring]
      have := mul_le_mul_of_nonneg_left hM1' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
      linarith only [hf, this]
    have hlip := l1p32_log_lip (a := 1 + f) (b := M)
      (by linarith only [hfM.1, hM1, hM1']) (by linarith only [hM1])
    have hd : |(k * lam + Real.log (1 + f) / L) - Real.log (1 + X) / L| ≤
        3 / 2 ^ 24 * |Real.log (1 + X) / L| := by
      rw [hY, show k * lam + Real.log (1 + f) / L - (k * lam + Real.log M / L) =
        (Real.log (1 + f) - Real.log M) / L by ring, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
      have h3 : 3 / 2 ^ 24 * (4869 / 10000 * (69 / 100)) * (69 / 100) ≤
          3 / 2 ^ 24 * |k * lam + Real.log M / L| * L := by
        rw [← hY]
        have := mul_le_mul hYb hL1 (by norm_num) (abs_nonneg _)
        nlinarith only [this]
      nlinarith only [hlip, hd0, h3]
    exact l1p32_shift hc0 hc (hk hk0) hd

/-! ## Binary32 steps -/

/-- `kc = RN(k·C)`: `0` at `k = 0`, within `1.6u·|k|·λ + η` of `k·λ` in general. -/
private theorem l1p32_kc {kf c : Binary32} {k : ℤ} {ch lam : ℝ} (fk : Fin32 kf) (fc : Fin32 c)
    (vk : val kf = k) (vc : val c = ch) (hk : |(k : ℝ)| ≤ 128) (hlam0 : 0 < lam)
    (hlam1 : lam ≤ 3 / 2) (hch : |ch - lam| ≤ lam / 2 ^ 25) :
    Fin32 (kf * c) ∧ (k = 0 → val (kf * c) = 0) ∧
      |val (kf * c) - k * lam| ≤ 16 / 10 / 2 ^ 24 * (|(k : ℝ)| * lam) + 1 / 2 ^ 150 := by
  have hchb : |ch| ≤ lam * (1 + 1 / 2 ^ 25) := by
    have := abs_sub_abs_le_abs_sub ch lam
    rw [abs_of_pos hlam0] at this; linarith only [this, hch]
  have hp : |val kf * val c| ≤ 2 ^ (127 : ℤ) := by
    rw [vk, vc, abs_mul]
    have := mul_le_mul hk hchb (abs_nonneg _) (by norm_num)
    have h2 : (128 : ℝ) * (lam * (1 + 1 / 2 ^ 25)) ≤ 2 ^ (127 : ℤ) := by
      have : lam * (1 + 1 / 2 ^ 25) ≤ 3 / 2 * (1 + 1 / 2 ^ 25) :=
        mul_le_mul_of_nonneg_right hlam1 (by norm_num)
      have h3 : (128 : ℝ) * (3 / 2 * (1 + 1 / 2 ^ 25)) ≤ 2 ^ (127 : ℤ) := by norm_num
      linarith only [this, h3]
    linarith only [this, h2]
  have f := mul_fin fk fc hp
  refine ⟨f, fun h0 => ?_, ?_⟩
  · rw [mul_val f, vk, h0]
    simp
  · have e := mul_err f
    rw [vk, vc] at e
    have hk0 := abs_nonneg (k : ℝ)
    have e1 : |(k : ℝ) * ch - k * lam| ≤ |(k : ℝ)| * (lam / 2 ^ 25) := by
      rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_left hch hk0
    have e2 : |(k : ℝ) * ch| ≤ |(k : ℝ)| * (lam * (1 + 1 / 2 ^ 25)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hchb hk0
    have := abs_sub_le (val (kf * c)) (k * ch) (k * lam)
    have hkl : 0 ≤ |(k : ℝ)| * lam := mul_nonneg hk0 hlam0.le
    norm_num [u, η] at e e1 e2 ⊢
    nlinarith only [this, e, e1, e2, hkl]

/-- `x·2^j` is a binary32 for `|x| ≥ 2^-24` and `j ≥ -24`. -/
private theorem onGrid_mul_pow {X : ℝ} (hg : OnGrid X) (hlo : 1 / 2 ^ 24 ≤ |X|) {j : ℤ}
    (hj : -24 ≤ j) : OnGrid (X * 2 ^ j) := by
  obtain ⟨m, e, rfl, hm, -⟩ := hg
  have he : -48 < e := by
    have hm' : |(m : ℝ)| < 2 ^ 24 := by exact_mod_cast hm
    have hp : (0 : ℝ) < 2 ^ e := zpow_pos (by norm_num) _
    rw [abs_mul, abs_of_pos hp] at hlo
    have h1 : (1 : ℝ) / 2 ^ 24 < 2 ^ 24 * 2 ^ e := lt_of_le_of_lt hlo
      (mul_lt_mul_of_pos_right hm' hp)
    rw [show (1 : ℝ) / 2 ^ 24 = 2 ^ (-24 : ℤ) by norm_num,
      show (2 : ℝ) ^ 24 * 2 ^ e = 2 ^ (24 + e) by rw [zpow_add₀ (by norm_num)]; norm_num] at h1
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 h1
    omega
  rw [mul_assoc, ← zpow_add₀ (by norm_num)]
  exact onGrid_of_int m (e + j) hm (by omega)

/-- **`f` with FMA**: `RN(x·s + t) = RN(M - 1)`, and `x` itself at `s = 1`, `t = 0`. -/
theorem l1p32_f {x s t : Binary32} {q : ℕ} (hx : Fin32 x)
    (fS : Fin32 s) (vS : val s = 2 ^ ((128 : ℤ) - q)) (fT : Fin32 t)
    (vT : val t = 2 ^ ((128 : ℤ) - q) - 1)
    (hM1 : 359 / 512 - 1 / 2 ^ 22 ≤ (1 + val x) * 2 ^ ((128 : ℤ) - q))
    (hM2 : (1 + val x) * 2 ^ ((128 : ℤ) - q) ≤ 359 / 256 + 1 / 2 ^ 22) :
    Fin32 (ExecFloat.Binary.fma x s t) ∧
      |val (ExecFloat.Binary.fma x s t) - ((1 + val x) * 2 ^ ((128 : ℤ) - q) - 1)| ≤
        1 / 2 ^ 24 * |(1 + val x) * 2 ^ ((128 : ℤ) - q) - 1| + 1 / 2 ^ 150 ∧
      (q = 128 → val (ExecFloat.Binary.fma x s t) = val x) := by
  have e : val x * val s + val t = (1 + val x) * 2 ^ ((128 : ℤ) - q) - 1 := by rw [vS, vT]; ring
  have fr := fma_fin hx fS fT (by
    rw [e, abs_le]; constructor <;> norm_num <;> linarith only [hM1, hM2])
  refine ⟨fr, ?_, fun hq => ?_⟩
  · have := fma_err fr
    rw [e, Log2.uη32] at this
    exact this
  · have e0 : val x * val s + val t = val x := by
      rw [vS, vT, hq]; norm_num
    rw [fma_exact fr (by rw [e0]; exact onGrid_val hx), e0]

/-- **`f` without FMA**: `RN(x·s) = x·s` exactly, then `RN(x·s + t) = RN(M - 1)`. -/
theorem l1pn32_f {x s t : Binary32} {q : ℕ} (hx : Fin32 x) (hlo : 1 / 2 ^ 24 ≤ |val x|)
    (hq1 : 104 ≤ q) (hq2 : q ≤ 152)
    (fS : Fin32 s) (vS : val s = 2 ^ ((128 : ℤ) - q)) (fT : Fin32 t)
    (vT : val t = 2 ^ ((128 : ℤ) - q) - 1)
    (hM1 : 359 / 512 - 1 / 2 ^ 22 ≤ (1 + val x) * 2 ^ ((128 : ℤ) - q))
    (hM2 : (1 + val x) * 2 ^ ((128 : ℤ) - q) ≤ 359 / 256 + 1 / 2 ^ 22) :
    Fin32 (x * s + t) ∧
      |val (x * s + t) - ((1 + val x) * 2 ^ ((128 : ℤ) - q) - 1)| ≤
        1 / 2 ^ 24 * |(1 + val x) * 2 ^ ((128 : ℤ) - q) - 1| + 1 / 2 ^ 150 ∧
      (q = 128 → val (x * s + t) = val x) := by
  have hS0 : (0 : ℝ) < 2 ^ ((128 : ℤ) - q) := zpow_pos (by norm_num) _
  have hS1 : (2 : ℝ) ^ ((128 : ℤ) - q) ≤ 2 ^ 24 := by
    have := zpow_le_zpow_right₀ (a := (2 : ℝ)) (by norm_num) (show (128 : ℤ) - q ≤ 24 by omega)
    simpa using this
  have fp := mul_fin hx fS (by
    rw [vS, show val x * 2 ^ ((128 : ℤ) - q) = (1 + val x) * 2 ^ ((128 : ℤ) - q) -
      2 ^ ((128 : ℤ) - q) by ring, abs_le]
    constructor <;> norm_num <;> linarith only [hM1, hM2, hS0, hS1])
  have vp : val (x * s) = val x * 2 ^ ((128 : ℤ) - q) := by
    rw [mul_val fp, vS]; exact roundAt_of_onGrid (onGrid_mul_pow (onGrid_val hx) hlo (by omega))
  have e : val (x * s) + val t = (1 + val x) * 2 ^ ((128 : ℤ) - q) - 1 := by rw [vp, vT]; ring
  obtain ⟨fr, er⟩ := Log2.add_stepN32 fp fT (B := 1) (by
    rw [e, abs_le]; constructor <;> linarith only [hM1, hM2]) (by norm_num)
  refine ⟨fr, by rw [e] at er; exact er, fun hq => ?_⟩
  have e0 : val (x * s) + val t = val x := by rw [vp, vT, hq]; norm_num
  rw [add_val fr, e0]; exact roundAt_of_onGrid (onGrid_val hx)

/-! ## The fast paths -/

/-- The instance's bound, in `ℝ`. -/
theorem l1p32_phi {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) :
    (0 : ℝ) ≤ φ ∧ (φ : ℝ) + 1 / 2 ^ 21 ≤ 1 / 10 ∧
      (107 / 100 * (φ + 1 / 2 ^ 21) + 3 / 2 ^ 21 + 1 / 2 ^ 22 : ℝ) ≤ 2 ^ (N : ℤ) / 2 ^ 24 := by
  have hφ0 : (0 : ℝ) ≤ φ := by exact_mod_cast hI.phi0
  have hb : ((107 / 100 * (φ + 1 / 2 ^ 21) + 3 / 2 ^ 21 + 1 / 2 ^ 22 : ℚ) : ℝ) ≤
      ((2 ^ N / 2 ^ 24 : ℚ) : ℝ) := Rat.cast_le.mpr hI.bound
  push_cast at hb
  rw [zpow_natCast]
  have h19 : (2 : ℝ) ^ N ≤ 2 ^ 19 := pow_le_pow_right₀ (by norm_num) hI.hN
  have h19' : (2 : ℝ) ^ N / 2 ^ 24 ≤ 1 / 32 := by
    rw [div_le_iff₀ (by norm_num)]; linarith only [h19]
  exact ⟨hφ0, by linarith only [hb, h19', hφ0], hb⟩

/-- A relative bound within the instance's bound is within `2^N` ulp. -/
private theorem l1p32_ulp {N : ℕ} {e y Y : ℝ} (hb : e ≤ 2 ^ (N : ℤ) / 2 ^ 24)
    (h : |y - Y| ≤ e * |Y|) : |y - Y| ≤ 2 ^ (N : ℤ) * ulp Y := by
  have hu := ulp_ge Y
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu
  have h3 : e * |Y| ≤ 2 ^ (N : ℤ) / 2 ^ 24 * |Y| := mul_le_mul_of_nonneg_right hb (abs_nonneg Y)
  have h4 : 2 ^ (N : ℤ) / 2 ^ 24 * |Y| ≤ 2 ^ (N : ℤ) * ulp Y := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
    have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ 2 ^ (N : ℤ))
    linarith only [this]
  linarith only [h, h3, h4]

/-- What both fast paths share: the reduction, `kc`, `λ` and the facts on `f`'s range. -/
private theorem l1p32_common {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) {x : Binary32} (hx : Fin32 x)
    (hhi : |val x| < 2 ^ 23) (h1 : -1 < val x) :
    ∃ q : ℕ, 104 ≤ q ∧ q ≤ 152 ∧ (l1p32KK x).toNat = q ∧
      Fin32 (l1p32S x) ∧ val (l1p32S x) = 2 ^ ((128 : ℤ) - q) ∧
      Fin32 (l1p32S x - d32 wOne32) ∧ val (l1p32S x - d32 wOne32) = 2 ^ ((128 : ℤ) - q) - 1 ∧
      359 / 512 - 1 / 2 ^ 22 ≤ (1 + val x) * 2 ^ ((128 : ℤ) - q) ∧
      (1 + val x) * 2 ^ ((128 : ℤ) - q) ≤ 359 / 256 + 1 / 2 ^ 22 ∧
      1 + val x = (1 + val x) * 2 ^ ((128 : ℤ) - q) * 2 ^ ((q : ℤ) - 128) ∧
      Fin32 (l1p32Kc P x) ∧ (((q : ℤ) - 128 = 0) → val (l1p32Kc P x) = 0) ∧
      |val (l1p32Kc P x) - (((q : ℤ) - 128 : ℤ) : ℝ) * (Real.log 2 / baseL b2)| ≤
        16 / 10 / 2 ^ 24 * (|((((q : ℤ) - 128 : ℤ)) : ℝ)| * (Real.log 2 / baseL b2)) +
          1 / 2 ^ 150 ∧
      |((((q : ℤ) - 128 : ℤ)) : ℝ)| ≤ 128 := by
  obtain ⟨q, hkk, hq1, hq2, fS, vS, fT, vT, hM1, hM2⟩ := l1p32_red hx hhi h1
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fCH, vCH⟩ := F32.of_decodes hdec.1
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  have hL0 : 0 < baseL b2 := by linarith only [hL1']
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  have hlam1 : 69 / 100 ≤ Real.log 2 / baseL b2 := by
    rw [le_div_iff₀ hL0]; nlinarith only [hl2, hL2', hL1']
  have hlam2 : Real.log 2 / baseL b2 ≤ 3 / 2 := by
    rw [div_le_iff₀ hL0]; nlinarith only [hl2', hL1']
  obtain ⟨hkf, hkv0⟩ := Log2.lp32_kf hkk (by omega)
  have hkv : val (cvtF ((l1p32KK x).setWidth 64) - d32 w128f) = (((q : ℤ) - 128 : ℤ) : ℝ) := by
    rw [hkv0]; push_cast; ring
  have hkb : |((((q : ℤ) - 128 : ℤ)) : ℝ)| ≤ 128 := by
    rw [← Int.cast_abs]
    have : |(q : ℤ) - 128| ≤ 128 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  obtain ⟨fkc, vkc0, ekc⟩ := l1p32_kc hkf fCH hkv vCH hkb (by linarith only [hlam1]) hlam2 hI.base
  have hM : 1 + val x = (1 + val x) * 2 ^ ((128 : ℤ) - q) * 2 ^ ((q : ℤ) - 128) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
  exact ⟨q, hq1, hq2, hkk, fS, vS, fT, vT, hM1, hM2, hM, fkc, vkc0, ekc, hkb⟩

/-- `f` within a rounding of `M - 1` lies in the polynomial's range. -/
private theorem l1p32_frange {f M : ℝ} (hM1 : 359 / 512 - 1 / 2 ^ 22 ≤ M)
    (hM2 : M ≤ 359 / 256 + 1 / 2 ^ 22) (hf : |f - (M - 1)| ≤ 1 / 2 ^ 24 * |M - 1| + 1 / 2 ^ 150) :
    f ∈ Set.Icc (-(153 / 512) - 1 / 2 ^ 20 : ℝ) (103 / 256 + 1 / 2 ^ 20) ∧ |f| ≤ 41 / 100 := by
  have hM1' : |M - 1| ≤ 41 / 100 := abs_le.2 ⟨by linarith only [hM1], by linarith only [hM2]⟩
  have := abs_le.1 hf
  have h3 := mul_le_mul_of_nonneg_left hM1' (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 24)
  refine ⟨⟨by linarith only [this.1, h3, hM1], by linarith only [this.2, h3, hM2]⟩, ?_⟩
  rw [abs_le]; constructor <;> linarith only [this.1, this.2, h3, hM1, hM2]

set_option maxHeartbeats 1000000 in
/-- **The fast path with FMA**: within `2^N` ulp of `log_b(1 + x)`, for any
evaluation `H` of the polynomial as accurate as Horner's scheme. -/
theorem l1p32FastH_spec {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) {H : Binary32 → Binary32}
    (hH : ∀ f : Binary32, Fin32 f → |val f| ≤ 41 / 100 → Fin32 (H f) ∧
      |val (H f) - hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 1 / 2 ^ 21 ∧
        |hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 3) {x : Binary32} (hx : Fin32 x)
    (hlo : 1 / 2 ^ 24 ≤ |val x|) (hhi : |val x| < 2 ^ 23) (h1 : -1 < val x) :
    Fin32 (l1p32FastH H P x) ∧
      |val (l1p32FastH H P x) - Real.log (1 + val x) / baseL b2| ≤
        2 ^ (N : ℤ) * ulp (Real.log (1 + val x) / baseL b2) := by
  obtain ⟨q, hq1, hq2, -, fS, vS, fT, vT, hM1, hM2, hM, fkc, vkc0, ekc, hkb⟩ :=
    l1p32_common hI hx hhi h1
  obtain ⟨hφ0, hφ1, hφb⟩ := l1p32_phi hI
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  have hL0 : 0 < baseL b2 := by linarith only [hL1']
  have hl2 := Real.log_two_gt_d9
  have hlam1 : 69 / 100 ≤ Real.log 2 / baseL b2 := by
    rw [le_div_iff₀ hL0]; nlinarith only [hl2, hL2', hL1']
  obtain ⟨fF, eF, hF0⟩ := l1p32_f hx fS vS fT vT hM1 hM2
  set f := ExecFloat.Binary.fma x (l1p32S x) (l1p32S x - d32 wOne32)
  obtain ⟨hfr, hfb⟩ := l1p32_frange hM1 hM2 eF
  obtain ⟨fp, ep, bp⟩ := hH f fF hfb
  set p := H f
  have happ := l1p32Approx hL1' hL2' hφ0 (by linarith only [hφ1])
    (cs := cs.map (fun q : ℚ => (q : ℝ))) hI.poly (w := val f) hfr
  set ρ : ℝ := φ + 1 / 2 ^ 21
  set kc := l1p32Kc P x
  set k : ℤ := (q : ℤ) - 128
  have hX : |val f * val p + val kc| ≤ 2 ^ (127 : ℤ) := by
    have hpb : |val p| ≤ 4 := by
      have := abs_sub_abs_le_abs_sub (val p) (hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f))
      linarith only [this, ep, bp]
    have h1 : |val f * val p| ≤ 2 := by
      rw [abs_mul]; have := mul_le_mul hfb hpb (abs_nonneg _) (by norm_num); linarith only [this]
    have h2 : |val kc| ≤ 200 := by
      have := abs_sub_abs_le_abs_sub (val kc) (k * (Real.log 2 / baseL b2))
      have hlam2 : Real.log 2 / baseL b2 ≤ 3 / 2 := by
        rw [div_le_iff₀ hL0]; nlinarith only [Real.log_two_lt_d9, hL1']
      have hm := mul_le_mul hkb hlam2 (by linarith only [hlam1]) (by norm_num)
      have h3 : |(k : ℝ) * (Real.log 2 / baseL b2)| ≤ 128 * (3 / 2) := by
        rw [abs_mul, abs_of_pos (by linarith only [hlam1] : (0 : ℝ) < Real.log 2 / baseL b2)]
        exact hm
      have h4 : 16 / 10 / 2 ^ 24 * (|(k : ℝ)| * (Real.log 2 / baseL b2)) ≤
          16 / 10 / 2 ^ 24 * (128 * (3 / 2)) := mul_le_mul_of_nonneg_left hm (by norm_num)
      linarith only [this, ekc, h3, h4]
    have := abs_add_le (val f * val p) (val kc)
    have h5 : (202 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [this, h1, h2, h5]
  have fy := fma_fin fF fp fkc hX
  have ey := fma_err fy
  rw [Log2.uη32] at ey
  refine ⟨fy, l1p32_ulp (e := 107 / 100 * ρ + 3 / 2 ^ 21 + 1 / 2 ^ 22) hφb ?_⟩
  have hρ0 : 0 ≤ ρ := by positivity
  have hc : 107 / 100 * ρ + 1 / 2 ^ 20 ≤ 1 / 5 := by linarith only [hφ1]
  have hfin := l1p32_finish (X := val x) (f := val f) (k := k)
    (y := val (ExecFloat.Binary.fma f p kc)) hL1' hL2' hM hM1 hM2 eF (fun hk0 => hF0 (by omega))
    (c := 107 / 100 * ρ + 1 / 2 ^ 20) (by positivity) hc
    (fun hk0 => by
      have hkc0 := vkc0 hk0
      rw [hkc0, add_zero] at ey
      have hf24 : 1 / 2 ^ 24 ≤ |val f| := by rw [hF0 (by omega)]; exact hlo
      have hg : 7 / 10 * |val f| ≤ |Real.log (1 + val f) / baseL b2| := by
        rw [abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
        have := mul_le_mul_of_nonneg_left hL2' (by positivity : (0 : ℝ) ≤ 7 / 10 * |val f|)
        have hlg := l1p32_log_ge (w := val f) (by linarith only [hfr.1]) (by linarith only [hfr.2])
        linarith only [hlg, this]
      exact Log2.lp32_zero_real hf24 hg ep happ hρ0 (by linarith only [hφ1]) ey)
    (fun hk0 => by
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have hlz := l1p32_abs_log_le (z := 1 + val f) (by linarith only [hfr.1])
        (by linarith only [hfr.2])
      have hgl : |Real.log (1 + val f) / baseL b2| ≤ 5131 / 10000 * (Real.log 2 / baseL b2) := by
        rw [abs_div, abs_of_pos hL0, ← mul_div_assoc, div_le_div_iff_of_pos_right hL0]
        exact hlz
      have hK : Real.log 2 / baseL b2 ≤ |(k : ℝ)| * (Real.log 2 / baseL b2) :=
        le_mul_of_one_le_left (by linarith only [hlam1]) hk1
      exact Log2.lp32_k_real hK hlam1 hgl rfl
        (by rw [abs_mul, abs_of_pos (by linarith only [hlam1] : (0 : ℝ) < Real.log 2 / baseL b2)])
        hfb ep happ hρ0 (by linarith only [hφ1]) ekc ey)
  have h2 : (107 / 100 * ρ + 1 / 2 ^ 20 + 1 / 2 ^ 22) * |Real.log (1 + val x) / baseL b2| ≤
      (107 / 100 * ρ + 3 / 2 ^ 21 + 1 / 2 ^ 22) * |Real.log (1 + val x) / baseL b2| :=
    mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
  exact hfin.trans h2

set_option maxHeartbeats 1000000 in
/-- **The fast path without FMA**: within `2^N` ulp of `log_b(1 + x)`, for any
evaluation `H` of the polynomial as accurate as Horner's scheme. -/
theorem l1pn32FastH_spec {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) {H : Binary32 → Binary32}
    (hH : ∀ f : Binary32, Fin32 f → |val f| ≤ 41 / 100 → Fin32 (H f) ∧
      |val (H f) - hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 7 / 2 ^ 24 ∧
        |hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 3) {x : Binary32} (hx : Fin32 x)
    (hlo : 1 / 2 ^ 24 ≤ |val x|) (hhi : |val x| < 2 ^ 23) (h1 : -1 < val x) :
    Fin32 (l1pn32FastH H P x) ∧
      |val (l1pn32FastH H P x) - Real.log (1 + val x) / baseL b2| ≤
        2 ^ (N : ℤ) * ulp (Real.log (1 + val x) / baseL b2) := by
  obtain ⟨q, hq1, hq2, -, fS, vS, fT, vT, hM1, hM2, hM, fkc, vkc0, ekc, hkb⟩ :=
    l1p32_common hI hx hhi h1
  obtain ⟨hφ0, hφ1, hφb⟩ := l1p32_phi hI
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  have hL0 : 0 < baseL b2 := by linarith only [hL1']
  have hl2 := Real.log_two_gt_d9
  have hlam1 : 69 / 100 ≤ Real.log 2 / baseL b2 := by
    rw [le_div_iff₀ hL0]; nlinarith only [hl2, hL2', hL1']
  obtain ⟨fF, eF, hF0⟩ := l1pn32_f hx hlo hq1 hq2 fS vS fT vT hM1 hM2
  set f := x * l1p32S x + (l1p32S x - d32 wOne32)
  obtain ⟨hfr, hfb⟩ := l1p32_frange hM1 hM2 eF
  obtain ⟨fp, ep, bp⟩ := hH f fF hfb
  set p := H f
  have happ := l1p32Approx hL1' hL2' hφ0 (by linarith only [hφ1])
    (cs := cs.map (fun q : ℚ => (q : ℝ))) hI.poly (w := val f) hfr
  set ρ : ℝ := φ + 1 / 2 ^ 21
  set kc := l1p32Kc P x
  set k : ℤ := (q : ℤ) - 128
  have hpb : |val p| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val p) (hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f))
    linarith only [this, ep, bp]
  have hfp : |val f * val p| ≤ 2 := by
    rw [abs_mul]; have := mul_le_mul hfb hpb (abs_nonneg _) (by norm_num); linarith only [this]
  obtain ⟨ft, et⟩ := Log2.mul_stepN32 fF fp hfp (by norm_num)
  set t := f * p
  have htb : |val t| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val t) (val f * val p)
    linarith only [this, et, hfp]
  have hsum : |val t + val kc| ≤ 203 := by
    have hlam2 : Real.log 2 / baseL b2 ≤ 3 / 2 := by
      rw [div_le_iff₀ hL0]; nlinarith only [Real.log_two_lt_d9, hL1']
    have := abs_sub_abs_le_abs_sub (val kc) (k * (Real.log 2 / baseL b2))
    have hm := mul_le_mul hkb hlam2 (by linarith only [hlam1]) (by norm_num)
    have h3 : |(k : ℝ) * (Real.log 2 / baseL b2)| ≤ 128 * (3 / 2) := by
      rw [abs_mul, abs_of_pos (by linarith only [hlam1] : (0 : ℝ) < Real.log 2 / baseL b2)]
      exact hm
    have h4 : 16 / 10 / 2 ^ 24 * (|(k : ℝ)| * (Real.log 2 / baseL b2)) ≤
        16 / 10 / 2 ^ 24 * (128 * (3 / 2)) := mul_le_mul_of_nonneg_left hm (by norm_num)
    have := abs_add_le (val t) (val kc)
    linarith only [this, htb, ekc, h3, h4, abs_sub_abs_le_abs_sub (val kc) (k * (Real.log 2 / baseL b2))]
  obtain ⟨fy, ey⟩ := Log2.add_stepN32 ft fkc hsum (by norm_num)
  refine ⟨fy, l1p32_ulp (e := 107 / 100 * ρ + 3 / 2 ^ 21 + 1 / 2 ^ 22) hφb ?_⟩
  have hρ0 : 0 ≤ ρ := by positivity
  have hc : 107 / 100 * ρ + 3 / 2 ^ 21 ≤ 1 / 5 := by linarith only [hφ1]
  exact l1p32_finish (X := val x) (f := val f) (k := k)
    (y := val (t + kc)) hL1' hL2' hM hM1 hM2 eF (fun hk0 => hF0 (by omega))
    (c := 107 / 100 * ρ + 3 / 2 ^ 21) (by positivity) hc
    (fun hk0 => by
      have hy : val (t + kc) = val t := by
        rw [add_val fy, vkc0 hk0, add_zero]; exact roundAt_of_onGrid (onGrid_val ft)
      rw [hy]
      have hf24 : 1 / 2 ^ 24 ≤ |val f| := by rw [hF0 (by omega)]; exact hlo
      have hg : 7 / 10 * |val f| ≤ |Real.log (1 + val f) / baseL b2| := by
        rw [abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
        have := mul_le_mul_of_nonneg_left hL2' (by positivity : (0 : ℝ) ≤ 7 / 10 * |val f|)
        have hlg := l1p32_log_ge (w := val f) (by linarith only [hfr.1]) (by linarith only [hfr.2])
        linarith only [hlg, this]
      exact Log2.lpn32_zero_real hf24 hg ep happ hρ0 (by linarith only [hφ1]) et)
    (fun hk0 => by
      have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
        rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hk0
      have hlz := l1p32_abs_log_le (z := 1 + val f) (by linarith only [hfr.1])
        (by linarith only [hfr.2])
      have hgl : |Real.log (1 + val f) / baseL b2| ≤ 5131 / 10000 * (Real.log 2 / baseL b2) := by
        rw [abs_div, abs_of_pos hL0, ← mul_div_assoc, div_le_div_iff_of_pos_right hL0]
        exact hlz
      have hK : Real.log 2 / baseL b2 ≤ |(k : ℝ)| * (Real.log 2 / baseL b2) :=
        le_mul_of_one_le_left (by linarith only [hlam1]) hk1
      exact Log2.lpn32_k_real hK hlam1 hgl rfl
        (by rw [abs_mul, abs_of_pos (by linarith only [hlam1] : (0 : ℝ) < Real.log 2 / baseL b2)])
        hfb ep happ hρ0 (by linarith only [hφ1]) ekc et ey)

/-- **The fast path without FMA**: within `2^N` ulp of `log_b(1 + x)`. -/
theorem l1pn32Fast_spec {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) {x : Binary32} (hx : Fin32 x)
    (hlo : 1 / 2 ^ 24 ≤ |val x|) (hhi : |val x| < 2 ^ 23) (h1 : -1 < val x) :
    Fin32 (l1pn32Fast P x) ∧
      |val (l1pn32Fast P x) - Real.log (1 + val x) / baseL b2| ≤
        2 ^ (N : ℤ) * ulp (Real.log (1 + val x) / baseL b2) := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  exact l1pn32FastH_spec hI (fun f ff hf => Log2.lpn32Horn_spec ff hf P.cs cs hI.ne hdec.2) hx hlo hhi h1

/-! ## The fast path with FMA on all of `0 < |x| < 2^126` -/

/-- **`k = 0`**, `f` of any size: `y = RN(f·Ph)`, whose absolute error `2^-150` does not vanish in `|g|`. -/
private theorem l1p32_tiny_real {f P Ph g y ρ : ℝ} (hg : 7 / 10 * |f| ≤ |g|)
    (hP : |Ph - P| ≤ 1 / 2 ^ 21) (happ : |f * P - g| ≤ ρ * |g|) (hρ0 : 0 ≤ ρ) (hρ : ρ ≤ 1 / 10)
    (hy : |y - f * Ph| ≤ 1 / 2 ^ 24 * |f * Ph| + 1 / 2 ^ 150) :
    |y - g| ≤ (107 / 100 * ρ + 1 / 2 ^ 20) * |g| + 1 / 2 ^ 150 := by
  have hg0 : 0 ≤ |g| := abs_nonneg g
  have e1 : |f * Ph - f * P| ≤ |f| / 2 ^ 21 := by
    rw [← mul_sub, abs_mul]
    have := mul_le_mul_of_nonneg_left hP (abs_nonneg f)
    linarith only [this]
  have hρg : ρ * |g| ≤ 1 / 10 * |g| := mul_le_mul_of_nonneg_right hρ hg0
  have h5 : 0 ≤ ρ * |g| := mul_nonneg hρ0 hg0
  have a1 := abs_sub_le (f * Ph) (f * P) g
  have a2 := abs_sub_abs_le_abs_sub (f * Ph) g
  have a3 := abs_sub_le y (f * Ph) g
  rw [show (107 / 100 * ρ + 1 / 2 ^ 20) * |g| = 107 / 100 * (ρ * |g|) + 1 / 2 ^ 20 * |g| by ring]
  linarith only [a1, a2, a3, hy, e1, happ, hg, hρg, h5, hg0]

/-- Such a bound in ulps: half an ulp at most is `2^-150`. -/
private theorem l1p32_tiny_ulp {N : ℕ} {c y Y : ℝ} (hb : c + 3 / 2 ^ 22 ≤ 2 ^ (N : ℤ) / 2 ^ 24)
    (h : |y - Y| ≤ c * |Y| + 1 / 2 ^ 150) : |y - Y| ≤ 2 ^ (N : ℤ) * ulp Y := by
  obtain ⟨e, he, hu, -⟩ := ulp_spec Y
  have hu1 := ulp_ge Y
  rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hu1
  have hu2 : (2 : ℝ) ^ (-149 : ℤ) ≤ ulp Y := by
    rw [hu]; exact zpow_le_zpow_right₀ (by norm_num) he
  have hu0 : 0 ≤ ulp Y := le_trans (by positivity) hu2
  have h1 : c * |Y| ≤ (2 ^ (N : ℤ) / 2 ^ 24 - 3 / 2 ^ 22) * |Y| :=
    mul_le_mul_of_nonneg_right (by linarith only [hb]) (abs_nonneg Y)
  have h2 := mul_le_mul_of_nonneg_left hu1 (by positivity : (0 : ℝ) ≤ 2 ^ (N : ℤ))
  have hN1 : (1 : ℝ) ≤ 2 ^ (N : ℤ) := by rw [zpow_natCast]; exact one_le_pow₀ (by norm_num)
  rw [show (1 : ℝ) / 2 ^ 150 = 1 / 2 * 2 ^ (-149 : ℤ) by norm_num] at h
  generalize (2 : ℝ) ^ (N : ℤ) = T at *
  generalize (2 : ℝ) ^ (-149 : ℤ) = t at *
  have hY0 := abs_nonneg Y
  by_cases hY : 1 / 2 ^ 24 * |Y| ≤ 1 / 2 * ulp Y
  · have h3 := mul_le_mul_of_nonneg_left hY (by linarith only [hN1] : (0 : ℝ) ≤ T)
    have h4 := mul_le_mul_of_nonneg_right hN1 hu0
    linarith only [h, h1, h3, h4, hu2, hY0]
  · push Not at hY
    linarith only [h, h1, h2, hu2, hY, hY0]

/-- `k·C` as in `l1p32_common`, for any `q ≤ 256`. -/
private theorem l1p32_kcq {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) {x : Binary32} {q : ℕ} (hkk : (l1p32KK x).toNat = q) (hq : q ≤ 256) :
    Fin32 (l1p32Kc P x) ∧
      |val (l1p32Kc P x) - (((q : ℤ) - 128 : ℤ) : ℝ) * (Real.log 2 / baseL b2)| ≤
        16 / 10 / 2 ^ 24 * (|((((q : ℤ) - 128 : ℤ)) : ℝ)| * (Real.log 2 / baseL b2)) +
          1 / 2 ^ 150 ∧
      |((((q : ℤ) - 128 : ℤ)) : ℝ)| ≤ 128 := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨fCH, vCH⟩ := F32.of_decodes hdec.1
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  have hL0 : 0 < baseL b2 := by linarith only [hL1']
  have hlam1 : 69 / 100 ≤ Real.log 2 / baseL b2 := by
    rw [le_div_iff₀ hL0]; linarith only [Real.log_two_gt_d9, hL2']
  have hlam2 : Real.log 2 / baseL b2 ≤ 3 / 2 := by
    rw [div_le_iff₀ hL0]; linarith only [Real.log_two_lt_d9, hL1']
  obtain ⟨hkf, hkv0⟩ := Log2.lp32_kf hkk hq
  have hkv : val (cvtF ((l1p32KK x).setWidth 64) - d32 w128f) = (((q : ℤ) - 128 : ℤ) : ℝ) := by
    rw [hkv0]; push_cast; ring
  have hkb : |((((q : ℤ) - 128 : ℤ)) : ℝ)| ≤ 128 := by
    rw [← Int.cast_abs]
    have : |(q : ℤ) - 128| ≤ 128 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  obtain ⟨fkc, -, ekc⟩ := l1p32_kc hkf fCH hkv vCH hkb (by linarith only [hlam1]) hlam2 hI.base
  exact ⟨fkc, ekc, hkb⟩

/-- **The fast path below `2^-24`**: there `f = x`. -/
private theorem l1p32FastH_tiny {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) {H : Binary32 → Binary32}
    (hH : ∀ f : Binary32, Fin32 f → |val f| ≤ 41 / 100 → Fin32 (H f) ∧
      |val (H f) - hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 1 / 2 ^ 21 ∧
        |hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 3) {x : Binary32} (hx : Fin32 x)
    (ht : |val x| < 1 / 2 ^ 24) :
    Fin32 (l1p32FastH H P x) ∧
      |val (l1p32FastH H P x) - Real.log (1 + val x) / baseL b2| ≤
        2 ^ (N : ℤ) * ulp (Real.log (1 + val x) / baseL b2) := by
  have hX := abs_lt.1 ht
  obtain ⟨q, hq1, hq2, -, fS, vS, fT, vT, hM1, hM2, hM, fkc, vkc0, -, -⟩ :=
    l1p32_common hI hx (ht.trans (by norm_num)) (by linarith only [hX.1])
  obtain ⟨hφ0, hφ1, hφb⟩ := l1p32_phi hI
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  have hL0 : 0 < baseL b2 := by linarith only [hL1']
  have hq : q = 128 := by
    have hS0 : (0 : ℝ) < 2 ^ ((128 : ℤ) - q) := zpow_pos (by norm_num) _
    rcases lt_trichotomy q 128 with h | h | h
    · have h2 : (2 : ℝ) ≤ 2 ^ ((128 : ℤ) - q) := by
        have : (2 : ℝ) ^ (1 : ℤ) ≤ 2 ^ ((128 : ℤ) - q) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        simpa using this
      have := mul_le_mul (show (1 : ℝ) - 1 / 2 ^ 24 ≤ 1 + val x by linarith only [hX.1]) h2 (by norm_num)
        (by linarith only [hX.1])
      linarith only [this, hM2]
    · exact h
    · have h2 : (2 : ℝ) ^ ((128 : ℤ) - q) ≤ 1 / 2 := by
        have : (2 : ℝ) ^ ((128 : ℤ) - q) ≤ 2 ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
        simpa using this
      have := mul_le_mul (show 1 + val x ≤ 1 + 1 / 2 ^ 24 by linarith only [hX.2]) h2 hS0.le (by norm_num)
      linarith only [this, hM1]
  obtain ⟨fF, eF, hF0⟩ := l1p32_f hx fS vS fT vT hM1 hM2
  set f := ExecFloat.Binary.fma x (l1p32S x) (l1p32S x - d32 wOne32)
  have vF := hF0 hq
  have hkc0 := vkc0 (by omega)
  obtain ⟨hfr, hfb⟩ := l1p32_frange hM1 hM2 eF
  obtain ⟨fp, ep, bp⟩ := hH f fF hfb
  set p := H f
  have happ := l1p32Approx hL1' hL2' hφ0 (by linarith only [hφ1])
    (cs := cs.map (fun q : ℚ => (q : ℝ))) hI.poly (w := val f) hfr
  set kc := l1p32Kc P x
  have hpb : |val p| ≤ 4 := by
    have := abs_sub_abs_le_abs_sub (val p) (hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f))
    linarith only [this, ep, bp]
  have fy := fma_fin fF fp fkc (by
    rw [hkc0, add_zero, abs_mul]
    have := mul_le_mul hfb hpb (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num))
  have ey := fma_err fy
  rw [Log2.uη32, hkc0, add_zero] at ey
  refine ⟨fy, l1p32_tiny_ulp (c := 107 / 100 * (φ + 1 / 2 ^ 21) + 1 / 2 ^ 20) (by linarith only [hφb]) ?_⟩
  rw [← vF]
  refine l1p32_tiny_real (f := val f) ?_ ep happ (by positivity) hφ1 ey
  rw [abs_div, abs_of_pos hL0, le_div_iff₀ hL0]
  have := mul_le_mul_of_nonneg_left hL2' (by positivity : (0 : ℝ) ≤ 7 / 10 * |val f|)
  have hlg := l1p32_log_ge (w := val f) (by linarith only [hfr.1]) (by linarith only [hfr.2])
  linarith only [hlg, this]

/-- `f` at a large `x`, where `t` is rounded too. -/
private theorem l1p32_f_big {x s t : Binary32} {S M : ℝ} (hx : Fin32 x) (fS : Fin32 s) (vS : val s = S)
    (fT : Fin32 t) (eT : |val t - (S - 1)| ≤ 1 / 2 ^ 24 + 1 / 2 ^ 150) (hM : M = (1 + val x) * S)
    (hM1 : 359 / 512 - 1 / 2 ^ 22 ≤ M) (hM2 : M ≤ 359 / 256 + 1 / 2 ^ 22) :
    Fin32 (ExecFloat.Binary.fma x s t) ∧ |val (ExecFloat.Binary.fma x s t) - (M - 1)| ≤ 1 / 2 ^ 23 := by
  have e : val x * val s + val t - (M - 1) = val t - (S - 1) := by rw [vS, hM]; ring
  have h1 : |val x * val s + val t - (M - 1)| ≤ 1 / 2 ^ 24 + 1 / 2 ^ 150 := by rw [e]; exact eT
  have h2 : |val x * val s + val t| ≤ 1 / 2 := by
    have := abs_le.1 h1
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hM1, hM2]
  have fr := fma_fin hx fS fT (h2.trans (by norm_num))
  have er := fma_err fr
  rw [Log2.uη32] at er
  have := abs_sub_le (val (ExecFloat.Binary.fma x s t)) (val x * val s + val t) (M - 1)
  exact ⟨fr, by linarith only [this, er, h1, h2]⟩

/-- **The last step at a large `x`**: `f` within `2^-23` of `M - 1`. -/
private theorem l1p32_finish_big {X M f L y c : ℝ} {k : ℤ} (hL1 : 69 / 100 ≤ L) (hL2 : L ≤ 1)
    (hM : 1 + X = M * 2 ^ k) (hM1 : 359 / 512 - 1 / 2 ^ 22 ≤ M)
    (hM2 : M ≤ 359 / 256 + 1 / 2 ^ 22) (hf : |f - (M - 1)| ≤ 1 / 2 ^ 23) (hk23 : 23 ≤ k)
    (hc0 : 0 ≤ c) (hc : c ≤ 1 / 5)
    (hk : |y - (k * (Real.log 2 / L) + Real.log (1 + f) / L)| ≤
      c * |k * (Real.log 2 / L) + Real.log (1 + f) / L|) :
    |y - Real.log (1 + X) / L| ≤ (c + 1 / 2 ^ 22) * |Real.log (1 + X) / L| := by
  have hL0 : 0 < L := by linarith only [hL1]
  have hM0 : 0 < M := by linarith only [hM1]
  have hl2 := Real.log_two_gt_d9
  set lam := Real.log 2 / L with hlamd
  have hlam : 69 / 100 ≤ lam := by
    rw [hlamd, le_div_iff₀ hL0]; linarith only [hl2, hL2]
  have hY : Real.log (1 + X) / L = k * lam + Real.log M / L := by
    rw [hM, Real.log_mul hM0.ne' (zpow_ne_zero _ (by norm_num)), Real.log_zpow, hlamd]
    ring
  have hk1 : (23 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk23
  have hlM := l1p32_abs_log_le (z := M) (by linarith only [hM1]) (by linarith only [hM2])
  have hgM : |Real.log M / L| ≤ 5131 / 10000 * lam := by
    rw [abs_div, abs_of_pos hL0, hlamd, ← mul_div_assoc, div_le_div_iff_of_pos_right hL0]
    exact hlM
  have hkl : 23 * lam ≤ k * lam := mul_le_mul_of_nonneg_right hk1 (by linarith only [hlam])
  have hYb : 15 ≤ |Real.log (1 + X) / L| := by
    rw [hY]
    have := (abs_le.1 hgM).1
    exact le_trans (by linarith only [this, hkl, hlam]) (le_abs_self _)
  have hfM := abs_le.1 hf
  have hlip := l1p32_log_lip (a := 1 + f) (b := M)
    (by linarith only [hfM.1, hM1]) (by linarith only [hM1])
  rw [show 1 + f - M = f - (M - 1) by ring] at hlip
  refine l1p32_shift hc0 hc hk ?_
  rw [hY, show k * lam + Real.log (1 + f) / L - (k * lam + Real.log M / L) =
    (Real.log (1 + f) - Real.log M) / L by ring, ← hY, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
  have h3 := mul_le_mul hYb hL1 (by norm_num) (abs_nonneg _)
  linarith only [hlip, hf, h3]

/-- **The fast path from `2^23` on.** -/
private theorem l1p32FastH_big {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) {H : Binary32 → Binary32}
    (hH : ∀ f : Binary32, Fin32 f → |val f| ≤ 41 / 100 → Fin32 (H f) ∧
      |val (H f) - hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 1 / 2 ^ 21 ∧
        |hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 3) {x : Binary32} (hx : Fin32 x)
    (hlo : 2 ^ 23 ≤ val x) (hhi : val x < 2 ^ 126) :
    Fin32 (l1p32FastH H P x) ∧
      |val (l1p32FastH H P x) - Real.log (1 + val x) / baseL b2| ≤
        2 ^ (N : ℤ) * ulp (Real.log (1 + val x) / baseL b2) := by
  obtain ⟨q, hkk, hq1, hq2, fS, vS, fT, eT, hM1, hM2⟩ := l1p32_red_big hx hlo hhi
  obtain ⟨fkc, ekc, hkb⟩ := l1p32_kcq hI hkk (by omega)
  obtain ⟨hφ0, hφ1, hφb⟩ := l1p32_phi hI
  obtain ⟨hL1', hL2'⟩ := baseL_bounds b2
  have hL0 : 0 < baseL b2 := by linarith only [hL1']
  have hlam1 : 69 / 100 ≤ Real.log 2 / baseL b2 := by
    rw [le_div_iff₀ hL0]; linarith only [Real.log_two_gt_d9, hL2']
  have hlam2 : Real.log 2 / baseL b2 ≤ 3 / 2 := by
    rw [div_le_iff₀ hL0]; linarith only [Real.log_two_lt_d9, hL1']
  have hM : 1 + val x = (1 + val x) * 2 ^ ((128 : ℤ) - q) * 2 ^ ((q : ℤ) - 128) := by
    rw [mul_assoc, ← zpow_add₀ (by norm_num)]; norm_num
  obtain ⟨fF, eF⟩ := l1p32_f_big hx fS vS fT eT rfl hM1 hM2
  set M := (1 + val x) * 2 ^ ((128 : ℤ) - q)
  set f := ExecFloat.Binary.fma x (l1p32S x) (l1p32S x - d32 wOne32)
  have hfM := abs_le.1 eF
  have hfr : val f ∈ Set.Icc (-(153 / 512) - 1 / 2 ^ 20 : ℝ) (103 / 256 + 1 / 2 ^ 20) :=
    ⟨by linarith only [hfM.1, hM1], by linarith only [hfM.2, hM2]⟩
  have hfb : |val f| ≤ 41 / 100 := by
    rw [abs_le]; constructor <;> linarith only [hfM.1, hfM.2, hM1, hM2]
  obtain ⟨fp, ep, bp⟩ := hH f fF hfb
  set p := H f
  have happ := l1p32Approx hL1' hL2' hφ0 (by linarith only [hφ1])
    (cs := cs.map (fun q : ℚ => (q : ℝ))) hI.poly (w := val f) hfr
  set ρ : ℝ := φ + 1 / 2 ^ 21
  set kc := l1p32Kc P x
  set k : ℤ := (q : ℤ) - 128
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs (show k ≠ 0 by omega)
  have hkl : |(k : ℝ)| * (Real.log 2 / baseL b2) ≤ 192 := by
    have := mul_le_mul hkb hlam2 (by linarith only [hlam1]) (by norm_num)
    linarith only [this]
  have hkla : |(k : ℝ) * (Real.log 2 / baseL b2)| = |(k : ℝ)| * (Real.log 2 / baseL b2) := by
    rw [abs_mul, abs_of_pos (by linarith only [hlam1] : (0 : ℝ) < Real.log 2 / baseL b2)]
  have hX : |val f * val p + val kc| ≤ 2 ^ (127 : ℤ) := by
    have hpb : |val p| ≤ 4 := by
      have := abs_sub_abs_le_abs_sub (val p) (hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f))
      linarith only [this, ep, bp]
    have h1 : |val f * val p| ≤ 2 := by
      rw [abs_mul]; have := mul_le_mul hfb hpb (abs_nonneg _) (by norm_num); linarith only [this]
    have h2 := abs_sub_abs_le_abs_sub (val kc) (k * (Real.log 2 / baseL b2))
    rw [hkla] at h2
    have h3 := abs_add_le (val f * val p) (val kc)
    have h5 : (202 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
    linarith only [h1, h2, h3, h5, ekc, hkl]
  have fy := fma_fin fF fp fkc hX
  have ey := fma_err fy
  rw [Log2.uη32] at ey
  have hρ0 : 0 ≤ ρ := by positivity
  refine ⟨fy, l1p32_ulp (e := 107 / 100 * ρ + 1 / 2 ^ 20 + 1 / 2 ^ 22) (by linarith only [hφb]) ?_⟩
  refine l1p32_finish_big (f := val f) (k := k) hL1' hL2' hM hM1 hM2 eF (by omega) (by positivity)
    (by linarith only [hφ1]) ?_
  have hlz := l1p32_abs_log_le (z := 1 + val f) (by linarith only [hfr.1]) (by linarith only [hfr.2])
  have hgl : |Real.log (1 + val f) / baseL b2| ≤ 5131 / 10000 * (Real.log 2 / baseL b2) := by
    rw [abs_div, abs_of_pos hL0, ← mul_div_assoc, div_le_div_iff_of_pos_right hL0]
    exact hlz
  exact Log2.lp32_k_real (le_mul_of_one_le_left (by linarith only [hlam1]) hk1) hlam1 hgl rfl hkla
    hfb ep happ hρ0 hφ1 ekc ey

/-- **The fast path with FMA on `0 < |x| < 2^126`**: within `2^N` ulp of `log_b(1 + x)`, for any evaluation
`H` of the polynomial as accurate as Horner's scheme. -/
theorem l1p32FastH_wide {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) {H : Binary32 → Binary32}
    (hH : ∀ f : Binary32, Fin32 f → |val f| ≤ 41 / 100 → Fin32 (H f) ∧
      |val (H f) - hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 1 / 2 ^ 21 ∧
        |hornR (cs.map (fun q : ℚ => (q : ℝ))) (val f)| ≤ 3) {x : Binary32} (hx : Fin32 x)
    (hhi : |val x| < 2 ^ 126) (h1 : -1 < val x) :
    Fin32 (l1p32FastH H P x) ∧
      |val (l1p32FastH H P x) - Real.log (1 + val x) / baseL b2| ≤
        2 ^ (N : ℤ) * ulp (Real.log (1 + val x) / baseL b2) := by
  rcases lt_or_ge |val x| (1 / 2 ^ 24) with ht | ht
  · exact l1p32FastH_tiny hI hH hx ht
  · rcases lt_or_ge |val x| (2 ^ 23) with hb | hb
    · exact l1p32FastH_spec hI hH hx ht hb h1
    · have h0 : 0 ≤ val x := by
        by_contra hn
        push Not at hn
        rw [abs_of_neg hn] at hb; linarith only [hb, h1]
      rw [abs_of_nonneg h0] at hb hhi
      exact l1p32FastH_big hI hH hx hb hhi

/-- **The fast path with FMA**: within `2^N` ulp of `log_b(1 + x)` on `0 < |x| < 2^126`. -/
theorem l1p32Fast_wide {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) {x : Binary32} (hx : Fin32 x)
    (hhi : |val x| < 2 ^ 126) (h1 : -1 < val x) :
    Fin32 (l1p32Fast P x) ∧
      |val (l1p32Fast P x) - Real.log (1 + val x) / baseL b2| ≤
        2 ^ (N : ℤ) * ulp (Real.log (1 + val x) / baseL b2) := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  exact l1p32FastH_wide hI (fun f ff hf => Log2.lp32Horn_spec ff (hf.trans (by norm_num)) P.cs cs hI.ne hdec.2) hx hhi h1

/-- **The fast path with FMA**: within `2^N` ulp of `log_b(1 + x)`. -/
theorem l1p32Fast_spec {b2 : Bool} {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst b2 P ch cs φ N) {x : Binary32} (hx : Fin32 x)
    (hlo : 1 / 2 ^ 24 ≤ |val x|) (hhi : |val x| < 2 ^ 23) (h1 : -1 < val x) :
    Fin32 (l1p32Fast P x) ∧
      |val (l1p32Fast P x) - Real.log (1 + val x) / baseL b2| ≤
        2 ^ (N : ℤ) * ulp (Real.log (1 + val x) / baseL b2) := by
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  exact l1p32FastH_spec hI (fun f ff hf => Log2.lp32Horn_spec ff (hf.trans (by norm_num)) P.cs cs hI.ne hdec.2) hx hlo hhi h1

/-! ## The whole function -/

/-- **`log1pf_pN`**: the fast path where the test holds, within `2^N` ulp, and the faithful
`slow` elsewhere: `Log1pSpec32`. -/
theorem l1p32F_spec {w : Bool} {fast slow : Binary32 → Binary32} {N : ℕ}
    (hf : ∀ x : Binary32, Fin32 x → L1PDom w (val x) → -1 < val x →
      Fin32 (fast x) ∧
        |val (fast x) - Real.log (1 + val x)| ≤ 2 ^ (N : ℤ) * ulp (Real.log (1 + val x)))
    (hs : Log1pSpec32 slow 0) : Log1pSpec32 (l1p32F w fast slow) N := by
  have hslow : ∀ x, ¬ l1p32T w x = 1#32 → l1p32F w fast slow x = slow x := fun x h => by
    unfold l1p32F; rw [ite_eq_right h]
  obtain ⟨hs1, hinf, hm1, hnan, hz⟩ := hs
  refine ⟨fun x hx h1 => ?_, ?_, ?_, fun x h hi => ?_, fun x hx h0 => ?_⟩
  · by_cases ht : l1p32T w x = 1#32
    · obtain ⟨-, hd, -⟩ := l1p32T_dom ht
      unfold l1p32F; rw [ite_eq_left ht]
      exact hf x hx hd h1
    · rw [hslow x ht]
      exact F32.close_mono (hs1 x hx h1) (by omega)
  · rw [hslow _ (l1p32T_special w (by decide))]; exact hinf
  · rw [hslow _ (l1p32T_special w (by decide))]; exact hm1
  · rw [hslow x (fun ht => by
      obtain ⟨hf, -, g⟩ := l1p32T_dom ht
      exact h ⟨hf, g.le⟩)]
    exact hnan x h hi
  · rw [hslow x (fun ht => (l1p32T_dom ht).2.1.pos h0)]
    exact hz x hx h0

/-- **`log1pf_pN` with FMA** as a program, around a faithful `f0` (`log1pf_p0`). -/
theorem l1p32Fn_log1p {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst false P ch cs φ N) {f0 : Mathri.IR.Fn1} (hs : Log1pSpec32 f0.run 0)
    (name : String) : Log1pSpec32 (l1p32Fn P f0.body name).run N := by
  rw [show (l1p32Fn P f0.body name).run = l1p32F true (l1p32Fast P) f0.run from
    funext (l1p32Fn_run P (fun _ => rfl) name)]
  refine l1p32F_spec (fun x hx hd h1 => ?_) hs
  have := l1p32Fast_wide hI hx hd.2 h1
  rwa [Log2.baseL_false, div_one] at this

/-- **`log1pf_pN` without FMA** as a program, around a faithful `f0`. -/
theorem l1pn32Fn_log1p {P : LP32Words} {ch : ℚ} {cs : List ℚ} {φ : ℚ} {N : ℕ}
    (hI : L1P32Inst false P ch cs φ N) {f0 : Mathri.IR.Fn1} (hs : Log1pSpec32 f0.run 0)
    (name : String) : Log1pSpec32 (l1pn32Fn P f0.body name).run N := by
  rw [show (l1pn32Fn P f0.body name).run = l1p32F false (l1pn32Fast P) f0.run from
    funext (l1pn32Fn_run P (fun _ => rfl) name)]
  refine l1p32F_spec (fun x hx hd h1 => ?_) hs
  have := l1pn32Fast_spec hI hx hd.1 hd.2 h1
  rwa [Log2.baseL_false, div_one] at this

end Mathri.Log1p
