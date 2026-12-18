/-
The kernel of the binary64 `log2` program of every rounding mode against `log2`: `log2_p0`'s
(`Mathri.Log2.l64KerB_spec`, `l64MainB_spec`) with every operation in the mode `m`.

* The reduction is exact in every mode: `x·2^52` for a subnormal `x`, `k - a` and `s0 = k + Lh`
  (`l2mPre_spec`, `l2mKerB_spec`).
* `l2mLhOK`: every `Lh` is `0` or at least `0.006` in magnitude, so that `s0 = 0` or `|th| ≤ |s0|`
  (`Mathri.Log2.L2mBodyOK`).
* `l2mKerB_spec`, `l2mMainB_spec`: `h + l` within `(1.1·c + 2^-80)·|y|` of `y`, and
  `|l| ≤ (1.5·L + 2^-30)·|y|`, with the body's constants of the mode (`l2m_rel_far`, `l2m_rel_mid`,
  `l2m_rel_one`).
-/
module

public import Mathri.Log2.F64.AnyMode.Body
public import Mathri.F64.Mode
import Mathri.Log2.F64.Spec
import Mathri.Log2.F64.Red
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- Every `Lh` is `0` or at least `0.006` in magnitude. -/
def l2mLhOK (R Lh Ll : List (BitVec 64)) : Bool :=
  l2TabOKP (fun _ _ lh _ => lh == 0 || decide (6 / 1000 ≤ |lh|)) R Lh Ll

/-- `x` scaled to a normal number, and `a`: `1024`, or `1076` after scaling, in the mode `m`. -/
noncomputable def l2mPre (m : Mode) (x : Binary64) : Binary64 × Binary64 :=
  if (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat then
    (ExecFloat.Binary.mul x (d64 w2p52) m, d64 w1076)
  else (x, d64 w1024)

/-- The kernel around a body in the mode `m`, with the reduction and the table reads of `l64Ker`. -/
noncomputable def l2mKerB (m : Mode)
    (body : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64)
    (W : L64Words) (x a : Binary64) : Binary64 × Binary64 :=
  body
    (ExecFloat.Binary.ofNatBits (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) -
      (((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)) + wAdd) >>> 52 <<< 52)) +
        0x4000000000000000#64).toNat)
    (l64Tab W.R ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45))
    (ExecFloat.Binary.add (ExecFloat.Binary.sub
      (cvt64M m ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52)) a m)
      (l64Tab W.Lh ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45)) m)
    (l64Tab W.Ll ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45))

/-! ## Relative errors -/

/-- `k ≠ 0`. -/
private theorem l2m_rel_far {y K lam ell lh ll hl lv zl th W c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hy : y = K + lam + ell)
    (hK1 : 1 ≤ |K|) (hK : |K| ≤ 1074) (hlh : |lh| ≤ 52 / 100) (hll : |ll| ≤ 1 / 2 ^ 43)
    (hlam : |lh + ll - lam| ≤ 1 / 2 ^ 94) (hW : W ≤ 1 / 256)
    (hell : |ell| ≤ 1449 / 1000 * W) (hzl : |zl| ≤ 1 / 2 ^ 51)
    (hth : |th| ≤ 29 / 20 * (W + |zl|) + 1 / 2 ^ 199)
    (E1 : |hl - (K + lh + ll + ell)| ≤ c * W + |zl| / 2 ^ 47 + |K + lh + th| / 2 ^ 101 +
      |ll| / 2 ^ 51 + 1 / 2 ^ 185)
    (E2 : |lv| ≤ |K + lh + th| / 2 ^ 51 + L * W + 7 * |zl| + 2 * |ll| + 1 / 2 ^ 180) :
    |hl - y| ≤ (11 / 10 * c + 1 / 2 ^ 80) * |y| ∧ |lv| ≤ (3 / 2 * L + 1 / 2 ^ 30) * |y| ∧
      46 / 100 ≤ |y| := by
  have hS : |K + lh + th| ≤ 1075 := by
    have := abs_add_le (K + lh) th; have := abs_add_le K lh
    linarith only [this, ‹|K + lh + th| ≤ |K + lh| + |th|›, hK, hlh, hth, hW, hzl]
  have hlam' : |lam| ≤ 53 / 100 := by
    have e : lam = (lh + ll) - (lh + ll - lam) := by ring
    rw [e]; have := abs_sub (lh + ll) (lh + ll - lam); have := abs_add_le lh ll
    linarith only [this, ‹|lh + ll - (lh + ll - lam)| ≤ |lh + ll| + |lh + ll - lam|›, hlh, hll,
      hlam]
  have hy1 : 46 / 100 ≤ |y| := by
    have := abs_sub_abs_le_abs_sub K y
    rw [show K - y = -(lam + ell) by rw [hy]; ring, abs_neg] at this
    have := abs_add_le lam ell
    linarith only [this, ‹|K| - |y| ≤ |lam + ell|›, hK1, hlam', hell, hW]
  have hd : |hl - y| ≤ |hl - (K + lh + ll + ell)| + |lh + ll - lam| := by
    rw [show hl - y = (hl - (K + lh + ll + ell)) + (lh + ll - lam) by rw [hy]; ring]
    exact abs_add_le _ _
  have h1 : c * W ≤ c * (1 / 256) := mul_le_mul_of_nonneg_left hW hc
  have h2 : c * (46 / 100) ≤ c * |y| := mul_le_mul_of_nonneg_left hy1 hc
  have h3 : L * W ≤ L * (1 / 256) := mul_le_mul_of_nonneg_left hW hL
  have h4 : L * (46 / 100) ≤ L * |y| := mul_le_mul_of_nonneg_left hy1 hL
  refine ⟨by linarith only [hd, E1, hlam, hzl, hS, hll, h1, h2, hy1, hc],
    by linarith only [E2, hS, h3, h4, hzl, hll, hy1, hL], hy1⟩

/-- `k = 0`, away from the interval of `1`. -/
private theorem l2m_rel_mid {y lam ell lh ll hl lv zl th W c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hy : y = lam + ell)
    (hll : |ll| ≤ 1 / 2 ^ 43) (hlam : |lh + ll - lam| ≤ 1 / 2 ^ 94)
    (hWy : W ≤ 108 / 100 * |y|) (hy9 : 1 / 512 ≤ |y|) (hzl : |zl| ≤ 1 / 2 ^ 51)
    (hS : |lh + th| ≤ 54 / 100)
    (E1 : |hl - (lh + ll + ell)| ≤ c * W + |zl| / 2 ^ 47 + |lh + th| / 2 ^ 101 +
      |ll| / 2 ^ 51 + 1 / 2 ^ 185)
    (E2 : |lv| ≤ |lh + th| / 2 ^ 51 + L * W + 7 * |zl| + 2 * |ll| + 1 / 2 ^ 180) :
    |hl - y| ≤ (11 / 10 * c + 1 / 2 ^ 80) * |y| ∧ |lv| ≤ (3 / 2 * L + 1 / 2 ^ 30) * |y| := by
  have hd : |hl - y| ≤ |hl - (lh + ll + ell)| + |lh + ll - lam| := by
    rw [show hl - y = (hl - (lh + ll + ell)) + (lh + ll - lam) by rw [hy]; ring]
    exact abs_add_le _ _
  have h1 : c * W ≤ c * (108 / 100 * |y|) := mul_le_mul_of_nonneg_left hWy hc
  have h3 : L * W ≤ L * (108 / 100 * |y|) := mul_le_mul_of_nonneg_left hWy hL
  have hy0 := abs_nonneg y
  have hc0 : 0 ≤ c * |y| := mul_nonneg hc hy0
  have hL0 : 0 ≤ L * |y| := mul_nonneg hL hy0
  refine ⟨by linarith only [hd, E1, hlam, hzl, hS, hll, h1, hy9, hc0],
    by linarith only [E2, hS, h3, hzl, hll, hy9, hL0]⟩

/-- The interval of `1`, `x' ≠ 1`. -/
private theorem l2m_rel_one {y hl lv th W c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L)
    (hWy : 139 / 100 * W ≤ |y|) (hW53 : 1 / 2 ^ 53 ≤ W)
    (hth : |th| ≤ 29 / 20 * W + 1 / 2 ^ 199)
    (E1 : |hl - y| ≤ c * W + |th| / 2 ^ 101 + 1 / 2 ^ 185)
    (E2 : |lv| ≤ |th| / 2 ^ 51 + L * W + 1 / 2 ^ 180) :
    |hl - y| ≤ (11 / 10 * c + 1 / 2 ^ 80) * |y| ∧ |lv| ≤ (3 / 2 * L + 1 / 2 ^ 30) * |y| ∧
      1 / 2 ^ 54 ≤ |y| := by
  have h1 : c * (139 / 100 * W) ≤ c * |y| := mul_le_mul_of_nonneg_left hWy hc
  have h3 : L * (139 / 100 * W) ≤ L * |y| := mul_le_mul_of_nonneg_left hWy hL
  have hcW : 0 ≤ c * W := mul_nonneg hc (le_trans (by norm_num) hW53)
  have hLW : 0 ≤ L * W := mul_nonneg hL (le_trans (by norm_num) hW53)
  refine ⟨by linarith only [E1, hth, hWy, hW53, h1, hcW],
    by linarith only [E2, hth, hWy, hW53, h3, hLW], by linarith only [hWy, hW53]⟩

/-! ## The kernel against `log2` -/

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8000 in
/-- **The kernel around a body** `body` (`L2mBodyOK body c L`) in the mode `m` on a normal
`x' > 0` and `a = A ∈ {1024, 1076}`, against `y = log2 x' + 1024 - A`. -/
theorem l2mKerB_spec (m : Mode)
    {body : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64}
    {c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (hB : L2mBodyOK body c L) {W : L64Words}
    (htab : l64TabOK W.R W.Lh W.Ll = true) (htab2 : l2mLhOK W.R W.Lh W.Ll = true)
    {x a : Binary64} (hx : Fin64 x) (hlo : 2 ^ (-1022 : ℤ) ≤ val x) (fa : Fin64 a) {A : ℤ}
    (hA : val a = A) (hA' : A = 1024 ∨ A = 1076) :
    Fin64 (l2mKerB m body W x a).1 ∧ Fin64 (l2mKerB m body W x a).2 ∧
      |val (l2mKerB m body W x a).1 + val (l2mKerB m body W x a).2 - (Real.logb 2 (val x) + 1024 - A)| ≤
        (11 / 10 * c + 1 / 2 ^ 80) * |Real.logb 2 (val x) + 1024 - A| ∧
      |val (l2mKerB m body W x a).2| ≤ (3 / 2 * L + 1 / 2 ^ 30) * |Real.logb 2 (val x) + 1024 - A| ∧
      (Real.logb 2 (val x) + 1024 - A = 0 ∨ 1 / 2 ^ 54 ≤ |Real.logb 2 (val x) + 1024 - A|) := by
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l64_red hx hlo
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2TabP_spec htab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr1, ⟨nr, hnr⟩, ⟨nl, hnl⟩, hlh, hll, hwb, hlam, hone, hother⟩ :=
    l2EntryG_spec hE
  push_cast at hll hlam
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l64Tab T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab; rw [hTl, hjj]
  unfold l2mKerB
  rw [hTab _ hRl, hTab _ hLhl, hTab _ hLll, hzw]
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  set z := wordAbs zw with hzd
  have hzlo : (zLo j : ℝ) ≤ z := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [hzd, show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : z ≤ (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  -- `s0 = k + Lh`
  have hkn : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52).toNat < 2 ^ 53 := by
    omega
  obtain ⟨fkd, vkd⟩ := cvt64M_small m hkn
  rw [hkk] at vkd
  have hkb : |(((q : ℤ) - A : ℤ) : ℝ)| ≤ 1074 := by
    rw [← Int.cast_abs]
    have : |(q : ℤ) - A| ≤ 1074 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have hkqA : val (cvt64M m ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52)) -
      val a = (((q : ℤ) - A : ℤ) : ℝ) := by rw [vkd, hA]; push_cast; ring
  obtain ⟨hkf, hkv⟩ := subM_exact m fkd fa (by rw [hkqA]; exact hkb.trans (by norm_num))
    (by rw [hkqA]; exact onGrid_int _ (by rw [abs_lt]; constructor <;> omega))
  rw [hkqA] at hkv
  obtain ⟨hs0f', hs0v'⟩ := l2_s0 hkf hkv (K := 1074) (G := 42) hkb (by norm_num) fLh vLh hlh hnl
  obtain ⟨hs0f, hs0v⟩ := addM_exact m hkf fLh
    (by rw [hkv, vLh]; exact (abs_add_le _ _).trans (by linarith only [hkb, hlh, show (1100 : ℝ) ≤ 2 ^ (1023 : ℤ) by norm_num]))
    (by rw [hkv, vLh, ← hs0v']; exact onGrid_val hs0f')
  rw [hkv, vLh] at hs0v
  set Kr : ℝ := (((q : ℤ) - A : ℤ) : ℝ) with hKr
  -- `s0 = 0` or `|s0| ≥ 0.006`
  have hs6 : Kr + (lh : ℝ) = 0 ∨ 6 / 1000 ≤ |Kr + (lh : ℝ)| := by
    obtain ⟨-, -, -, hT2⟩ := l2TabP_spec htab2
    obtain ⟨-, lh', -, -, -, -, vLh', -, -, hE2⟩ := hT2 j hj
    by_cases hK : (q : ℤ) - A = 0
    · have hK0 : Kr = 0 := by rw [hKr, hK]; simp
      rw [hK0, zero_add]
      have e : (lh : ℝ) = lh' := by rw [← vLh, ← vLh']
      rw [e]
      simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hE2
      rcases hE2 with h | h
      · left; rw [h]; simp
      · right; have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; exact this
    · right
      have hK1 : 1 ≤ |Kr| := by
        rw [hKr, ← Int.cast_abs]
        have := Int.one_le_abs hK; exact_mod_cast this
      have := abs_sub_abs_le_abs_sub Kr (-(lh : ℝ))
      rw [sub_neg_eq_add, abs_neg] at this
      linarith only [this, hK1, hlh]
  -- the body
  have hwb' := hwb z hzlo hzhi
  obtain ⟨fh, fl, zl, th, hzl, hzl1, hth, E1, E2, Ez⟩ := hB fZ fR hs0f fLl
    (by rw [vZ]; exact hz7) (by rw [vZ]; linarith only [hzhi.trans zh141]) (by rw [vR]; exact_mod_cast hr0) ⟨nr, by rw [vR]; exact hnr⟩
    (by rw [vZ, vR]; exact hwb')
    ⟨((q : ℤ) - A) * 2 ^ 42 + nl, by
      rw [hs0v, hnl, hKr]; push_cast
      rw [show (2 : ℝ) ^ (-42 : ℤ) = 1 / 2 ^ 42 by norm_num]; ring⟩
    (by rw [hs0v]; exact (abs_add_le _ _).trans (by linarith only [hlh, hkb])) (by rw [vLl]; exact hll)
    (by rw [hs0v]; exact hs6)
  rw [vZ, vR, vLl, hs0v] at E1 E2 Ez
  rw [vZ, vR] at hth
  rw [vR] at hzl1
  refine ⟨fh, fl, ?_⟩
  -- `y = k + λ + log2 (z·R)`
  have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
  have hdec := l2_decomp hz0 hr0' hzx (w := z * r - 1) rfl
  rw [show 1 + (z * r - 1) = z * r by ring] at hdec
  set lam := -Real.log r / Real.log 2 with hlamd
  set ell := Real.logb 2 (z * r) with hell
  have hy : Real.logb 2 (val x) + 1024 - A = Kr + lam + ell := by
    rw [hdec, hKr]; push_cast; ring
  rw [hy]
  have hell' : |ell| ≤ 1449 / 1000 * |z * r - 1| := by
    have := Mathri.Real.abs_logb2_one_add_le hwb'
    rwa [show 1 + (z * r - 1) = z * r by ring] at this
  have hW0 := abs_nonneg (z * r - 1)
  have hzl0 := abs_nonneg zl
  by_cases hK : (q : ℤ) - A = 0
  · have hK0 : Kr = 0 := by rw [hKr, hK]; simp
    rw [hK0, zero_add] at E1 E2 Ez ⊢
    -- `y = log2 z`
    have hyz : lam + ell = Real.logb 2 z := by
      rw [hlamd, hell, Real.logb_mul hz0.ne' hr0'.ne', Mathri.Real.logb2_eq r]; ring
    by_cases hjo : j = iOne
    · obtain ⟨hr1', hlh0, hll0⟩ := hone hjo
      have hR1 : (r : ℝ) = 1 := by rw [hr1']; norm_num
      have hLh0 : (lh : ℝ) = 0 := by rw [hlh0]; norm_num
      have hLl0 : (ll : ℝ) = 0 := by rw [hll0]; norm_num
      have hzl00 : zl = 0 := hzl1 hR1
      have hlam0 : lam = 0 := by rw [hlamd, hR1, Real.log_one]; simp
      have hell1 : ell = Real.logb 2 z := by rw [hell, hR1, mul_one]
      rw [hR1, mul_one] at E1 E2 hth hwb'
      rw [hLh0, hLl0, hzl00] at E1 E2
      rw [hLh0, hLl0] at Ez
      simp only [zero_add, abs_zero, zero_div, add_zero, mul_zero] at E1 E2
      rw [hzl00, abs_zero, add_zero] at hth
      rw [hlam0, zero_add]
      by_cases hz1 : z = 1
      · have := Ez hz1 hR1
        rw [this.1, this.2, hell1, hz1, Real.logb_one]
        simp
      · have hW53 : 1 / 2 ^ 53 ≤ |z - 1| := by
          have := near1_grid (onGrid_val fZ) (by rw [vZ]; linarith only [hz7]) (by rw [vZ]; exact hz1)
          rwa [vZ] at this
        have hzn := Mathri.Real.logb2_near hz0 (by linarith only [(abs_le.1 hwb').2])
        rw [← hell1] at hzn
        obtain ⟨r1, r2, r3⟩ := l2m_rel_one hc hL hzn hW53 hth E1 E2
        exact ⟨r1, r2, Or.inr r3⟩
    · obtain ⟨h1, h2⟩ := hother hjo z hzlo hzhi
      have hy9 : 1 / 512 ≤ |lam + ell| ∧ |z * r - 1| ≤ 108 / 100 * |lam + ell| := by
        rw [hyz]
        by_cases hn : |z - 1| ≤ 1 / 32
        · have hzn := Mathri.Real.logb2_near hz0 (by linarith only [(abs_le.1 hn).2])
          constructor <;> linarith only [h2, hzn, h1]
        · have hf := Mathri.Real.logb2_far hz0 (le_of_lt (not_le.1 hn))
          constructor <;> linarith only [hf, hwb']
      have hS : |lh + th| ≤ 54 / 100 := by
        have := abs_add_le (lh : ℝ) th; linarith only [hlh, hwb', hzl, hth, this]
      obtain ⟨r1, r2⟩ := l2m_rel_mid hc hL rfl hll hlam hy9.2 hy9.1 hzl hS E1 E2
      exact ⟨r1, r2, Or.inr (by linarith only [hy9.1])⟩
  · have hK1 : 1 ≤ |Kr| := by
      rw [hKr, ← Int.cast_abs]
      have := Int.one_le_abs hK; exact_mod_cast this
    obtain ⟨r1, r2, r3⟩ := l2m_rel_far hc hL rfl hK1 hkb hlh hll hlam (by linarith only [hwb']) hell' hzl
      hth E1 E2
    exact ⟨r1, r2, Or.inr (by linarith only [r3])⟩

/-! ## The main path -/

theorem l2mPre_spec (m : Mode) {x : Binary64} (hx : Fin64 x) (hpos : 0 < val x)
    (hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63) :
    Fin64 (l2mPre m x).1 ∧ 2 ^ (-1022 : ℤ) ≤ val (l2mPre m x).1 ∧ Fin64 (l2mPre m x).2 ∧
      ((val (l2mPre m x).2 = 1024 ∧ val (l2mPre m x).1 = val x) ∨
        (val (l2mPre m x).2 = 1076 ∧ val (l2mPre m x).1 = val x * 2 ^ 52)) := by
  have hw := toNatBits_lt64 x
  have hn : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hw
  have hm : wMinN.toNat = 2 ^ 52 := rfl
  unfold l2mPre
  by_cases hs : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat < wMinN.toNat
  · simp only [hs, ↓reduceIte]
    rw [hn, hm] at hs
    obtain ⟨f52, v52⟩ := of_decodes (w := w2p52) (q := 2 ^ 52) (by decide +kernel)
    obtain ⟨fa, va⟩ := of_decodes (w := w1076) (q := 1076) (by decide +kernel)
    push_cast at v52 va
    have hlt := abs_val_lt_of_word (x := x) (by omega)
    rw [abs_of_pos hpos] at hlt
    have hge := f64_pos_ge hx hpos
    have hb : |val x * val (d64 w2p52)| ≤ 2 ^ (-1022 : ℤ) * 2 ^ 52 := by
      rw [v52, abs_mul, abs_of_pos hpos, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 52)]
      have : val x * 2 ^ 52 ≤ 2 ^ (-1022 : ℤ) * 2 ^ 52 :=
        mul_le_mul_of_nonneg_right hlt.le (by norm_num)
      exact this
    obtain ⟨hf, hv⟩ := mulM_exact m hx f52 (hb.trans (by norm_num)) (by
      rw [v52]
      obtain ⟨M, e, hX, hm1, he⟩ := onGrid_val hx
      refine ⟨M, e + 52, ?_, hm1, by omega⟩
      rw [hX, zpow_add₀ (by norm_num), mul_assoc]; norm_num)
    rw [v52] at hv
    refine ⟨hf, ?_, fa, Or.inr ⟨va, hv⟩⟩
    rw [hv]
    calc (2 : ℝ) ^ (-1022 : ℤ) = 2 ^ (-1074 : ℤ) * 2 ^ 52 := by norm_num
      _ ≤ val x * 2 ^ 52 := mul_le_mul_of_nonneg_right hge (by norm_num)
  · simp only [hs, ↓reduceIte]
    rw [hn, hm] at hs
    push Not at hs
    obtain ⟨fa, va⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
    push_cast at va
    refine ⟨hx, ?_, fa, Or.inl ⟨va, trivial⟩⟩
    have hc := (word_cmp hx (c := 2 ^ 52) le_rfl)
    have hw' : wordAbs (2 ^ 52) = 2 ^ (-1022 : ℤ) := by unfold wordAbs; norm_num
    rw [hw'] at hc
    have hs' : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
      rw [Nat.mod_eq_of_lt hw63]; exact hs
    rcases lt_or_eq_of_le hs' with h1 | h1
    · have := hc.2.2 h1; rw [abs_of_pos hpos] at this; exact this.le
    · have := hc.2.1 h1.symm; rw [abs_of_pos hpos] at this; exact this.ge

/-- **The main path around a body** in the mode `m` on a finite `x > 0`, against `log2 x`. -/
theorem l2mMainB_spec (m : Mode)
    {body : Binary64 → Binary64 → Binary64 → Binary64 → Binary64 × Binary64}
    {c L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) (hB : L2mBodyOK body c L) {W : L64Words}
    (htab : l64TabOK W.R W.Lh W.Ll = true) (htab2 : l2mLhOK W.R W.Lh W.Ll = true) {x : Binary64}
    (hx : Fin64 x) (hpos : 0 < val x) :
    Fin64 (l2mKerB m body W (l2mPre m x).1 (l2mPre m x).2).1 ∧
      Fin64 (l2mKerB m body W (l2mPre m x).1 (l2mPre m x).2).2 ∧
      |val (l2mKerB m body W (l2mPre m x).1 (l2mPre m x).2).1 +
          val (l2mKerB m body W (l2mPre m x).1 (l2mPre m x).2).2 - Real.logb 2 (val x)| ≤
        (11 / 10 * c + 1 / 2 ^ 80) * |Real.logb 2 (val x)| ∧
      |val (l2mKerB m body W (l2mPre m x).1 (l2mPre m x).2).2| ≤
        (3 / 2 * L + 1 / 2 ^ 30) * |Real.logb 2 (val x)| ∧
      (Real.logb 2 (val x) = 0 ∨ 1 / 2 ^ 54 ≤ |Real.logb 2 (val x)|) := by
  have hw63 : ExecFloat.Binary.toNatBits x < 2 ^ 63 := by
    by_contra h
    have := (val_word_sign x hx).2.1 (by omega); linarith only [hpos, this]
  obtain ⟨f1, hlo, fa, hcase⟩ := l2mPre_spec m hx hpos hw63
  rcases hcase with ⟨va, vx⟩ | ⟨va, vx⟩
  · have hy : Real.logb 2 (val (l2mPre m x).1) + 1024 - ((1024 : ℤ) : ℝ) = Real.logb 2 (val x) := by
      rw [vx]; push_cast; ring
    have := l2mKerB_spec m hc hL hB htab htab2 f1 hlo fa (A := 1024) (by rw [va]; norm_num) (Or.inl rfl)
    rwa [hy] at this
  · have hy : Real.logb 2 (val (l2mPre m x).1) + 1024 - ((1076 : ℤ) : ℝ) = Real.logb 2 (val x) := by
      rw [vx, mul_comm, show (2 : ℝ) ^ 52 = 2 ^ (52 : ℤ) by norm_num,
        Mathri.Real.logb2_mul_zpow hpos]
      push_cast; ring
    have := l2mKerB_spec m hc hL hB htab htab2 f1 hlo fa (A := 1076) (by rw [va]; norm_num) (Or.inr rfl)
    rwa [hy] at this

end Mathri.Log2
