/-
The logarithm of `h + l`: `lgF H L = (k·log 2 + 2s·(1 + s²·A(s²))) + l/h` with `h = 2^k·m`, `0.70 < m < 1.41` and `s = (m-1)/(m+1)`,
within a few units of `|log h| + |l/h|` (`lgF_near`): relative, for the exponents `a·log(…)` with a large `a`.
-/
module

public import Mathri.Log.F64.PnRed
public import Mathri.Special.GammaInc.F32.Fn
public import Mathri.Special.GammaInc.LoopsErr
public import Mathri.Erf.F32.Poly
public import Mathri.Real.ListPoly
import Mathri.Special.GammaInc.Words
import Mathri.Special.GammaInc.Root
import Mathri.Log2.F64.P1.Kernel
import Mathri.F64.FastSum
import Mathri.F64.Bits
import Mathri.F64.Scale
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.BetaincReg.F32

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Special.GammaInc Mathri.Special.GammaInc.F32 Mathri.Special.GammaInc.F32.Data
open Mathri.Log (wAdd9 wOff9 lnKf ln_red lnKf_spec)
open Mathri.Erf (dq)

/-- `log 2`. -/
def wLn2 : Nat := 0x3fe62e42fefa39ef
/-- `1/3, 1/5, …, 1/19`. -/
def wB : List Nat := wA.take 9

/-- `log m` for `m` near 1. -/
def lmF (M : Binary64) : Binary64 :=
  let S := (M - cN 1) / (M + cN 1)
  let Z := S * S
  (S + S) * (cN 1 + Z * estF (sqs Z 4) (cs64 wB))

/-- `log h`. -/
def lg0F (H : Binary64) : Binary64 :=
  let w := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits H)
  let k := (w + wAdd9) >>> 52
  let M := ExecFloat.Binary.ofNatBits (w - (k <<< 52) + 0x4000000000000000#64).toNat
  lnKf k * c64 wLn2 + lmF M

/-- `log h + l/h`. -/
def lgF (H L : Binary64) : Binary64 := lg0F H + L / H

private theorem wB_ok : wsOK 1 wB = true ∧ pabs (wB.map dq) (1 / 13) ≤ 2 / 5 ∧
    pabs (padd (wB.map dq) (psmul (-1) (atT 9))) (1 / 25) ≤ 1 / 2 ^ 50 := by decide +kernel

private theorem small_mid {z : ℝ} (h : 1 / 2 ^ 700 ≤ z) (h' : z ≤ 2 ^ 700) : Mid z := mid_of (by norm_num) h h'

/-- `log m` is `2w + 2w³·A(w²)`. -/
theorem lm_real {m : ℝ} (h1 : 7 / 10 ≤ m) (h2 : m ≤ 141 / 100) (hne : m ≠ 1) :
    |(m - 1) / (m + 1)| ≤ 9 / 50 ∧ 9 / 5 * |(m - 1) / (m + 1)| ≤ |Real.log m| ∧
    |((m - 1) / (m + 1) + (m - 1) / (m + 1)) * (1 + ((m - 1) / (m + 1) * ((m - 1) / (m + 1))) * pv (wB.map dq) ((m - 1) / (m + 1) * ((m - 1) / (m + 1)))) -
      Real.log m| ≤ 1 / 2 ^ 47 * |(m - 1) / (m + 1)| ∧ |pv (wB.map dq) ((m - 1) / (m + 1) * ((m - 1) / (m + 1)))| ≤ 2 / 5 := by
  have p : 0 < m + 1 := by linarith only [h1]
  set w := (m - 1) / (m + 1) with hw
  have w1 : |w| ≤ 9 / 50 := by
    rw [hw, abs_div, abs_of_pos p, div_le_iff₀ p, abs_le]; constructor <;> linarith only [h1, h2]
  have w0 : w ≠ 0 := by rw [hw]; exact div_ne_zero (sub_ne_zero.2 hne) p.ne'
  have e1 : 1 - w = 2 / (m + 1) := by rw [hw]; field_simp; ring
  have e2 : 1 + w = 2 * m / (m + 1) := by rw [hw]; field_simp; ring
  have e3 : Real.log m = 2 * w + 2 * w ^ 3 * atA w := by
    rw [← log_atA w0, e1, e2, ← Real.log_div (by positivity) (by positivity)]
    congr 1; field_simp
  obtain ⟨-, -, o3⟩ := wB_ok
  have o2 : pabs (wB.map dq) (1 / 25) ≤ 2 / 5 := by decide +kernel
  have a0 := abs_nonneg w
  have sq : w * w = w ^ 2 := (pow_two w).symm
  have w9 : |w ^ 2| ≤ ((1 / 25 : ℚ) : ℝ) := by
    rw [abs_pow, pow_two]; push_cast; exact (mul_le_mul w1 w1 a0 (by norm_num)).trans (by norm_num)
  have near := atA_near 9 w0 w1 (by norm_num)
  have k2 := (abs_pv_le w9 (wB.map dq)).trans ((Rat.cast_le (K := ℝ)).2 o2)
  have k3 := (abs_pv_le w9 (padd (wB.map dq) (psmul (-1) (atT 9)))).trans ((Rat.cast_le (K := ℝ)).2 o3)
  rw [pv_padd, pv_psmul] at k3
  push_cast at k2 k3 w9
  rw [sq]
  have nP : |atA w - pv (wB.map dq) (w ^ 2)| ≤ 1 / 2 ^ 44 := by
    have s1 := abs_sub_le (atA w) (pv (atT 9) (w ^ 2)) (pv (wB.map dq) (w ^ 2))
    rw [abs_sub_comm (pv (atT 9) (w ^ 2))] at s1
    rw [show pv (wB.map dq) (w ^ 2) + -1 * pv (atT 9) (w ^ 2) = pv (wB.map dq) (w ^ 2) - pv (atT 9) (w ^ 2) by ring] at k3
    norm_num at near k3 ⊢; linarith only [s1, near, k3]
  have wabs : w ^ 2 ≤ 1 / 25 := (le_abs_self _).trans w9
  have E : |(w + w) * (1 + w ^ 2 * pv (wB.map dq) (w ^ 2)) - Real.log m| ≤ 1 / 2 ^ 47 * |w| := by
    rw [e3, show (w + w) * (1 + w ^ 2 * pv (wB.map dq) (w ^ 2)) - (2 * w + 2 * w ^ 3 * atA w) = -(2 * w * (w ^ 2 * (atA w - pv (wB.map dq) (w ^ 2)))) by ring,
      abs_neg, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg w), abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have := mul_le_mul wabs nP (abs_nonneg _) (by norm_num)
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * |w|)
    refine this.trans ?_
    rw [show 2 * |w| * (1 / 25 * (1 / 2 ^ 44)) = 2 / 25 / 2 ^ 44 * |w| by ring]
    exact mul_le_mul_of_nonneg_right (by norm_num) a0
  refine ⟨w1, ?_, E, k2⟩
  have q : |w ^ 2 * pv (wB.map dq) (w ^ 2)| ≤ 1 / 25 * (2 / 5) := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg w)]; exact mul_le_mul wabs k2 (abs_nonneg _) (by norm_num)
  have q1 : 123 / 125 ≤ |1 + w ^ 2 * pv (wB.map dq) (w ^ 2)| := by
    refine le_trans ?_ (le_abs_self _); have := (abs_le.1 q).1; linarith only [this]
  have q2 : 2 * |w| * (123 / 125) ≤ |(w + w) * (1 + w ^ 2 * pv (wB.map dq) (w ^ 2))| := by
    rw [abs_mul, ← two_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left q1 (by positivity)
  have q3 := abs_sub_abs_le_abs_sub ((w + w) * (1 + w ^ 2 * pv (wB.map dq) (w ^ 2))) (Real.log m)
  have : (1 : ℝ) / 2 ^ 47 ≤ 1 / 100 := by norm_num
  linarith only [q2, q3, E, mul_le_mul_of_nonneg_right this a0]

private theorem zero_mul_val {X Y : Binary64} (fX : Fin64 X) (fY : Fin64 Y) (h : val X = 0) : Fin64 (X * Y) ∧ val (X * Y) = 0 := by
  have f := mul_fin fX fY (by rw [h, zero_mul, abs_zero]; positivity)
  exact ⟨f, by rw [mul_exact f (by rw [h, zero_mul]; exact onGrid_zero), h, zero_mul]⟩

/-- **`log m`.** -/
theorem lmF_near {M : Binary64} (fM : Fin64 M) (h1 : 7 / 10 ≤ val M) (h2 : val M ≤ 141 / 100) :
    Fin64 (lmF M) ∧ |val (lmF M) - Real.log (val M)| ≤ 160 / 2 ^ 52 * |Real.log (val M)| := by
  obtain ⟨f1, v1⟩ := cN_spec (n := 1) (by norm_num)
  rw [Nat.cast_one] at v1
  have gd : OnGrid (val M - val (cN 1)) := by
    rw [v1]
    have := onGrid_roundAt (val M - 1)
    rwa [sterbenz (onGrid_val fM) (by simpa using onGrid_int 1 (by norm_num)) (by linarith only [h2]) (by linarith only [h1])] at this
  have fD : Fin64 (M - cN 1) := sub_fin fM f1 (by
    rw [v1]; refine le_trans (b := 1) ?_ (one_le_zpow₀ (by norm_num) (by norm_num)); rw [abs_le]; constructor <;> linarith only [h1, h2])
  have vD : val (M - cN 1) = val M - 1 := by rw [sub_exact fD gd, v1]
  have nM : Nr 0 M (val M) := Nr.exact fM (by linarith only [h1]) 0
  have n1 := cN_nr (n := 1) (by norm_num) 0
  rw [Nat.cast_one] at n1
  have nP := nM.add n1 (mid_ge (by linarith only [h1]) (le_trans (by linarith only [h2] : _ ≤ (4 : ℝ)) (by norm_num))) (by norm_num)
  have p : 0 < val M + 1 := by linarith only [h1]
  obtain ⟨o1, o2, -⟩ := wB_ok
  have z0 : |(0 : ℝ)| ≤ 2 ^ (1023 : ℤ) := abs_zero.le.trans (two_zpow_pos _).le
  by_cases hne : val M = 1
  · -- `m = 1`: zero
    have vD0 : val (M - cN 1) = 0 := by rw [vD, hne, sub_self]
    have fS := div_fin fD nP.1 (by
      have := (abs_le.1 nP.2.2).1; rw [hne] at this; norm_num at this; intro h; rw [h] at this; norm_num at this) ((congrArg abs (by rw [vD0, zero_div])).le.trans z0)
    have vS : val ((M - cN 1) / (M + cN 1)) = 0 := by
      rw [div_val nP.1 fS, vD0, zero_div]
      exact roundAt_of_onGrid onGrid_zero
    obtain ⟨fZ, vZ⟩ := zero_mul_val fS fS vS
    have aZ : Ab 5 ((M - cN 1) / (M + cN 1) * ((M - cN 1) / (M + cN 1))) 0 ((1 / 13 : ℚ) : ℝ) := by
      have := Ab.exact fZ (b := ((1 / 13 : ℚ) : ℝ)) (by rw [vZ, abs_zero]; norm_num) 5
      rwa [vZ] at this
    have P := est_words (l := 4) (W := 1 / 13) o1 (by decide) (by decide) aZ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
    obtain ⟨fT, vT⟩ := zero_mul_val fZ P.1 vZ
    have fU := add_fin f1 fT (by rw [v1, vT, add_zero, abs_one]; exact one_le_zpow₀ (by norm_num) (by norm_num))
    have fV := add_fin fS fS ((congrArg abs (by rw [vS, add_zero])).le.trans z0)
    have vV : val ((M - cN 1) / (M + cN 1) + (M - cN 1) / (M + cN 1)) = 0 := by
      rw [add_val fV, vS, add_zero]; exact roundAt_of_onGrid onGrid_zero
    obtain ⟨fW, vW⟩ := zero_mul_val fV fU vV
    exact ⟨fW, by change |val (_ * _) - _| ≤ _; rw [vW, hne]; simp⟩
  · obtain ⟨w1, l1, E, k2⟩ := lm_real h1 h2 hne
    set w := (val M - 1) / (val M + 1) with hw
    have d0 : 1 / 2 ^ 60 ≤ |val M - 1| := by
      obtain ⟨m, e, hm, h3, h4⟩ := onGrid_val fM
      by_contra hc
      rw [not_le] at hc
      have := sterbenz (onGrid_val fM) (by simpa using onGrid_int 1 (by norm_num) : OnGrid (1 : ℝ)) (by linarith only [h2]) (by linarith only [h1])
      -- a multiple of `2^-60`
      have he : -60 ≤ e := by
        by_contra he
        rw [not_le] at he
        have h5 : |val M| < 2 ^ 53 * 2 ^ e := by
          rw [hm, abs_mul, abs_of_pos (two_zpow_pos e), ← Int.cast_abs]
          exact mul_lt_mul_of_pos_right (by exact_mod_cast h3) (two_zpow_pos e)
        have h6 : (2 : ℝ) ^ e ≤ 2 ^ (-60 : ℤ) := zpow_le_zpow_right₀ (by norm_num) he.le
        rw [abs_of_pos (by linarith only [h1])] at h5
        norm_num at h6 h5; linarith only [h5, h6, h1]
      obtain ⟨n, hn⟩ : ∃ n : ℤ, val M - 1 = n * (1 / 2 ^ 60) := by
        refine ⟨m * 2 ^ (e + 60).toNat - 2 ^ 60, ?_⟩
        rw [hm]; push_cast
        have : (2 : ℝ) ^ (e + 60).toNat = 2 ^ e * 2 ^ 60 := by
          rw [← zpow_natCast, Int.toNat_of_nonneg (by omega), zpow_add₀ (by norm_num)]; norm_num
        rw [this]; field_simp; ring
      rw [hn, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / 2 ^ 60)] at hc
      have n0 : |(n : ℝ)| < 1 := by
        by_contra h; rw [not_lt] at h
        have := mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
        linarith only [this, hc]
      have : n = 0 := by rw [← Int.cast_abs] at n0; exact Int.abs_lt_one_iff.1 (by exact_mod_cast n0)
      rw [this] at hn; exact hne (by linarith only [hn, show ((0 : ℤ) : ℝ) * (1 / 2 ^ 60) = 0 by simp])
    have wl : 1 / 2 ^ 62 ≤ |w| := by
      rw [hw, abs_div, abs_of_pos p, le_div_iff₀ p]
      have : 1 / 2 ^ 62 * (val M + 1) ≤ 1 / 2 ^ 62 * 4 := mul_le_mul_of_nonneg_left (by linarith only [h2]) (by positivity)
      norm_num at this d0 ⊢; linarith only [this, d0]
    have w0 : 0 < |w| := lt_of_lt_of_le (by positivity) wl
    have hD := Ab.exact fD (b := |val M - 1|) (by rw [vD]) 0
    rw [vD] at hD
    have hS := Ab.div hD nP p (by
      rw [← abs_of_pos p, ← abs_div]
      exact small_mid (le_trans (by norm_num) wl) (w1.trans (by norm_num))) (by norm_num)
    rw [show |val M - 1| / (val M + 1) = |w| by rw [hw, abs_div, abs_of_pos p], ← hw] at hS
    have ww : 1 / 2 ^ 124 ≤ |w| * |w| := by
      refine le_trans (le_of_eq ?_) (mul_le_mul wl wl (by positivity) w0.le); rw [one_div_mul_one_div, ← pow_add]
    have ww1 : |w| * |w| ≤ 1 / 25 := (mul_le_mul w1 w1 w0.le (by norm_num)).trans (by norm_num)
    have hZ := hS.mul hS (small_mid (le_trans (by norm_num) ww) (ww1.trans (by norm_num))) (by norm_num)
    have P := est_words (l := 4) (W := 1 / 13) o1 (by decide) (by decide) (hZ.mono (m := 5) (by norm_num) (by push_cast; exact ww1.trans (by norm_num))) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by decide) (by norm_num)
    rw [show estC 4 0 5 = 94 by decide] at P
    have o2' : ((pabs (wB.map dq) (1 / 13) : ℚ) : ℝ) ≤ 2 / 5 := by have := (Rat.cast_le (K := ℝ)).2 o2; push_cast at this ⊢; exact this
    have hT := (hZ.mono (m := 5) (by norm_num) le_rfl).mul (P.mono (m := 94) le_rfl o2')
      (small_mid (le_trans (by norm_num) (mul_le_mul_of_nonneg_right ww (by norm_num : (0 : ℝ) ≤ 2 / 5))) ((mul_le_mul_of_nonneg_right ww1 (by norm_num)).trans (by norm_num)))
      (by norm_num)
    have hT1 := hT.2.1
    have hU := Ab.addK (K := 1) (e := 51 / 50) (n1.mono (m := 100) (by norm_num) le_rfl) hT (mid_ge (by norm_num) (by norm_num))
      ((abs_add_le _ _).trans (by rw [abs_one]; linarith only [hT1, ww1])) (by push_cast; linarith only [ww1]) (by norm_num)
    have hV := Ab.addK (K := 1) (e := 2 * |w|) (hS.mono (m := 2) (by norm_num) le_rfl) (hS.mono (m := 2) (by norm_num) le_rfl)
      (small_mid (le_trans (by norm_num) (mul_le_mul_of_nonneg_left wl (by norm_num : (0 : ℝ) ≤ 2))) ((mul_le_mul_of_nonneg_left w1 (by norm_num)).trans (by norm_num)))
      ((abs_add_le _ _).trans (by linarith only)) (by push_cast; linarith only) (by norm_num)
    have hW := hV.mul hU (small_mid (by norm_num at wl ⊢; linarith only [wl]) (by norm_num; linarith only [w1])) (by norm_num)
    refine ⟨hW.1, ?_⟩
    have s := abs_sub_le (val (lmF M)) ((w + w) * (1 + w * w * pv (wB.map dq) (w * w))) (Real.log (val M))
    have r := hW.2.2
    change |val (lmF M) - _| ≤ _ at r
    push_cast at r
    norm_num at r E s ⊢
    linarith only [s, r, E, l1, w0]

private theorem wLn2_near : Fin64 (c64 wLn2) ∧ |val (c64 wLn2) - Real.log 2| ≤ 1 / 2 ^ 54 := by
  obtain ⟨f, v⟩ := of_decodes (w := wLn2) (q := dq wLn2) (by decide +kernel)
  obtain ⟨m1, m2⟩ := Mathri.Real.ln2_mem
  refine ⟨f, ?_⟩
  rw [v, abs_le]
  have h : dq wLn2 = 6243314768165359 / 2 ^ 53 := by decide +kernel
  rw [h]
  constructor <;> norm_num [Mathri.Real.ln2Lo, Mathri.Real.ln2Hi] at m1 m2 ⊢ <;> linarith only [m1, m2]

theorem roff {z y e : ℝ} (h : |z - y| ≤ e) : |Model.roundAt fmt z - y| ≤ e + 1 / 2 ^ 53 * (|y| + e) + 1 / 2 ^ 1070 := by
  have E := roundAt_err z
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have η1 : η ≤ 1 / 2 ^ 1070 := by norm_num [η]
  rw [u0] at E
  have a := abs_sub_le (Model.roundAt fmt z) z y
  have b := abs_sub_abs_le_abs_sub z y
  linarith only [E, η1, a, b, h]

/-- The word of `m` and the exponent. -/
private theorem red_near {H : Binary64} (fH : Fin64 H) (h0 : 1 / 2 ^ 1010 ≤ val H) :
    ∃ (K M : Binary64) (e : ℤ), lg0F H = K * c64 wLn2 + lmF M ∧ Fin64 K ∧ val K = e ∧ |(e : ℝ)| ≤ 1024 ∧ Fin64 M ∧
      7 / 10 ≤ val M ∧ val M ≤ 141 / 100 ∧ Real.log (val H) = e * Real.log 2 + Real.log (val M) := by
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, -, hzw, hzx⟩ := ln_red fH (le_trans (by
    rw [show (-1022 : ℤ) = -((1022 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast, ← one_div]
    exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))) h0)
  have o : wOff9 = 4604486416288710656 := rfl
  obtain ⟨fM, vM⟩ := Mathri.Log2.f64_word (a := zw) (by omega) (by omega)
  obtain ⟨fK, vK⟩ := lnKf_spec (kk := (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits H) + wAdd9) >>> 52) (by omega)
  have l1 : 7 / 10 ≤ wordAbs zw := by
    have : 7 / 10 ≤ wordAbs 4604486416288710656 := by unfold wordAbs; norm_num
    rcases Nat.lt_or_ge 4604486416288710656 zw with h | h
    · exact this.trans (wordAbs_lt (by norm_num) h).le
    · rwa [show zw = 4604486416288710656 by omega]
  have l2 : wordAbs zw ≤ 141 / 100 := by
    refine (wordAbs_lt (c := 4604486416288710656 + 2 ^ 52) (by omega) (by omega)).le.trans ?_
    unfold wordAbs; norm_num
  refine ⟨lnKf ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits H) + wAdd9) >>> 52), ExecFloat.Binary.ofNatBits zw, (q : ℤ) - 1024, ?_, fK, by rw [vK, hkk], ?_,
    fM, by rw [vM]; exact l1, by rw [vM]; exact l2, ?_⟩
  · rw [← hzw]; rfl
  · have q3 : (q : ℝ) ≤ 2048 := by exact_mod_cast hq3
    have q2 : (0 : ℝ) ≤ q := q.cast_nonneg
    push_cast; rw [abs_le]; constructor <;> linarith only [q2, q3]
  · rw [vM, ← hzx, Real.log_mul (wordAbs_pos zw).ne' (two_zpow_pos _).ne', Real.log_zpow]; ring

/-- **`log h`.** -/
theorem lg0F_near' {H : Binary64} (fH : Fin64 H) (h0 : 1 / 2 ^ 1010 ≤ val H) :
    Fin64 (lg0F H) ∧ |val (lg0F H) - Real.log (val H)| ≤ 276 / 2 ^ 52 * |Real.log (val H)| + 21 / 10 / 2 ^ 1070 ∧ |Real.log (val H)| ≤ 1000 := by
  obtain ⟨K, M, e, eq, fK, vK, eK, fM, m1, m2, hlog⟩ := red_near fH h0
  obtain ⟨fC, vC⟩ := wLn2_near
  obtain ⟨fP, vP⟩ := lmF_near fM m1 m2
  rw [eq]
  have h00 : 0 < val H := lt_of_lt_of_le (by positivity) h0
  have b1 := Real.log_two_gt_d9
  have b2 := Real.log_two_lt_d9
  have m0 : 0 < val M := by linarith only [m1]
  have p1 : |Real.log (val M)| ≤ 43 / 100 := by
    have a1 := Real.log_le_sub_one_of_pos m0
    have a2 := Real.one_sub_inv_le_log_of_pos m0
    have a3 : (val M)⁻¹ ≤ 10 / 7 := by rw [inv_le_comm₀ m0 (by norm_num)]; linarith only [m1]
    rw [abs_le]; constructor <;> linarith only [a1, a2, a3, m2]
  -- `k·log 2`
  have c1 : |val (c64 wLn2)| ≤ 1 := by
    obtain ⟨a1, a2⟩ := abs_le.1 vC
    norm_num at a1 a2; rw [abs_le]; constructor <;> linarith only [a1, a2, b1, b2]
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have fA := mul_fin fK fC (by
    rw [vK, abs_mul]
    refine (mul_le_mul eK c1 (abs_nonneg _) (by norm_num)).trans (le_trans (by norm_num) big))
  have vA := mul_val fA
  have e0 := abs_nonneg (e : ℝ)
  have kA : |val (K * c64 wLn2) - e * Real.log 2| ≤ 1 / 2 ^ 52 * |(e : ℝ)| + 1 / 2 ^ 1070 := by
    rw [vA, vK]
    have := roff (z := e * val (c64 wLn2)) (y := e * Real.log 2) (e := 1 / 2 ^ 54 * |(e : ℝ)|) (by
      rw [← mul_sub, abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right vC e0)
    rw [abs_mul, abs_of_pos (by linarith only [b1] : 0 < Real.log 2)] at this
    have q := mul_le_mul_of_nonneg_left b2.le e0
    refine this.trans ?_
    norm_num at q ⊢; linarith only [q, e0]
  have t0 : (0 : ℝ) < 1 / 2 ^ 1070 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1070 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have elog : |(e : ℝ) * Real.log 2| ≤ 7 / 10 * |(e : ℝ)| := by
    rw [abs_mul, abs_of_pos (by linarith only [b1] : 0 < Real.log 2), mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith only [b2]) e0
  have kS : |val (K * c64 wLn2) + val (lmF M) - Real.log (val H)| ≤ 1 / 2 ^ 52 * |(e : ℝ)| + 160 / 2 ^ 52 * |Real.log (val M)| + 1 / 2 ^ 1070 := by
    rw [hlog, show val (K * c64 wLn2) + val (lmF M) - (e * Real.log 2 + Real.log (val M)) =
      (val (K * c64 wLn2) - e * Real.log 2) + (val (lmF M) - Real.log (val M)) by ring]
    exact (abs_add_le _ _).trans (by linarith only [kA, vP])
  -- relative to `log h`
  have rel : 1 / 2 ^ 52 * |(e : ℝ)| + 160 / 2 ^ 52 * |Real.log (val M)| ≤ 275 / 2 ^ 52 * |Real.log (val H)| := by
    by_cases he : e = 0
    · rw [hlog, he]; simp only [Int.cast_zero, abs_zero, zero_mul, zero_add, mul_zero]
      exact mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    · have h2 : (1 : ℝ) ≤ |(e : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs he
      have h3 : 69 / 100 * |(e : ℝ)| ≤ |(e : ℝ) * Real.log 2| := by
        rw [abs_mul, abs_of_pos (by linarith only [b1] : 0 < Real.log 2), mul_comm |(e : ℝ)|]; exact mul_le_mul_of_nonneg_right (by linarith only [b1]) e0
      have h4 : |(e : ℝ) * Real.log 2| - |Real.log (val M)| ≤ |Real.log (val H)| := by
        rw [hlog]; have := abs_sub_abs_le_abs_sub ((e : ℝ) * Real.log 2) (-Real.log (val M)); rwa [abs_neg, sub_neg_eq_add] at this
      norm_num
      linarith only [h2, h3, h4, p1]
  have lh : |Real.log (val H)| ≤ 1000 := by
    rw [hlog]; refine (abs_add_le _ _).trans ?_; linarith only [elog, eK, p1]
  have l0 := abs_nonneg (Real.log (val H))
  have fS := add_fin fA fP (by
    have := abs_sub_abs_le_abs_sub (val (K * c64 wLn2) + val (lmF M)) (Real.log (val H))
    refine le_trans ?_ big
    norm_num at kS rel ⊢; linarith only [this, kS, rel, lh, t1])
  have vS := add_val fS
  have kS' := roff (kS.trans (add_le_add rel le_rfl))
  rw [← vS] at kS'
  refine ⟨fS, kS'.trans ?_, lh⟩
  have e4 : (21 / 10 : ℝ) / 2 ^ 1070 = 21 / 10 * (1 / 2 ^ 1070) := by ring
  rw [e4]
  generalize (1 : ℝ) / 2 ^ 1070 = t at *
  norm_num; linarith only [t0, l0]

/-- **`log h + l/h`.** -/
theorem lgF_near' {H L : Binary64} (fH : Fin64 H) (fL : Fin64 L) (h0 : 1 / 2 ^ 1010 ≤ val H) (hl : |val L| ≤ val H) :
    Fin64 (lgF H L) ∧ |val (lgF H L) - (Real.log (val H) + val L / val H)| ≤
      280 / 2 ^ 52 * |Real.log (val H)| + 2 / 2 ^ 52 * |val L / val H| + 1 / 2 ^ 1060 := by
  obtain ⟨fS, kS', lh⟩ := lg0F_near' fH h0
  have h00 : 0 < val H := lt_of_lt_of_le (by positivity) h0
  have big : (2 : ℝ) ^ 20 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (1023 : ℤ) = ((1023 : ℕ) : ℤ) by norm_num, zpow_natCast]; exact pow_le_pow_right₀ (by norm_num) (by norm_num)
  have t0 : (0 : ℝ) < 1 / 2 ^ 1070 := by positivity
  have t1 : (1 : ℝ) / 2 ^ 1070 ≤ 1 := by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num)
  have l0 := abs_nonneg (Real.log (val H))
  have e3 : (21 / 10 : ℝ) / 2 ^ 1070 = 21 / 10 * (1 / 2 ^ 1070) := by ring
  rw [e3] at kS'
  unfold lgF
  -- the quotient
  have x1 : |val L / val H| ≤ 1 := by rw [abs_div, abs_of_pos h00, div_le_one h00]; exact hl
  have fQ := div_fin fL fH h00.ne' (x1.trans (one_le_zpow₀ (by norm_num) (by norm_num)))
  have kQ := roff (z := val L / val H) (y := val L / val H) (e := 0) (by rw [sub_self, abs_zero])
  rw [← div_val fH fQ, add_zero, zero_add] at kQ
  have x0 := abs_nonneg (val L / val H)
  have kT : |val (lg0F H) + val (L / H) - (Real.log (val H) + val L / val H)| ≤
      276 / 2 ^ 52 * |Real.log (val H)| + 1 / 2 ^ 53 * |val L / val H| + 4 / 2 ^ 1070 := by
    rw [show val (lg0F H) + val (L / H) - (Real.log (val H) + val L / val H) =
      (val (lg0F H) - Real.log (val H)) + (val (L / H) - val L / val H) by ring]
    refine (abs_add_le _ _).trans ?_
    norm_num at kS' kQ t0 ⊢
    linarith only [kS', kQ, l0, x0]
  have tt : |Real.log (val H) + val L / val H| ≤ |Real.log (val H)| + |val L / val H| := abs_add_le _ _
  have fR := add_fin fS fQ (by
    have := abs_sub_abs_le_abs_sub (val (lg0F H) + val (L / H)) (Real.log (val H) + val L / val H)
    refine le_trans ?_ big
    norm_num at kT t1 ⊢; linarith only [this, kT, tt, lh, x1, t1])
  refine ⟨fR, ?_⟩
  have kR := roff kT
  rw [← add_val fR] at kR
  refine kR.trans ?_
  have : (8 : ℝ) / 2 ^ 1070 ≤ 1 / 2 ^ 1060 := by norm_num
  have e4 : (4 : ℝ) / 2 ^ 1070 = 4 * (1 / 2 ^ 1070) := by ring
  have e8 : (8 : ℝ) / 2 ^ 1070 = 8 * (1 / 2 ^ 1070) := by ring
  rw [e8] at this
  rw [e4]
  generalize (1 : ℝ) / 2 ^ 1070 = t at *
  generalize (1 : ℝ) / 2 ^ 1060 = t' at *
  norm_num at tt ⊢
  linarith only [tt, this, t0, l0, x0]

private theorem p400 {v : ℝ} (h : 1 / 2 ^ 400 ≤ v) : 1 / 2 ^ 1010 ≤ v :=
  (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by norm_num))).trans h

theorem lg0F_near {H : Binary64} (fH : Fin64 H) (h0 : 1 / 2 ^ 400 ≤ val H) :
    Fin64 (lg0F H) ∧ |val (lg0F H) - Real.log (val H)| ≤ 276 / 2 ^ 52 * |Real.log (val H)| + 21 / 10 / 2 ^ 1070 ∧ |Real.log (val H)| ≤ 1000 :=
  lg0F_near' fH (p400 h0)

theorem lgF_near {H L : Binary64} (fH : Fin64 H) (fL : Fin64 L) (h0 : 1 / 2 ^ 400 ≤ val H) (hl : |val L| ≤ val H) :
    Fin64 (lgF H L) ∧ |val (lgF H L) - (Real.log (val H) + val L / val H)| ≤
      280 / 2 ^ 52 * |Real.log (val H)| + 2 / 2 ^ 52 * |val L / val H| + 1 / 2 ^ 1060 :=
  lgF_near' fH fL (p400 h0) hl

end Mathri.Special.BetaincReg.F32
