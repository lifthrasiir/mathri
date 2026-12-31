/-
The fast path of `mathri_cbrt_cr` without FMA (`Mathri.Cbrt.F64.CR.FastNoFma`) on a normal `x`: `t` is
`M·R[j] - 1` rounded once (`nT_err`), `P` within `13.8·2^-64` of `∛x/g - 1` (`nP_err`), and where
`lo = hi`, `lo` is `RN(∛x)` (`n6_rn`).
-/
module

public import Mathri.Cbrt.F64.CR.FastNoFma
public import Mathri.Real.Cbrt
import Mathri.Cbrt.F64.Red
import Mathri.Cbrt.Dec
import Mathri.F64.EFT
import Mathri.F64.Exact
import Mathri.F64.Tight
import Mathri.F64.Mode
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real
open Mathri.Cbrt

set_option exponentiation.threshold 2000

private theorem coef {w : ℕ} {q : ℚ} (h : cbQ w = some q) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (d64 w) ∧ |val (d64 w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := cbQ_spec h
  refine ⟨f, by rw [show val (d64 w) = _ from v, sub_self, abs_zero], ?_⟩
  have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this

private theorem self (a : ℝ) : |a - a| ≤ 0 := by rw [sub_self, abs_zero]

private theorem p9 : (2 : ℝ) ^ (-9 : ℤ) = 1 / 2 ^ 9 := by norm_num
private theorem p63 : (2 : ℝ) ^ ((-9 : ℤ) - 54) = 2 / 2 ^ 64 := by norm_num

/-- **The roundings of `P`**, in units of `2^-64`: three of `2`, the rest small. -/
private theorem n6P_err {t lam : Binary64} (ft : Fin64 t) (fl : Fin64 lam) (ht : |val t| ≤ 1 / 200)
    (hl : |val lam| ≤ 1 / 2 ^ 53) (hp : |D6Data.poly (val t)| ≤ 161 / 100000) :
    Fin64 (n6P t lam) ∧ |val (n6P t lam) - (val lam + D6Data.poly (val t))| ≤ 61 / 10 / 2 ^ 64 := by
  obtain ⟨f1, e1, b1⟩ := coef D6Data.c1_q (334 / 1000) (by unfold D6Data.qC1; norm_num [abs_le])
  obtain ⟨f2, e2, b2⟩ := coef D6Data.c2_q (1 / 8) (by unfold D6Data.qC2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef D6Data.c3_q (1 / 16) (by unfold D6Data.qC3; norm_num [abs_le])
  obtain ⟨f4, e4, b4⟩ := coef D6Data.c4_q (1 / 16) (by unfold D6Data.qC4; norm_num [abs_le])
  obtain ⟨f5, e5, b5⟩ := coef D6Data.c5_q (1 / 16) (by unfold D6Data.qC5; norm_num [abs_le])
  obtain ⟨f6, e6, b6⟩ := coef D6Data.c6_q (1 / 16) (by unfold D6Data.qC6; norm_num [abs_le])
  push_cast at b1 b2 b3 b4 b5 b6
  have v1 : val (d64 D6Data.wC1) = D6Data.qC1 := sub_eq_zero.1 (abs_nonpos_iff.1 e1)
  unfold n6P
  set T := val t
  have k2 : |T * T| ≤ 1 / 40000 := (pm ht ht).trans (by norm_num)
  have g2 : Fin64 (t * t) := mul_fin ft ft (k2.trans (by norm_num))
  have h2 : |val (t * t) - T * T| ≤ 1 / 2 ^ 68 := by
    rw [mul_val g2]
    refine (roundAt_err _).trans ?_
    have := mul_le_mul_of_nonneg_left k2 (by norm_num [u] : (0 : ℝ) ≤ u)
    refine (add_le_add_left this _).trans (by norm_num [u, η])
  -- the inner rows
  obtain ⟨g3, h3⟩ := maE false f5 ft f4 e5 (self _) e4 b5 ht b4 (by norm_num)
  replace h3 := h3.trans (show _ ≤ (1 : ℝ) / 2 ^ 55 by norm_num)
  have k3 : |(D6Data.qC5 : ℝ) * T + D6Data.qC4| ≤ 1 / 8 :=
    (abs_add_le _ _).trans ((add_le_add (pm b5 ht) b4).trans (by norm_num))
  obtain ⟨g4, h4⟩ := maE false f6 g2 g3 e6 h2 h3 b6 k2 k3 (by norm_num)
  replace h4 := h4.trans (show _ ≤ (1 : ℝ) / 2 ^ 54 by norm_num)
  have k4 : |(D6Data.qC6 : ℝ) * (T * T) + (D6Data.qC5 * T + D6Data.qC4)| ≤ 1 / 4 :=
    (abs_add_le _ _).trans ((add_le_add (pm b6 k2) k3).trans (by norm_num))
  obtain ⟨g5, h5⟩ := maE false f3 ft f2 e3 (self _) e2 b3 ht b2 (by norm_num)
  replace h5 := h5.trans (show _ ≤ (1 : ℝ) / 2 ^ 55 by norm_num)
  have k5 : |(D6Data.qC3 : ℝ) * T + D6Data.qC2| ≤ 126 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b3 ht) b2).trans (by norm_num))
  obtain ⟨g6, h6⟩ := maE false g4 g2 g5 h4 h2 h5 k4 k2 k5 (by norm_num)
  replace h6 := h6.trans (show _ ≤ (1 : ℝ) / 2 ^ 54 by norm_num)
  have k6 := (abs_add_le _ _).trans ((add_le_add (pm k4 k2) k5).trans
    (show _ ≤ (127 / 1000 : ℝ) by norm_num))
  set Q := ((D6Data.qC6 : ℝ) * (T * T) + (D6Data.qC5 * T + D6Data.qC4)) * (T * T) +
    (D6Data.qC3 * T + D6Data.qC2)
  set qb := ma false (ma false (d64 D6Data.wC6) (t * t) _) (t * t) _
  have hpe : D6Data.poly T = D6Data.qC1 * T + T * T * Q := by unfold D6Data.poly; ring
  rw [hpe] at hp ⊢
  have hTQ : |T * T * Q| ≤ 1 / 40000 * (127 / 1000) := pm k2 k6
  -- `t²·q`
  have hprod : |val (t * t) * val qb - T * T * Q| ≤ 4 / 100 / 2 ^ 64 := by
    rw [show val (t * t) * val qb - T * T * Q = T * T * (val qb - Q) + Q * (val (t * t) - T * T) +
      (val (t * t) - T * T) * (val qb - Q) by ring]
    refine (abs_add_three _ _ _).trans ?_
    refine (add_le_add (add_le_add (pm k2 h6) (pm k6 h2)) (pm h2 h6)).trans (by norm_num)
  have hpr : |val (t * t) * val qb| ≤ 2 ^ (-18 : ℤ) := (abs_le_of_sub hprod).trans
    ((add_le_add_left hTQ _).trans (by norm_num))
  have big : ∀ e : ℤ, e ≤ 0 → (2 : ℝ) ^ e ≤ 2 ^ (1023 : ℤ) := fun e he =>
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have fm : Fin64 (t * t * qb) := mul_fin g2 g6 (hpr.trans (big _ (by norm_num)))
  have hm := rn_half (-18) (by norm_num) hpr
  rw [← mul_val fm, show (2 : ℝ) ^ ((-18 : ℤ) - 54) = 1 / 2 ^ 8 / 2 ^ 64 by norm_num] at hm
  -- `c1·t + lam`
  have hA0 : |(D6Data.qC1 : ℝ) * T| ≤ 168 / 100000 := (pm b1 ht).trans (by norm_num)
  have hA9 : |val (d64 D6Data.wC1) * T| ≤ 2 ^ (-9 : ℤ) := by
    rw [v1, p9]; exact hA0.trans (by norm_num)
  have fA1 : Fin64 (d64 D6Data.wC1 * t) := mul_fin f1 ft (hA9.trans (big _ (by norm_num)))
  have hA1 := rn_half (-9) (by norm_num) hA9
  rw [← mul_val fA1, p63, v1] at hA1
  have hA2 : |val (d64 D6Data.wC1 * t) + val lam| ≤ 2 ^ (-9 : ℤ) := by
    rw [p9]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_le_of_sub hA1).trans
      (add_le_add_left hA0 _)) hl).trans (by norm_num))
  have fA : Fin64 (d64 D6Data.wC1 * t + lam) := add_fin fA1 fl (hA2.trans (big _ (by norm_num)))
  have hA3 := rn_half (-9) (by norm_num) hA2
  rw [← add_val fA, p63] at hA3
  -- `P`
  have hS : |val (t * t * qb) + val (d64 D6Data.wC1 * t + lam) -
      (val lam + (D6Data.qC1 * T + T * T * Q))| ≤ 405 / 100 / 2 ^ 64 := by
    rw [show val (t * t * qb) + val (d64 D6Data.wC1 * t + lam) -
      (val lam + (D6Data.qC1 * T + T * T * Q)) =
      ((val (t * t * qb) - val (t * t) * val qb) + (val (t * t) * val qb - T * T * Q)) +
      ((val (d64 D6Data.wC1 * t + lam) - (val (d64 D6Data.wC1 * t) + val lam)) +
        (val (d64 D6Data.wC1 * t) - D6Data.qC1 * T)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add ((abs_add_le _ _).trans (add_le_add hm hprod))
      ((abs_add_le _ _).trans (add_le_add hA3 hA1))).trans (by norm_num))
  have hS0 : |val (t * t * qb) + val (d64 D6Data.wC1 * t + lam)| ≤ 2 ^ (-9 : ℤ) := by
    refine (abs_le_of_sub hS).trans ?_
    rw [p9]
    have := abs_add_le (val lam) (D6Data.qC1 * T + T * T * Q)
    refine le_trans (add_le_add (this.trans (add_le_add hl hp)) le_rfl) (by norm_num)
  have fP : Fin64 (t * t * qb + (d64 D6Data.wC1 * t + lam)) :=
    add_fin fm fA (hS0.trans (big _ (by norm_num)))
  have hP := rn_half (-9) (by norm_num) hS0
  rw [p63, ← add_val fP] at hP
  exact ⟨fP, (abs_sub_le _ _ _).trans ((add_le_add hP hS).trans (by norm_num))⟩

/-- `mh`: `M` without its low 27 bits. -/
private theorem nMh_spec {w : ℕ} (hw : w < 2 ^ 64) :
    Fin64 (nMh (BitVec.ofNat 64 w)) ∧ val (nMh (BitVec.ofNat 64 w)) =
      ((2 ^ 25 + w % 2 ^ 52 / 2 ^ 27 : ℕ) : ℝ) / 2 ^ 25 := by
  have e : (BitVec.ofNat 64 w >>> 27) <<< 27 = BitVec.ofNat 64 (w / 2 ^ 27 * 2 ^ 27) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hw]
  obtain ⟨f, v⟩ := cbSig_spec (w := w / 2 ^ 27 * 2 ^ 27) (by omega)
  unfold nMh
  rw [e]
  refine ⟨f, ?_⟩
  rw [v, show 2 ^ 52 + w / 2 ^ 27 * 2 ^ 27 % 2 ^ 52 = (2 ^ 25 + w % 2 ^ 52 / 2 ^ 27) * 2 ^ 27 by omega]
  push_cast; ring

/-- Both partial products are exact in every mode. Only the final sum rounds. -/
theorem nTM_spec (m : Mathri.IR.Mode) {w : ℕ} (hw : w < 2 ^ 64) (fr : Fin64 (cbR (BitVec.ofNat 64 w)))
    (r1 : 1 / 2 < val (cbR (BitVec.ofNat 64 w))) (r2 : val (cbR (BitVec.ofNat 64 w)) ≤ 1)
    (rM : ∃ n : ℤ, val (cbR (BitVec.ofNat 64 w)) = n / 2 ^ 9)
    (h : |val (cbSig (BitVec.ofNat 64 w)) * val (cbR (BitVec.ofNat 64 w)) - 1| ≤ 299 / 65536) :
    Fin64 (nTM m (BitVec.ofNat 64 w)) ∧ val (nTM m (BitVec.ofNat 64 w)) =
      Model.roundAt fmt (val (cbSig (BitVec.ofNat 64 w)) * val (cbR (BitVec.ofNat 64 w)) - 1) m := by
  obtain ⟨fs, vs⟩ := cbSig_spec hw
  obtain ⟨fh, vh⟩ := nMh_spec hw
  obtain ⟨n, hn⟩ := rM
  obtain ⟨fo, vo⟩ := of_decodes (show decodes wNeg1 (-1) = true by decide +kernel)
  have vo' : val (d64 wNeg1) = -1 := (show _ = _ from vo).trans (by norm_num)
  unfold nTM
  generalize cbR (BitVec.ofNat 64 w) = r at *
  generalize cbSig (BitVec.ofNat 64 w) = M at *
  generalize nMh (BitVec.ofNat 64 w) = H at *
  have hF : w % 2 ^ 52 < 2 ^ 52 := Nat.mod_lt _ (by norm_num)
  generalize w % 2 ^ 52 = F at *
  have n1 : 256 < n := by
    rw [hn, lt_div_iff₀ (by norm_num)] at r1
    have : ((256 : ℤ) : ℝ) < n := by push_cast; linarith only [r1]
    exact Int.cast_lt.1 this
  have n2 : n ≤ 512 := by
    rw [hn, div_le_iff₀ (by norm_num)] at r2
    have : (n : ℝ) ≤ ((512 : ℤ) : ℝ) := by push_cast; linarith only [r2]
    exact Int.cast_le.1 this
  set A : ℤ := ((2 ^ 25 + F / 2 ^ 27 : ℕ) : ℤ) with hAd
  set B : ℤ := ((F % 2 ^ 27 : ℕ) : ℤ) with hBd
  have a1 : 0 ≤ A ∧ A < 2 ^ 26 := by omega
  have b1 : 0 ≤ B ∧ B < 2 ^ 27 := by omega
  have vH : val H = A / 2 ^ 25 := by rw [vh, hAd, Int.cast_natCast]
  have vM : val M = val H + B / 2 ^ 52 := by
    have : ((2 ^ 52 + F : ℕ) : ℝ) = A * 2 ^ 27 + B := by
      rw [hAd, hBd]; exact_mod_cast (by omega : 2 ^ 52 + F = (2 ^ 25 + F / 2 ^ 27) * 2 ^ 27 + F % 2 ^ 27)
    rw [vs, vH, this]; ring
  have big : ∀ {z : ℝ} (e : ℤ), e ≤ 1000 → |z| ≤ 2 ^ e → |z| ≤ 2 ^ (1023 : ℤ) := fun e he hz =>
    hz.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
  have cast : ∀ {k : ℤ} {c : ℕ}, |k| ≤ 2 ^ c → |(k : ℝ)| ≤ 2 ^ c := fun hk => by exact_mod_cast hk
  -- `mh·R[j]`
  have q1 : |A * n| ≤ 2 ^ 35 := by
    rw [abs_of_nonneg (mul_nonneg a1.1 (by omega))]
    nlinarith only [a1.1, a1.2, n1, n2]
  have e1 : val H * val r = (A * n : ℤ) * 2 ^ (-34 : ℤ) := by rw [vH, hn]; push_cast; norm_num; ring
  have g1 : OnGrid (val H * val r) := by
    rw [e1]; exact onGrid_of_int_le _ _ (q1.trans (by norm_num)) (by norm_num)
  have h1 : |val H * val r| ≤ 2 ^ (1 : ℤ) := by
    rw [e1, abs_mul, abs_of_pos (two_zpow_pos _)]
    have := mul_le_mul_of_nonneg_right (cast q1) (two_zpow_pos (-34)).le
    exact this.trans (by norm_num)
  obtain ⟨f1, v1⟩ := mulM_exact m fh fr (big _ (by norm_num) h1) g1
  -- `mh·R[j] - 1`
  have q2 : |A * n - 2 ^ 34| ≤ 2 ^ 36 := by
    have := abs_le.1 q1
    rw [abs_le]; constructor <;> linarith only [this.1, this.2]
  have e2 : val (ExecFloat.Binary.mul H r m) + val (d64 wNeg1) = (A * n - 2 ^ 34 : ℤ) * 2 ^ (-34 : ℤ) := by
    rw [v1, vo', e1]; push_cast; norm_num; ring
  have g2 : OnGrid (val (ExecFloat.Binary.mul H r m) + val (d64 wNeg1)) := by
    rw [e2]; exact onGrid_of_int_le _ _ (q2.trans (by norm_num)) (by norm_num)
  have h2 : |val (ExecFloat.Binary.mul H r m) + val (d64 wNeg1)| ≤ 2 ^ (2 : ℤ) := by
    rw [e2, abs_mul, abs_of_pos (two_zpow_pos _)]
    have := mul_le_mul_of_nonneg_right (cast q2) (two_zpow_pos (-34)).le
    exact this.trans (by norm_num)
  obtain ⟨f2, v2⟩ := addM_exact m f1 fo (big _ (by norm_num) h2) g2
  -- `M - mh`
  have q3 : |B| ≤ 2 ^ 27 := by rw [abs_of_nonneg b1.1]; exact b1.2.le
  have e3 : val M - val H = B * 2 ^ (-52 : ℤ) := by rw [vM]; norm_num; ring
  have g3 : OnGrid (val M - val H) := by
    rw [e3]; exact onGrid_of_int_le _ _ (q3.trans (by norm_num)) (by norm_num)
  have h3 : |val M - val H| ≤ 2 ^ (0 : ℤ) := by
    rw [e3, abs_mul, abs_of_pos (two_zpow_pos _)]
    have := mul_le_mul_of_nonneg_right (cast q3) (two_zpow_pos (-52)).le
    exact this.trans (by norm_num)
  obtain ⟨f3, v3⟩ := subM_exact m fs fh (big _ (by norm_num) h3) g3
  -- its product with `R[j]`
  have q4 : |B * n| ≤ 2 ^ 36 := by
    rw [abs_of_nonneg (mul_nonneg b1.1 (by omega))]
    nlinarith only [b1.1, b1.2, n1, n2]
  have e4 : val (ExecFloat.Binary.sub M H m) * val r = (B * n : ℤ) * 2 ^ (-61 : ℤ) := by
    rw [v3, e3, hn]; push_cast; norm_num; ring
  have g4 : OnGrid (val (ExecFloat.Binary.sub M H m) * val r) := by
    rw [e4]; exact onGrid_of_int_le _ _ (q4.trans (by norm_num)) (by norm_num)
  have h4 : |val (ExecFloat.Binary.sub M H m) * val r| ≤ 2 ^ (0 : ℤ) := by
    rw [e4, abs_mul, abs_of_pos (two_zpow_pos _)]
    have := mul_le_mul_of_nonneg_right (cast q4) (two_zpow_pos (-61)).le
    exact this.trans (by norm_num)
  obtain ⟨f4, v4⟩ := mulM_exact m f3 fr (big _ (by norm_num) h4) g4
  -- the sum
  have es : val (ExecFloat.Binary.add (ExecFloat.Binary.mul H r m) (d64 wNeg1) m) +
      val (ExecFloat.Binary.mul (ExecFloat.Binary.sub M H m) r m) = val M * val r - 1 := by
    rw [v2, v1, v4, v3, vo']; ring
  have h7 : |val (ExecFloat.Binary.add (ExecFloat.Binary.mul H r m) (d64 wNeg1) m) +
      val (ExecFloat.Binary.mul (ExecFloat.Binary.sub M H m) r m)| ≤ 2 ^ (-7 : ℤ) := by
    rw [es]; exact h.trans (by norm_num)
  obtain ⟨f5, v5⟩ := addM_spec m f2 f4 (big _ (by norm_num) h7)
  rw [es] at v5
  exact ⟨f5, v5⟩

private theorem nT_err {w : ℕ} (hw : w < 2 ^ 64) (fr : Fin64 (cbR (BitVec.ofNat 64 w)))
    (r1 : 1 / 2 < val (cbR (BitVec.ofNat 64 w))) (r2 : val (cbR (BitVec.ofNat 64 w)) ≤ 1)
    (rM : ∃ n : ℤ, val (cbR (BitVec.ofNat 64 w)) = n / 2 ^ 9)
    (h : |val (cbSig (BitVec.ofNat 64 w)) * val (cbR (BitVec.ofNat 64 w)) - 1| ≤ 299 / 65536) :
    Fin64 (nT (BitVec.ofNat 64 w)) ∧ |val (nT (BitVec.ofNat 64 w)) -
      (val (cbSig (BitVec.ofNat 64 w)) * val (cbR (BitVec.ofNat 64 w)) - 1)| ≤ 8 / 2 ^ 64 := by
  obtain ⟨f, v⟩ := nTM_spec .nearest hw fr r1 r2 rM h
  have e := rn_half (-7) (by norm_num) (h.trans (by norm_num))
  rw [← v] at e
  exact ⟨f, e.trans (by norm_num)⟩

/-- **The kernel** on a normal `x`. -/
theorem nP_err {x : Binary64} (h : dNormal (bits64 x)) :
    Fin64 x ∧ val x ≠ 0 ∧ ∃ W : ℝ, Fin64 (dG (bits64 x)) ∧
      (2 : ℝ) ^ (-900 : ℤ) ≤ |val (dG (bits64 x))| ∧ |val (dG (bits64 x))| ≤ 2 ^ (400 : ℤ) ∧
      cbrt (val x) = val (dG (bits64 x)) * (1 + W) ∧ |W| ≤ 16 / 10000 ∧ Fin64 (nP (bits64 x)) ∧
      |val (nP (bits64 x)) - W| ≤ 138 / 10 / 2 ^ 64 := by
  obtain ⟨fx, h0, W, V, R⟩ := w_red h
  refine ⟨fx, h0, W, R.fg, R.g1, R.g2, R.v, R.w, ?_⟩
  obtain ⟨ft, et⟩ := nT_err (toNatBits_lt64 x) R.fr R.r1 R.r2 R.rM R.t
  change Fin64 (nT (bits64 x)) at ft
  change |val (nT (bits64 x)) - (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1)| ≤ _ at et
  have ht : |val (nT (bits64 x))| ≤ 29901 / 6553600 :=
    (abs_le_of_sub et).trans ((add_le_add_left R.t _).trans (by norm_num))
  have hc := D6Data.poly_cube (abs_le.1 ht).1 (abs_le.1 ht).2
  unfold nP
  have hV := R.vs
  have hvc := R.vc
  have wv := R.wv
  have hl := R.l
  have fl := R.fl
  generalize nT (bits64 x) = t at *
  generalize val (cbSig (bits64 x)) * val (cbR (bits64 x)) = X at *
  generalize dL (bits64 x) = lam at *
  have hp := near_of_cube (A := 1 + D6Data.poly (val t)) (B := 1 + V)
    (by rwa [add_sub_cancel_left]) (e := 1301 / 100 / 2 ^ 64) (by
      rw [show (1 + D6Data.poly (val t)) ^ 3 - (1 + V) ^ 3 =
        ((1 + D6Data.poly (val t)) ^ 3 - (1 + val t)) + (val t - (X - 1)) + -((1 + V) ^ 3 - X) by ring]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg]
      exact (add_le_add (add_le_add hc et) hvc).trans (by norm_num)) (by norm_num)
  rw [show 1 + D6Data.poly (val t) - (1 + V) = D6Data.poly (val t) - V by ring] at hp
  have hps : |D6Data.poly (val t)| ≤ 161 / 100000 :=
    (abs_le_of_sub hp).trans ((add_le_add_left hV _).trans (by norm_num))
  obtain ⟨fP, eP⟩ := n6P_err ft fl (ht.trans (by norm_num)) hl hps
  refine ⟨fP, ?_⟩
  rw [show val (n6P t lam) - W = (val (n6P t lam) - (val lam + D6Data.poly (val t))) +
    (D6Data.poly (val t) - V) + -(val lam * V) by linear_combination -wv]
  refine (abs_add_three _ _ _).trans ?_
  rw [abs_neg]
  exact (add_le_add (add_le_add eP hp) (pm hl hV)).trans (by norm_num)

/-- `g·q` rounded, for a small `q`. -/
theorem gq {g q : Binary64} (fg : Fin64 g) (fq : Fin64 q) (g1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val g|)
    (g2 : |val g| ≤ 2 ^ (400 : ℤ)) (hq : |val q| ≤ 1 / 2 ^ 9) :
    Fin64 (g * q) ∧ |val (g * q) - val g * val q| ≤ |val g| * (401 / 100 / 2 ^ 64) ∧
      Fin64 (g + g * q) := by
  have hg0 := abs_nonneg (val g)
  have hz : |val g * val q| ≤ |val g| * (1 / 2 ^ 9) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hq hg0
  have big : (2 : ℝ) ^ (400 : ℤ) * 4 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have f : Fin64 (g * q) := mul_fin fg fq (by linarith only [hz, g2, big, hg0])
  have hη : η ≤ 1 / 2 ^ 100 * |val g| := by
    have : η ≤ 1 / 2 ^ 100 * (2 : ℝ) ^ (-900 : ℤ) := by norm_num [η]
    generalize (2 : ℝ) ^ (-900 : ℤ) = q at *
    generalize η = n at *
    linarith only [this, g1]
  have e := roundAt_err (val g * val q)
  rw [← mul_val f, show u = 1 / 2 ^ 53 by norm_num [u]] at e
  have e' : |val (g * q) - val g * val q| ≤ |val g| * (401 / 100 / 2 ^ 64) := by
    generalize η = n at *
    linarith only [e, hz, hη, hg0]
  refine ⟨f, e', add_fin fg f ?_⟩
  have h1 := abs_le_of_sub e'
  have h2 := abs_add_le (val g) (val (g * q))
  linarith only [h1, h2, hz, g2, big, hg0]

/-- **`P - ε` and `P + ε` are on the two sides of `W`**, with room for the product by `g`. -/
private theorem sidesN {P : Binary64} {W : ℝ} (fP : Fin64 P) (hW : |W| ≤ 16 / 10000)
    (h : |val P - W| ≤ 138 / 10 / 2 ^ 64) :
    Fin64 (P - d64 wEpsN) ∧ Fin64 (P + d64 wEpsN) ∧ val (P - d64 wEpsN) ≤ W - 5 / 2 ^ 64 ∧
      W + 5 / 2 ^ 64 ≤ val (P + d64 wEpsN) ∧ |val (P - d64 wEpsN)| ≤ 1 / 2 ^ 9 ∧
      |val (P + d64 wEpsN)| ≤ 1 / 2 ^ 9 := by
  obtain ⟨fe, ve⟩ := of_decodes (show decodes wEpsN (21 / 2 ^ 64) = true by decide +kernel)
  have ve' : val (d64 wEpsN) = 21 / 2 ^ 64 := (show _ = _ from ve).trans (by norm_num)
  have fe' : Fin64 (d64 wEpsN) := fe
  have h' := abs_le.1 h
  have hW' := abs_le.1 hW
  have b1 : |val P - val (d64 wEpsN)| ≤ 2 ^ (-9 : ℤ) := by
    rw [ve', p9, abs_le]; constructor <;> linarith only [h'.1, h'.2, hW'.1, hW'.2]
  have b2 : |val P + val (d64 wEpsN)| ≤ 2 ^ (-9 : ℤ) := by
    rw [ve', p9, abs_le]; constructor <;> linarith only [h'.1, h'.2, hW'.1, hW'.2]
  have big : (2 : ℝ) ^ (-9 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have f1 := sub_fin fP fe' (b1.trans big)
  have f2 := add_fin fP fe' (b2.trans big)
  have r1 := rn_half (-9) (by norm_num) b1
  have r2 := rn_half (-9) (by norm_num) b2
  rw [← sub_val f1, p63, ve'] at r1
  rw [← add_val f2, p63, ve'] at r2
  have r1' := abs_le.1 r1
  have r2' := abs_le.1 r2
  refine ⟨f1, f2, ?_, ?_, ?_, ?_⟩
  · linarith only [r1'.2, h'.2]
  · linarith only [r2'.1, h'.1]
  · rw [abs_le]; constructor <;> linarith only [r1'.1, r1'.2, h'.1, h'.2, hW'.1, hW'.2]
  · rw [abs_le]; constructor <;> linarith only [r2'.1, r2'.2, h'.1, h'.2, hW'.1, hW'.2]

/-- **The fast path**: where `lo = hi` on a normal `x`, `lo` is `RN(∛x)`. -/
theorem n6_rn {x : Binary64} (h : dNormal (bits64 x))
    (he : bits64 (nLo (bits64 x)) = bits64 (nHi (bits64 x))) :
    Fin64 (nLo (bits64 x)) ∧ val (nLo (bits64 x)) = Model.roundAt fmt (cbrt (val x)) := by
  obtain ⟨-, -, W, fg, g1, g2, hv, hW, fP, eP⟩ := nP_err h
  obtain ⟨f1, f2, s1, s2, b1, b2⟩ := sidesN fP hW eP
  obtain ⟨m1, e1, fl⟩ := gq fg f1 g1 g2 b1
  obtain ⟨m2, e2, fh⟩ := gq fg f2 g1 g2 b2
  change Fin64 (nLo (bits64 x)) at fl
  change Fin64 (nHi (bits64 x)) at fh
  have vl : val (nLo (bits64 x)) = Model.roundAt fmt _ := add_val fl
  have vh : val (nHi (bits64 x)) = Model.roundAt fmt _ := add_val fh
  have hlh : nLo (bits64 x) = nHi (bits64 x) := by
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
      Nat.mod_eq_of_lt (toNatBits_lt64 _)] at this
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (nLo (bits64 x)), this,
      ExecFloat.Binary.ofNatBits_toNatBits]
  refine ⟨fl, ?_⟩
  have hr := vl.symm.trans ((congrArg val hlh).trans vh)
  have e1' := abs_le.1 e1
  have e2' := abs_le.1 e2
  rw [vl, hv]
  generalize val (dG (bits64 x)) = G at *
  rcases le_total 0 G with hg | hg
  · rw [abs_of_nonneg hg] at e1' e2'
    have a1 := mul_le_mul_of_nonneg_left s1 hg
    have a2 := mul_le_mul_of_nonneg_left s2 hg
    exact le_antisymm (Model.roundAt_mono fmt (by linarith only [a1, e1'.2, hg]))
      ((Model.roundAt_mono fmt (by linarith only [a2, e2'.1, hg])).trans hr.ge)
  · rw [abs_of_nonpos hg] at e1' e2'
    have a1 := mul_le_mul_of_nonpos_left s1 hg
    have a2 := mul_le_mul_of_nonpos_left s2 hg
    exact le_antisymm (hr.le.trans (Model.roundAt_mono fmt (by linarith only [a2, e2'.2, hg])))
      (Model.roundAt_mono fmt (by linarith only [a1, e1'.1, hg]))

end Mathri.Cbrt.F64
