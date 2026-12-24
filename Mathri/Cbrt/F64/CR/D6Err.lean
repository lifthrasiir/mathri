/-
The fast path of `mathri_cbrt_cr` with FMA (`Mathri.Cbrt.F64.CR.FastD6`) on a normal `x`: `P` is
within `12·2^-64` of `∛x/g - 1` (`dP_err`; `lam + p` within `7.7`, the roundings `4.1`), `P - ε` and
`P + ε` are on its two sides, and where `lo = hi`, `lo` is `RN(∛x)` (`d6_rn`).
-/
module

public import Mathri.Cbrt.F64.CR.D6Word
public import Mathri.Real.Cbrt
import Mathri.Cbrt.F64.CR.D6Real
import Mathri.Cbrt.Err
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Scale
import Mathri.F64.Word
import Mathri.F64.SignBit
import Mathri.F64.Sign
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Cbrt.F64

open Mathri.Cbrt Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Real

set_option exponentiation.threshold 2000

/-- Rounding below `2^e`. -/
private theorem rn_half {z : ℝ} (e : ℤ) (he : -1021 ≤ e) (hz : |z| ≤ 2 ^ e) :
    |Model.roundAt fmt z - z| ≤ 2 ^ (e - 54) := by
  have hg := two_zpow_pos (e - 53)
  have e1 : (2 : ℝ) ^ e = 2 ^ 53 * 2 ^ (e - 53) := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num)]; congr 1; push_cast; ring
  have e2 : (2 : ℝ) ^ (e - 54) = 1 / 2 * 2 ^ (e - 53) := by
    rw [show e - 54 = e - 53 - 1 by ring, zpow_sub_one₀ (by norm_num)]; ring
  have hq : |z / 2 ^ (e - 53)| ≤ 2 ^ 53 := by
    rw [abs_div, abs_of_pos hg, div_le_iff₀ hg, ← e1]; exact hz
  have hr := abs_sub_round (z / 2 ^ (e - 53))
  set n := round (z / 2 ^ (e - 53))
  have hn : |n| ≤ 2 ^ 53 := by
    have a := abs_le.1 hq
    have b := abs_le.1 hr
    have c1 : (n : ℝ) < ((2 ^ 53 + 1 : ℤ) : ℝ) := by push_cast; linarith only [a.2, b.1]
    have c2 : ((-2 ^ 53 - 1 : ℤ) : ℝ) < n := by push_cast; linarith only [a.1, b.2]
    have d1 := Int.cast_lt.1 c1
    have d2 := Int.cast_lt.1 c2
    rw [abs_le]; constructor <;> omega
  refine (round_nearest (onGrid_of_int_le n (e - 53) hn (by omega)) z).trans ?_
  rw [e2, abs_sub_comm]
  have : z - n * 2 ^ (e - 53) = (z / 2 ^ (e - 53) - n) * 2 ^ (e - 53) := by field_simp
  rw [this, abs_mul, abs_of_pos hg]
  exact mul_le_mul_of_nonneg_right hr hg.le

private theorem coef {w : ℕ} {q : ℚ} (h : cbQ w = some q) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (d64 w) ∧ val (d64 w) = (q : ℝ) ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := cbQ_spec h
  refine ⟨f, v, ?_⟩
  have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this

/-- One FMA from bounds on its arguments. -/
private theorem fmaE {a b c : Binary64} {A B C MA MB MC ea eb ec : ℝ} (fa : Fin64 a) (fb : Fin64 b)
    (fc : Fin64 c) (ha : |val a - A| ≤ ea) (hb : |val b - B| ≤ eb) (hc : |val c - C| ≤ ec)
    (hA : |A| ≤ MA) (hB : |B| ≤ MB) (hC : |C| ≤ MC) (hs : (MA + ea) * (MB + eb) + (MC + ec) ≤ 1) :
    Fin64 (ExecFloat.Binary.fma a b c) ∧ |val (ExecFloat.Binary.fma a b c) - (A * B + C)| ≤
      MA * eb + MB * ea + ea * eb + ec + 1 / 2 ^ 53 * ((MA + ea) * (MB + eb) + (MC + ec)) +
        1 / 2 ^ 1000 := by
  have ha' : |val a| ≤ MA + ea := (abs_le_of_sub ha).trans (by linarith only [hA])
  have hb' : |val b| ≤ MB + eb := (abs_le_of_sub hb).trans (by linarith only [hB])
  have hc' : |val c| ≤ MC + ec := (abs_le_of_sub hc).trans (by linarith only [hC])
  obtain ⟨f, e, -⟩ := rn_fma fa fb fc ha' hb' hc' (hs.trans (by norm_num))
  refine ⟨f, ?_⟩
  have hp : |val a * val b + val c| ≤ (MA + ea) * (MB + eb) + (MC + ec) :=
    (abs_add_le _ _).trans (add_le_add (pm ha' hb') hc')
  have hd : |val a * val b + val c - (A * B + C)| ≤ MA * eb + MB * ea + ea * eb + ec := by
    rw [show val a * val b + val c - (A * B + C) = A * (val b - B) + B * (val a - A) +
      (val a - A) * (val b - B) + (val c - C) by ring]
    refine (abs_add4 _ _ _ _).trans ?_
    exact add_le_add (add_le_add (add_le_add (pm hA hb) (pm hB ha)) (pm ha hb)) hc
  have u0 : u = 1 / 2 ^ 53 := by norm_num [u]
  have h0 : η ≤ 1 / 2 ^ 1000 := by norm_num [η]
  rw [u0] at e
  have h2 := mul_le_mul_of_nonneg_left hp (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 53)
  have := abs_sub_le (val (ExecFloat.Binary.fma a b c)) (val a * val b + val c) (A * B + C)
  linarith only [this, e, hd, h2, h0]

/-- **The roundings of `P`**, in units of `2^-64`: two of `2`, the rest small. -/
theorem d6P_err {t lam : Binary64} (ft : Fin64 t) (fl : Fin64 lam) (ht : |val t| ≤ 1 / 200)
    (hl : |val lam| ≤ 1 / 2 ^ 53) (hp : |D6Data.poly (val t)| ≤ 153 / 100000) :
    Fin64 (d6P t lam) ∧
      |val (d6P t lam) - (val lam + D6Data.poly (val t))| ≤ 41 / 10 / 2 ^ 64 := by
  obtain ⟨f1, e1, b1⟩ := coef D6Data.c1_q (1 / 2) (by unfold D6Data.qC1; norm_num [abs_le])
  obtain ⟨f2, e2, b2⟩ := coef D6Data.c2_q (1 / 8) (by unfold D6Data.qC2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef D6Data.c3_q (1 / 16) (by unfold D6Data.qC3; norm_num [abs_le])
  obtain ⟨f4, e4, b4⟩ := coef D6Data.c4_q (1 / 16) (by unfold D6Data.qC4; norm_num [abs_le])
  obtain ⟨f5, e5, b5⟩ := coef D6Data.c5_q (1 / 16) (by unfold D6Data.qC5; norm_num [abs_le])
  obtain ⟨f6, e6, b6⟩ := coef D6Data.c6_q (1 / 16) (by unfold D6Data.qC6; norm_num [abs_le])
  push_cast at b1 b2 b3 b4 b5 b6
  have z : ∀ {a b : ℝ}, a = b → |a - b| ≤ 0 := fun h => by rw [h, sub_self, abs_zero]
  unfold d6P
  set T := val t
  -- `t²`
  have k2 : |T * T| ≤ 1 / 200 * (1 / 200) := pm ht ht
  have g2 : Fin64 (t * t) := mul_fin ft ft (k2.trans (by norm_num))
  have h2 : |val (t * t) - T * T| ≤ 1 / 2 ^ 68 := by
    rw [mul_val g2]
    refine (roundAt_err _).trans ?_
    have := mul_le_mul_of_nonneg_left k2 (by norm_num [u] : (0 : ℝ) ≤ u)
    refine (add_le_add_left this _).trans (by norm_num [u, η])
  -- the inner rows
  obtain ⟨g3, h3⟩ := fmaE f5 ft f4 (z e5) (z rfl) (z e4) b5 ht b4 (by norm_num)
  replace h3 := h3.trans (show _ ≤ (1 : ℝ) / 2 ^ 56 by norm_num)
  have k3 : |(D6Data.qC5 : ℝ) * T + D6Data.qC4| ≤ 1 / 8 :=
    (abs_add_le _ _).trans ((add_le_add (pm b5 ht) b4).trans (by norm_num))
  obtain ⟨g4, h4⟩ := fmaE f6 g2 g3 (z e6) h2 h3 b6 k2 k3 (by norm_num)
  replace h4 := h4.trans (show _ ≤ (1 : ℝ) / 2 ^ 54 by norm_num)
  have k4 : |(D6Data.qC6 : ℝ) * (T * T) + (D6Data.qC5 * T + D6Data.qC4)| ≤ 1 / 4 :=
    (abs_add_le _ _).trans ((add_le_add (pm b6 k2) k3).trans (by norm_num))
  obtain ⟨g5, h5⟩ := fmaE f3 ft f2 (z e3) (z rfl) (z e2) b3 ht b2 (by norm_num)
  replace h5 := h5.trans (show _ ≤ (1 : ℝ) / 2 ^ 55 by norm_num)
  have k5 : |(D6Data.qC3 : ℝ) * T + D6Data.qC2| ≤ 126 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b3 ht) b2).trans (by norm_num))
  obtain ⟨g6, h6⟩ := fmaE g4 g2 g5 h4 h2 h5 k4 k2 k5 (by norm_num)
  replace h6 := h6.trans (show _ ≤ (1 : ℝ) / 2 ^ 54 by norm_num)
  have k6 : |((D6Data.qC6 : ℝ) * (T * T) + (D6Data.qC5 * T + D6Data.qC4)) * (T * T) +
      (D6Data.qC3 * T + D6Data.qC2)| ≤ 1 / 4 :=
    (abs_add_le _ _).trans ((add_le_add (pm k4 k2) k5).trans (by norm_num))
  set Q := ((D6Data.qC6 : ℝ) * (T * T) + (D6Data.qC5 * T + D6Data.qC4)) * (T * T) +
      (D6Data.qC3 * T + D6Data.qC2)
  -- `A = c1·t + lam`
  have hpe : D6Data.poly T = D6Data.qC1 * T + T * T * Q := by unfold D6Data.poly; ring
  rw [hpe] at hp ⊢
  have hTQ : |T * T * Q| ≤ 1 / 200 * (1 / 200) * (1 / 4) := pm k2 k6
  have p9 : (2 : ℝ) ^ (-9 : ℤ) = 1 / 2 ^ 9 := by norm_num
  have p63 : (2 : ℝ) ^ ((-9 : ℤ) - 54) = 2 / 2 ^ 64 := by norm_num
  have hA0 : |(D6Data.qC1 : ℝ) * T + val lam| ≤ 155 / 100000 := by
    have h' := abs_le.1 hp
    have h'' := abs_le.1 hTQ
    have h3 := abs_le.1 hl
    rw [abs_le]
    constructor <;> linarith only [h'.1, h'.2, h''.1, h''.2, h3.1, h3.2]
  have fA : Fin64 (ExecFloat.Binary.fma (d64 D6Data.wC1) t lam) :=
    fma_fin f1 ft fl (by rw [e1]; exact hA0.trans (by norm_num))
  have hA := rn_half (-9) (by norm_num) (hA0.trans (by rw [p9]; norm_num))
  rw [p63] at hA
  have vA := fma_val fA
  rw [e1] at vA
  rw [← vA] at hA
  set A := ExecFloat.Binary.fma (d64 D6Data.wC1) t lam
  -- `P`
  set qb := ExecFloat.Binary.fma _ (t * t) (ExecFloat.Binary.fma (d64 D6Data.wC3) t (d64 D6Data.wC2))
  have hprod : |val (t * t) * val qb - T * T * Q| ≤ 5 / 100 / 2 ^ 64 := by
    rw [show val (t * t) * val qb - T * T * Q = T * T * (val qb - Q) + Q * (val (t * t) - T * T) +
      (val (t * t) - T * T) * (val qb - Q) by ring]
    refine (abs_add_three _ _ _).trans ?_
    refine (add_le_add (add_le_add (pm k2 h6) (pm k6 h2)) (pm h2 h6)).trans (by norm_num)
  have hS : |val (t * t) * val qb + val A - (val lam + (D6Data.qC1 * T + T * T * Q))| ≤
      205 / 100 / 2 ^ 64 := by
    rw [show val (t * t) * val qb + val A - (val lam + (D6Data.qC1 * T + T * T * Q)) =
      (val (t * t) * val qb - T * T * Q) + (val A - (D6Data.qC1 * T + val lam)) by ring]
    refine (abs_add_le _ _).trans ((add_le_add hprod hA).trans (by norm_num))
  have hS0 : |val (t * t) * val qb + val A| ≤ 2 ^ (-9 : ℤ) := by
    refine (abs_le_of_sub hS).trans ?_
    rw [p9]
    have := abs_add_le (val lam) (D6Data.qC1 * T + T * T * Q)
    refine le_trans (add_le_add (this.trans (add_le_add hl hp)) le_rfl) (by norm_num)
  have fP : Fin64 (ExecFloat.Binary.fma (t * t) qb A) :=
    fma_fin g2 g6 fA (hS0.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have hP := rn_half (-9) (by norm_num) hS0
  rw [p63, ← fma_val fP] at hP
  refine ⟨fP, ?_⟩
  refine (abs_sub_le _ (val (t * t) * val qb + val A) _).trans ((add_le_add hP hS).trans ?_)
  norm_num

/-- **`t = M·R[j] - 1`** by one FMA. -/
private theorem dT_err {sg r : Binary64} (fs : Fin64 sg) (fr : Fin64 r)
    (h : |val sg * val r - 1| ≤ 299 / 65536) :
    Fin64 (ExecFloat.Binary.fma sg r (d64 wNeg1)) ∧
      |val (ExecFloat.Binary.fma sg r (d64 wNeg1)) - (val sg * val r - 1)| ≤ 8 / 2 ^ 64 := by
  obtain ⟨fo, vo⟩ := of_decodes (show decodes wNeg1 (-1) = true by decide +kernel)
  have vo' : val (d64 wNeg1) = -1 := (show _ = _ from vo).trans (by norm_num)
  have e : val sg * val r + val (d64 wNeg1) = val sg * val r - 1 := by rw [vo']; ring
  have f := fma_fin fs fr fo (by
    refine le_trans (le_of_eq (congrArg abs e)) (h.trans (by norm_num)))
  refine ⟨f, ?_⟩
  have h3 := rn_half (z := val sg * val r - 1) (-7) (by norm_num) (h.trans (by norm_num))
  rw [fma_val f, e]
  exact h3.trans (by norm_num)

/-- The facts of the fast path on the word `w` of a normal number. -/
theorem dP_err {w : ℕ} (hw : w < 2 ^ 64) (h1 : 2 ^ 52 ≤ w % 2 ^ 63) (h2 : w % 2 ^ 63 < 2047 * 2 ^ 52) :
    ∃ G' W : ℝ, Fin64 (dG (BitVec.ofNat 64 w)) ∧ val (dG (BitVec.ofNat 64 w)) = G' ∧
      |G'| ≤ 2 ^ (400 : ℤ) ∧
      cbrt ((if w < 2 ^ 63 then 1 else -1) * wordAbs (w % 2 ^ 63)) = G' * (1 + W) ∧
      Fin64 (dP (BitVec.ofNat 64 w)) ∧ |W| ≤ 16 / 10000 ∧
      |val (dP (BitVec.ofNat 64 w)) - W| ≤ 118 / 10 / 2 ^ 64 := by
  obtain ⟨hRl, hGl, ht⟩ := cbTabOK_spec Data.tabOK
  obtain ⟨hTl, hL⟩ := d6TabOK_spec D6Data.tabOK
  set E := w % 2 ^ 63 / 2 ^ 52 with hEd
  set j := w % 2 ^ 52 / 2 ^ 45 with hjd
  have hj : j < 128 := by omega
  obtain ⟨fr, hR, hti⟩ := ht j hj
  set i := E % 3 with hid
  have hi : i < 3 := by omega
  obtain ⟨hgE, fg, hG⟩ := hti i hi
  obtain ⟨hTg, fl, hl⟩ := hL j hj i hi
  obtain ⟨fG, vG⟩ := dG_val hw h1 h2 hTl hTg hgE
  obtain ⟨fs, vs⟩ := cbSig_spec hw
  unfold dP
  rw [dL_eq hw hTl, cbR_eq hw hRl]
  set M := val (cbSig (BitVec.ofNat 64 w)) with hM
  have hM1 : 1 + (j : ℝ) / 128 ≤ M := by
    have h : ((2 ^ 52 + j * 2 ^ 45 : ℕ) : ℝ) ≤ ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 52 + j * 2 ^ 45 ≤ 2 ^ 52 + w % 2 ^ 52)
    rw [vs, le_div_iff₀ (by norm_num)]
    push_cast at h ⊢
    linarith only [h]
  have hM2 : M ≤ 1 + ((j : ℝ) + 1) / 128 := by
    have h : ((2 ^ 52 + w % 2 ^ 52 : ℕ) : ℝ) ≤ ((2 ^ 52 + (j + 1) * 2 ^ 45 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ^ 52 + w % 2 ^ 52 ≤ 2 ^ 52 + (j + 1) * 2 ^ 45)
    rw [vs, div_le_iff₀ (by norm_num)]
    push_cast at h ⊢
    linarith only [h]
  have hMr := mr_near hR hM1 hM2
  obtain ⟨ft, et⟩ := dT_err fs fr hMr
  have hr0 : 0 < val (ExecFloat.Binary.ofNatBits (Data.R.getD j 0).toNat : Binary64) := by
    linarith only [hR.r1]
  set t := ExecFloat.Binary.fma (cbSig (BitVec.ofNat 64 w))
    (ExecFloat.Binary.ofNatBits (Data.R.getD j 0).toNat) (d64 wNeg1)
  set r := val (ExecFloat.Binary.ofNatBits (Data.R.getD j 0).toNat : Binary64)
  set lamb : Binary64 := ExecFloat.Binary.ofNatBits (D6Data.T.getD (2 * (128 * i + j) + 1) 0).toNat
  set G := val (ExecFloat.Binary.ofNatBits (Data.G.getD (128 * i + j) 0).toNat : Binary64)
  have hMr' := abs_le.1 hMr
  have et' := abs_le.1 et
  have t1 : -(29901 / 6553600 : ℝ) ≤ val t := by linarith only [et'.1, hMr'.1]
  have t2 : val t ≤ 29901 / 6553600 := by linarith only [et'.2, hMr'.2]
  have hc := D6Data.poly_cube t1 t2
  have hps := p_small t1 t2 hc
  obtain ⟨fP, eP⟩ := d6P_err ft fl (abs_le.2 ⟨by linarith only [t1], by linarith only [t2]⟩)
    hl.small hps
  -- the real side
  have hj0 : (0 : ℝ) ≤ (j : ℝ) / 128 := by positivity
  have c0 : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have cp : (0 : ℝ) < 2 ^ i := by positivity
  have hP3 : |(1 + D6Data.poly (val t)) ^ 3 - M * r| ≤ 131 / 10 / 2 ^ 64 := by
    have e3 := abs_sub_le ((1 + D6Data.poly (val t)) ^ 3) (1 + val t) (M * r)
    rw [show 1 + val t - M * r = val t - (M * r - 1) by ring] at e3
    linarith only [e3, hc, et]
  have hy0 : 0 < cbrt (2 ^ i * M) := cbrt_pos (mul_pos cp (by linarith only [hM1, hj0]))
  have hs := d6_sum hG.g0 c0 hMr hr0
    (le_trans (mul_le_mul_of_nonneg_left (by norm_num) cp.le) hG.gl)
    (hG.gu.trans (mul_le_mul_of_nonneg_left (by norm_num) cp.le))
    hl.small hl.cube (hps.trans (by norm_num)) hP3 (cbrt_pow3 (2 ^ i * M)) hy0
  set W := cbrt (2 ^ i * M) / G - 1
  refine ⟨_, W, fG, vG, ?_, ?_, fP, ?_, ?_⟩
  · have hk : (2 : ℝ) ^ (((E / 3 : ℕ) : ℤ) - 341) ≤ 2 ^ (399 : ℤ) :=
      zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hk0 := two_zpow_pos (((E / 3 : ℕ) : ℤ) - 341)
    rw [abs_mul, show |(if w < 2 ^ 63 then (1 : ℝ) else -1)| = 1 by split_ifs <;> simp, one_mul,
      abs_of_pos (mul_pos hG.g0 hk0)]
    refine (mul_le_mul hG.g2 hk hk0.le (by norm_num)).trans (by norm_num)
  · have hsplit : wordAbs (w % 2 ^ 63) = 2 ^ i * M * 2 ^ (3 * (((E / 3 : ℕ) : ℤ) - 341)) := by
      unfold wordAbs
      rw [vs, show w % 2 ^ 63 % 2 ^ 52 = w % 2 ^ 52 by omega,
        show ((w % 2 ^ 63 / 2 ^ 52 : ℕ) : ℤ) - 1075 = (i : ℤ) + 3 * (((E / 3 : ℕ) : ℤ) - 341) - 52 by
          omega, zpow_sub₀ (by norm_num), zpow_add₀ (by norm_num), zpow_natCast]
      ring
    have hy : cbrt (wordAbs (w % 2 ^ 63)) = G * 2 ^ (((E / 3 : ℕ) : ℤ) - 341) * (1 + W) := by
      rw [hsplit, cbrt_mul, cbrt_two_zpow_three]
      have := hG.g0.ne'
      show _ = G * _ * (1 + (cbrt (2 ^ i * M) / G - 1))
      field_simp
      ring
    split_ifs
    · rw [one_mul, one_mul, hy]
    · rw [neg_one_mul, neg_one_mul, cbrt_neg, hy]; ring
  · have := abs_sub_abs_le_abs_sub W (val lamb + D6Data.poly (val t))
    rw [abs_sub_comm W] at this
    have h4 := abs_add_le (val lamb) (D6Data.poly (val t))
    linarith only [this, hs, h4, hl.small, hps]
  · exact (abs_sub_le _ _ _).trans ((add_le_add eP hs).trans (by norm_num))

/-- `RN` of two reals that round alike, and of what lies between them. -/
private theorem rn_between {a b v : ℝ} (h : Model.roundAt fmt a = Model.roundAt fmt b)
    (hv : (a ≤ v ∧ v ≤ b) ∨ (b ≤ v ∧ v ≤ a)) : Model.roundAt fmt v = Model.roundAt fmt a := by
  rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact le_antisymm (h ▸ Model.roundAt_mono fmt h2) (Model.roundAt_mono fmt h1)
  · exact le_antisymm (Model.roundAt_mono fmt h2) (h ▸ Model.roundAt_mono fmt h1)

/-- **`P - ε` and `P + ε` are on the two sides of `W`.** -/
private theorem sides {P : Binary64} {W : ℝ} (fP : Fin64 P) (hW : |W| ≤ 16 / 10000)
    (h : |val P - W| ≤ 118 / 10 / 2 ^ 64) :
    Fin64 (P - d64 wEps) ∧ Fin64 (P + d64 wEps) ∧ val (P - d64 wEps) ≤ W ∧ W ≤ val (P + d64 wEps) ∧
      |val (P - d64 wEps)| ≤ 1 ∧ |val (P + d64 wEps)| ≤ 1 := by
  obtain ⟨fe, ve⟩ := of_decodes (show decodes wEps (15 / 2 ^ 64) = true by decide +kernel)
  have ve' : val (d64 wEps) = 15 / 2 ^ 64 := (show _ = _ from ve).trans (by norm_num)
  have fe' : Fin64 (d64 wEps) := fe
  have h' := abs_le.1 h
  have hW' := abs_le.1 hW
  have p9 : (2 : ℝ) ^ (-9 : ℤ) = 1 / 2 ^ 9 := by norm_num
  have p63 : (2 : ℝ) ^ ((-9 : ℤ) - 54) = 2 / 2 ^ 64 := by norm_num
  have b1 : |val P - val (d64 wEps)| ≤ 2 ^ (-9 : ℤ) := by
    rw [ve', p9, abs_le]; constructor <;> linarith only [h'.1, h'.2, hW'.1, hW'.2]
  have b2 : |val P + val (d64 wEps)| ≤ 2 ^ (-9 : ℤ) := by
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
theorem d6_rn {x : Binary64} (h : dNormal (bits64 x))
    (he : bits64 (dLo (bits64 x)) = bits64 (dHi (bits64 x))) :
    Fin64 x ∧ val x ≠ 0 ∧ Fin64 (dLo (bits64 x)) ∧
      val (dLo (bits64 x)) = Model.roundAt fmt (cbrt (val x)) := by
  have hw := toNatBits_lt64 x
  obtain ⟨h1, h2⟩ := (dNormal_iff hw).1 h
  have fx : Fin64 x := (fin_iff_word64 x).2 (by omega)
  have hv := val_word fx h1
  obtain ⟨G', W, fG, vG, bG, hc, fP, bW, eP⟩ := dP_err hw h1 h2
  rw [← hv] at hc
  change Fin64 (dG (bits64 x)) at fG
  change val (dG (bits64 x)) = G' at vG
  change Fin64 (dP (bits64 x)) at fP
  change |val (dP (bits64 x)) - W| ≤ _ at eP
  refine ⟨fx, (val_word_sign x fx).2.2.1 (by omega), ?_⟩
  obtain ⟨f1, f2, s1, s2, b1, b2⟩ := sides fP bW eP
  have key : ∀ {z : Binary64}, Fin64 z → |val z| ≤ 1 →
      Fin64 (ExecFloat.Binary.fma (dG (bits64 x)) z (dG (bits64 x))) := fun {z} fz bz =>
    fma_fin fG fz fG (by
      rw [vG]
      have := (abs_add_le (G' * val z) G').trans (add_le_add (pm bG bz) bG)
      exact this.trans (by norm_num))
  have fl : Fin64 (dLo (bits64 x)) := key f1 b1
  have fh : Fin64 (dHi (bits64 x)) := key f2 b2
  have vl : val (dLo (bits64 x)) = Model.roundAt fmt (G' * val (dP (bits64 x) - d64 wEps) + G') := by
    rw [← vG]; exact fma_val fl
  have vh : val (dHi (bits64 x)) = Model.roundAt fmt (G' * val (dP (bits64 x) + d64 wEps) + G') := by
    rw [← vG]; exact fma_val fh
  have hlh : dLo (bits64 x) = dHi (bits64 x) := by
    have := congrArg BitVec.toNat he
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 _),
      Nat.mod_eq_of_lt (toNatBits_lt64 _)] at this
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (dLo (bits64 x)), this,
      ExecFloat.Binary.ofNatBits_toNatBits]
  refine ⟨fl, ?_⟩
  rw [vl, hc]
  refine (rn_between (vl.symm.trans ((congrArg val hlh).trans vh)) ?_).symm
  rcases le_total 0 G' with hg | hg
  · left
    have a1 := mul_le_mul_of_nonneg_left s1 hg
    have a2 := mul_le_mul_of_nonneg_left s2 hg
    constructor <;> linarith only [a1, a2]
  · right
    have a1 := mul_le_mul_of_nonpos_left s1 hg
    have a2 := mul_le_mul_of_nonpos_left s2 hg
    constructor <;> linarith only [a1, a2]

end Mathri.Cbrt.F64
