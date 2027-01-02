/-
A second kernel for what the rounding test of the first one (`Mathri.Sin.F64.AnyMode.Head`, `…Kernel`) does not decide, in
every rounding mode and on the same reduction and table: `h + l` is within `70·2^-69 ≈ 2^-62.9` of `sin(a + rh + rl)`,
relatively (`midKer_near`), where the first is within about `2^-60.5`. The quadratic term `-sh·rh²/2` is exact here, a
sum of two doubles, as `ch·rh` is there. It leaves about one input in 500 to the integer path, where the first leaves
one in 100.
-/
module

public import Mathri.Sin.F64.AnyMode.Head
import all Mathri.Sin.F64.AnyMode.Kernel
import Mathri.Sin.F64.AnyMode.MidReal
import Mathri.Sin.F64.CR.Quick
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.Sin.F64.Kernel
import Mathri.Sin.F64.Core
import Mathri.Sin.F64.PHF
import Mathri.Real.SinTaylor
import Mathri.Sin.F32.P0.Faithful

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The model -/

/-- The kernel on a row of the table, in the mode `m`, with FMA (`f`) or without: `(h, l)`. -/
def midRow (m : Mode) (f : Bool) (sh sl ch cl rh rl : Binary64) : Binary64 × Binary64 :=
  let z := ExecFloat.Binary.mul rh rh m
  let ze := peM m f rh rh z
  let nz := ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wNH) z m
  let v := (anPoly m f rh (maM m f nz rl rl)).1
  let q := ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m)
    (maM m f z (ExecFloat.Binary.ofNatBits wqC6) (ExecFloat.Binary.ofNatBits wqC4)) m
  let p := ExecFloat.Binary.mul ch rh m
  let pe := peM m f ch rh p
  let s0 := ExecFloat.Binary.add sh p m
  let he := ExecFloat.Binary.add (ExecFloat.Binary.sub sh s0 m) p m
  let a3 := ExecFloat.Binary.add (ExecFloat.Binary.add he (maM m f nz sl sl) m) (maM m f cl rh pe) m
  let hs := ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wNH) sh m
  let w := ExecFloat.Binary.mul hs z m
  let we := peM m f hs z w
  let h := ExecFloat.Binary.add s0 w m
  let l1 := ExecFloat.Binary.add (ExecFloat.Binary.sub s0 h m) w m
  let zt := maM m f rh (ExecFloat.Binary.add rl rl m) ze
  let lo := ExecFloat.Binary.add a3 (ExecFloat.Binary.add l1 (maM m f hs zt we) m) m
  (h, maM m f ch v (maM m f sh q lo))

/-- The kernel at the table's row `i mod 256`. -/
def midKer (ws : List (BitVec 64)) (m : Mode) (f : Bool) (i : BitVec 32) (rh rl : Binary64) : Binary64 × Binary64 :=
  midRow m f (ExecFloat.Binary.ofNatBits (ws.getD ((i <<< 2).toNat % ws.length) 0).toNat)
    (ahWord ws i 1#32) (ahWord ws i 2#32) (ahWord ws i 3#32) rh rl

/-! ## The error -/

/-- Half of a double of the table. -/
private theorem onGrid_half {v : ℝ} (h : OnGrid v) (h0 : v = 0 ∨ 1 / 64 ≤ |v|) : OnGrid (-1 / 2 * v) := by
  rcases h0 with h0 | h0
  · rw [h0, mul_zero]; exact onGrid_zero
  obtain ⟨k, e, rfl, hk, he⟩ := h
  by_cases h1 : -1074 ≤ e - 1
  · refine ⟨-k, e - 1, ?_, by rwa [abs_neg], h1⟩
    rw [zpow_sub_one₀ (by norm_num)]; push_cast; ring
  · exfalso
    have e' : e = -1074 := by omega
    subst e'
    rw [abs_mul, abs_of_pos (two_zpow_pos _), ← Int.cast_abs] at h0
    have a : ((|k| : ℤ) : ℝ) ≤ 2 ^ 53 := by exact_mod_cast hk.le
    have b := mul_le_mul_of_nonneg_right a (two_zpow_pos (-1074)).le
    have c : (2 : ℝ) ^ 53 * 2 ^ (-1074 : ℤ) < 1 / 64 := by norm_num
    exact absurd (h0.trans b) (not_le.2 c)

/-- The leading sum is the larger by far. -/
private theorem mid_big {S C SH CH H p s0 σ r : ℝ} (hσ0 : 0 ≤ σ) (hσ : |S * Real.cos r + C * Real.sin r| = σ)
    (hC : |C| ≤ 1) (hS : |S| ≤ 2011 / 1000 * σ) (hSd : |SH - S| ≤ 1 / 2 ^ 40 * σ) (hCd : |CH - C| ≤ 1 / 2 ^ 40)
    (hr : |r| ≤ 102 / 100 * σ) (hr1 : |r| ≤ 123 / 10000) (hH : |H| ≤ 1011 / 1000 * σ)
    (hHr : |H - r| ≤ 1 / 2 ^ 14 * σ) (ep : |p - CH * H| ≤ 1 / 2 ^ 40 * σ) (es : |s0 - (SH + p)| ≤ 1 / 2 ^ 40 * σ) :
    9 / 10 * σ ≤ |s0| := by
  have c1 : |Real.cos r - 1| ≤ 1 / 10000 := by
    refine (abs_cos_sub_one_le r).trans ?_
    rw [← sq_abs]; have := pow_le_pow_left₀ (abs_nonneg r) hr1 2; linarith only [this]
  have s1 : |Real.sin r - r| ≤ 1 / 10000 * σ := by
    refine (Mathri.Real.abs_sin_sub_self_le r).trans ?_
    have a := mul_le_mul (pow_le_pow_left₀ (abs_nonneg r) hr1 2) hr (abs_nonneg r) (by norm_num)
    have e : |r| ^ 3 = |r| ^ 2 * |r| := by ring
    rw [e]; linarith only [a, hσ0]
  have t1 := pm hS c1
  have t2 : |C * (Real.sin r - r)| ≤ 1 * (1 / 10000 * σ) := pm hC s1
  have t3 := pm hCd hH
  have t4 : |C * (H - r)| ≤ 1 * (1 / 2 ^ 14 * σ) := pm hC hHr
  have e : S * Real.cos r + C * Real.sin r = s0 + (-(s0 - (SH + p)) + -(p - CH * H) + -(SH - S) + -((CH - C) * H)) +
      (-(C * (H - r)) + S * (Real.cos r - 1) + C * (Real.sin r - r)) := by ring
  rw [e] at hσ
  have k := abs_add_three s0 (-(s0 - (SH + p)) + -(p - CH * H) + -(SH - S) + -((CH - C) * H))
    (-(C * (H - r)) + S * (Real.cos r - 1) + C * (Real.sin r - r))
  have k1 := abs_add4 (-(s0 - (SH + p))) (-(p - CH * H)) (-(SH - S)) (-((CH - C) * H))
  have k2 := abs_add_three (-(C * (H - r))) (S * (Real.cos r - 1)) (C * (Real.sin r - r))
  simp only [abs_neg] at k1 k2
  linarith only [hσ, k, k1, k2, t1, t2, t3, t4, es, ep, hSd, hσ0]

/-- `RM(s + w)` with the rest `s - RM(s + w)` exact, for `|w| ≤ |s|`. -/
private theorem mid_f2s (m : Mode) {s w : Binary64} (fs : Fin64 s) (fw : Fin64 w) (hw : |val w| ≤ |val s|)
    (h0 : 1 / 2 ^ 62 ≤ |val s|) (h1 : |val s| ≤ 16) :
    val (ExecFloat.Binary.sub s (ExecFloat.Binary.add s w m) m) = val s - val (ExecFloat.Binary.add s w m) := by
  have h64 := two64_le
  have a := abs_add_le (val s) (val w)
  obtain ⟨fh, vh⟩ := addM_spec m fs fw (by linarith only [a, hw, h1, h64])
  have b := weakenM (by rw [vh]; exact roundAtM_err m _ : |val (ExecFloat.Binary.add s w m) - (val s + val w)| ≤ _)
  have c := abs_le_of_sub b
  refine (subM_exact m fs fh ?_ ?_).2
  · have := abs_sub (val s) (val (ExecFloat.Binary.add s w m))
    linarith only [this, c, a, hw, h1, h64]
  · rw [vh]
    refine f2s_first_onGrid m (onGrid_val fs) (onGrid_val fw) hw (le_trans ?_ h0)
    exact (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-1000 : ℤ) ≤ -62)).trans (by norm_num)

/-- A factor for `peM_spec`. -/
private theorem low484 {x : ℝ} (h : 1 / 2 ^ 402 ≤ |x|) : (2 : ℝ) ^ (-484 : ℤ) ≤ |x| :=
  (zpow_le_zpow_right₀ (by norm_num) (by norm_num : (-484 : ℤ) ≤ -402)).trans (le_trans (by norm_num) h)

set_option maxHeartbeats 1000000 in
/-- **The kernel on a row, in any mode**, for `s = sin(K·π/128 + r)` and the reduced argument `rh + rl ≈ r`. -/
theorem midRow_near (m : Mode) (f : Bool) {sh sl ch cl : Binary64} {K : ℤ} {rh rl : Binary64} {r s : ℝ}
    (hR : AhRow sh sl ch cl (Real.sin (K * Real.pi / 128)) (Real.cos (K * Real.pi / 128))) (frh : Fin64 rh) (frl : Fin64 rl)
    (hs : s = Real.sin (K * Real.pi / 128 + r)) (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hh : |val rh| ≤ 1 / 80) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hred : |val rh + val rl - r| ≤ 8 / 2 ^ 69 * |s|) (hL : |val rl| ≤ 1 / 2 ^ 15 * |s|)
    (hLr : |val rl| ≤ 4 * (1 / 4503599627370496) * |r| + 1 / 2 ^ 74) (hs1 : 1 / 2 ^ 61 ≤ |s|) :
    Fin64 (midRow m f sh sl ch cl rh rl).1 ∧ Fin64 (midRow m f sh sl ch cl rh rl).2 ∧
      |val (midRow m f sh sl ch cl rh rl).1 + val (midRow m f sh sl ch cl rh rl).2 - s| ≤ 70 / 2 ^ 69 * |s| ∧
      |val (midRow m f sh sl ch cl rh rl).2| ≤ 1 / 4000 * |s| := by
  have hσ2 : |s| ≤ 1 := by rw [hs]; exact Real.abs_sin_le_one _
  have hge := qk_sin_ge K hr
  rw [← hs] at hge
  have hσ0 := abs_nonneg s
  have hL0 := abs_nonneg (val rl)
  have hr81 : |r| ≤ 12285 / 1000000 := hr.trans (by linarith only [Real.pi_lt_d4])
  have hr1 : |r| ≤ 102 / 100 * |s| := by linarith only [hge, hσ0]
  obtain ⟨f0, f1, f2, f3, hSH1, hSL, hsh0, hCH, hCL, hch0, tS, tC⟩ := hR
  have hC1 := Real.abs_cos_le_one (K * Real.pi / 128)
  have hS : |Real.sin (K * Real.pi / 128)| ≤ 2011 / 1000 * |s| := by
    have h1 := Real.abs_sin_sub_sin_le (K * Real.pi / 128) (K * Real.pi / 128 + r)
    rw [show K * Real.pi / 128 - (K * Real.pi / 128 + r) = -r by ring, abs_neg, ← hs] at h1
    have h2 := abs_sub_abs_le_abs_sub (Real.sin (K * Real.pi / 128)) s
    linarith only [h1, h2, hge, hσ0]
  have hsS : |Real.sin (K * Real.pi / 128) * Real.cos r + Real.cos (K * Real.pi / 128) * Real.sin r| = |s| := by
    rw [hs, Real.sin_add]
  have hsr := Real.abs_sin_sub_sin_le (K * Real.pi / 128 + (val rh + val rl)) (K * Real.pi / 128 + r)
  rw [← hs, show K * Real.pi / 128 + (val rh + val rl) - (K * Real.pi / 128 + r) = val rh + val rl - r by ring,
    Real.sin_add] at hsr
  generalize Real.sin (K * Real.pi / 128) = S at *
  generalize Real.cos (K * Real.pi / 128) = C at *
  generalize |s| = σ at *
  have hLt : |val rl| ≤ 1 / 2 ^ 55 := by linarith only [hLr, hr81]
  have hρr := abs_le_of_sub hred
  have hHr : |val rh| ≤ |r| + 8 / 2 ^ 69 * σ + |val rl| := by
    have := abs_sub (val rh + val rl) (val rl); rw [add_sub_cancel_right] at this; linarith only [this, hρr]
  have hH : |val rh| ≤ 123 / 10000 := by linarith only [hHr, hr81, hLt, hσ2]
  have hHs : |val rh| ≤ 1011 / 1000 * σ := by linarith only [hHr, hge, hL, hσ0]
  have hSH : |val sh| ≤ 2012 / 1000 * σ := by
    have a := abs_le_of_sub tS
    have b : |val sh| ≤ |val sh + val sl| + |val sl| := by
      have := abs_sub (val sh + val sl) (val sl); rwa [add_sub_cancel_right] at this
    linarith only [a, b, hSL, hS, hSH1, hσ0, hs1, abs_nonneg (val sh)]
  have h0X := mul_self_nonneg (val rh)
  have h1X : val rh * val rh ≤ 1 / 6561 := by
    rw [← abs_mul_abs_self]
    exact (mul_le_mul hH hH (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have hXb : |val rh * val rh| ≤ 1 / 6561 := by rwa [abs_of_nonneg h0X]
  have one : (1 : ℝ) ≤ 2 ^ (500 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  have brh : |val rh| ≤ 1 := hh.trans (by norm_num)
  have bsl : |val sl| ≤ 1 := by linarith only [hSL, hSH1]
  have bcl : |val cl| ≤ 1 := hCL.trans (by norm_num)
  have brl : |val rl| ≤ 1 := hLt.trans (by norm_num)
  obtain ⟨-, -, -, -, ⟨fNH, vNH⟩⟩ := d1PHF_consts
  obtain ⟨⟨fC4, vC4⟩, ⟨fC6, vC6⟩⟩ := qk_coeffs
  replace vNH : val (ExecFloat.Binary.ofNatBits wNH : Binary64) = -1 / 2 := by rw [vNH]; norm_num
  have bN : |val (ExecFloat.Binary.ofNatBits wNH : Binary64)| ≤ 1 := by rw [vNH]; norm_num
  have b4 : |val (ExecFloat.Binary.ofNatBits wqC4 : Binary64)| ≤ 1 := by
    rw [vC4]; unfold qkC4; push_cast; norm_num [abs_le]
  have b6 : |val (ExecFloat.Binary.ofNatBits wqC6 : Binary64)| ≤ 1 := by
    rw [vC6]; unfold qkC6; push_cast; norm_num [abs_le]
  unfold midRow
  dsimp only
  -- `z = rh²` with its error
  obtain ⟨fz, ez', bz⟩ := rm_mul m frh frh brh brh (by norm_num)
  have hz484 : val (ExecFloat.Binary.mul rh rh m) = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val (ExecFloat.Binary.mul rh rh m)| := by
    rcases hrh0 with h | h
    · left
      have e := (mulM_spec m frh frh (hXb.trans (le_trans (by norm_num) two64_le))).2
      rw [e, h, mul_zero, roundAtM_of_onGrid m onGrid_zero]
    · right
      refine low484 ?_
      have a : 1 / 2 ^ 400 ≤ |val rh * val rh| := by
        rw [abs_mul]; exact le_trans (by norm_num) (mul_le_mul h h (by positivity) (abs_nonneg _))
      have b := abs_sub_abs_le_abs_sub (val rh * val rh) (val (ExecFloat.Binary.mul rh rh m))
      rw [abs_sub_comm] at b
      have c : 2 * η ≤ 1 / 2 ^ 410 := by unfold η; norm_num
      rw [u_eq] at ez'
      linarith only [a, b, c, ez', abs_nonneg (val rh * val rh)]
  have ez := weakenM ez'
  obtain ⟨-, fze, vze⟩ := peM_spec m f frh frh (hrh0.imp_right fun h => low484 (le_trans (by norm_num) h)) (brh.trans one)
    (hrh0.imp_right fun h => low484 (le_trans (by norm_num) h)) (brh.trans one)
  generalize hzd : ExecFloat.Binary.mul rh rh m = z at *
  have hzb := abs_le_of_sub ez
  have bz1 : |val z| ≤ 1 := by linarith only [hzb, hXb]
  have bze : |val (peM m f rh rh z)| ≤ 1 := by
    rw [vze, abs_sub_comm]; linarith only [ez, hXb]
  obtain ⟨fnz, enz, bnz⟩ := rm_mul m fNH fz bN bz1 (by norm_num)
  rw [vNH] at enz
  generalize ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wNH) z m = nz at *
  -- the tails of the argument and of the table
  obtain ⟨fL1, eL1, bL1⟩ := maM_weak m f fnz frl frl bnz brl brl (by norm_num)
  obtain ⟨fsl1, esl1, bsl1⟩ := maM_weak m f fnz f1 f1 bnz bsl bsl (by norm_num)
  have dnz : |val nz - -1 / 2 * (val rh * val rh)| ≤ 1 / 2 ^ 60 := by
    have a := weakenM enz
    have b : |-1 / 2 * val z| = 1 / 2 * |val z| := by rw [abs_mul]; norm_num
    have c : |-1 / 2 * (val z - val rh * val rh)| = 1 / 2 * |val z - val rh * val rh| := by rw [abs_mul]; norm_num
    rw [show val nz - -1 / 2 * (val rh * val rh) = (val nz - -1 / 2 * val z) + -1 / 2 * (val z - val rh * val rh) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [b] at a; rw [c]
    linarith only [a, ez, hXb, hzb]
  have bL1' : |val (maM m f nz rl rl) - val rl * (1 - val rh * val rh / 2)| ≤
      102 / 100 * (1 / 4503599627370496) * |val rl| + 1 / 2 ^ 190 := by
    have a := abs_le_of_sub dnz
    have b : |-1 / 2 * (val rh * val rh)| = 1 / 2 * |val rh * val rh| := by rw [abs_mul]; norm_num
    rw [b] at a
    have c := pm (show |val nz| ≤ 1 / 10000 by linarith only [a, hXb]) (le_refl |val rl|)
    have d := pm dnz (le_refl |val rl|)
    have e := abs_add_le (val nz * val rl) (val rl)
    rw [show val (maM m f nz rl rl) - val rl * (1 - val rh * val rh / 2) =
      (val (maM m f nz rl rl) - (val nz * val rl + val rl)) + (val nz - -1 / 2 * (val rh * val rh)) * val rl by ring]
    refine (abs_add_le _ _).trans ?_
    linarith only [eL1, c, d, e, hL0]
  generalize maM m f nz rl rl = L1 at *
  generalize hsl : maM m f nz sl sl = sl1 at *
  -- the polynomials
  have hL1 : |val L1| ≤ 1 := by
    have a := abs_le_of_sub bL1'
    have b : |val rl * (1 - val rh * val rh / 2)| ≤ |val rl| * 1 := by
      rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ hL0
      rw [abs_le]; constructor <;> linarith only [h0X, h1X]
    linarith only [a, b, hLt, hL0]
  obtain ⟨fv, -, -, -, v1, v2⟩ := ahPoly_spec m f frh fL1 (hH.trans (by norm_num)) hL1
  generalize (anPoly m f rh L1).1 = v at *
  have bv : |val v| ≤ 2 := by
    have := mul_le_mul hH h1X h0X (by norm_num)
    linarith only [v2, this, hL1, abs_nonneg (val L1)]
  obtain ⟨fz4, ez4, bz4⟩ := rm_mul m fz fz bz1 bz1 (by norm_num)
  obtain ⟨fq1, eq1, bq1⟩ := maM_weak m f fz fC6 fC4 bz1 b6 b4 (by norm_num)
  obtain ⟨fq, eq, bq⟩ := rm_mul m fz4 fq1 bz4 bq1 (by norm_num)
  rw [vC4, vC6] at eq1
  obtain ⟨q1, q2⟩ := mid_q rfl h1X ez (weakenM ez4) eq1 (weakenM eq)
  generalize ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m)
    (maM m f z (ExecFloat.Binary.ofNatBits wqC6) (ExecFloat.Binary.ofNatBits wqC4)) m = q at *
  -- the leading sum
  obtain ⟨⟨fpe, hpe⟩, hd⟩ := an_eft m f f0 f2 frh hSH1 hCH hh hch0 hrh0 hsh0
  obtain ⟨fp, ep, bp⟩ := rm_mul m f2 frh hCH brh (by norm_num)
  generalize ExecFloat.Binary.mul ch rh m = p at *
  generalize peM m f ch rh p = pe at *
  obtain ⟨fs0, es0, bs0⟩ := rm_add m f0 fp hSH1 bp (by norm_num)
  have bpe : |val pe| ≤ 4 := by
    rw [hpe]; exact (abs_sub _ _).trans ((add_le_add (pm hCH brh) bp).trans (by norm_num))
  obtain ⟨fd, -⟩ := subM_spec m f0 fs0
    (((abs_sub _ _).trans (add_le_add hSH1 bs0)).trans (le_trans (by norm_num) two64_le))
  generalize ExecFloat.Binary.add sh p m = s0 at *
  generalize ExecFloat.Binary.sub sh s0 m = d at *
  have bd : |val d| ≤ 10 := by rw [hd]; exact ((abs_sub _ _).trans (add_le_add hSH1 bs0)).trans (by norm_num)
  obtain ⟨fhe, ehe, bhe⟩ := rm_add m fd fp bd bp (by norm_num)
  rw [hd, show val sh - val s0 + val p = val sh + val p - val s0 by ring] at ehe
  obtain ⟨fa1, ea1, ba1⟩ := rm_add m fhe fsl1 bhe bsl1 (by norm_num)
  obtain ⟨fa2, ea2, ba2⟩ := maM_weak m f f3 frh fpe bcl brh bpe (by norm_num)
  obtain ⟨fa3, ea3, ba3⟩ := rm_add m fa1 fa2 ba1 ba2 (by norm_num)
  have hz60 : |val z - val rh * val rh| ≤ 1 / 2 ^ 60 := by linarith only [ez, hXb]
  obtain ⟨r1, r2, r3⟩ := mid_lo1 hσ0 hSH hSL hCH hCL hHs hXb hz60 (weakenM ep) hpe (weakenM es0) (weakenM ehe) (weakenM enz)
    esl1 (weakenM ea1) ea2 (weakenM ea3)
  generalize ExecFloat.Binary.add (ExecFloat.Binary.add (ExecFloat.Binary.add d p m) sl1 m) (maM m f cl rh pe) m = a3 at *
  -- the quadratic term
  have hSh2 : |-1 / 2 * val sh| ≤ 1 := by rw [abs_mul]; norm_num; linarith only [hSH1]
  obtain ⟨fhs, vhs⟩ := mulM_spec m fNH f0 (by rw [vNH]; exact hSh2.trans (le_trans (by norm_num) two64_le))
  rw [vNH, roundAtM_of_onGrid m (onGrid_half (onGrid_val f0) hsh0)] at vhs
  generalize ExecFloat.Binary.mul (ExecFloat.Binary.ofNatBits wNH) sh m = hs' at *
  have bhs : |val hs'| ≤ 1 := by rw [vhs]; exact hSh2
  have hhs0 : val hs' = 0 ∨ (2 : ℝ) ^ (-484 : ℤ) ≤ |val hs'| := by
    rw [vhs]
    rcases hsh0 with h | h
    · left; rw [h, mul_zero]
    · right; refine low484 ?_; rw [abs_mul]; norm_num; linarith only [h]
  obtain ⟨fw, fwe, vwe⟩ := peM_spec m f fhs fz hhs0 (bhs.trans one) hz484 (bz1.trans one)
  obtain ⟨-, ew, bw⟩ := rm_mul m fhs fz bhs bz1 (by norm_num)
  generalize ExecFloat.Binary.mul hs' z m = w at *
  have bwe : |val (peM m f hs' z w)| ≤ 4 := by
    rw [vwe]; exact (abs_sub _ _).trans ((add_le_add (pm bhs bz1) bw).trans (by norm_num))
  generalize peM m f hs' z w = we at *
  have bws : |val w| ≤ 1 / 1000 * σ := by
    have a := abs_le_of_sub (weakenM ew)
    have b : |val hs' * val z| ≤ 1006 / 1000 * σ * (1 / 6000) := by
      refine pm ?_ (by linarith only [hzb, hXb])
      rw [vhs, abs_mul, show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]; linarith only [hSH]
    linarith only [a, b, hσ0, hs1]
  have big : 9 / 10 * σ ≤ |val s0| := by
    have a := abs_le_of_sub (weakenM ep)
    have b := pm hCH hHs
    have c := abs_add_le (val sh) (val p)
    refine mid_big (SH := val sh) (CH := val ch) (H := val rh) (p := val p) hσ0 hsS hC1 hS ?_ ?_ hr1 (hr81.trans (by norm_num)) hHs ?_ ?_ ?_
    · rw [show val sh - S = (val sh + val sl - S) - val sl by ring]
      refine (abs_sub _ _).trans ?_; linarith only [tS, hSL, hSH, hS, hσ0]
    · rw [show val ch - C = (val ch + val cl - C) - val cl by ring]
      exact (abs_sub _ _).trans ((add_le_add tC hCL).trans (by norm_num))
    · rw [show val rh - r = (val rh + val rl - r) - val rl by ring]
      refine (abs_sub _ _).trans ?_; linarith only [hred, hL, hσ0]
    · have := weakenM ep; linarith only [this, b, hs1]
    · have := weakenM es0; linarith only [this, a, b, c, hSH, hs1]
  have hd2 := mid_f2s m fs0 fw (by linarith only [big, bws, hσ0]) (by linarith only [big, hs1]) (bs0.trans (by norm_num))
  obtain ⟨fh, eh, bh⟩ := rm_add m fs0 fw bs0 bw (by norm_num)
  obtain ⟨fd2, -⟩ := subM_spec m fs0 fh
    (((abs_sub _ _).trans (add_le_add bs0 bh)).trans (le_trans (by norm_num) two64_le))
  generalize ExecFloat.Binary.add s0 w m = h at *
  generalize ExecFloat.Binary.sub s0 h m = d2 at *
  have bd2 : |val d2| ≤ 40 := by rw [hd2]; exact ((abs_sub _ _).trans (add_le_add bs0 bh)).trans (by norm_num)
  obtain ⟨fl1, el1, bl1⟩ := rm_add m fd2 fw bd2 bw (by norm_num)
  rw [hd2] at el1
  obtain ⟨fL2, eL2, bL2⟩ := rm_add m frl frl brl brl (by norm_num)
  obtain ⟨fzt, ezt, bzt⟩ := maM_weak m f frh fL2 fze brh bL2 bze (by norm_num)
  obtain ⟨ftc, etc, btc⟩ := maM_weak m f fhs fzt fwe bhs bzt bwe (by norm_num)
  obtain ⟨fa4, ea4, ba4⟩ := rm_add m fl1 ftc bl1 btc (by norm_num)
  obtain ⟨u1, u2⟩ := mid_lo2 hσ0 hSH hH (hLt.trans (by norm_num)) rfl hXb ez vze (weakenM eL2) ezt vhs (weakenM ew) vwe r3 (weakenM eh)
    (weakenM el1) etc (weakenM ea4)
  generalize ExecFloat.Binary.add (ExecFloat.Binary.add d2 w m)
    (maM m f hs' (maM m f rh (ExecFloat.Binary.add rl rl m) (peM m f rh rh z)) we) m = a4 at *
  -- the sum
  obtain ⟨flo, elo, blo⟩ := rm_add m fa3 fa4 ba3 ba4 (by norm_num)
  obtain ⟨fm, em, bm⟩ := maM_weak m f f0 fq flo hSH1 bq blo (by norm_num)
  obtain ⟨fl, el, -⟩ := maM_weak m f f2 fv fm hCH bv bm (by norm_num)
  obtain ⟨g1, g2⟩ := mid_sum hσ0 hs1 hS hSH hCH hSL hCL tS tC hHs hH (hLt.trans (by norm_num)) hL rfl bL1' r1 u1 r2 u2
    (weakenM elo) q1 q2 v1 v2 em el
  have t := mid_turn hC1 rfl hσ0 hS hHs hH (hLt.trans (by norm_num)) hL hr1 hLr
  refine ⟨fh, fl, ?_, g2.trans (by linarith only [hσ0])⟩
  refine le_trans (le_of_eq (congrArg abs ?_)) (((abs_add_three _ _ _).trans
    (add_le_add (add_le_add g1 t) (hsr.trans hred))).trans ?_)
  · ring
  · linarith only [hσ0]

/-- **The kernel at its row.** -/
theorem midKer_near {T : D1Tab} (hok : T.ok = true) (hcr : d1TabCR T.qs Mathri.Sin.F64.CR.AccTableData.c64T = true) (m : Mode)
    (f : Bool) {i : BitVec 32} {K : ℤ} {rh rl : Binary64} {r s : ℝ} (hi : (i.toNat : ℤ) % 256 = K % 256) (frh : Fin64 rh)
    (frl : Fin64 rl) (hs : s = Real.sin (K * Real.pi / 128 + r)) (hr : |r| ≤ Real.pi / 256 * (1 + 1 / 2 ^ 10))
    (hh : |val rh| ≤ 1 / 80) (hrh0 : val rh = 0 ∨ 1 / 2 ^ 200 ≤ |val rh|)
    (hred : |val rh + val rl - r| ≤ 8 / 2 ^ 69 * |s|) (hL : |val rl| ≤ 1 / 2 ^ 15 * |s|)
    (hLr : |val rl| ≤ 4 * (1 / 4503599627370496) * |r| + 1 / 2 ^ 74) (hs1 : 1 / 2 ^ 61 ≤ |s|) :
    Fin64 (midKer T.ws m f i rh rl).1 ∧ Fin64 (midKer T.ws m f i rh rl).2 ∧
      |val (midKer T.ws m f i rh rl).1 + val (midKer T.ws m f i rh rl).2 - s| ≤ 70 / 2 ^ 69 * |s| ∧
      |val (midKer T.ws m f i rh rl).2| ≤ 1 / 4000 * |s| :=
  midRow_near m f (ah_row hok hcr hi) frh frl hs hr hh hrh0 hred hL hLr hs1

end Mathri.Sin
