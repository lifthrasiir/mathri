/-
The small path of the correctly rounded binary64 `2^x - 1` on `2^-53 ≤ |x| < 23/256`
(`smCRF_spec`): Ziv's test on `smP` either calls the accurate path or gives `RN(2^x - 1)`.

`zh = RN(x·C1)` is in `[2^-54, 1/16)`, where `expm1`'s polynomial path keeps its promise
(`Mathri.Expm1.emPolyP_spec`); `lo = x·C1 - zh` exactly, and `zh + RN(RN(x·C1L) + lo)` is within
`2^-105·|x|` of `x·log 2` (`C1 + C1L` within `2^-110` of `log 2`). Then `2^x - 1 = e^zh·e^d - 1` with
`d = x·log 2 - zh`, and `Mathri.Exp2m1.sm_core` bounds the rest.
-/
module

public import Mathri.Exp2m1.F64.CR.Fn
public import Mathri.Exp2m1.F64.CR.Ziv
import Mathri.Exp2m1.F64.CR.SmallCore
import Mathri.Expm1.F64.PolyPath
import Mathri.Expm1.F64.IN.Poly
public import Mathri.Expm1.F64.Poly
import Mathri.Expm1.F64.Horner
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Abs
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2m1

open Mathri.F64 Mathri.Expm1 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `RN(log 2 - C1)`. -/
def qL2L : ℚ := 7525737178955839 / 324518553658426726783156020576256

set_option maxRecDepth 10000 in
theorem vL2L : Fin64 (d64 wL2L) ∧ val (d64 wL2L) = qL2L := of_decodes (by decide +kernel)

set_option maxRecDepth 10000 in
theorem vK2 : Fin64 (d64 wK2) ∧ val (d64 wK2) = 2 + 1 / 2 ^ 46 := by
  have := of_decodes (w := wK2) (q := 2 + 1 / 2 ^ 46) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

set_option maxRecDepth 10000 in
theorem vK100 : Fin64 (d64 wK100) ∧ val (d64 wK100) = 1 / 2 ^ 100 := by
  have := of_decodes (w := wK100) (q := 1 / 2 ^ 100) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-- `C1 + C1L` against `log 2`. -/
theorem c1_l2l : |(qC1 : ℝ) + qL2L - Real.log 2| ≤ 1 / 2 ^ 110 := by
  obtain ⟨h1, h2⟩ := Mathri.Real.ln2_256
  rw [abs_le]
  unfold qC1 qL2L Mathri.Real.ln2N256 at *
  push_cast at *
  constructor <;> linarith only [h1, h2]

private theorem re_of {r z : ℝ} (h : |r - z| ≤ u * |z| + η) : RE r z := weaken_η h

/-- What the small path's pair and width `(s, l, w)` keep: `s + l` within `B` of `2^x - 1`, `w` the
width of Ziv's test for it, and the bounds the interval version's step needs (`B ≤ 2^-58·|x|`,
`|l| ≤ |x|/16`). -/
def SmOK (x : Binary64) (p : Binary64 × Binary64 × Binary64) : Prop :=
  Fin64 p.1 ∧ Fin64 p.2.1 ∧ Fin64 p.2.2 ∧ ∃ B : ℝ,
    |val p.1 + val p.2.1 - ((2 : ℝ) ^ val x - 1)| ≤ B ∧
    B + (|val p.2.1| + val p.2.2) / 2 ^ 53 + 1 / 2 ^ 200 ≤ val p.2.2 ∧ 0 ≤ val p.2.2 ∧
    val p.2.2 ≤ 4 ∧ |val p.2.1| ≤ 2 ∧ |val p.1| ≤ 1 ∧ B ≤ |val x| / 2 ^ 58 ∧ |val p.2.1| ≤ |val x| / 16

set_option maxHeartbeats 1000000 in
/-- **The small path's pair**: `smP` keeps `SmOK`. -/
theorem smP_spec {hor : Binary64 → Binary64} {lo : Binary64 → Binary64 → Binary64 → Binary64}
    (hH : HorGood hor) (hL : LoGood lo) {x : Binary64} (hx : Fin64 x)
    (ha0 : 1 / 2 ^ 53 ≤ |val x|) (ha1 : |val x| < 23 / 256) : SmOK x (smP hor lo x) := by
  unfold SmOK smP
  dsimp only
  set a := |val x| with had
  set X := val x with hXd
  have hapos : 0 < a := lt_of_lt_of_le (by norm_num) ha0
  have h200 : (1 : ℝ) / 2 ^ 200 ≤ a / 2 ^ 147 := by
    have : (1 : ℝ) / 2 ^ 200 = 1 / 2 ^ 53 / 2 ^ 147 := by norm_num
    rw [this]; exact div_le_div_of_nonneg_right ha0 (by norm_num)
  obtain ⟨fC, vC⟩ := vC1
  have hC : (6931 / 10000 : ℝ) ≤ qC1 ∧ (qC1 : ℝ) ≤ 6932 / 10000 := by
    unfold qC1; push_cast; constructor <;> norm_num
  have aC : |val (d64 wC1)| ≤ 7 / 10 := by
    rw [show d64 wC1 = f64w wC1 from rfl, vC, abs_of_pos (by linarith only [hC.1])]
    linarith only [hC.2]
  -- `zh = RN(x·C1)`
  obtain ⟨fz, ez, -⟩ := rn_mul hx fC (le_of_eq had.symm) aC (by nlinarith only [ha1, hapos])
  have vC' : val (d64 wC1) = qC1 := vC
  rw [vC'] at ez
  set zh := x * d64 wC1 with hzhd
  have aXC : |X * qC1| = a * qC1 := by
    rw [abs_mul, ← had, abs_of_pos (by linarith only [hC.1] : (0 : ℝ) < qC1)]
  have ez' := weaken_η ez
  rw [aXC] at ez'
  have bz := abs_le.1 ez'
  have az : |val zh| ≤ a * (6932 / 10000) * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val zh) (X * qC1)
    rw [aXC] at this
    nlinarith only [this, ez', hC.2, hapos]
  have az0 : a * (69 / 100) ≤ |val zh| := by
    have := abs_sub_abs_le_abs_sub (X * qC1) (val zh)
    rw [aXC, abs_sub_comm] at this
    nlinarith only [this, ez', hC.1, hapos, h200]
  have az1 : |val zh| < 1 / 16 := by nlinarith only [az, ha1, hapos]
  have az2 : 1 / 2 ^ 54 ≤ |val zh| := by linarith only [az0, ha0]
  -- `lo = x·C1 - zh`
  obtain ⟨flo, vlo⟩ := hL x (d64 wC1) hx fC (by linarith only [ha0]) (by linarith only [ha1])
    (by rw [vC', abs_of_pos (by linarith only [hC.1])]; linarith only [hC.1])
    (by rw [vC', abs_of_pos (by linarith only [hC.1])]; linarith only [hC.2])
  rw [vC'] at vlo
  -- `p1 = RN(x·C1L)`, `zl = RN(p1 + lo)`
  obtain ⟨fL2, vL2⟩ := vL2L
  have hqL : (0 : ℝ) < qL2L ∧ (qL2L : ℝ) ≤ 1 / 2 ^ 55 := by
    unfold qL2L; push_cast; constructor <;> norm_num
  obtain ⟨fp1, ep1, -⟩ := rn_mul hx fL2 (le_of_eq had.symm)
    (show |val (d64 wL2L)| ≤ 1 by rw [vL2, abs_of_pos hqL.1]; linarith only [hqL.2])
    (by nlinarith only [ha1, hapos])
  rw [vL2] at ep1
  have aXL : |X * qL2L| ≤ a * (1 / 2 ^ 55) := by
    rw [abs_mul, ← had, abs_of_pos hqL.1]; exact mul_le_mul_of_nonneg_left hqL.2 hapos.le
  have ep1' := weaken_η ep1
  have ap1 : |val (x * d64 wL2L)| ≤ a / 2 ^ 55 * (1 + 1 / 2 ^ 53) + 1 / 2 ^ 200 := by
    have := abs_sub_abs_le_abs_sub (val (x * d64 wL2L)) (X * qL2L)
    linarith only [this, ep1', aXL]
  have alo : |val (lo x (d64 wC1) zh)| ≤ a / 2 ^ 53 := by
    rw [vlo, abs_sub_comm]
    have := mul_le_mul_of_nonneg_left hC.2 hapos.le
    linarith only [ez', this, hapos, h200]
  obtain ⟨fzl, ezl, -⟩ := rn_add fp1 flo (A := 1) (B := 1) (by linarith only [ap1, hapos, ha1, h200])
    (by linarith only [alo, hapos, ha1]) (by norm_num)
  have ezl' := weaken_η ezl
  set zl := x * d64 wL2L + lo x (d64 wC1) zh with hzld
  have apl : |val (x * d64 wL2L) + val (lo x (d64 wC1) zh)| ≤ a / 2 ^ 53 * (13 / 10) := by
    have := abs_add_le (val (x * d64 wL2L)) (val (lo x (d64 wC1) zh))
    linarith only [this, ap1, alo, hapos, h200]
  have azl : |val zl| ≤ a / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub (val zl) (val (x * d64 wL2L) + val (lo x (d64 wC1) zh))
    linarith only [this, ezl', apl, hapos, h200]
  -- `zh + zl` against `x·log 2`
  have hcl := c1_l2l
  have hZ : |Real.log 2 * X - val zh - val zl| ≤ a / 2 ^ 105 := by
    have e : Real.log 2 * X - val zh - val zl =
        -(val zl - (val (x * d64 wL2L) + val (lo x (d64 wC1) zh))) - (val (x * d64 wL2L) - X * qL2L) -
          X * (qC1 + qL2L - Real.log 2) := by rw [vlo]; ring
    rw [e]
    have t1 : |X * (qC1 + qL2L - Real.log 2)| ≤ a * (1 / 2 ^ 110) := by
      rw [abs_mul, ← had]; exact mul_le_mul_of_nonneg_left hcl hapos.le
    have := abs_sub (-(val zl - (val (x * d64 wL2L) + val (lo x (d64 wC1) zh))) -
      (val (x * d64 wL2L) - X * qL2L)) (X * (qC1 + qL2L - Real.log 2))
    have := abs_sub (-(val zl - (val (x * d64 wL2L) + val (lo x (d64 wC1) zh))))
      (val (x * d64 wL2L) - X * qL2L)
    rw [abs_neg] at this
    linarith only [‹|-(val zl - _) - _ - _| ≤ _›, this, ezl', ep1', t1, apl, aXL, hapos, h200]
  -- `expm1`'s polynomial path on `zh`
  obtain ⟨fs, fl0, fw0, hP, hW, hw0, hw01, hl01, hs1⟩ := emPolyP_spec hH hL fz az2 az1
  set p := emPolyP hor lo zh with hpd
  have hD0 : 0 ≤ emPolyD |val zh| := by unfold emPolyD; positivity
  have hD1 : emPolyD |val zh| ≤ 1 / 2 ^ 60 := by
    unfold emPolyD
    have h3 : |val zh| ^ 3 ≤ (1 / 16) ^ 3 := pow_le_pow_left₀ (abs_nonneg _) az1.le 3
    nlinarith only [h3, az1, abs_nonneg (val zh)]
  have hE0 : |Real.exp (val zh) - 1| ≤ 1 / 15 := by
    have h := Real.abs_exp_sub_one_sub_id_le (x := val zh) (by linarith only [az1])
    have := abs_sub_abs_le_abs_sub (Real.exp (val zh) - 1) (val zh)
    have : val zh ^ 2 ≤ 1 / 256 := by
      rw [← sq_abs]; nlinarith only [az1, abs_nonneg (val zh)]
    linarith only [h, ‹|Real.exp (val zh) - 1| - |val zh| ≤ _›, az1, this]
  -- `q`, `m`, `c`, `l`
  obtain ⟨fq, eq, -⟩ := rn_add fs fl0 (A := 1) (B := 1) hs1 hl01 (by norm_num)
  have aq : |val (p.1 + p.2.1)| ≤ 1 := by
    have := re_abs (weaken_η eq)
    have := abs_add_le (val p.1) (val p.2.1)
    nlinarith only [‹|val (p.1 + p.2.1)| ≤ _›, this, hP, hD1, hE0, abs_nonneg (val p.1 + val p.2.1),
      abs_sub_abs_le_abs_sub (val p.1 + val p.2.1) (Real.exp (val zh) - 1)]
  obtain ⟨fm, em, -⟩ := rn_mul fzl fq (A := 1) (B := 1) (by linarith only [azl, ha1, hapos]) aq
    (by norm_num)
  have azq : |val zl * val (p.1 + p.2.1)| ≤ a / 2 ^ 52 := by
    rw [abs_mul]
    have := mul_le_mul azl aq (abs_nonneg _) (by positivity)
    linarith only [this]
  have am' : |val (zl * (p.1 + p.2.1))| ≤ a / 2 ^ 51 := by
    have := re_abs (weaken_η em)
    linarith only [this, azq, hapos, h200]
  have am : |val (zl * (p.1 + p.2.1))| ≤ 1 := by linarith only [am', ha1, hapos]
  obtain ⟨fc, ec, -⟩ := rn_add fzl fm (A := 1) (B := 1) (by linarith only [azl, ha1, hapos]) am
    (by norm_num)
  have ac : |val (zl + zl * (p.1 + p.2.1))| ≤ 1 := by
    have h1 := re_abs (weaken_η ec)
    have h2 := abs_add_le (val zl) (val (zl * (p.1 + p.2.1)))
    linarith only [h1, h2, am', azl, ha1, hapos, h200]
  obtain ⟨fl, el, -⟩ := rn_add fl0 fc (A := 1) (B := 1) hl01 ac (by norm_num)
  -- the width
  obtain ⟨fK2, vK2'⟩ := vK2
  obtain ⟨fwK, ewK, -⟩ := rn_mul fw0 fK2 (A := 1) (B := 3)
    (by rw [abs_of_nonneg hw0]; exact hw01) (by rw [vK2', abs_of_pos (by norm_num)]; norm_num)
    (by norm_num)
  rw [vK2'] at ewK
  obtain ⟨fK100, vK100'⟩ := vK100
  have fA : Fin64 (emAbs zh) := by rw [emAbs_eq]; exact abs_fin fz
  have vA : val (emAbs zh) = |val zh| := by rw [emAbs_eq]; exact val_abs fz
  obtain ⟨fwk, ewk, -⟩ := rn_mul fA fK100 (A := 1) (B := 1)
    (by rw [vA, abs_abs]; linarith only [az1]) (by rw [vK100', abs_of_pos (by norm_num)]; norm_num)
    (by norm_num)
  rw [vA, vK100'] at ewk
  have awK : |val (p.2.2 * d64 wK2)| ≤ 3 := by
    have := re_abs (weaken_η ewK)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ val p.2.2 * (2 + 1 / 2 ^ 46))] at this
    nlinarith only [this, hw01, hw0]
  have awk : |val (emAbs zh * d64 wK100)| ≤ 1 := by
    have := re_abs (weaken_η ewk)
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ |val zh| * (1 / 2 ^ 100))] at this
    nlinarith only [this, az1, abs_nonneg (val zh)]
  obtain ⟨fw, ew, -⟩ := rn_add fwK fwk (A := 3) (B := 1) awK awk (by norm_num)
  -- the core
  obtain ⟨k1, k2, k3, k4, k5⟩ := sm_core (a := a) (z := val zh) (d := Real.log 2 * X - val zh)
    (zl := val zl) (E0 := Real.exp (val zh) - 1) (s := val p.1) (l0 := val p.2.1) (w0 := val p.2.2)
    (D0 := emPolyD |val zh|) (q := val (p.1 + p.2.1)) (m := val (zl * (p.1 + p.2.1)))
    (c := val (zl + zl * (p.1 + p.2.1))) (l := val (p.2.1 + (zl + zl * (p.1 + p.2.1))))
    (wK := val (p.2.2 * d64 wK2)) (wk := val (emAbs zh * d64 wK100))
    (w := val (p.2.2 * d64 wK2 + emAbs zh * d64 wK100))
    ha0 (by linarith only [ha1]) az0 az1.le azl (by rw [abs_sub_comm]; rw [show val zl -
      (Real.log 2 * X - val zh) = -(Real.log 2 * X - val zh - val zl) by ring, abs_neg]; exact hZ)
    hE0 hP hD0 hD1 hW hw01 hl01 (weaken_η eq) (weaken_η em) (weaken_η ec) (weaken_η el)
    (weaken_η ewK) (weaken_η ewk) (weaken_η ew)
  have hy : (2 : ℝ) ^ X - 1 = Real.exp (val zh) - 1 + (1 + (Real.exp (val zh) - 1)) *
      (Real.exp (Real.log 2 * X - val zh) - 1) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    have : Real.exp (Real.log 2 * X) = Real.exp (val zh) * Real.exp (Real.log 2 * X - val zh) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]; ring
  -- the bounds of the interval version
  have hwU := emPolyP_wUp (hor := hor) (lo := lo) fz az2 az1
  have hl0w : |val p.2.1| ≤ 2 ^ 53 * val p.2.2 := by
    have := abs_nonneg (val p.2.1); linarith only [hW, hD0, hw0]
  set z := |val zh| with hzd
  have hz0 : 0 ≤ z := abs_nonneg _
  have hz2 : z ^ 2 ≤ 1 / 256 := by nlinarith only [az1, hz0]
  have hz3 : z ^ 3 ≤ z / 256 := by
    have e : z ^ 3 = z * z ^ 2 := by ring
    rw [e]; nlinarith only [hz2, hz0]
  have hza : z ≤ a * (6933 / 10000) := by linarith only [az, hapos, h200]
  have hl0a : |val p.2.1| ≤ a / 45 := by linarith only [hl0w, hwU, hz3, hza, hz0]
  set c := val (zl + zl * (p.1 + p.2.1)) with hcd
  have hca : |c| ≤ a / 2 ^ 50 := by
    have := re_abs (weaken_η ec)
    have := abs_add_le (val zl) (val (zl * (p.1 + p.2.1)))
    linarith only [‹|c| ≤ _›, this, azl, am', hapos, h200]
  have hlc : |val p.2.1 + c| ≤ a / 45 + a / 2 ^ 50 := by
    have := abs_add_le (val p.2.1) c; linarith only [this, hl0a, hca]
  have hDz : emPolyD z ≤ a / 2 ^ 60 := by
    unfold emPolyD
    have : (1 : ℝ) / 2 ^ 190 ≤ a / 2 ^ 137 := by
      have : (1 : ℝ) / 2 ^ 190 = 1 / 2 ^ 53 / 2 ^ 137 := by norm_num
      rw [this]; exact div_le_div_of_nonneg_right ha0 (by norm_num)
    linarith only [hz3, hza, hz0, hapos, this]
  refine ⟨fs, fl, fw, _, by rw [hy]; exact k1, k2, k3, k4, k5, hs1, ?_, ?_⟩
  · have : |val p.2.1 + c| / 2 ^ 53 ≤ (a / 45 + a / 2 ^ 50) / 2 ^ 53 :=
      div_le_div_of_nonneg_right hlc (by positivity)
    linarith only [this, hDz, h200, hapos]
  · have := re_abs (weaken_η el)
    linarith only [this, hlc, hapos, h200]

set_option maxHeartbeats 400000 in
/-- **The small path**: the accurate path, or `RN(2^x - 1)`. -/
theorem smCRF_spec {hor : Binary64 → Binary64} {lo : Binary64 → Binary64 → Binary64 → Binary64}
    {acc : BitVec 64 → Binary64} (hH : HorGood hor) (hL : LoGood lo) {x : Binary64} (hx : Fin64 x)
    (ha0 : 1 / 2 ^ 53 ≤ |val x|) (ha1 : |val x| < 23 / 256) :
    smCRF hor lo acc x = acc (wordOf x) ∨
      (Fin64 (smCRF hor lo acc x) ∧
        val (smCRF hor lo acc x) = Model.roundAt fmt ((2 : ℝ) ^ (val x) - 1)) := by
  obtain ⟨fs, fl, fw, B, k1, k2, k3, k4, k5, hs1, -, -⟩ := smP_spec hH hL hx ha0 ha1
  unfold smCRF
  rcases emZiv4_spec (fin := id) (acc := acc) (u := wordOf x) (y := (2 : ℝ) ^ val x - 1) fs fl fw
    k1 k3 k4 (by linarith only [k5]) (by linarith only [hs1]) k2 with h | ⟨lb, g, v, e⟩
  · exact Or.inl h
  · right; rw [e]; exact ⟨g, v⟩

end Mathri.Exp2m1
