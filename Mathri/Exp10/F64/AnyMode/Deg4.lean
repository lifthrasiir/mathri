/-
The kernels of `mathri_exp10_p4` and `mathri_exp10_p49` with FMA in every rounding mode: that of `p1`, which
keeps the promise of `p4` (`deg4_spec`, `Mathri.Exp2.Deg4`), and Schraudolph's trick (`sch_spec`).
-/
module

public import Mathri.Exp2.F64.AnyMode.Deg4
public import Mathri.Exp2.F64.AnyMode.Shift
public import Mathri.Exp2.F64.CR.QuickData
public import Mathri.Exp10.F64.PnInst
public import Mathri.Exp10.F64.P49.Gen
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Mode
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.Real.Exp2
import Mathri.Exp10.Real

@[expose] public section

namespace Mathri.Exp10.F64.AnyMode.Deg4

open Mathri.IR Mathri.F64 Mathri.Exp10 Mathri.Exp2 Mathri.Exp2.Deg4 FloatLib.Floats

open Mathri.Exp (pnEIR)

/-- The kernel of `p1`. -/
def deg4 (name : String) : Fn1D :=
  ⟨name, pnEIR true false false true (pnTV true quickW10) Mathri.Exp2.F64.CR.QuickData.T512 (pnYIR true)⟩

private theorem deg4_runM (name : String) (m : Mode) (x : Binary64) :
    (deg4 name).runM m x =
      (let t := quickTF Mathri.Exp2.F64.CR.QuickData.T512 (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (sM m wQInv10 x)))
      let z := zM m wQInv10 wQL2H10 x
      let l := ExecFloat.Binary.fma z (d64 quickW10.wC1) (ExecFloat.Binary.mul (-(kM m wQInv10 x)) (d64 wQLp10) m) m
      ExecFloat.Binary.fma t (qM m quickW10 z l) t m) := by
  unfold deg4 pnEIR pnTailIR Mathri.Exp.pnLIR pnEndIR pnYIR Fn1D.runM
  simp only [Exp.evalM, Env.get]
  rw [pn_idx (quickTab_spec Mathri.Exp2.F64.CR.QuickData.tabOK).1]
  rfl

private theorem ln2 : 6931471805599453094172321214 / 10 ^ 28 ≤ Real.log 2 ∧
    Real.log 2 ≤ 6931471805599453094172321215 / 10 ^ 28 := by
  obtain ⟨l1, l2⟩ := Mathri.Real.ln2_mem
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  push_cast at l1 l2
  constructor <;> norm_num at l1 l2 ⊢ <;> linarith only [l1, l2]

private theorem ln10 : 23025850929940456840179914546 / 10 ^ 28 ≤ Real.log 10 ∧
    Real.log 10 ≤ 23025850929940456840179914547 / 10 ^ 28 := by
  obtain ⟨l1, l2⟩ := ln10_mem
  unfold ln10Lo at l1; unfold ln10Hi at l2
  push_cast at l1 l2
  constructor <;> norm_num at l1 l2 ⊢ <;> linarith only [l1, l2]

private theorem coef : Coef quickW10 (Real.log 10) := by
  have h2 := of_decodes (w := quickW10.wC2) (q := 5969406588676713 / 2251799813685248) (by decide +kernel)
  have h3 := of_decodes (w := quickW10.wC3) (q := 2290844483125419 / 1125899906842624) (by decide +kernel)
  have h4 := of_decodes (w := quickW10.wC4) (q := 1318716063049265 / 1125899906842624) (by decide +kernel)
  obtain ⟨l1, l2⟩ := ln10
  refine ⟨h2.1, h3.1, h4.1, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show val (d64 quickW10.wC2) = _ from h2.2, div_eq_mul_one_div (Real.log 10 ^ 2) (10 ^ 12)]
    exact near_pow (by norm_num) (by norm_num) l1 l2 (by norm_num) (by norm_num) (by norm_num)
  · rw [show val (d64 quickW10.wC3) = _ from h3.2, div_eq_mul_one_div (Real.log 10 ^ 3) (10 ^ 8)]
    exact near_pow (by norm_num) (by norm_num) l1 l2 (by norm_num) (by norm_num) (by norm_num)
  · rw [show val (d64 quickW10.wC4) = _ from h4.2, div_eq_mul_one_div (Real.log 10 ^ 4) (10 ^ 8)]
    exact near_pow (by norm_num) (by norm_num) l1 l2 (by norm_num) (by norm_num) (by norm_num)
  · norm_num at l1 ⊢; linarith only [l1]
  · norm_num at l2 ⊢; linarith only [l2]

/-- A bound on `|c·Λ - d|`, `Λ = log10 2/512`, from one on `c·log 2/512 - d·log 10`. -/
private theorem lam_near {c d K : ℝ} (h : |c * (Real.log 2 / 512) - d * Real.log 10| ≤ 2 * K) (hK : 0 ≤ K) :
    |c * (Real.log 2 / Real.log 10 / 512) - d| ≤ K := by
  have h10 : 2 ≤ Real.log 10 := by have := ln10.1; norm_num at this; linarith only [this]
  have h0 : 0 < Real.log 10 := by linarith only [h10]
  have e : c * (Real.log 2 / Real.log 10 / 512) - d = (c * (Real.log 2 / 512) - d * Real.log 10) / Real.log 10 := by
    field_simp
  rw [e, abs_div, abs_of_pos h0, div_le_iff₀ h0]
  have := mul_le_mul_of_nonneg_left h10 hK
  linarith only [h, this]

/-- **Within 16 ulp in every mode**, on finite `|x| < 304`. -/
theorem deg4_spec (name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 304) :
    Fin64 ((deg4 name).runM m x) ∧
      |val ((deg4 name).runM m x) - (10 : ℝ) ^ val x| ≤ 2 ^ (4 : ℤ) * ulp ((10 : ℝ) ^ val x) := by
  obtain ⟨l1, l2⟩ := ln2
  obtain ⟨t1, t2⟩ := ln10
  norm_num at l1 l2 t1 t2
  have hi := of_decodes (w := wQInv10) (q := 7480317065143153 / 4398046511104) (by decide +kernel)
  have hh := of_decodes (w := wQL2H10) (q := 5422874305198591 / 9223372036854775808) (by decide +kernel)
  have hl := of_decodes (w := wQLp10) (q := -2095034210181337 / 166153499473114484112975882535043072)
    (by decide +kernel)
  have hc := of_decodes (w := quickW10.wC1) (q := 2592480341699211 / 1125899906842624) (by decide +kernel)
  push_cast at hi hh hl hc
  have h0 : 0 < Real.log 10 := by linarith only [t1]
  set Lam := Real.log 2 / Real.log 10 / 512 with hLam
  have hLl : Lam * Real.log 10 = Real.log 2 / 512 := by rw [hLam]; field_simp
  have b1 : |1 * Lam - 5422874305198591 / 9223372036854775808| ≤ 5 / 10 ^ 20 :=
    lam_near (by rw [abs_le]; constructor <;> norm_num <;> linarith only [l1, l2, t1, t2]) (by norm_num)
  have b2 : |7480317065143153 / 4398046511104 * Lam - 1| ≤ 1 / 10 ^ 12 :=
    lam_near (by rw [abs_le]; constructor <;> norm_num <;> linarith only [l1, l2, t1, t2]) (by norm_num)
  rw [one_mul] at b1
  obtain ⟨b3, b4⟩ := abs_le.1 b1
  obtain ⟨n, n1, n2, hna, fk, vk, hmod, fz, ez1, ez2, hr⟩ := deg4_red m (Lam := Lam) hx hi.1 hi.2
    hh.1 hh.2 (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7480317065143153 / 4398046511104)]
      have := mul_le_mul_of_nonneg_right hxa.le (by norm_num : (0 : ℝ) ≤ 7480317065143153 / 4398046511104)
      norm_num at this ⊢; linarith only [this])
    (by norm_num at b3; linarith only [b3]) (by norm_num at b4 ⊢; linarith only [b4]) (by
      rw [show val x * (7480317065143153 / 4398046511104) * Lam - val x =
        val x * (7480317065143153 / 4398046511104 * Lam - 1) by ring, abs_mul]
      exact (mul_le_mul hxa.le b2 (abs_nonneg _) (by norm_num)).trans (by norm_num))
    (by rw [abs_sub_comm]; exact b1)
  set z := zM m wQInv10 wQL2H10 x
  have hra : |val x - n * Lam| ≤ 589 / 10 ^ 6 := by
    norm_num at b4 hr ⊢; linarith only [b4, hr]
  have hza : |val z| ≤ 1 / 1000 := by
    have h1 := abs_le_of_sub ez2
    norm_num at h1 hra ⊢; linarith only [h1, hra]
  have vnk : val (-(kM m wQInv10 x)) = -n := by rw [val_neg fk, vk]
  -- the linear term
  obtain ⟨fa, ea, -⟩ := rm_mul m (neg_fin fk) hl.1 (A := 518400) (B := 1) (by rw [vnk, abs_neg]; exact hna)
    (by rw [hl.2]; norm_num [abs_le]) (by norm_num)
  have ea' := weakM ea
  rw [vnk, hl.2] at ea'
  set a := ExecFloat.Binary.mul (-(kM m wQInv10 x)) (d64 wQLp10) m
  have hnl : |-(n : ℝ) * (-2095034210181337 / 166153499473114484112975882535043072)| ≤ 1 / 10 ^ 13 := by
    rw [abs_mul, abs_neg]
    have := mul_le_mul hna (by norm_num [abs_le] : |(-2095034210181337 / 166153499473114484112975882535043072 : ℝ)| ≤
      13 / 10 ^ 21) (abs_nonneg _) (by norm_num)
    exact this.trans (by norm_num)
  have ea2 : |val a - -(n : ℝ) * (-2095034210181337 / 166153499473114484112975882535043072)| ≤ 1 / 10 ^ 20 := by
    norm_num at ea' hnl ⊢; linarith only [ea', hnl]
  have haa : |val a| ≤ 1 / 1000 := by
    have := abs_le_of_sub ea2; norm_num at this hnl ⊢; linarith only [this, hnl]
  obtain ⟨fl, el, -⟩ := rm_fma m fz hc.1 fa hza (B := 3) (by
    rw [show val (d64 quickW10.wC1) = _ from hc.2]; norm_num [abs_le]) haa (by norm_num)
  have el' := weakM el
  rw [show val (d64 quickW10.wC1) = _ from hc.2] at el'
  set c : ℝ := 2592480341699211 / 1125899906842624 with hcd
  set L' : ℝ := -2095034210181337 / 166153499473114484112975882535043072 with hLd
  have ca : |c| ≤ 3 := by rw [hcd]; norm_num [abs_le]
  have hzc : |val z * c + val a| ≤ 1 / 200 := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    have := mul_le_mul hza ca (abs_nonneg _) (by norm_num)
    norm_num at this haa ⊢; linarith only [this, haa]
  have hcl : |c - Real.log 10| ≤ 2 / 10 ^ 15 := by
    rw [hcd, abs_le]; constructor <;> norm_num <;> linarith only [t1, t2]
  have hHL : |Real.log 2 / 512 - 5422874305198591 / 9223372036854775808 * Real.log 10 - L'| ≤ 1 / 10 ^ 26 := by
    rw [hLd, abs_le]; constructor <;> norm_num <;> linarith only [l1, l2, t1, t2]
  have hzH : |val x - n * (5422874305198591 / 9223372036854775808)| ≤ 1 / 1000 := by
    have := abs_le_of_sub (show |(val x - n * (5422874305198591 / 9223372036854775808)) - val z| ≤ 1 / 10 ^ 18 by
      rwa [abs_sub_comm])
    have h1 := abs_le_of_sub ez2
    norm_num at this h1 hra ⊢; linarith only [this, h1, hra]
  have hlr : |val (ExecFloat.Binary.fma z (d64 quickW10.wC1) a m) - (val x - n * Lam) * Real.log 10| ≤ 1 / 10 ^ 17 := by
    have e : val (ExecFloat.Binary.fma z (d64 quickW10.wC1) a m) - (val x - n * Lam) * Real.log 10 =
        (val (ExecFloat.Binary.fma z (d64 quickW10.wC1) a m) - (val z * c + val a)) + (val a - -(n : ℝ) * L') +
        (val z - (val x - n * (5422874305198591 / 9223372036854775808))) * c +
        (val x - n * (5422874305198591 / 9223372036854775808)) * (c - Real.log 10) +
        n * (Real.log 2 / 512 - 5422874305198591 / 9223372036854775808 * Real.log 10 - L') := by
      rw [← hLl]; ring
    rw [e]
    have i := mul_le_mul ez1 ca (abs_nonneg _) (by norm_num)
    have j := mul_le_mul hzH hcl (abs_nonneg _) (by norm_num)
    have k := mul_le_mul hna hHL (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at i j k
    obtain ⟨a1, a2⟩ := abs_le.1 el'
    obtain ⟨b1, b2⟩ := abs_le.1 ea2
    obtain ⟨i1, i2⟩ := abs_le.1 i
    obtain ⟨j1, j2⟩ := abs_le.1 j
    obtain ⟨k1, k2⟩ := abs_le.1 k
    have q0 : (1 : ℝ) / 4503599627370496 * |val z * c + val a| + 1 / 2 ^ 199 ≤ 2 / 10 ^ 18 := by
      norm_num at hzc ⊢; linarith only [hzc]
    have q1 : (1 : ℝ) / 10 ^ 18 * 3 ≤ 3 / 10 ^ 18 := by norm_num
    have q2 : (1 : ℝ) / 1000 * (2 / 10 ^ 15) ≤ 2 / 10 ^ 18 := by norm_num
    have q3 : (518400 : ℝ) * (1 / 10 ^ 26) ≤ 1 / 10 ^ 18 := by norm_num
    have q4 : (1 : ℝ) / 10 ^ 20 ≤ 1 / 10 ^ 18 := by norm_num
    have q5 : (2 : ℝ) / 10 ^ 18 + 1 / 10 ^ 18 + 3 / 10 ^ 18 + 2 / 10 ^ 18 + 1 / 10 ^ 18 ≤ 1 / 10 ^ 17 := by norm_num
    rw [abs_le]
    constructor <;> linarith only [a1, a2, b1, b2, i1, i2, j1, j2, k1, k2, q0, q1, q2, q3, q4, q5]
  have key := deg4_all m Mathri.Exp2.F64.CR.QuickData.tabOK coef hLl n1 n2 hmod fz fl ez2 hlr (by
    rw [abs_mul, abs_of_pos h0]
    have := mul_le_mul hra t2 h0.le (by norm_num)
    norm_num at this ⊢; linarith only [this])
  have hF : Real.exp (val x * Real.log 10) = (10 : ℝ) ^ val x := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [hF] at key
  rw [deg4_runM]
  exact key

/-- **Schraudolph's trick in every mode**: within `2^49` ulp, on finite `|x| < 304`. -/
theorem sch_spec (name : String) (m : Mode) {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 304) :
    Fin64 ((schFn wSchAT name).runM m x) ∧
      |val ((schFn wSchAT name).runM m x) - (10 : ℝ) ^ val x| ≤ 2 ^ (49 : ℤ) * ulp ((10 : ℝ) ^ val x) := by
  have ha := of_decodes (w := wSchAT) (q := 7480317065143153 / 34359738368) (by decide +kernel)
  push_cast at ha
  obtain ⟨l1, l2⟩ := ln2
  obtain ⟨t1, t2⟩ := ln10
  norm_num at l1 l2 t1 t2
  have hl0 : 0 < Real.log 2 := by linarith only [l1]
  have hlog : |val x * (7480317065143153 / 34359738368) / 65536 - val x * (Real.log 10 / Real.log 2)| ≤ 1 / 50000 := by
    have e : val x * (7480317065143153 / 34359738368) / 65536 - val x * (Real.log 10 / Real.log 2) =
        val x * (7480317065143153 / 2251799813685248 * Real.log 2 - Real.log 10) / Real.log 2 := by
      field_simp; ring
    have hc : |7480317065143153 / 2251799813685248 * Real.log 2 - Real.log 10| ≤ 1 / 10 ^ 8 := by
      rw [abs_le]; constructor <;> norm_num <;> linarith only [l1, l2, t1, t2]
    rw [e, abs_div, abs_of_pos hl0, div_le_iff₀ hl0, abs_mul]
    have h1 := mul_le_mul hxa.le hc (abs_nonneg _) (by norm_num)
    norm_num at h1 ⊢; linarith only [h1, l1]
  obtain ⟨hf, hb⟩ := sch_ratio m name hx ha.1 ha.2 (by linarith only [hxa]) (by norm_num [abs_le]) (by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 7480317065143153 / 34359738368)]
      have := mul_le_mul_of_nonneg_right hxa.le (by norm_num : (0 : ℝ) ≤ 7480317065143153 / 34359738368)
      norm_num at this ⊢; linarith only [this])
    (z := val x * (Real.log 10 / Real.log 2)) (hlog.trans (by norm_num))
  rw [exp10_eq_two_rpow]
  exact ⟨hf, sch_ulp (Real.rpow_pos_of_pos (by norm_num) _) hb⟩

end Mathri.Exp10.F64.AnyMode.Deg4
