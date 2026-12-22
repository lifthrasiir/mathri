/-
The cores of the binary64 powers within `2^12` ulp (`Mathri.Pow.pqMagW`, `Mathri.Pow.pqnMagW`) and
the three functions, with no axiom:

* `pq_log`: `L` is within `2^-51·|log2 a| + 2^-1072` of `log2 a`. Above `2^-1022`, `log2_p1`'s fast
  path is within `2 ulp ≤ 2^-51·|log2 a| + 2^-1073`. Below, it runs on `a·2^52`, exactly, where
  `log2(a·2^52) = log2 a + 52` lies in `[-1022, -970)`: within `2^-42`, and the subtraction of `52`
  adds `1200u`, together less than `2^-51·1022 ≤ 2^-51·|log2 a|`.
* `pq_t`: for `|y| < 2^64`, `t = RN(y·L)` is within `5.001u·|X| + 2^-1000` of `X = y·log2 a`.
* then `pq_exp` (`Mathri.Pow.F64.P12.Spec`) on `exp2_p1`.
-/
module

public import Mathri.Pow.F64.P12.Spec
import Mathri.Pow.F64.P0.Spec
import Mathri.Pow.F64.P0.SpecN
import Mathri.Pow.F64.Big
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.CoreN
import Mathri.Pow.F64.Split
import Mathri.Log2.F64.P1.Core
import Mathri.Log2.F64.Red
import Mathri.Log2.F64.Spec
import Mathri.Atan.F64.SpecWord

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (LQ64Words LQ64Inst L64Words L64Inst lq64Fast l64Pre wMinN w2p52)
open Mathri.Exp2 (E64Words E64Inst Exp2Spec64)

set_option exponentiation.threshold 2000

/-! ## The logarithm -/

set_option maxRecDepth 100000 in
/-- **The logarithm**: `L` within `2^-51·|log2 a| + 2^-1072` of `log2 a`. -/
theorem pq_log {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {ax : BitVec 64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) :
    Fin64 (p12Log P ax) ∧ |val (p12Log P ax) - Real.logb 2 (val (ofW64 ax))| ≤
      1 / 2 ^ 51 * |Real.logb 2 (val (ofW64 ax))| + 1 / 2 ^ 1072 := by
  have hxw : ExecFloat.Binary.toNatBits (ofW64 ax) = ax.toNat := toNatBits_ofW64 ax
  have hw63 : ExecFloat.Binary.toNatBits (ofW64 ax) < 2 ^ 63 := by
    have := (val_word_sign (ofW64 ax) hx).2.1
    by_contra h; push Not at h; linarith only [this h, hpos]
  obtain ⟨f1, hn1, -, hcase⟩ := Mathri.Log2.l64Pre_spec hx hpos hw63
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 ax)) = ax := word64_ofW64 ax
  have hpre : (if decide (ax.toNat < wMinN.toNat) = true then ofW64 ax * d64 w2p52 else ofW64 ax) =
      (l64Pre (ofW64 ax)).1 := by
    unfold l64Pre; rw [hw]
    by_cases hs : ax.toNat < wMinN.toNat <;> simp [hs]
  have hflag : (l64Pre (ofW64 ax)).2.2 =
      if decide (ax.toNat < wMinN.toNat) = true then 0x8000000000000000#64 else 0#64 := by
    unfold l64Pre; rw [hw]
    by_cases hs : ax.toNat < wMinN.toNat <;> simp [hs]
  have hlog := Mathri.Log2.abs_logb2_le64 hx hpos
  obtain ⟨fL, hL⟩ := Mathri.Log2.lq64Fast_spec hI f1 hn1
  have eb : ∀ v : ℝ, Real.log v / Mathri.Log2.baseL true = Real.logb 2 v := fun v => by
    rw [Mathri.Log2.baseL_true]; rfl
  rw [eb] at hL
  unfold p12Log
  simp only []
  rw [hpre]
  set x' := (l64Pre (ofW64 ax)).1 with hx'
  set a := val (ofW64 ax) with ha
  set ℓ := Real.logb 2 a with hℓ
  have hu := ulp_le_abs64 (Real.logb 2 (val x'))
  by_cases hs : ax.toNat < wMinN.toNat
  · rw [ite_eq_left (decide_eq_true hs)]
    rw [ite_eq_left (decide_eq_true hs)] at hflag
    have hv : val x' = a * 2 ^ 52 := by
      rcases hcase with ⟨-, -, h0⟩ | ⟨-, h1, -⟩
      · rw [hflag] at h0; exact absurd h0 (by decide)
      · exact h1
    -- `log2 a < -1022`
    have hsub : a < 2 ^ (-1022 : ℤ) := by
      have := abs_val_lt_of_word (x := ofW64 ax) (by
        rw [hxw, Nat.mod_eq_of_lt (by omega)]; exact hs)
      rwa [abs_of_pos hpos] at this
    have hℓlt : ℓ < -1022 := by
      rw [hℓ, Real.logb_lt_iff_lt_rpow (by norm_num) hpos]
      rw [show ((-1022 : ℝ)) = ((-1022 : ℤ) : ℝ) by norm_num, Mathri.Real.two_rpow_int]
      exact hsub
    have hℓ' : Real.logb 2 (val x') = ℓ + 52 := by
      rw [hv, Real.logb_mul hpos.ne' (by positivity), hℓ]
      congr 1
      rw [show ((2 : ℝ) ^ 52) = (2 : ℝ) ^ ((52 : ℕ) : ℝ) by norm_cast, Real.logb_rpow (by norm_num)
        (by norm_num)]
      norm_num
    rw [hℓ'] at hL
    have hab : |ℓ + 52| < 2 ^ (10 : ℤ) := by
      rw [abs_lt]; constructor <;> norm_num <;> linarith only [hℓlt, (abs_le.1 hlog).1]
    have hu10 := ulp_le_of_lt (v := ℓ + 52) (by linarith only [hℓlt]) (by norm_num) hab
    rw [show (2 : ℝ) ^ ((10 : ℤ) - 53) = 1 / 2 ^ 43 by norm_num] at hu10
    have hL' : |val (lq64Fast P x') - (ℓ + 52)| ≤ 1 / 2 ^ 42 := by
      refine hL.trans ?_; linarith only [hu10]
    obtain ⟨f52, v52⟩ := of_decodes (w := wD52) (q := 52) (by decide +kernel)
    push_cast at v52
    have hz : |val (lq64Fast P x') - val (d64 wD52)| ≤ 1200 := by
      rw [v52]
      have := abs_le_of_sub hL'
      rw [abs_le]; constructor <;> linarith only [(abs_le.1 hL').1, (abs_le.1 hL').2, hℓlt,
        (abs_le.1 hlog).1]
    have fs : Fin64 (lq64Fast P x' - d64 wD52) := sub_fin fL f52 (hz.trans (by norm_num))
    refine ⟨fs, ?_⟩
    rw [sub_val fs]
    have he := roundAt_err (val (lq64Fast P x') - val (d64 wD52))
    have hη := η_le
    have hu' := u_eq
    rw [v52] at he hz
    have e : Model.roundAt fmt (val (lq64Fast P x') - 52) - ℓ =
        (Model.roundAt fmt (val (lq64Fast P x') - 52) - (val (lq64Fast P x') - 52)) +
          (val (lq64Fast P x') - (ℓ + 52)) := by ring
    rw [v52, e, abs_of_neg (by linarith only [hℓlt] : ℓ < 0)]
    have := abs_add_le (Model.roundAt fmt (val (lq64Fast P x') - 52) - (val (lq64Fast P x') - 52))
      (val (lq64Fast P x') - (ℓ + 52))
    have hm : u * |val (lq64Fast P x') - 52| ≤ 1200 / 2 ^ 53 := by
      rw [hu']
      have := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
      linarith only [this]
    have hk : (1 : ℝ) / 2 ^ 51 * 1022 ≤ 1 / 2 ^ 51 * -ℓ :=
      mul_le_mul_of_nonneg_left (by linarith only [hℓlt]) (by norm_num)
    have hc : (1 : ℝ) / 2 ^ 42 + 1200 / 2 ^ 53 + 1 / 2 ^ 200 ≤ 1 / 2 ^ 51 * 1022 := by norm_num
    have h0 : (0 : ℝ) ≤ 1 / 2 ^ 1072 := by norm_num
    have h1 := le_trans this (add_le_add he hL')
    have h2 : u * |val (lq64Fast P x') - 52| + η + 1 / 2 ^ 42 ≤ 1 / 2 ^ 51 * -ℓ := by
      linarith only [hm, hη, hk, hc]
    linarith only [h1, h2, h0]
  · rw [ite_eq_right (by simp [hs])]
    rw [ite_eq_right (by simp [hs])] at hflag
    have hv : val x' = a := by
      rcases hcase with ⟨-, h1, -⟩ | ⟨-, -, h0⟩
      · exact h1
      · rw [hflag] at h0; exact absurd h0 (by decide)
    rw [hv] at hL hu
    refine ⟨fL, hL.trans ?_⟩
    linarith only [hu]

/-! ## The exponent -/

/-- **The exponent on real numbers**: `T` within one rounding of `Y·L`, `L` within
`2^-51·|ℓ| + 2^-1072` of `ℓ` and `|Y| ≤ 2^64`: `T` is within `5.001u·|Y·ℓ| + 2^-1000` of `Y·ℓ`.
`pq_t` (`T = RN(y·L)`) and `Mathri.Rootn` (`T = RN(L/n)`, `Y = 1/n`) use it. -/
theorem pq_t_real {Y L ℓ T : ℝ} (hL : |L - ℓ| ≤ 1 / 2 ^ 51 * |ℓ| + 1 / 2 ^ 1072)
    (hy : |Y| ≤ 2 ^ 64) (he : |T - Y * L| ≤ 1 / 2 ^ 53 * |Y * L| + η) :
    |T - Y * ℓ| ≤ 5001 / 1000 / 2 ^ 53 * |Y * ℓ| + 1 / 2 ^ 1000 := by
  have hη := η_le
  -- `|Y|·|L - ℓ|`
  have h1 : |Y * L - Y * ℓ| ≤ 1 / 2 ^ 51 * |Y * ℓ| + 1 / 2 ^ 1008 := by
    rw [← mul_sub, abs_mul, abs_mul]
    have := mul_le_mul_of_nonneg_left hL (abs_nonneg Y)
    have h2 : |Y| * (1 / 2 ^ 1072) ≤ 2 ^ 64 * (1 / 2 ^ 1072) :=
      mul_le_mul_of_nonneg_right hy (by norm_num)
    nlinarith [abs_nonneg Y, abs_nonneg ℓ]
  have h3 : |Y * L| ≤ |Y * ℓ| * (1 + 1 / 2 ^ 51) + 1 / 2 ^ 1008 := by
    have := abs_sub_abs_le_abs_sub (Y * L) (Y * ℓ)
    linarith only [this, h1]
  have e : T - Y * ℓ = (T - Y * L) + (Y * L - Y * ℓ) := by ring
  rw [e]
  have := abs_add_le (T - Y * L) (Y * L - Y * ℓ)
  nlinarith [abs_nonneg (Y * ℓ)]

set_option maxRecDepth 10000 in
/-- **The exponent**: for `|y| < 2^64`, `t = RN(y·L)` within `5.001u·|X| + 2^-1000` of `X`. -/
theorem pq_t {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {ax : BitVec 64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) {y : Binary64} (fy : Fin64 y)
    (hy : |val y| ≤ 2 ^ 64) :
    Fin64 (y * p12Log P ax) ∧ |val (y * p12Log P ax) - val y * Real.logb 2 (val (ofW64 ax))| ≤
      5001 / 1000 / 2 ^ 53 * |val y * Real.logb 2 (val (ofW64 ax))| + 1 / 2 ^ 1000 := by
  obtain ⟨fL, hL⟩ := pq_log hI hx hpos
  have hlog := Mathri.Log2.abs_logb2_le64 hx hpos
  set ℓ := Real.logb 2 (val (ofW64 ax))
  set L := p12Log P ax
  have hLb : |val L| ≤ 1075 := by
    have := abs_le_of_sub hL
    linarith only [this, hlog, abs_nonneg ℓ]
  have hyL : |val y * val L| ≤ 2 ^ 64 * 1075 := by
    rw [abs_mul]; exact mul_le_mul hy hLb (abs_nonneg _) (by positivity)
  have ft : Fin64 (y * L) := mul_fin fy fL (hyL.trans (by norm_num))
  refine ⟨ft, ?_⟩
  rw [mul_val ft]
  have he := roundAt_err (val y * val L)
  rw [u_eq] at he
  exact pq_t_real hL hy (by convert he using 3; norm_num)

/-! ## The core -/

set_option maxRecDepth 10000 in
/-- **The core below `|y| = 2^64`**: within `2^12` ulp of `a^y`. -/
theorem pqMagS_spec {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {W : E64Words} {T : List (BitVec 64)}
    (hE : Exp2Spec64 (Mathri.Exp2.e64p1F W T) 1) {ax : BitVec 64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) {y : Binary64} (fy : Fin64 y)
    (hy : |val y| ≤ 2 ^ 64) :
    Close64 (pqMagS P W T ax y) (val (ofW64 ax) ^ val y) 12 := by
  rw [pd_rpow hpos]
  obtain ⟨ft, ht⟩ := pq_t hI hx hpos fy hy
  exact pq_exp hE ft ht

set_option maxRecDepth 100000 in
/-- **The core's word**: below `2^63` and within `2^12` ulp of `|x|^y`, or `+∞` past the largest
finite value. -/
theorem pqMagW_p12 {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {W : E64Words} {T : List (BitVec 64)}
    (hE : Exp2Spec64 (Mathri.Exp2.e64p1F W T) 1) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) :
    (pqMagW P W T ax y).toNat < 2 ^ 63 ∧
      Close64 (ofW64 (pqMagW P W T ax y)) (val (ofW64 ax) ^ val y) 12 := by
  have hr0 : 0 < val (ofW64 ax) ^ val y := Real.rpow_pos_of_pos hpos _
  have hay := ax_toNatD y
  unfold pqMagW
  by_cases hs : (word64 y &&& 0x7fffffffffffffff#64).toNat < wBig64.toNat
  · rw [ite_eq_left (decide_eq_true hs)]
    have hy : |val y| ≤ 2 ^ 64 := by
      rw [hay] at hs
      have h1 := (word_cmp fy (c := 0x43f0000000000000) (by norm_num)).1 hs
      have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
      rw [h2] at h1; exact h1.le
    refine ⟨?_, close64_absP hr0 (pqMagS_spec hI hE hx hpos fy hy)⟩
    rw [BitVec.toNat_and]
    exact lt_of_le_of_lt Nat.and_le_right (by decide)
  rw [ite_eq_right (by simp only [hs, decide_false, Bool.false_eq_true, not_false_eq_true])]
  have hy : 2 ^ 64 ≤ |val y| := by
    rw [hay] at hs
    have h2 : wordAbs 0x43f0000000000000 = 2 ^ 64 := by unfold wordAbs; norm_num
    rcases Nat.lt_or_eq_of_le (not_lt.1 hs) with h | h
    · have := ((word_cmp fy (c := 0x43f0000000000000) (by norm_num)).2.2 h); rw [h2] at this
      exact this.le
    · have := ((word_cmp fy (c := 0x43f0000000000000) (by norm_num)).2.1 h.symm); rw [h2] at this
      exact this.ge
  have hxw : ExecFloat.Binary.toNatBits (ofW64 ax) = ax.toNat := toNatBits_ofW64 ax
  have hax63 : ax.toNat < 2 ^ 63 := by
    have := (val_word_sign (ofW64 ax) hx).2.1
    rw [hxw] at this
    by_contra h; push Not at h; linarith only [this h, hpos]
  by_cases h1 : ax = 0x3ff0000000000000#64
  · rw [ite_eq_left (decide_eq_true h1)]
    have hv : val (ofW64 ax) = 1 := by
      rw [h1]; exact (of_toRat64' (q := 1) (by decide +kernel)).2.trans (by norm_num)
    refine ⟨by decide, ?_⟩
    rw [hv, Real.one_rpow]; exact close64_mono close64_one (by norm_num)
  rw [ite_eq_right (by simp only [h1, decide_false, Bool.false_eq_true, not_false_eq_true])]
  have hne : val (ofW64 ax) ≠ 1 := by
    intro hv
    have hw := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).2
    have h2 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
    rw [hxw, Nat.mod_eq_of_lt hax63, h2] at hw
    rcases lt_trichotomy ax.toNat 0x3ff0000000000000 with h | h | h
    · have := (word_cmp hx (c := 0x3ff0000000000000) (by norm_num)).1
      rw [hxw, Nat.mod_eq_of_lt hax63, h2, hv, abs_one] at this; exact lt_irrefl _ (this h)
    · exact h1 (BitVec.eq_of_toNat_eq h)
    · have := hw.2 h; rw [hv, abs_one] at this; exact lt_irrefl _ this
  have hlt : ax.toNat < 0x3ff0000000000000 ↔ val (ofW64 ax) < 1 := by
    obtain ⟨w1, -, w3⟩ := word_cmp hx (c := 0x3ff0000000000000) (by norm_num)
    have h2 : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num
    rw [hxw, Nat.mod_eq_of_lt hax63, h2, abs_of_pos hpos] at w1 w3
    constructor
    · exact w1
    · intro h; by_contra h'; push Not at h'
      rcases Nat.lt_or_eq_of_le h' with h'' | h''
      · linarith only [w3 h'', h]
      · exact h1 (BitVec.eq_of_toNat_eq h''.symm)
  have hyn : (0x7fffffffffffffff < (word64 y).toNat) ↔ val y < 0 := by
    rw [ux_toNatD]
    have hw := toNatBits_lt64 y
    obtain ⟨s0, s1, s2, -⟩ := val_word_sign y fy
    have hy0 : val y ≠ 0 := by intro h; rw [h, abs_zero] at hy; norm_num at hy
    have hnz := s2 (fun h => hy0 ((val_word_sign y fy).2.2.2 h))
    constructor
    · intro h; exact lt_of_le_of_ne (s1 (by omega)) hnz
    · intro h; by_contra h'; push Not at h'; linarith only [s0 (by omega), h]
  obtain ⟨hbig1, hbig2⟩ := pd_big (onGrid_val hx) hpos hne hy
  have dA : decide (ax.toNat < (0x3ff0000000000000#64).toNat) = decide (val (ofW64 ax) < 1) :=
    decide_eq_decide.2 hlt
  have dY : decide ((0x7fffffffffffffff#64).toNat < (word64 y).toNat) = decide (val y < 0) :=
    decide_eq_decide.2 hyn
  rw [dA, dY]
  by_cases hc : (val (ofW64 ax) < 1 ↔ val y < 0)
  · have e : decide ((if decide (val (ofW64 ax) < 1) then 1#64 else 0#64) =
        (if decide (val y < 0) then 1#64 else 0#64)) = true := by
      by_cases ha : val (ofW64 ax) < 1
      · simp [ha, hc.1 ha]
      · have : ¬ val y < 0 := fun h => ha (hc.2 h)
        simp [ha, this]
    rw [ite_eq_left e]
    refine ⟨by decide, close64_mono (close64_inf (le_trans ?_ (hbig1 hc))) (by norm_num)⟩
    exact Mathri.Real.two_rpow_le (by norm_num)
  · have e : decide ((if decide (val (ofW64 ax) < 1) then 1#64 else 0#64) =
        (if decide (val y < 0) then 1#64 else 0#64)) = false := by
      by_cases ha : val (ofW64 ax) < 1
      · have : ¬ val y < 0 := fun h => hc ⟨fun _ => h, fun _ => ha⟩
        simp [ha, this]
      · have : val y < 0 := by
          by_contra h; exact hc ⟨fun h' => absurd h' ha, fun h' => absurd h' h⟩
        simp [ha, this]
    rw [ite_eq_right (by rw [e]; decide)]
    refine ⟨by decide, close64_mono (close64_zero hr0 (le_trans (hbig2 hc) ?_)) (by norm_num)⟩
    exact Mathri.Real.two_rpow_le (by norm_num)

/-! ## `pown` -/

set_option maxRecDepth 100000 in
/-- p0's word model is p0's core. -/
private theorem pnMagWord_eq' (L : L64Words) (E : E64Words) (ax n : BitVec 64) :
    ofW64 (pnMagWord false L E ax n) = pnMag false L E ax (cvt64F n) (pnNl n) := by
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (ofW64 ax)) = ax := word64_ofW64 ax
  unfold pnMagWord pnMag pdScale pdW pdY pdFl pnTl pnTh pnC pdTl pdTh pdLn pdHn pdLog
    Mathri.Log2.l64Pre
  simp only [hw]
  by_cases hx : ax.toNat < Mathri.Log2.wMinN.toNat <;>
    simp only [hx, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;>
    split_ifs <;> (try rw [ofW64_word64]) <;> simp only [F64.d64]

/-- p0's core for `pown`: below `2^63` and within an ulp of `|x|^n`. -/
private theorem pnMagW_p0' {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {ax : BitVec 64} (n : BitVec 64)
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) :
    (pnMagW false L E ax n).toNat < 2 ^ 63 ∧
      Close64 (ofW64 (pnMagW false L E ax n)) (val (ofW64 ax) ^ n.toInt) 0 := by
  obtain ⟨fh, fl, hs, hnl, hrel, hnh⟩ := pn_split n
  have hc := pnMag_spec (nf := false) hL hE hx hpos fh fl hnh hnl hrel
  rw [hs, Real.rpow_intCast] at hc
  have hc' := close64_absP (zpow_pos hpos _) hc
  rw [← pnMagWord_eq', word64_ofW64] at hc'
  refine ⟨?_, hc'⟩
  unfold pnMagW
  rw [BitVec.toNat_and]
  exact lt_of_le_of_lt Nat.and_le_right (by decide)

/-- `|n| ≤ 2^53` from the test on the word. -/
theorem pqnSmall_spec {n : BitVec 64} (h : pqnSmall n = true) : |n.toInt| ≤ 2 ^ 53 := by
  unfold pqnSmall at h
  rw [decide_eq_true_iff, BitVec.toNat_add] at h
  simp only [BitVec.toNat_ofNat] at h
  rw [BitVec.toInt_eq_toNat_cond, abs_le]
  have := n.isLt
  split_ifs with hc <;> constructor <;> omega

set_option maxRecDepth 100000 in
/-- **`pown`'s core's word**: below `2^63` and within `2^12` ulp of `|x|^n`. -/
theorem pqnMagW_p12 {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {W : E64Words} {T : List (BitVec 64)}
    (hE2 : Exp2Spec64 (Mathri.Exp2.e64p1F W T) 1)
    {L : L64Words} {c1h c1l c2h c2l c3' c4' c5' c6' c7' c8' c9' : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3' c4' c5' c6' c7' c8' c9')
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) {ax : BitVec 64} (n : BitVec 64)
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) :
    (pqnMagW P W T L E ax n).toNat < 2 ^ 63 ∧
      Close64 (ofW64 (pqnMagW P W T L E ax n)) (val (ofW64 ax) ^ n.toInt) 12 := by
  unfold pqnMagW
  by_cases hs : pqnSmall n = true
  · rw [ite_eq_left hs]
    have hn := pqnSmall_spec hs
    obtain ⟨fc, vc⟩ := cvt64_spec n
    have hv : val (cvt64F n) = (n.toInt : ℝ) := by
      rw [vc, roundAt_of_onGrid]
      have := onGrid_of_int_le n.toInt 0 hn (by norm_num)
      simpa using this
    have h := pqMagW_p12 hI hE2 (y := cvt64F n) hx hpos fc
    rw [hv, Real.rpow_intCast] at h
    exact h
  · rw [ite_eq_right hs]
    obtain ⟨hm, hc⟩ := pnMagW_p0' hL hE n hx hpos
    exact ⟨hm, close64_mono hc (by norm_num)⟩

/-! ## The functions -/

/-- **`pow` within `2^12` ulp**, with no axiom. -/
theorem pow_p12 {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {W : E64Words} {T : List (BitVec 64)}
    (hE : Exp2Spec64 (Mathri.Exp2.e64p1F W T) 1) :
    PowSpec64 (powG (pqMagW P W T)) 12 := by
  refine ⟨fun x y hd => ?_, powG_endsD _⟩
  refine (powG_domD _ (fun z r => r ≠ 0 ∧ Close64 z r 12)
    ⟨one_ne_zero, close64_mono close64_one (by norm_num)⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close64_neg hm h.1 h.2⟩)
    (fun ax y h1 h2 h3 _ => ?_) hd).2
  obtain ⟨hm, hc⟩ := pqMagW_p12 hI hE h1 h2 h3
  exact ⟨hm, (Real.rpow_pos_of_pos h2 _).ne', hc⟩

/-- **`powr` within `2^12` ulp**, with no axiom. -/
theorem powr_p12 {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {W : E64Words} {T : List (BitVec 64)}
    (hE : Exp2Spec64 (Mathri.Exp2.e64p1F W T) 1) :
    PowrSpec64 (powrG (pqMagW P W T)) 12 :=
  ⟨fun _ _ hd => powrG_domD _ (fun z r => Close64 z r 12) (close64_mono close64_one (by norm_num))
    (fun _ _ h1 h2 h3 _ => (pqMagW_p12 hI hE h1 h2 h3).2) hd, powrG_endsD _⟩

/-- **`pown` within `2^12` ulp**, with no axiom. -/
theorem pown_p12 {P : LQ64Words} {ch cl c0 c1 c2 c3 c4 c5 c6 c7 : ℚ}
    (hI : LQ64Inst true P ch cl c0 c1 c2 c3 c4 c5 c6 c7) {W : E64Words} {T : List (BitVec 64)}
    (hE2 : Exp2Spec64 (Mathri.Exp2.e64p1F W T) 1)
    {L : L64Words} {c1h c1l c2h c2l c3' c4' c5' c6' c7' c8' c9' : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3' c4' c5' c6' c7' c8' c9')
    {E : E64Words} {e1 e2 e3 e4 : ℚ} (hE : E64Inst E e1 e2 e3 e4) :
    PownSpec64 (pownG (pqnMagW P W T L E)) 12 := by
  refine ⟨fun x n hxf hx0 => ?_, pownG_ends _⟩
  refine (pownG_dom _ (fun z r => r ≠ 0 ∧ Close64 z r 12)
    ⟨one_ne_zero, close64_mono close64_one (by norm_num)⟩
    (fun m r hm h => ⟨neg_ne_zero.2 h.1, close64_neg hm h.1 h.2⟩)
    (fun _ ax h1 h2 => ?_) hxf hx0).2
  obtain ⟨hm, hc⟩ := pqnMagW_p12 hI hE2 hL hE n h1 h2
  exact ⟨hm, (zpow_pos h2 _).ne', hc⟩

end Mathri.Pow
