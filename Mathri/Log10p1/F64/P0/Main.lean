/-
**`mathri_log10p1_p0` with FMA on `log2_p0`'s kernel is faithful** (`p0P_faithful`), with no axiom:
the main path `mainP` is within `2^-54·|F|` of `F = log10(1 + x)` (`mainP_spec`, from
`main_realP`); the other paths are `p0F`'s.
-/
module

public import Mathri.Log10p1.F64.P0.Fn
public import Mathri.Log10p1.F64.P0.Spec
public import Mathri.Log2.F64.P0.Kernel
import Mathri.Log10p1.F64.P0.Err
import Mathri.Log10p1.F64.Err
import Mathri.Real.Log2
import Mathri.F64.Exact
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Log10p1

open Mathri.IR Mathri.F64 Mathri.Log2 Mathri.Log1p FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The main path -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 400000 in
/-- **The main path**, on finite `x ≥ -1 + 2^-53`, `|x| ≥ 2^-30`. -/
theorem mainP_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) {x : Binary64} (hx : Fin64 x)
    (h1 : -1 + 1 / 2 ^ 53 ≤ val x) (h30 : 1 / 2 ^ 30 ≤ |val x|)
    (hn : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    Fin64 (mainP W x).1 ∧ Fin64 (mainP W x).2 ∧
      |val (mainP W x).1 + val (mainP W x).2 - l10p1 (val x)| ≤
        1 / 2 ^ 54 * |l10p1 (val x)| ∧
      1 / 2 ^ 32 ≤ |l10p1 (val x)| ∧ |l10p1 (val x)| ≤ 330 := by
  obtain ⟨⟨f1h, v1h⟩, ⟨f1l, v1l⟩, -, -, ⟨fLH, vLH⟩, ⟨fLL, vLL⟩⟩ := consts_spec
  have hη := η_small
  have hc := c_mem
  have hΛ := lg_mem
  have c1 := c1_near
  have lgn := lg_near
  push_cast at c1 lgn
  obtain ⟨fX, fT, hsum, hX0, hT⟩ := log1pT_spec hx h1 hn
  unfold mainP
  dsimp only
  set X := (log1pT x).1
  set T := (log1pT x).2
  have hXp : 0 < val X := lt_of_lt_of_le (by norm_num) hX0
  set ε := val T / val X with hεd
  have hε : |ε| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos hXp, div_le_iff₀ hXp]; linarith only [hT]
  obtain ⟨fc, vc⟩ := div_ok fT fX hXp.ne' (by rw [← hεd]; linarith only [hε])
  have ec := roundAt_err ε
  rw [← vc, u_val] at ec
  -- the function
  have hε1 : 0 < 1 + ε := by have := abs_le.1 hε; linarith only [this.1]
  have hx1 : -1 < val x := by linarith only [h1]
  have hF : l10p1 (val x) = Real.logb 10 2 * Real.logb 2 (val X) +
      1 / Real.log 10 * Real.log (1 + ε) := by
    unfold l10p1
    rw [← hsum, show val X + val T = val X * (1 + ε) by rw [hεd]; field_simp,
      Real.logb_mul hXp.ne' hε1.ne']
    unfold Real.logb; field_simp
  have hF0 : 1 / 2 ^ 32 ≤ |l10p1 (val x)| := by
    rw [l10p1_eq', abs_mul, abs_of_pos (show (0 : ℝ) < 1 / Real.log 10 by linarith only [hc.1])]
    have := log1p_ge30 hx1 h30
    nlinarith only [this, hc.1, abs_nonneg (Real.log (1 + val x))]
  -- the kernel
  have hX1000 : 1 / 2 ^ 1000 ≤ val X := le_trans (by norm_num) hX0
  obtain ⟨fa, va⟩ := of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  push_cast at va
  have k := l64KerB_spec (by norm_num) (by norm_num) (l64pBody_ok hI hP) hI.tab fX
    (le_trans (by norm_num) hX0) fa (A := 1024) (by rw [va]; norm_num) (Or.inl rfl)
  rw [show Real.logb 2 (val X) + 1024 - ((1024 : ℤ) : ℝ) = Real.logb 2 (val X) by push_cast; ring]
    at k
  obtain ⟨fh, fl, ek0, el0, -⟩ := k
  have ek : |val (l64pKer W X (d64 w1024)).1 + val (l64pKer W X (d64 w1024)).2 -
      Real.logb 2 (val X)| ≤ 9 / 2 ^ 58 * |Real.logb 2 (val X)| :=
    ek0.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  have el : |val (l64pKer W X (d64 w1024)).2| ≤ 1 / 2 ^ 7 * |Real.logb 2 (val X)| :=
    el0.trans (mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _))
  set h := (l64pKer W X (d64 w1024)).1
  set l := (l64pKer W X (d64 w1024)).2
  set y := Real.logb 2 (val X)
  have hy1 := abs_logb2_le64 fX hXp
  have hδ : |1 / Real.log 10 * Real.log (1 + ε)| ≤ 1 / 2 ^ 52 := by
    have hl := Mathri.Real.log_one_add_taylor (w := ε) (by linarith only [hε]) 0
    simp only [Finset.sum_range_zero, sub_zero, zero_add, pow_one] at hl
    have k : |ε| / (1 - |ε|) ≤ 2 / 2 ^ 52 := by
      rw [div_le_iff₀ (by linarith only [hε])]; nlinarith only [hε, abs_nonneg ε]
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < 1 / Real.log 10 by linarith only [hc.1])]
    nlinarith only [hl.trans k, hc.2, abs_nonneg (Real.log (1 + ε))]
  have hFy : |l10p1 (val x)| ≤ 30104 / 100000 * |y| + 1 / 2 ^ 52 := by
    rw [hF]
    have := abs_add_le (Real.logb 10 2 * y) (1 / Real.log 10 * Real.log (1 + ε))
    rw [abs_mul, abs_of_pos (show (0 : ℝ) < Real.logb 10 2 by linarith only [hΛ.1])] at this
    nlinarith only [this, hδ, hΛ.2, abs_nonneg y]
  have hyl : 1 / 2 ^ 34 ≤ |y| := by
    have : 30104 / 100000 * |y| ≥ 1 / 2 ^ 32 - 1 / 2 ^ 52 := by linarith only [hFy, hF0]
    nlinarith only [this]
  have bh : |val h| ≤ 1100 ∧ 1 / 2 ^ 35 ≤ |val h| := by
    have a1 := abs_sub_abs_le_abs_sub (val h + val l) y
    have a2 := abs_sub_abs_le_abs_sub y (val h + val l)
    have a3 := abs_add_le (val h) (val l)
    have a4 := abs_sub_abs_le_abs_sub (val h) (-(val l))
    rw [sub_neg_eq_add, abs_neg] at a4
    rw [abs_sub_comm] at a2
    constructor <;> nlinarith only [a1, a2, a3, a4, ek, el, hy1, hyl, abs_nonneg y]
  -- the products
  have z484 : (2 : ℝ) ^ (-484 : ℤ) = 1 / 2 ^ 484 := by norm_num
  have z500 : (2 : ℝ) ^ (500 : ℤ) = 2 ^ 500 := by norm_num
  have z1000 : (2 : ℝ) ^ (1000 : ℤ) = 2 ^ 1000 := by norm_num
  have vLH' : val (d64 wLH) = 5422874305198591 / 2 ^ 54 := by rw [vLH]; push_cast; ring
  have bLH : |val (d64 wLH)| ≤ 31 / 100 := by rw [vLH', abs_of_pos (by norm_num)]; norm_num
  have bLL : |val (d64 wLL)| ≤ 1 / 2 ^ 58 := by rw [vLL, abs_le]; push_cast; constructor <;> norm_num
  have bC1h : |val (d64 wC1h)| ≤ 44 / 100 := by rw [v1h, abs_le]; push_cast; constructor <;> norm_num
  have bhLH : |val h * val (d64 wLH)| ≤ 400 := by
    have := pm bh.1 bLH; linarith only [this]
  obtain ⟨frh, ffm, vfm⟩ := fmsN_spec false fh fLH
    (by rw [z484]; exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 484 ≤ 1 / 2 ^ 35) bh.2)
    (by rw [z500]; exact bh.1.trans (by norm_num : (1100 : ℝ) ≤ 2 ^ 500))
    (by rw [z484, vLH', abs_of_pos (by norm_num)]
        exact le_trans (by norm_num : (1 : ℝ) / 2 ^ 484 ≤ 1 / 4) (by norm_num))
    (by rw [z500, vLH', abs_of_pos (by norm_num)]
        exact le_trans (by norm_num : (5422874305198591 : ℝ) / 2 ^ 54 ≤ 1) (by norm_num))
    (by rw [z1000]; linarith only [bhLH])
  have erh := roundAt_err (val h * val (d64 wLH))
  rw [← mul_val frh, u_val] at erh
  obtain ⟨fa1, ea1⟩ := rmul fh fLL ((pm bh.1 bLL).trans (by norm_num))
  rw [u_val] at ea1
  have b64 : ∀ {a b : ℝ}, |a| ≤ 1 → |b| ≤ 1 → |a + b| ≤ 2 ^ 64 := fun {a b} ha hb => by
    have := abs_add_le a b; linarith only [this, ha, hb]
  have bfm : |val (fmsN false h (d64 wLH) (h * d64 wLH))| ≤ 1 := by
    rw [vfm, abs_sub_comm]; linarith only [erh, bhLH, hη]
  have ba1 : |val (h * d64 wLL)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (h * d64 wLL)) (val h * val (d64 wLL))
    have k := pm bh.1 bLL
    linarith only [this, ea1, k, hη]
  obtain ⟨ft, et⟩ := radd ffm fa1 (b64 bfm ba1)
  rw [vfm, u_val] at et
  have bc : |val (T / X)| ≤ 1 / 2 ^ 51 := by
    have := abs_sub_abs_le_abs_sub (val (T / X)) ε; linarith only [this, ec, hε, hη]
  obtain ⟨fq, eq⟩ := rmul fc f1h ((pm bc bC1h).trans (by norm_num))
  rw [u_val] at eq
  have bt : |val (fmsN false h (d64 wLH) (h * d64 wLH) + h * d64 wLL)| ≤ 3 := by
    have := abs_sub_abs_le_abs_sub (val (fmsN false h (d64 wLH) (h * d64 wLH) + h * d64 wLL))
      (val h * val (d64 wLH) - val (h * d64 wLH) + val (h * d64 wLL))
    have k : |val h * val (d64 wLH) - val (h * d64 wLH) + val (h * d64 wLL)| ≤ 2 := by
      have := abs_add_le (val (fmsN false h (d64 wLH) (h * d64 wLH))) (val (h * d64 wLL))
      rw [vfm] at this bfm
      linarith only [this, bfm, ba1]
    linarith only [this, et, k, hη]
  have bq : |val (T / X * d64 wC1h)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (T / X * d64 wC1h)) (val (T / X) * val (d64 wC1h))
    have k := pm bc bC1h
    linarith only [this, eq, k, hη]
  obtain ⟨fm, em⟩ := radd ft fq (by
    have := abs_add_le (val (fmsN false h (d64 wLH) (h * d64 wLH) + h * d64 wLL)) (val (T / X * d64 wC1h))
    linarith only [this, bt, bq])
  rw [u_val] at em
  have bm : |val (fmsN false h (d64 wLH) (h * d64 wLH) + h * d64 wLL + T / X * d64 wC1h)| ≤ 5 := by
    have := abs_sub_abs_le_abs_sub
      (val (fmsN false h (d64 wLH) (h * d64 wLH) + h * d64 wLL + T / X * d64 wC1h))
      (val (fmsN false h (d64 wLH) (h * d64 wLH) + h * d64 wLL) + val (T / X * d64 wC1h))
    have k := abs_add_le (val (fmsN false h (d64 wLH) (h * d64 wLH) + h * d64 wLL))
      (val (T / X * d64 wC1h))
    linarith only [this, em, k, bt, bq, hη]
  have blLH : |val l * val (d64 wLH)| ≤ 2 ^ 64 := by
    have := pm (el.trans (show 1 / 2 ^ 7 * |y| ≤ 9 by nlinarith only [hy1])) bLH
    linarith only [this]
  obtain ⟨ftl, P, eP, etl⟩ := fmaN_spec false fl fLH fm
    (by rw [z1000]; linarith only [blLH]) (by rw [z1000]; linarith only [bm])
  rw [u_val] at eP etl
  refine ⟨frh, ftl, ?_⟩
  have hC1 : |val (d64 wC1h) - 1 / Real.log 10| ≤ 1 / 2 ^ 56 := by
    rw [v1h]; push_cast
    rw [abs_le] at c1 ⊢
    constructor <;> linarith only [c1.1, c1.2]
  have hLHLL : |val (d64 wLH) + val (d64 wLL) - Real.logb 10 2| ≤ 1 / 2 ^ 108 := by
    rw [abs_sub_comm, vLH, vLL]; push_cast; convert lgn using 2; ring
  have hFy' : |l10p1 (val x)| ≤ 330 := by linarith only [hFy, hy1]
  have r1 := main_realP hΛ.1 hΛ.2 hc.1 hc.2 hF hF0 hε hη hLHLL bLL bLH hC1 bC1h ek el ec
    erh ea1 et eq em eP etl
  exact ⟨r1, hF0, hFy'⟩

/-! ## The shell -/

private theorem bits_eq (x : Binary64) (c : ℕ) (hc : c < 2 ^ 64) :
    bits64 x = BitVec.ofNat 64 c ↔ ExecFloat.Binary.toNatBits x = c := by
  rw [← BitVec.toNat_inj, sp64_bits, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]

private theorem wa_60 : wordAbs 0x3c30000000000000 = 1 / 2 ^ 60 := by unfold wordAbs; norm_num
private theorem wa_30 : wordAbs 0x3e10000000000000 = 1 / 2 ^ 30 := by unfold wordAbs; norm_num
private theorem wa_one : wordAbs 0x3ff0000000000000 = 1 := by unfold wordAbs; norm_num

/-- The model on the words. -/
theorem p0P_eq (W : L64Words) (x : Binary64) :
    p0P W x =
      if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000 then x * d64 wC1h
      else if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e10000000000000 then
        (smallT false x).1 + (smallT false x).2
      else if ExecFloat.Binary.toNatBits x < 0xbff0000000000000 then
        if ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 then
          (mainP W x).1 + (mainP W x).2
        else if ExecFloat.Binary.toNatBits x = 0x7ff0000000000000 then x else d64 wNaN64
      else if ExecFloat.Binary.toNatBits x = 0xbff0000000000000 then d64 0xfff0000000000000
      else d64 wNaN64 := by
  unfold p0P
  simp only [sp64_absW, sp64_bits, bits_eq x 0x7ff0000000000000 (by norm_num),
    bits_eq x 0xbff0000000000000 (by norm_num)]

set_option maxRecDepth 8000 in
/-- **`log10p1_p0` is faithful**, with no axiom. -/
theorem p0P_faithful {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true) : Log10p1Spec64 (p0P W) 0 := by
  have hη := η_small
  obtain ⟨⟨f1h, v1h⟩, -⟩ := consts_spec
  refine ⟨fun x hx hx1 => ?_, ends_of _ (fun x hd => ?_) (fun x hx h0 => ?_)⟩
  · rw [zpow_zero, one_mul, p0P_eq]
    have hb := toNatBits_lt64 x
    by_cases ht : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3c30000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true ht)]
      have k := ((word_cmp hx (by norm_num)).1 ht).le
      rw [wa_60] at k
      have hv : |val x * val (d64 wC1h)| ≤ 1 := by
        have := pm k (show |val (d64 wC1h)| ≤ 1 by
          rw [v1h, abs_le]; push_cast; constructor <;> norm_num)
        linarith only [this]
      obtain ⟨f, v⟩ := mul_ok hx f1h (hv.trans (by norm_num))
      refine ⟨f, ?_⟩
      rw [v]
      apply rn_faith'
      rw [v1h]
      exact tiny_ok k
    rw [ite_eq_right_of_eq_false _ _ (eq_false ht)]
    have k0 := word_ge hx (by norm_num) ht
    rw [wa_60] at k0
    by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e10000000000000
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hs)]
      have k1 := (word_cmp hx (by norm_num)).1 hs
      rw [wa_30] at k1
      obtain ⟨f1, f2, e, -⟩ := smallT_spec false hx (le_trans (by norm_num) k0) k1.le
      have hF : |l10p1 (val x)| ≤ 1 := by
        rw [l10p1_eq', abs_mul]
        have hc := c_mem
        have := log1p_ge (x := val x) (by linarith only [k1])
        have hl := Mathri.Real.log_one_add_taylor (w := val x) (by linarith only [k1]) 0
        simp only [Finset.sum_range_zero, sub_zero, zero_add, pow_one] at hl
        have hk : |val x| / (1 - |val x|) ≤ 1 := by
          rw [div_le_iff₀ (by linarith only [k1])]; linarith only [k1]
        rw [abs_of_pos (by linarith only [hc.1])]
        nlinarith only [hl.trans hk, hc.2, abs_nonneg (Real.log (1 + val x))]
      have fs : Fin64 ((smallT false x).1 + (smallT false x).2) := add_fin f1 f2 (by
        have := abs_sub_abs_le_abs_sub (val (smallT false x).1 + val (smallT false x).2) (l10p1 (val x))
        have : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
        nlinarith only [this, ‹|_| - |_| ≤ _›, e, hF, abs_nonneg (l10p1 (val x))])
      refine ⟨fs, ?_⟩
      rw [add_val fs]
      apply rn_faith'
      exact e.trans (by have := abs_nonneg (l10p1 (val x)); linarith only [this])
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hs)]
      have k1 := word_ge hx (by norm_num) hs
      rw [wa_30] at k1
      obtain ⟨s0, s1, -, -⟩ := val_word_sign x hx
      have k2 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000 := by
        by_contra k
        have hneg := s1 (by omega)
        have := word_ge hx (c := 0x3ff0000000000000) (by norm_num) (by omega)
        rw [wa_one, abs_of_nonpos hneg] at this
        linarith only [this, hx1]
      have k3 := sp64_fin_lt hx
      rw [ite_eq_left_of_eq_true _ _ (eq_true k2),
        ite_eq_left_of_eq_true _ _ (eq_true (show ExecFloat.Binary.toNatBits x % 2 ^ 63 <
          0x7ff0000000000000 by omega))]
      obtain ⟨-, g⟩ := dom_of_word k2 (by omega)
      obtain ⟨f1, f2, e, -, hF⟩ := mainP_spec hI hP hx g k1 (by omega)
      have fs : Fin64 ((mainP W x).1 + (mainP W x).2) := add_fin f1 f2 (by
        have := abs_sub_abs_le_abs_sub (val (mainP W x).1 + val (mainP W x).2) (l10p1 (val x))
        have : (400 : ℝ) ≤ 2 ^ (1023 : ℤ) := by norm_num
        nlinarith only [this, ‹|_| - |_| ≤ _›, e, hF, abs_nonneg (l10p1 (val x))])
      refine ⟨fs, ?_⟩
      rw [add_val fs]
      apply rn_faith'
      exact e.trans (by have := abs_nonneg (l10p1 (val x)); nlinarith only [this])
  · have hb := toNatBits_lt64 x
    rw [p0P_eq, ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
      ite_eq_right_of_eq_false _ _ (eq_false (by omega))]
    by_cases k1 : ExecFloat.Binary.toNatBits x < 0xbff0000000000000
    · have k2 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := fun k => hd ⟨k1, k⟩
      simp only [k1, k2, ↓reduceIte]
    · simp only [k1, ↓reduceIte]
  · have := sp64_zero hx h0
    rw [p0P_eq, this]
    simp only [show (0 : ℕ) < 0x3c30000000000000 by norm_num, ↓reduceIte]
    exact zero_mulC this

end Mathri.Log10p1
