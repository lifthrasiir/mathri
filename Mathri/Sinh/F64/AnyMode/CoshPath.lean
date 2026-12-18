/-
The binary64 `cosh` program of every mode (`Mathri.Sinh.chaF`): its middle and big paths on the
kernels of `exp_cr` (`chaMid_spec`, `chaBig_spec`), and the whole program, faithful in round-down,
round-up and round-toward-zero on `|x| < 700` (`cha_spec`).
-/
module

public import Mathri.Sinh.F64.AnyMode.CoshSpec
import Mathri.Sinh.F64.AnyMode.CoshErr
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (E64eWords Ef64Inst acKer)

set_option exponentiation.threshold 2000

theorem t22_spec' : Fin64 (d64 wT22) ∧ val (d64 wT22) = 22 := by
  obtain ⟨f, v⟩ := of_decodes (w := wT22) (q := 22) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem one_spec' : Fin64 (d64 wOneC) ∧ val (d64 wOneC) = 1 := by
  obtain ⟨f, v⟩ := of_decodes (w := wOneC) (q := 1) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

theorem log2_lt' : Real.log 2 < 6932 / 10000 := by
  have h2 := Real.log_two_lt_d9; norm_num at h2 ⊢; linarith only [h2]

theorem log2_gt' : 6931 / 10000 < Real.log 2 := by
  have h2 := Real.log_two_gt_d9; norm_num at h2 ⊢; linarith only [h2]

theorem two_pow_exp (n : ℕ) : (2 : ℝ) ^ n = Real.exp (n * Real.log 2) := by
  rw [← Real.exp_log (by positivity : (0 : ℝ) < 2 ^ n), Real.log_pow]

/-- `(e^a·2^-ie + e^-a·2^-ie)·2^(ie - 1) = cosh a`. -/
theorem cosh_scale (t : ℝ) (ie : ℤ) :
    (Real.exp t * 2 ^ (-ie) + Real.exp (-t) * 2 ^ (-ie)) * 2 ^ (ie - 1) = Real.cosh t := by
  rw [Real.cosh_eq, ← add_mul, mul_assoc, ← zpow_add₀ (by norm_num),
    show -ie + (ie - 1) = (-1 : ℤ) by ring, zpow_neg_one]
  ring

/-! ## The big path -/

set_option maxHeartbeats 1000000 in
theorem chaBig_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {a : Binary64} (ha : Fin64 a) (h1 : 22 < val a) (h2 : val a < 700) :
    Fin64 (ExecFloat.Binary.mul (scaleF (fixDD m (acKer E m a).1 (acKer E m a).2.1)
      (acKer E m a).2.2) (d64 wHalfC) m) ∧
    |val (ExecFloat.Binary.mul (scaleF (fixDD m (acKer E m a).1 (acKer E m a).2.1)
      (acKer E m a).2.2) (d64 wHalfC) m) - Real.cosh (val a)| ≤ ulp (Real.cosh (val a)) := by
  obtain ⟨ie, hsc, fth, ffl, t1, t2, hfl, hA⟩ :=
    chaKer hI m ha (by rw [abs_of_pos (by linarith only [h1])]; linarith only [h2])
  generalize acKer E m a = k at *
  obtain ⟨th, fl, sb⟩ := k
  dsimp only at *
  have hp : (0 : ℝ) < 2 ^ (-ie) := by positivity
  set A := Real.exp (val a) * 2 ^ (-ie) with hAd
  set B := Real.exp (-val a) * 2 ^ (-ie) with hBd
  have hB0 : 0 ≤ B := by positivity
  have h63 : (2 : ℝ) ^ 63 ≤ Real.exp (2 * val a) := by
    rw [two_pow_exp]; exact Real.exp_le_exp.2 (by push_cast; linarith only [log2_lt', h1])
  have hBA : B ≤ A / 2 ^ 63 := by
    rw [le_div_iff₀ (by norm_num)]
    have e : Real.exp (val a) = Real.exp (-val a) * Real.exp (2 * val a) := by
      rw [← Real.exp_add]; ring_nf
    have := mul_le_mul_of_nonneg_left h63 (Real.exp_pos (-val a)).le
    rw [← e] at this
    have := mul_le_mul_of_nonneg_right this hp.le
    rw [hAd, hBd]; linarith only [this]
  obtain ⟨hV, hl4, hpos⟩ := chaBig_real t1 t2 hfl hA hB0 hBA
  obtain ⟨Ar1, Ar2⟩ := ker_range t1 t2 hfl hA
  have hth : |val th| = val th := abs_of_pos (by linarith only [t1])
  obtain ⟨fy, ey⟩ := fixDD_faithful hm fth ffl (by rw [hth]; exact le_trans (by norm_num) t1)
    (by rw [hth]; exact t2.trans (by norm_num)) hl4
    (by rw [abs_of_pos (by linarith only [hpos])]; exact le_trans (by norm_num) hpos) hV
  obtain ⟨ie1, ie2⟩ := ie_range (by linarith only [h1]) h2.le Ar1 Ar2
  have := chaOut m fy hsc (v := A + B) (by linarith only [hpos])
    (by have : A / 2 ^ 63 ≤ A := div_le_self (by linarith only [Ar1]) (by norm_num)
        linarith only [hBA, this, Ar2]) ie1 ie2 ey
  rwa [hAd, hBd, cosh_scale] at this

/-! ## The middle path -/

/-- `D = 2^(ie2 - ie)` from the words of the two kernels. -/
theorem chaD_spec {sb sb2 : BitVec 64} {ie ie2 : ℤ}
    (hsc : (sb >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52))
    (hsc2 : (sb2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie2 * 2 ^ 52))
    (h1 : -1022 ≤ ie2 - ie) (h2 : ie2 - ie ≤ 2) :
    Fin64 (chaD sb sb2) ∧ val (chaD sb sb2) = 2 ^ (ie2 - ie) := by
  obtain ⟨f1, v1⟩ := one_spec'
  have hw : BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (d64 wOneC)) = 0x3ff0000000000000#64 := by
    unfold d64 wOneC
    rw [ExecFloat.Binary.toNatBits_ofNatBits_of_lt _ (by change _ < 2 ^ 64; norm_num)]
  have e : chaD sb sb2 = ExecFloat.Binary.ofNatBits (BitVec.ofNat 64
      (ExecFloat.Binary.toNatBits (d64 wOneC)) + BitVec.ofInt 64 ((ie2 - ie) * 2 ^ 52)).toNat := by
    unfold chaD
    rw [hsc, hsc2, hw, show (ie2 - ie) * 2 ^ 52 = ie2 * 2 ^ 52 - ie * 2 ^ 52 by ring,
      Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]
  rw [e]
  have p1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (ie2 - ie) := zpow_le_zpow_right₀ (by norm_num) h1
  have p2 : (2 : ℝ) ^ (ie2 - ie) ≤ 2 ^ (2 : ℤ) := zpow_le_zpow_right₀ (by norm_num) h2
  obtain ⟨f, v⟩ := scale_word f1 (ie2 - ie) (by rw [v1]; norm_num) (by rw [v1, one_mul]; exact p1)
    (by rw [v1, one_mul]; exact p2.trans_lt (by norm_num))
  exact ⟨f, by rw [v, v1, one_mul]⟩

/-- The exponents of the two kernels. -/
theorem chaK_range {t A B P : ℝ} {ie ie2 : ℤ} (ht : t ≤ 22)
    (hA1 : 1 / 2 ≤ A) (hA2 : A ≤ 3) (hB1 : 1 / 2 ≤ B) (hB2 : B ≤ 3)
    (hP : B * 2 ^ (ie2 - ie) = P) (hPA : P * Real.exp (2 * t) = A) (ht0 : 0 ≤ t) :
    -67 ≤ ie2 - ie ∧ ie2 - ie ≤ 2 := by
  have hE1 : 1 ≤ Real.exp (2 * t) := Real.one_le_exp (by linarith only [ht0])
  have hE2 : Real.exp (2 * t) ≤ 2 ^ 64 := by
    rw [two_pow_exp]; exact Real.exp_le_exp.2 (by push_cast; linarith only [log2_gt', ht])
  have hP1 : P ≤ 3 := by nlinarith only [hPA, hE1, hA2, hB1, hP]
  have hP2 : 1 / 2 ^ 66 ≤ P := by
    by_contra hc
    have hP0 : P * Real.exp (2 * t) ≤ 1 / 2 ^ 66 * 2 ^ 64 := by
      have : 0 ≤ P := by
        rw [← hP]; exact mul_nonneg (by linarith only [hB1]) (by positivity)
      exact mul_le_mul (by linarith only [hc]) hE2 (by positivity) (by norm_num)
    linarith only [hP0, hPA, hA1]
  constructor
  · by_contra hc
    have : (2 : ℝ) ^ (ie2 - ie) ≤ 2 ^ (-68 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul hB2 this (by positivity) (by norm_num)
    rw [hP] at this; norm_num at this; linarith only [this, hP2]
  · by_contra hc
    have : (2 : ℝ) ^ (3 : ℤ) ≤ 2 ^ (ie2 - ie) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have := mul_le_mul hB1 this (by norm_num) (by linarith only [hB1])
    rw [hP] at this; norm_num at this; linarith only [this, hP1]

set_option maxHeartbeats 2000000 in
theorem chaMid_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {a : Binary64} (ha : Fin64 a) (h1 : 1 / 2 ^ 11 ≤ val a) (h2 : val a ≤ 22) :
    Fin64 (ExecFloat.Binary.mul (scaleF (fixDD m (chaMidHL m (acKer E m a) (acKer E m (-a))).1
      (chaMidHL m (acKer E m a) (acKer E m (-a))).2) (acKer E m a).2.2) (d64 wHalfC) m) ∧
    |val (ExecFloat.Binary.mul (scaleF (fixDD m (chaMidHL m (acKer E m a) (acKer E m (-a))).1
      (chaMidHL m (acKer E m a) (acKer E m (-a))).2) (acKer E m a).2.2) (d64 wHalfC) m) -
      Real.cosh (val a)| ≤ ulp (Real.cosh (val a)) := by
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  have fn := neg_fin ha
  have vn : val (-a) = -val a := val_neg ha
  obtain ⟨ie, hsc, fth, ffl, t1, t2, hfl, hA⟩ :=
    chaKer hI m ha (by rw [abs_of_pos ha0]; linarith only [h2])
  obtain ⟨ie2, hsc2, fth2, ffl2, u1, u2, hfl2, hB⟩ :=
    chaKer hI m fn (by rw [vn, abs_neg, abs_of_pos ha0]; linarith only [h2])
  rw [vn] at hB
  generalize acKer E m a = k at *
  generalize acKer E m (-a) = k2 at *
  obtain ⟨th, fl, sb⟩ := k
  obtain ⟨th2, fl2, sb2⟩ := k2
  dsimp only at *
  unfold chaMidHL
  dsimp only
  set A := Real.exp (val a) * 2 ^ (-ie) with hAd
  set B := Real.exp (-val a) * 2 ^ (-ie2) with hBd
  obtain ⟨Ar1, Ar2⟩ := ker_range t1 t2 hfl hA
  obtain ⟨Br1, Br2⟩ := ker_range u1 u2 hfl2 hB
  obtain ⟨ie1, ie1'⟩ := ie_range ha0.le (by linarith only [h2]) Ar1 Ar2
  -- `B·2^(ie2 - ie) = e^-a·2^-ie`, `A = that·e^(2a)`
  have hP : B * 2 ^ (ie2 - ie) = Real.exp (-val a) * 2 ^ (-ie) := by
    rw [hBd, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  have hPA : Real.exp (-val a) * 2 ^ (-ie) * Real.exp (2 * val a) = A := by
    rw [hAd, mul_comm (Real.exp (-val a)), mul_assoc, ← Real.exp_add]; ring_nf
  obtain ⟨k1, k2⟩ := chaK_range h2 Ar1 Ar2 Br1 Br2 hP hPA ha0.le
  obtain ⟨fD, vD⟩ := chaD_spec hsc hsc2 (by omega) k2
  set D := chaD sb sb2
  have hD0 : 0 < val D := by rw [vD]; positivity
  have hAB : (1 + 1 / 2 ^ 10) * (B * val D) ≤ A := by
    rw [vD, hP, ← hPA]
    have := Real.add_one_le_exp (2 * val a)
    have hq : (0 : ℝ) ≤ Real.exp (-val a) * 2 ^ (-ie) := by positivity
    have := mul_le_mul_of_nonneg_left (show 1 + 1 / 2 ^ 10 ≤ Real.exp (2 * val a) by
      linarith only [this, h1]) hq
    linarith only [this]
  have hNth := cha_order t1 u1 hfl hfl2 hA hB hD0 hAB
  have hD2 : val D ≤ 2 := by
    have := mul_le_mul_of_nonneg_right u1 hD0.le; linarith only [this, hNth, t2]
  -- `N = th2·D`, exact
  have hth2 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val th2| :=
    by rw [abs_of_pos (by linarith only [u1])]; exact le_trans (by norm_num) u1
  have hN1 : (2 : ℝ) ^ (-1022 : ℤ) ≤ |val th2 * 2 ^ (ie2 - ie)| := by
    rw [abs_of_pos (by positivity)]
    have : (2 : ℝ) ^ (-67 : ℤ) ≤ 2 ^ (ie2 - ie) := zpow_le_zpow_right₀ (by norm_num) k1
    have := mul_le_mul u1 this (by norm_num) (by linarith only [u1])
    exact le_trans (by norm_num) this
  obtain ⟨fN, vN⟩ := mulM_spec m fth2 fD (by
    rw [abs_mul, abs_of_pos (by linarith only [u1]), abs_of_pos hD0]
    exact le_trans (mul_le_mul u2 hD2 hD0.le (by norm_num)) (by norm_num))
  rw [vD, roundAtM_mul_two_zpow m (ie2 - ie) hth2 hN1, roundAtM_of_onGrid m (onGrid_val fth2),
    ← vD] at vN
  set N := ExecFloat.Binary.mul th2 D m
  have hN0 : 0 ≤ val N := by rw [vN]; exact mul_nonneg (by linarith only [u1]) hD0.le
  have hNle : val N ≤ val th := by rw [vN]; exact hNth
  -- `h = th + N`
  have bth : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [t1])]; exact t2
  have bN : |val N| ≤ 2 := by rw [abs_of_nonneg hN0]; linarith only [hNle, t2]
  obtain ⟨gh, eh, -⟩ := rm_add m fth fN bth bN (by norm_num)
  have s4 : |val th + val N| ≤ 4 := (abs_add_le _ _).trans (by linarith only [bth, bN])
  obtain ⟨-, vh⟩ := addM_spec m fth fN (s4.trans (by norm_num))
  set h := ExecFloat.Binary.add th N m
  have eh' := weakM eh
  rw [vN] at eh'
  -- `th - h`, exact
  have hthb : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val th| :=
    by rw [abs_of_pos (by linarith only [t1])]; exact le_trans (by norm_num) t1
  have gd : OnGrid (val th - val h) := by
    rw [vh]
    exact f2s_first_onGrid m (onGrid_val fth) (onGrid_val fN)
      (by rw [abs_of_nonneg hN0, abs_of_pos (by linarith only [t1])]; exact hNle) hthb
  have dh : |val h - (val th + val N)| ≤ 1 := by
    have := weakM eh
    have s : |val th + val N| ≤ 4 := (abs_add_le _ _).trans (by linarith only [bth, bN])
    linarith only [this, s]
  have bd : |val th - val h| ≤ 3 := by
    have := abs_le.1 dh
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hN0, hNle, t2]
  obtain ⟨fd, vd⟩ := subM_exact m fth gh (bd.trans (by norm_num)) gd
  set d := ExecFloat.Binary.sub th h m
  -- `e = (th - h) + N`
  obtain ⟨ge, ee, be⟩ := rm_add m fd fN (A := 3) (by rw [vd]; exact bd) bN (by norm_num)
  set e := ExecFloat.Binary.add d N m
  have ee' := weakM ee
  rw [vd, vN] at ee'
  -- `f = fma(fl2, D, fl)`
  have bfl : |val fl| ≤ 1 := hfl.trans (by linarith only [t2])
  have bfl2 : |val fl2| ≤ 1 := hfl2.trans (by linarith only [u2])
  have bD : |val D| ≤ 2 := by rw [abs_of_pos hD0]; exact hD2
  obtain ⟨gf, ef, bf⟩ := rm_fma m ffl2 fD ffl bfl2 bD bfl (by norm_num)
  set f := ExecFloat.Binary.fma fl2 D fl m
  have ef' := weakM ef
  -- `l = f + e`
  obtain ⟨gl, el, -⟩ := rm_add m gf ge bf be (by norm_num)
  set l := ExecFloat.Binary.add f e m
  have el' := weakM el
  obtain ⟨hV, hl4, hh1, hh2, hVpos⟩ :=
    chaMid_real t1 t2 u1 u2 hfl hfl2 hA hB hD0 hD2 hNth eh' ee' ef' el'
  have hhabs : |val h| = val h := abs_of_pos (by linarith only [hh1])
  obtain ⟨fy, ey⟩ := fixDD_faithful hm gh gl (by rw [hhabs]; exact le_trans (by norm_num) hh1)
    (by rw [hhabs]; exact hh2.trans (by norm_num)) hl4
    (by rw [abs_of_pos (by linarith only [hVpos])]; exact le_trans (by norm_num) hVpos) hV
  have hBD : B * val D ≤ A := by
    have : 0 ≤ B * val D := mul_nonneg (by linarith only [Br1]) hD0.le
    linarith only [hAB, this]
  have := chaOut m fy hsc (v := A + B * val D) (by linarith only [hVpos])
    (by linarith only [hBD, Ar2]) ie1 ie1' ey
  rwa [vD, hP, hAd, cosh_scale] at this

/-! ## The program -/

theorem ge_of_word {x : Binary64} (hx : Fin64 x) {c : ℕ} (hc : 2 ^ 52 ≤ c)
    (h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < c) : wordAbs c ≤ |val x| := by
  obtain ⟨-, h2, h3⟩ := word_cmp hx hc
  rcases Nat.eq_or_lt_of_le (not_lt.1 h) with e | l
  · exact (h2 e.symm).ge
  · exact (h3 l).le

theorem wordAbs_t26' : wordAbs 0x3e50000000000000 = 1 / 2 ^ 26 := by
  unfold wordAbs; norm_num
theorem wordAbs_t11' : wordAbs 0x3f40000000000000 = 1 / 2 ^ 11 := by
  unfold wordAbs; norm_num

/-- **Faithful in round-down, round-up and round-toward-zero** on `|x| < 700`. -/
theorem cha_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700) :
    Fin64 (chaF E m x) ∧ |val (chaF E m x) - Real.cosh (val x)| ≤ ulp (Real.cosh (val x)) := by
  have hw := word64_abs_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  have fa := abs_fin hx
  have va := val_abs hx
  have hc : Real.cosh (val x) = Real.cosh (val (ExecFloat.Binary.abs x)) := by
    rw [va, Real.cosh_abs]
  unfold chaF
  dsimp only
  simp only [wAbsMask] at *
  simp only [hw, haeq]
  by_cases h26 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT26.toNat
  · rw [ite_eq_left h26]
    have := (word_cmp hx (c := 0x3e50000000000000) (by norm_num)).1 h26
    rw [wordAbs_t26'] at this
    exact chaTiny m hx this
  rw [ite_eq_right h26]
  have g26 := ge_of_word hx (c := 0x3e50000000000000) (by norm_num) h26
  rw [wordAbs_t26'] at g26
  rw [hc]
  by_cases h11 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT11.toNat
  · rw [ite_eq_left h11]
    have := (word_cmp hx (c := 0x3f40000000000000) (by norm_num)).1 h11
    rw [wordAbs_t11'] at this
    exact chaSmall_spec hm fa (by rw [va]; exact g26) (by rw [va]; exact this.le)
  rw [ite_eq_right h11]
  have g11 := ge_of_word hx (c := 0x3f40000000000000) (by norm_num) h11
  rw [wordAbs_t11'] at g11
  obtain ⟨f22, v22⟩ := t22_spec'
  by_cases h22 : (d64 wT22 : Binary64) < ExecFloat.Binary.abs x
  · rw [ite_eq_left h22]
    have := (lt_iff f22 fa).1 h22
    rw [v22] at this
    exact chaBig_spec hI hm fa this (by rw [va]; exact hxa)
  · rw [ite_eq_right h22]
    have := (lt_iff f22 fa).not.1 h22
    rw [v22, not_lt] at this
    exact chaMid_spec hI hm fa (by rw [va]; exact g11) this

end Mathri.Sinh
