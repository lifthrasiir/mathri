/-
The binary64 `sinh` program of every mode (`Mathri.Sinh.shaF`) is faithful in round-down, round-up
and round-toward-zero on `|x| < 700` (`sha_spec`), path by path on `a = |x|`, as `cosh`'s
(`Mathri.Sinh.cha_spec`), with the sign put back by negation:

* below `2^-26`, `x` itself (`shaTiny`);
* `shaSmall_spec`: `fixDD(a, a·(a²·q))` (`Mathri.Sinh.shaSmall_real`, in `SinhSmall`);
* `shaMid_spec`: `th - N` with `th - h` exact (`Mathri.F64.f2s_first_onGrid` on `th + (-N)`), then
  `Mathri.Sinh.shaMid_real`;
* `shaBig_spec`: `fixDD(th, fl)`, `e^-a` dropped (`Mathri.Sinh.shaBig_real`).
-/
module

public import Mathri.Sinh.F64.AnyMode.SinhFn
public import Mathri.Sinh.F64.AnyMode.CoshSpec
import Mathri.Sinh.F64.AnyMode.CoshPath
import Mathri.Sinh.F64.AnyMode.CoshErr
import Mathri.Sinh.F64.AnyMode.SinhErr
import Mathri.Sinh.F64.AnyMode.SinhSmall
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.Real.Sinh
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.ModeZiv
import Mathri.F64.Scale
import Mathri.F64.Sign
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Sinh

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (E64eWords Ef64Inst acKer)

set_option exponentiation.threshold 2000

/-! ## Constants and real facts -/

private theorem s3_spec : Fin64 (d64 wS3d) ∧ val (d64 wS3d) = 6004799503160661 / 2 ^ 55 := by
  obtain ⟨f, v⟩ := of_decodes (w := wS3d) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩
private theorem s5_spec : Fin64 (d64 wS5d) ∧ val (d64 wS5d) = 4803839602528529 / 2 ^ 59 := by
  obtain ⟨f, v⟩ := of_decodes (w := wS5d) (q := 4803839602528529 / 2 ^ 59) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩
private theorem s7_spec : Fin64 (d64 wS7d) ∧ val (d64 wS7d) = 3660068268593165 / 2 ^ 64 := by
  obtain ⟨f, v⟩ := of_decodes (w := wS7d) (q := 3660068268593165 / 2 ^ 64) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩
private theorem s9_spec : Fin64 (d64 wS9d) ∧ val (d64 wS9d) = 1626697008263629 / 2 ^ 69 := by
  obtain ⟨f, v⟩ := of_decodes (w := wS9d) (q := 1626697008263629 / 2 ^ 69) (by decide +kernel)
  exact ⟨f, by rw [v]; norm_num⟩

private theorem wordAbs_t3 : wordAbs 0x3fc0000000000000 = 1 / 8 := by unfold wordAbs; norm_num

/-- `(e^a·2^-ie - e^-a·2^-ie)·2^(ie - 1) = sinh a`. -/
private theorem sinh_scale (t : ℝ) (ie : ℤ) :
    (Real.exp t * 2 ^ (-ie) - Real.exp (-t) * 2 ^ (-ie)) * 2 ^ (ie - 1) = Real.sinh t := by
  rw [Real.sinh_eq, ← sub_mul, mul_assoc, ← zpow_add₀ (by norm_num),
    show -ie + (ie - 1) = (-1 : ℤ) by ring, zpow_neg_one]
  ring

/-- Below `2^-26`, `a` is within an ulp of `sinh a`. -/
private theorem sinh_tiny' {a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2 ^ 26) :
    |a - Real.sinh a| ≤ ulp (Real.sinh a) := by
  have hs := Real.self_le_sinh_iff.2 h0
  have ht := abs_le.1 (Mathri.Real.sinh_taylor9 h0 (h1.trans (by norm_num)))
  have h2 : a ^ 2 ≤ 1 / 2 ^ 52 := by
    have := pow_le_pow_left₀ h0 h1 2; norm_num at this ⊢; linarith only [this]
  have h3 : a ^ 3 ≤ a / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_left h2 h0
    rw [show a ^ 3 = a * a ^ 2 by ring]; linarith only [this]
  have hk : ∀ n : ℕ, a ^ (n + 2) ≤ a ^ n := fun n => by
    have := mul_le_mul_of_nonneg_left (h2.trans (by norm_num : (1 : ℝ) / 2 ^ 52 ≤ 1))
      (pow_nonneg h0 n)
    rw [show a ^ (n + 2) = a ^ n * a ^ 2 by ring]; linarith only [this]
  have h5 := hk 3
  have h7 := hk 5
  have h9 := hk 7
  have h11 := hk 9
  have h30 : 0 ≤ a ^ 3 := by positivity
  have hu := ulp_ge (Real.sinh a)
  rw [abs_of_nonneg (h0.trans hs), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  rw [abs_of_nonpos (by linarith only [hs])]
  norm_num at h5 h7 h9 h11
  linarith only [ht.2, h3, h5, h7, h9, h11, hu, hs, h30]

/-- An odd function's bound at `|v|` gives it at `v`, with the sign put back. -/
private theorem sinh_odd' {v r : ℝ} (h : |r - Real.sinh (|v|)| ≤ ulp (Real.sinh (|v|))) :
    (0 ≤ v → |r - Real.sinh v| ≤ ulp (Real.sinh v)) ∧
      (v ≤ 0 → |-r - Real.sinh v| ≤ ulp (Real.sinh v)) := by
  refine ⟨fun hv => by rwa [abs_of_nonneg hv] at h, fun hv => ?_⟩
  rw [abs_of_nonpos hv, Real.sinh_neg, ulp_neg] at h
  rwa [show -r - Real.sinh v = -(r - -Real.sinh v) by ring, abs_neg]

/-! ## The paths -/

theorem shaTiny {x : Binary64} (_hx : Fin64 x) (hxa : |val x| < 1 / 2 ^ 26) :
    |val x - Real.sinh (val x)| ≤ ulp (Real.sinh (val x)) := by
  have h := sinh_tiny' (abs_nonneg (val x)) hxa.le
  rcases le_total 0 (val x) with h0 | h0
  · exact (sinh_odd' (r := |val x|) h).1 h0 |>.trans_eq' (by rw [abs_of_nonneg h0])
  · have := (sinh_odd' (r := |val x|) h).2 h0
    rwa [abs_of_nonpos h0, neg_neg] at this

set_option maxHeartbeats 1000000 in
theorem shaSmall_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {a : Binary64}
    (ha : Fin64 a) (h1 : 1 / 2 ^ 26 ≤ val a) (h2 : val a ≤ 1 / 8) :
    Fin64 (shaSmall m a) ∧ |val (shaSmall m a) - Real.sinh (val a)| ≤ ulp (Real.sinh (val a)) := by
  obtain ⟨f3, v3⟩ := s3_spec
  obtain ⟨f5, v5⟩ := s5_spec
  obtain ⟨f7, v7⟩ := s7_spec
  obtain ⟨f9, v9⟩ := s9_spec
  have ha0 : 0 < val a := lt_of_lt_of_le (by norm_num) h1
  have ha1 : |val a| ≤ 1 := by rw [abs_of_pos ha0]; linarith only [h2]
  have b3 : |val (d64 wS3d)| ≤ 1 := by rw [v3]; norm_num
  have b5 : |val (d64 wS5d)| ≤ 1 := by rw [v5]; norm_num
  have b7 : |val (d64 wS7d)| ≤ 1 := by rw [v7]; norm_num
  have b9 : |val (d64 wS9d)| ≤ 1 := by rw [v9]; norm_num
  obtain ⟨gs, es, bs⟩ := rm_mul m ha ha ha1 ha1 (by norm_num)
  have bs' : |val (ExecFloat.Binary.mul a a m)| ≤ 3 := bs.trans (by norm_num)
  obtain ⟨g3, e3, c3⟩ := rm_fma m gs f9 f7 bs' b9 b7 (by norm_num)
  obtain ⟨g2, e2, c2⟩ := rm_fma m gs g3 f5 bs' (c3.trans (by norm_num : 2 * (3 * 1 + 1) + 1 ≤ (9 : ℝ)))
    b5 (by norm_num)
  obtain ⟨gq, eq, cq⟩ := rm_fma m gs g2 f3 bs'
    (c2.trans (by norm_num : 2 * (3 * 9 + 1) + 1 ≤ (57 : ℝ))) b3 (by norm_num)
  obtain ⟨gt, et, ct⟩ := rm_mul m gs gq bs'
    (cq.trans (by norm_num : 2 * (3 * 57 + 1) + 1 ≤ (345 : ℝ))) (by norm_num)
  obtain ⟨gl, el, -⟩ := rm_mul m ha gt ha1
    (ct.trans (by norm_num : 2 * (3 * 345) + 1 ≤ (2071 : ℝ))) (by norm_num)
  have hC3 : |val (d64 wS3d) - 1 / 6| ≤ 1 / 2 ^ 56 := by rw [v3]; norm_num
  have hC5 : |val (d64 wS5d) - 1 / 120| ≤ 1 / 2 ^ 62 := by rw [v5]; norm_num
  have hC7 : |val (d64 wS7d) - 1 / 5040| ≤ 1 / 2 ^ 72 := by rw [v7]; norm_num
  have hC9 : |val (d64 wS9d) - 1 / 362880| ≤ 1 / 2 ^ 72 := by rw [v9]; norm_num
  obtain ⟨hV, hl⟩ := shaSmall_real h1 h2 hC3 hC5 hC7 hC9 (weakM es) (weakM e3) (weakM e2)
    (weakM eq) (weakM et) (weakM el)
  have hs0 : val a ≤ Real.sinh (val a) := Real.self_le_sinh_iff.2 ha0.le
  unfold shaSmall
  dsimp only
  exact fixDD_faithful hm ha gl (by rw [abs_of_pos ha0]; exact le_trans (by norm_num) h1)
    (by rw [abs_of_pos ha0]; exact h2.trans (by norm_num)) hl
    (by rw [abs_of_pos (by linarith only [hs0, ha0])]; exact le_trans (by norm_num) (h1.trans hs0))
    hV

set_option maxHeartbeats 1000000 in
theorem shaBig_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {a : Binary64} (ha : Fin64 a) (h1 : 22 < val a) (h2 : val a < 700) :
    Fin64 (ExecFloat.Binary.mul (scaleF (fixDD m (acKer E m a).1 (acKer E m a).2.1)
      (acKer E m a).2.2) (d64 wHalfC) m) ∧
    |val (ExecFloat.Binary.mul (scaleF (fixDD m (acKer E m a).1 (acKer E m a).2.1)
      (acKer E m a).2.2) (d64 wHalfC) m) - Real.sinh (val a)| ≤ ulp (Real.sinh (val a)) := by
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
  obtain ⟨hV, hl4, hpos, hpos3⟩ := shaBig_real t1 t2 hfl hA hB0 hBA
  obtain ⟨Ar1, Ar2⟩ := ker_range t1 t2 hfl hA
  have hth : |val th| = val th := abs_of_pos (by linarith only [t1])
  obtain ⟨fy, ey⟩ := fixDD_faithful hm fth ffl (by rw [hth]; exact le_trans (by norm_num) t1)
    (by rw [hth]; exact t2.trans (by norm_num)) hl4
    (by rw [abs_of_pos (by linarith only [hpos])]; exact le_trans (by norm_num) hpos) hV
  obtain ⟨ie1, ie2⟩ := ie_range (by linarith only [h1]) h2.le Ar1 Ar2
  have := chaOut m fy hsc (v := A - B) (by linarith only [hpos]) (by linarith only [hpos3])
    ie1 ie2 ey
  rwa [hAd, hBd, sinh_scale] at this

set_option maxHeartbeats 2000000 in
theorem shaMid_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {a : Binary64} (ha : Fin64 a) (h1 : 1 / 8 ≤ val a) (h2 : val a ≤ 22) :
    Fin64 (ExecFloat.Binary.mul (scaleF (fixDD m (shaMidHL m (acKer E m a) (acKer E m (-a))).1
      (shaMidHL m (acKer E m a) (acKer E m (-a))).2) (acKer E m a).2.2) (d64 wHalfC) m) ∧
    |val (ExecFloat.Binary.mul (scaleF (fixDD m (shaMidHL m (acKer E m a) (acKer E m (-a))).1
      (shaMidHL m (acKer E m a) (acKer E m (-a))).2) (acKer E m a).2.2) (d64 wHalfC) m) -
      Real.sinh (val a)| ≤ ulp (Real.sinh (val a)) := by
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
  unfold shaMidHL
  dsimp only
  set A := Real.exp (val a) * 2 ^ (-ie) with hAd
  set B := Real.exp (-val a) * 2 ^ (-ie2) with hBd
  obtain ⟨Ar1, Ar2⟩ := ker_range t1 t2 hfl hA
  obtain ⟨Br1, Br2⟩ := ker_range u1 u2 hfl2 hB
  obtain ⟨ie1, ie1'⟩ := ie_range ha0.le (by linarith only [h2]) Ar1 Ar2
  have hP : B * 2 ^ (ie2 - ie) = Real.exp (-val a) * 2 ^ (-ie) := by
    rw [hBd, mul_assoc, ← zpow_add₀ (by norm_num)]; congr 2; ring
  have hPA : Real.exp (-val a) * 2 ^ (-ie) * Real.exp (2 * val a) = A := by
    rw [hAd, mul_comm (Real.exp (-val a)), mul_assoc, ← Real.exp_add]; ring_nf
  obtain ⟨k1, k2⟩ := chaK_range h2 Ar1 Ar2 Br1 Br2 hP hPA ha0.le
  obtain ⟨fD, vD⟩ := chaD_spec hsc hsc2 (by omega) k2
  set D := chaD sb sb2
  have hD0 : 0 < val D := by rw [vD]; positivity
  have hBD0 : 0 ≤ B * val D := mul_nonneg (by linarith only [Br1]) hD0.le
  have hAB4 : (1 + 1 / 4) * (B * val D) ≤ A := by
    rw [vD, hP, ← hPA]
    have := Real.add_one_le_exp (2 * val a)
    have hq : (0 : ℝ) ≤ Real.exp (-val a) * 2 ^ (-ie) := by positivity
    have := mul_le_mul_of_nonneg_left (show 1 + 1 / 4 ≤ Real.exp (2 * val a) by
      linarith only [this, h1]) hq
    linarith only [this]
  have hAB : (1 + 1 / 2 ^ 10) * (B * val D) ≤ A := by linarith only [hAB4, hBD0]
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
  -- `h = th - N`
  have bth : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [t1])]; exact t2
  have bN : |val N| ≤ 2 := by rw [abs_of_nonneg hN0]; linarith only [hNle, t2]
  have s4 : |val th - val N| ≤ 2 := by
    rw [abs_of_nonneg (by linarith only [hNle])]; linarith only [t2, hN0]
  obtain ⟨gh, eh⟩ := subM_err m fth fN (s4.trans (by norm_num))
  obtain ⟨-, vh⟩ := subM_spec m fth fN (s4.trans (by norm_num))
  set h := ExecFloat.Binary.sub th N m
  have eh' := weakM eh
  rw [vN] at eh'
  -- `th - h`, exact
  have hthb : (2 : ℝ) ^ (-1000 : ℤ) ≤ |val th| :=
    by rw [abs_of_pos (by linarith only [t1])]; exact le_trans (by norm_num) t1
  have gd : OnGrid (val th - val h) := by
    rw [vh, sub_eq_add_neg (val th) (val N)]
    exact f2s_first_onGrid m (onGrid_val fth) (onGrid_neg (onGrid_val fN))
      (by rw [abs_neg, abs_of_nonneg hN0, abs_of_pos (by linarith only [t1])]; exact hNle) hthb
  have dh : |val h - (val th - val N)| ≤ 1 := by
    have := weakM eh
    linarith only [this, s4]
  have bd : |val th - val h| ≤ 3 := by
    have := abs_le.1 dh
    rw [abs_le]; constructor <;> linarith only [this.1, this.2, hN0, hNle, t2]
  obtain ⟨fd, vd⟩ := subM_exact m fth gh (bd.trans (by norm_num)) gd
  set d := ExecFloat.Binary.sub th h m
  -- `e = (th - h) - N`
  have s5 : |val d - val N| ≤ 5 := by
    rw [vd]; exact (abs_sub _ _).trans (by linarith only [bd, bN])
  obtain ⟨ge, ee⟩ := subM_err m fd fN (s5.trans (by norm_num))
  set e := ExecFloat.Binary.sub d N m
  have ee' := weakM ee
  rw [vd, vN] at ee'
  have be : |val e| ≤ 6 := by
    have := abs_le_of_sub ee'
    have := mul_le_mul_of_nonneg_left (show |val th - val h - val th2 * val D| ≤ 5 by
      rw [← vN, ← vd]; exact s5) (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
    have h5 : |val th - val h - val th2 * val D| ≤ 5 := by rw [← vN, ← vd]; exact s5
    linarith only [‹|val e| ≤ _›, this, h5]
  -- `f = fma(-fl2, D, fl)`
  have ffl2' := neg_fin ffl2
  have vfl2' : val (-fl2) = -val fl2 := val_neg ffl2
  have bfl : |val fl| ≤ 1 := hfl.trans (by linarith only [t2])
  have bfl2 : |val (-fl2)| ≤ 1 := by rw [vfl2', abs_neg]; exact hfl2.trans (by linarith only [u2])
  have bD : |val D| ≤ 2 := by rw [abs_of_pos hD0]; exact hD2
  obtain ⟨gf, ef, bf⟩ := rm_fma m ffl2' fD ffl bfl2 bD bfl (by norm_num)
  set f := ExecFloat.Binary.fma (-fl2) D fl m
  have ef' := weakM ef
  rw [vfl2'] at ef'
  -- `l = f + e`
  obtain ⟨gl, el, -⟩ := rm_add m gf ge bf be (by norm_num)
  set l := ExecFloat.Binary.add f e m
  have el' := weakM el
  obtain ⟨hV, hl4, hh1, hh2, hVpos, hV3⟩ :=
    shaMid_real t1 t2 u1 hfl hfl2 hA hB hD0 hNth hAB4 eh' ee' ef' el'
  have hhabs : |val h| = val h := abs_of_pos (by linarith only [hh1])
  obtain ⟨fy, ey⟩ := fixDD_faithful hm gh gl (by rw [hhabs]; exact le_trans (by norm_num) hh1)
    (by rw [hhabs]; exact hh2.trans (by norm_num)) hl4
    (by rw [abs_of_pos (by linarith only [hVpos])]; exact le_trans (by norm_num) hVpos) hV
  have := chaOut m fy hsc (v := A - B * val D) (by linarith only [hVpos])
    (by linarith only [hV3]) ie1 ie1' ey
  rwa [vD, hP, hAd, sinh_scale] at this

/-! ## The program -/

/-- The paths on `a = |x|` from `2^-26` up, within an ulp of `sinh a`. -/
private theorem shaR_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700)
    (h26 : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x3e50000000000000) :
    Fin64 (shaR E m (ExecFloat.Binary.abs x)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask)) ∧
    |val (shaR E m (ExecFloat.Binary.abs x)
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask)) - Real.sinh (|val x|)| ≤
      ulp (Real.sinh (|val x|)) := by
  have hw := word64_abs_toNat x
  have fa := abs_fin hx
  have va := val_abs hx
  have g26 := ge_of_word hx (c := 0x3e50000000000000) (by norm_num) h26
  rw [wordAbs_t26'] at g26
  unfold shaR
  simp only [wAbsMask] at *
  rw [hw, ← va]
  by_cases h3 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT3.toNat
  · rw [ite_eq_left h3]
    have := (word_cmp hx (c := 0x3fc0000000000000) (by norm_num)).1 h3
    rw [wordAbs_t3] at this
    exact shaSmall_spec hm fa (by rw [va]; exact g26) (by rw [va]; exact this.le)
  rw [ite_eq_right h3]
  have g3 := ge_of_word hx (c := 0x3fc0000000000000) (by norm_num) h3
  rw [wordAbs_t3] at g3
  obtain ⟨f22, v22⟩ := t22_spec'
  by_cases h22 : (d64 wT22 : Binary64) < ExecFloat.Binary.abs x
  · rw [ite_eq_left h22]
    have := (lt_iff f22 fa).1 h22
    rw [v22] at this
    exact shaBig_spec hI hm fa this (by rw [va]; exact hxa)
  · rw [ite_eq_right h22]
    have := (lt_iff f22 fa).not.1 h22
    rw [v22, not_lt] at this
    exact shaMid_spec hI hm fa (by rw [va]; exact g3) this

/-- **Faithful in round-down, round-up and round-toward-zero** on `|x| < 700`. -/
theorem sha_spec {E : E64eWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ}
    (hI : Ef64Inst E inv M l2l c3 c4) {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero)
    {x : Binary64} (hx : Fin64 x) (hxa : |val x| < 700) :
    Fin64 (shaF E m x) ∧ |val (shaF E m x) - Real.sinh (val x)| ≤ ulp (Real.sinh (val x)) := by
  have hw := word64_abs_toNat x
  have haeq : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x % 2 ^ 63) : Binary64) =
      ExecFloat.Binary.abs x := (abs_eq_word x).symm
  unfold shaF
  dsimp only
  by_cases h26 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wT26.toNat
  · have h26' : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat <
        wT26.toNat := by simp only [wAbsMask] at *; rw [hw]; exact h26
    rw [ite_eq_left h26']
    have := (word_cmp hx (c := 0x3e50000000000000) (by norm_num)).1 h26
    rw [wordAbs_t26'] at this
    exact ⟨hx, shaTiny hx this⟩
  have h26' : ¬ (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat <
      wT26.toNat := by simp only [wAbsMask] at *; rw [hw]; exact h26
  rw [ite_eq_right h26']
  have hax : (ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& wAbsMask).toNat : Binary64) =
      ExecFloat.Binary.abs x := by simp only [wAbsMask]; rw [hw, haeq]
  rw [hax]
  obtain ⟨fr, er⟩ := shaR_spec hI hm hx hxa h26
  obtain ⟨o1, o2⟩ := sinh_odd' er
  obtain ⟨hs0, hs1, -, -⟩ := val_word_sign x hx
  have hsg : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x)).toNat = ExecFloat.Binary.toNatBits x :=
    word64_toNat x
  rw [hsg, show wSignB.toNat = 2 ^ 63 from rfl]
  split_ifs with hs
  · exact ⟨fr, o1 (hs0 hs)⟩
  · exact ⟨neg_fin fr, by rw [val_neg fr]; exact o2 (hs1 (by omega))⟩

end Mathri.Sinh
