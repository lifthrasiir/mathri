/-
The exp path of the binary64 `tanh` (`Mathri.Sinh.thExpF`) on `1/8 ≤ a ≤ 20`, from the promise of
`exp`'s kernel on `-2a` (`Mathri.Exp2.E64KerOK`) at `Y = -2a/log 2 ∈ [-60, 0]`:

* `P = th·q` is exact and `F = fl·q` nearly so, with `q = 2^(ie - 1)` (`thSide`, as `cosh`'s
  `chSide`), so `V = P + F` is within `60·2^-69·A + 2^-200` of `A = 2^Y/2 = e^(-2a)/2`; Fast2Sum
  renormalizes it to `Ph + Pl` exactly;
* `nh + ((1/2 - nh) - Ph)` is `1/2 - Ph` exactly (`th_f2s_sub`, by Sterbenz or with `nh = 1/2 - Ph`),
  and `dh + (Ph - (dh - 1/2))` is `1/2 + Ph` (Fast2Sum), so `N = nh + nl` and `D = dh + dl` are
  within `2^-64` of `1/2 - A` and `1/2 + A`, and `N/D` within `2^-61` of `tanh a` (`th_ratio`);
* the quotient then rounds faithfully (`Mathri.Sinh.thDiv_spec`): `tanh a ≥ 1/9`, so half an ulp
  is at least `2^-57.2`.
-/
module

public import Mathri.Exp.F64.KernelF
public import Mathri.Sinh.F64.TanhDiv
import Mathri.Real.Tanh
public import Mathri.Sinh.F64.Kernel
public import Mathri.Atan.F64.RedEFT
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp Mathri.Exp2 Mathri.Sin FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The kernel's output, scaled -/

/-- The kernel's output on `2^Y`, `-60 ≤ Y ≤ 0`, scaled by `q = 2^(ie - 1)`: `P = th·q` and
`F = fl·q`, against `A = 2^Y/2` (`chSide` on a wider range of `Y`). -/
private theorem thSide {Y : ℝ} {r : Binary64 × Binary64 × BitVec 64} (hK : E64KerOK Y r)
    (hY1 : -60 ≤ Y) (hY2 : Y ≤ 0) :
    ∃ f : ℝ, Fin64 (r.1 * scaleF (d64 wHalf64) r.2.2) ∧
      Fin64 (r.2.1 * scaleF (d64 wHalf64) r.2.2) ∧
      |val (r.1 * scaleF (d64 wHalf64) r.2.2) + f - (2 : ℝ) ^ Y / 2| ≤
        44 / 2 ^ 69 * ((2 : ℝ) ^ Y / 2) ∧
      |f| ≤ (2 : ℝ) ^ Y / 2 / 2 ^ 12 ∧
      |val (r.2.1 * scaleF (d64 wHalf64) r.2.2) - f| ≤ 1 / 9007199254740992 * |f| + 1 / 2 ^ 200 := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr, hfl⟩ := hK
  obtain ⟨hT1, hT2, hX⟩ := e64T h1 h2
  have hie1 : -62 ≤ ie := by
    have : (-62 : ℝ) < ie := by linarith only [h1, hY1]
    have : (-62 : ℤ) < ie := by exact_mod_cast this
    omega
  have hie2 : ie ≤ 1 := by
    have : (ie : ℝ) < 2 := by linarith only [h2, hY2]
    have : ie < 2 := by exact_mod_cast this
    omega
  obtain ⟨fq, vq⟩ := chScaleQ hsb (by omega) (by omega)
  set T := (2 : ℝ) ^ (Y - ie)
  set q := scaleF (d64 wHalf64) r.2.2
  have hth := abs_le.1 herr
  have hfl' := abs_le.1 hfl
  obtain ⟨fP, vP⟩ := chMulExact fth fq vq (by linarith only [hth.1, hfl'.2, hT1])
    (by linarith only [hth.2, hfl'.1, hT2]) (by omega) (by omega)
  have hQ := two_zpow_pos (ie - 1)
  have hQ40 : (2 : ℝ) ^ (ie - 1) ≤ 2 ^ 40 := by
    have : (2 : ℝ) ^ (ie - 1) ≤ 2 ^ (40 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    simpa using this
  obtain ⟨fF, eF, -⟩ := rn_mul ffl fq (A := 1) (B := 2 ^ 40)
    (by linarith only [hfl, hT2]) (by rw [vq, abs_of_pos hQ]; exact hQ40) (by norm_num)
  have hTA : T * 2 ^ (ie - 1) = (2 : ℝ) ^ Y / 2 := by rw [hX, zpow_sub_one_eq]; ring
  refine ⟨val r.2.1 * 2 ^ (ie - 1), fP, fF, ?_, ?_, ?_⟩
  · rw [vP, show val r.1 * 2 ^ (ie - 1) + val r.2.1 * 2 ^ (ie - 1) - (2 : ℝ) ^ Y / 2 =
      (val r.1 + val r.2.1 - T) * 2 ^ (ie - 1) by rw [← hTA]; ring, abs_mul, abs_of_pos hQ, ← hTA,
      ← mul_assoc]
    exact mul_le_mul_of_nonneg_right herr hQ.le
  · rw [abs_mul, abs_of_pos hQ, ← hTA]
    calc |val r.2.1| * 2 ^ (ie - 1) ≤ T / 2 ^ 12 * 2 ^ (ie - 1) :=
          mul_le_mul_of_nonneg_right hfl hQ.le
      _ = T * 2 ^ (ie - 1) / 2 ^ 12 := by ring
  · rw [vq] at eF; exact weaken_η eF

/-- `V = P + F` against `A`. -/
private theorem th_V {A P F f : ℝ} (hA : 0 ≤ A) (hP : |P + f - A| ≤ 44 / 2 ^ 69 * A)
    (hf : |f| ≤ A / 2 ^ 12) (hF : |F - f| ≤ 1 / 9007199254740992 * |f| + 1 / 2 ^ 200) :
    |P + F - A| ≤ 60 / 2 ^ 69 * A + 1 / 2 ^ 200 ∧ A / 2 ≤ P ∧ P ≤ A * (1 + 1 / 2 ^ 11) ∧
      |F| ≤ A / 2 ^ 11 + 1 / 2 ^ 200 := by
  have p := abs_le.1 hP
  have q := abs_le.1 hF
  have r := abs_le.1 hf
  refine ⟨?_, by linarith only [p.1, r.2, hA], by linarith only [p.2, r.1, hA], ?_⟩
  · rw [abs_le]; constructor <;> linarith only [p.1, p.2, q.1, q.2, hf, hA]
  · rw [abs_le]; constructor <;> linarith only [q.1, q.2, r.1, r.2, hf, hA]

/-! ## The numerator and the denominator -/

/-- `(1/2 - nh) - P` with `nh = RN(1/2 - P)` is exact, for `0 ≤ P ≤ 1/2`. -/
private theorem th_f2s_sub {P : Binary64} (fP : Fin64 P) (hP0 : 0 ≤ val P) (hP1 : val P ≤ 1 / 2) :
    Fin64 (d64 wHalf64 - P) ∧ val (d64 wHalf64 - P) = Model.roundAt fmt (1 / 2 - val P) ∧
      Fin64 ((d64 wHalf64 - (d64 wHalf64 - P)) - P) ∧
      val ((d64 wHalf64 - (d64 wHalf64 - P)) - P) = 1 / 2 - val P - val (d64 wHalf64 - P) := by
  obtain ⟨fh, vh⟩ := half64_spec
  have gh : OnGrid (1 / 2 : ℝ) := by have := onGrid_val fh; rwa [vh] at this
  have gP := onGrid_val fP
  obtain ⟨fn, vn⟩ := Mathri.F64.sub_ok fh fP (by
    rw [vh, abs_le]; constructor <;> linarith only [hP0, hP1])
  rw [vh] at vn
  have hn1 : val (d64 wHalf64 - P) ≤ 1 / 2 := by rw [vn]; exact Mathri.F64.rn_le gh (by linarith only [hP0])
  have hn0 : 0 ≤ val (d64 wHalf64 - P) := by
    rw [vn]; exact Mathri.F64.rn_ge onGrid_zero (by linarith only [hP1])
  have g1 : OnGrid (1 / 2 - val (d64 wHalf64 - P)) := by
    by_cases hc : 1 / 4 ≤ val P
    · have e : Model.roundAt fmt (1 / 2 - val P) = 1 / 2 - val P :=
        sterbenz gh gP (by linarith only [hc]) (by linarith only [hP1])
      rw [vn, e, show (1 : ℝ) / 2 - (1 / 2 - val P) = val P by ring]; exact gP
    · have hn4 : 1 / 4 ≤ val (d64 wHalf64 - P) := by
        rw [vn]
        have := Mathri.F64.rn_ge (z := 1 / 2 - val P) (Mathri.F64.onGrid_pow 2 (by norm_num))
          (by norm_num; linarith only [hc])
        norm_num at this ⊢; exact this
      have e := sterbenz gh (onGrid_val fn) (by linarith only [hn4]) (by linarith only [hn1])
      rw [← e]; exact onGrid_roundAt _
  obtain ⟨fd, vd⟩ := Mathri.F64.sub_ex fh fn (by rw [vh]; exact g1) (by
    rw [vh, abs_le]; constructor <;> linarith only [hn0, hn1])
  rw [vh] at vd
  have g2 : OnGrid (val (d64 wHalf64 - (d64 wHalf64 - P)) - val P) := by
    rw [vd, show 1 / 2 - val (d64 wHalf64 - P) - val P =
      1 / 2 + -val P - Model.roundAt fmt (1 / 2 + -val P) by rw [vn, ← sub_eq_add_neg]; ring]
    exact add_err_onGrid gh (onGrid_neg gP)
  obtain ⟨fe, ve⟩ := Mathri.F64.sub_ex fd fP g2 (by
    rw [vd, abs_le]; constructor <;> linarith only [hn0, hn1, hP0, hP1])
  exact ⟨fn, vn, fe, by rw [ve, vd]; ring⟩

/-- The ratio `N/D` against `(1/2 - A)/(1/2 + A)`, to `31·2^-69`. -/
private theorem th_ratio {N D A : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 3903 / 10000)
    (hN : |N - (1 / 2 - A)| ≤ 60 / 2 ^ 69 * A + 1 / 2 ^ 105)
    (hD : |D - (1 / 2 + A)| ≤ 60 / 2 ^ 69 * A + 1 / 2 ^ 105) :
    |N / D - (1 / 2 - A) / (1 / 2 + A)| ≤ 31 / 2 ^ 69 := by
  have hD' := abs_le.1 hD
  have hD0 : 1 / 4 ≤ D := by linarith only [hD'.1, hA0, hA1]
  have hS0 : 0 < 1 / 2 + A := by linarith only [hA0]
  have hD1 : 49 / 100 ≤ D := by linarith only [hD'.1, hA0, hA1]
  have hP : 6 / 25 ≤ D * (1 / 2 + A) := by nlinarith only [hD1, hA0]
  have hS1 : 1 / 2 + A ≤ 1 := by linarith only [hA1]
  have hSq : 2 * A ≤ (1 / 2 + A) * (1 / 2 + A) := by
    have : 0 ≤ (1 / 2 - A) ^ 2 := sq_nonneg _
    linarith only [this]
  have hDlo : 1 / 2 + A - 1 / 2 ^ 64 ≤ D := by linarith only [hD'.1, hA0, hA1]
  have hDA : 2 * A - 1 / 2 ^ 64 ≤ D * (1 / 2 + A) := by
    have h1 : (1 / 2 + A - 1 / 2 ^ 64) * (1 / 2 + A) ≤ D * (1 / 2 + A) :=
      mul_le_mul_of_nonneg_right hDlo hS0.le
    linarith only [h1, hSq, hS1]
  rw [div_sub_div _ _ (by linarith only [hD0]) hS0.ne', abs_div,
    abs_of_pos (by linarith only [hP] : (0 : ℝ) < D * (1 / 2 + A)), div_le_iff₀ (by linarith only [hP])]
  have e : N * (1 / 2 + A) - D * (1 / 2 - A) =
      (N - (1 / 2 - A)) * (1 / 2 + A) - (1 / 2 - A) * (D - (1 / 2 + A)) := by ring
  have k1 : |(N - (1 / 2 - A)) * (1 / 2 + A)| ≤ (60 / 2 ^ 69 * A + 1 / 2 ^ 105) * (1 / 2 + A) := by
    rw [abs_mul, abs_of_pos hS0]; exact mul_le_mul_of_nonneg_right hN hS0.le
  have k2 : |(1 / 2 - A) * (D - (1 / 2 + A))| ≤ (1 / 2 - A) * (60 / 2 ^ 69 * A + 1 / 2 ^ 105) := by
    have h12 : 0 ≤ 1 / 2 - A := by linarith only [hA1]
    rw [abs_mul, abs_of_nonneg h12]; exact mul_le_mul_of_nonneg_left hD h12
  have ksum : (60 / 2 ^ 69 * A + 1 / 2 ^ 105) * (1 / 2 + A) +
      (1 / 2 - A) * (60 / 2 ^ 69 * A + 1 / 2 ^ 105) = 60 / 2 ^ 69 * A + 1 / 2 ^ 105 := by ring
  rw [e]
  have := abs_sub (((N - (1 / 2 - A)) * (1 / 2 + A))) ((1 / 2 - A) * (D - (1 / 2 + A)))
  linarith only [this, k1, k2, ksum, hP, hDA]

/-! ## The path -/

theorem thLog2_gt : 6931 / 10000 < Real.log 2 := by
  have := Real.log_two_gt_d9; linarith only [this]

/-- `-(a + a)` is `-2a`. -/
theorem th_m {a : Binary64} (fa : Fin64 a) (h : |val a| ≤ 2 ^ 60) :
    Fin64 (-(a + a)) ∧ val (-(a + a)) = -(2 * val a) := by
  obtain ⟨f, v⟩ := Mathri.F64.add_ex fa fa (by rw [← two_mul]; exact onGrid_two_mul (onGrid_val fa))
    (by rw [← two_mul, abs_mul]; norm_num; linarith only [h])
  exact ⟨neg_fin f, by rw [val_neg f, v]; ring⟩

/-- The numerator `(nh, nl)` and the denominator `(dh, dl)` of the exp path. -/
def thExpND (E : E64eWords) (a : Binary64) : Binary64 × Binary64 × Binary64 × Binary64 :=
  let r := efKer64F E (-(a + a))
  let q := scaleF (d64 wHalf64) r.2.2
  let e := Atan.a64F2S (r.1 * q) (r.2.1 * q)
  let nh := d64 wHalf64 - e.1
  let dh := d64 wHalf64 + e.1
  (nh, ((d64 wHalf64 - nh) - e.1) - e.2, dh, (e.1 - (dh - d64 wHalf64)) + e.2)

/-- `thExpND` around any kernel. -/
def thExpNDK (ker : Ker64) (a : Binary64) : Binary64 × Binary64 × Binary64 × Binary64 :=
  let r := ker (-(a + a))
  let q := scaleF (d64 wHalf64) r.2.2
  let e := Atan.a64F2S (r.1 * q) (r.2.1 * q)
  let nh := d64 wHalf64 - e.1
  let dh := d64 wHalf64 + e.1
  (nh, ((d64 wHalf64 - nh) - e.1) - e.2, dh, (e.1 - (dh - d64 wHalf64)) + e.2)

private theorem thExpND_eq (E : E64eWords) : thExpND E = thExpNDK (efKer64F E) := rfl

private theorem thExpK_ND (ker : Ker64) (dv : Binary64 → Binary64 → Binary64 → Binary64 → Binary64)
    (a : Binary64) :
    thExpK ker dv a = dv (thExpNDK ker a).1 (thExpNDK ker a).2.1 (thExpNDK ker a).2.2.1
      (thExpNDK ker a).2.2.2 :=
  rfl

private theorem thExpF_ND (E : E64eWords) (a : Binary64) :
    thExpF E a = thDivF (thExpND E a).1 (thExpND E a).2.1 (thExpND E a).2.2.1 (thExpND E a).2.2.2 :=
  rfl

/-- What the exp path's numerator and denominator satisfy, against `T = tanh a`: the hypotheses of
the quotient (`Mathri.Sinh.thDiv_spec`), `N/D` within `31·2^-69` of `T`, and `T ≥ 1/9`. -/
def ThND (nh nl dh dl : Binary64) (T : ℝ) : Prop :=
  Fin64 nh ∧ Fin64 nl ∧ Fin64 dh ∧ Fin64 dl ∧ 1 / 2 ≤ val dh ∧ val dh ≤ 1 ∧ 0 ≤ val nh ∧
    val nh ≤ 1 / 2 ∧ |val nl| ≤ 1 / 2 ^ 52 ∧ |val dl| ≤ 1 / 2 ^ 52 ∧
    |(val nh + val nl) / (val dh + val dl) - T| ≤ 31 / 2 ^ 69 ∧ 1 / 9 ≤ T

set_option maxRecDepth 10000 in
/-- **The numerator and the denominator of the exp path**, around any kernel, on `1/8 ≤ a ≤ 20`, given the kernel's
promise on `-2a`. -/
theorem thExpNDK_spec {ker : Ker64} {a : Binary64} (h0 : 1 / 8 ≤ val a)
    (h1 : val a ≤ 20) (hK : E64KerOK (-(2 * val a) / Real.log 2) (ker (-(a + a)))) :
    ThND (thExpNDK ker a).1 (thExpNDK ker a).2.1 (thExpNDK ker a).2.2.1 (thExpNDK ker a).2.2.2
      (Real.tanh (val a)) := by
  have hL1 := thLog2_gt
  have hL0 : 0 < Real.log 2 := by linarith only [hL1]
  have hY1 : -60 ≤ -(2 * val a) / Real.log 2 := by
    rw [le_div_iff₀ hL0]; linarith only [h1, hL1]
  have hY2 : -(2 * val a) / Real.log 2 ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [h0]) hL0.le
  have hAe : (2 : ℝ) ^ (-(2 * val a) / Real.log 2) = Real.exp (-2 * val a) := by
    rw [Mathri.Real.exp_eq_two_rpow, neg_mul]
  obtain ⟨f, fP, fF, hP, hf, hF⟩ := thSide hK hY1 hY2
  rw [hAe] at hP hf
  set A := Real.exp (-2 * val a) / 2 with hAd
  have hA0 : 0 < A := by rw [hAd]; have := Real.exp_pos (-2 * val a); linarith only [this]
  have hA1 : A ≤ 3903 / 10000 := by rw [hAd]; have := exp_m2a_le h0; linarith only [this]
  have hA2 : 1 / 2 ^ 61 ≤ A := by
    have c : (2 : ℝ) ^ (-60 : ℤ) ≤ 2 ^ (-(2 * val a) / Real.log 2) := zpow_two_rpow (by
      push_cast; exact hY1)
    rw [hAe] at c; rw [hAd]; norm_num at c ⊢; linarith only [c]
  simp only [thExpNDK]
  generalize ker (-(a + a)) = r at fP fF hP hF
  generalize r.1 * scaleF (d64 wHalf64) r.2.2 = P at fP hP
  generalize r.2.1 * scaleF (d64 wHalf64) r.2.2 = F at fF hF
  obtain ⟨hV, hPA1, hPA2, hFb⟩ := th_V hA0.le hP hf hF
  -- Fast2Sum
  obtain ⟨fe1, fe2, ve1, ve⟩ := Mathri.Atan.f2s_spec fP fF (by linarith only [hPA1, hA2])
    (by linarith only [hPA2, hA1]) (by
      have := abs_nonneg (val F); linarith only [hFb, hPA1, hA2])
  generalize Mathri.Atan.a64F2S P F = e at fe1 fe2 ve1 ve
  have he1 := Mathri.F64.rn_err (val P + val F)
  rw [← ve1] at he1
  have hV' := abs_le.1 hV
  have hV0 : 0 < val P + val F := by linarith only [hV'.1, hA0, hA2]
  have hV1 : val P + val F ≤ 2 / 5 := by linarith only [hV'.2, hA1]
  rw [abs_of_pos hV0] at he1
  have he1' := abs_le.1 he1
  have e10 : 0 ≤ val e.1 := by linarith only [he1'.1, hV'.1, hA0, hA2]
  have e11 : val e.1 ≤ 41 / 100 := by linarith only [he1'.2, hV1]
  have ae2 : |val e.2| ≤ 1 / 2 ^ 54 := by
    have : val e.2 = val P + val F - val e.1 := by linarith only [ve]
    rw [this, abs_le]; constructor <;> linarith only [he1'.1, he1'.2, hV1]
  -- the numerator
  obtain ⟨fnh, vnh, fne, vne⟩ := th_f2s_sub fe1 e10 (by linarith only [e11])
  generalize d64 wHalf64 - e.1 = nh at fnh vnh fne vne
  have hn := Mathri.F64.rn_err (1 / 2 - val e.1)
  rw [← vnh, abs_of_nonneg (a := 1 / 2 - val e.1) (by linarith only [e11])] at hn
  have hnh0 : 0 ≤ val nh := by
    rw [vnh]; exact Mathri.F64.rn_ge onGrid_zero (by linarith only [e11])
  have hnh1 : val nh ≤ 1 / 2 := by
    rw [vnh]
    have gh : OnGrid (1 / 2 : ℝ) := by
      have := onGrid_val half64_spec.1; rwa [half64_spec.2] at this
    exact Mathri.F64.rn_le gh (by linarith only [e10])
  have ane : |val (d64 wHalf64 - nh - e.1)| ≤ 1 / 2 ^ 53 := by
    rw [vne, show 1 / 2 - val e.1 - val nh = -(val nh - (1 / 2 - val e.1)) by ring, abs_neg]
    linarith only [hn, e10]
  obtain ⟨fnl, enl, -⟩ := rn_sub fne fe2 ane ae2 (by norm_num)
  have enl' := abs_le.1 (weaken_η enl)
  have ane' := abs_le.1 ane
  have ae2' := abs_le.1 ae2
  have bne : |val (d64 wHalf64 - nh - e.1) - val e.2| ≤ 3 / 2 ^ 54 := by
    have := abs_sub (val (d64 wHalf64 - nh - e.1)) (val e.2)
    linarith only [this, ane, ae2]
  have bne' := abs_le.1 bne
  have anl : |val (d64 wHalf64 - nh - e.1 - e.2)| ≤ 1 / 2 ^ 52 := by
    rw [abs_le]; constructor <;> linarith only [enl'.1, enl'.2, bne'.1, bne'.2, bne]
  -- the denominator
  obtain ⟨fh, vh⟩ := half64_spec
  obtain ⟨fdh, vdh⟩ := Mathri.F64.add_ok fh fe1 (by
    rw [vh, abs_le]; constructor <;> linarith only [e10, e11])
  obtain ⟨fde, vde⟩ := f2s fh fe1 fdh vdh e10 (Or.inl (by rw [vh]; linarith only [e11]))
    (by rw [vh]; exact le_trans (by norm_num) (one_le_zpow₀ (by norm_num) (by norm_num)))
    (by exact le_trans (by linarith only [e11]) (one_le_zpow₀ (by norm_num) (by norm_num)))
  rw [vh] at vdh vde
  generalize d64 wHalf64 + e.1 = dh at fdh vdh fde vde
  have hd := Mathri.F64.rn_err (1 / 2 + val e.1)
  rw [← vdh, abs_of_nonneg (a := 1 / 2 + val e.1) (by linarith only [e10])] at hd
  have hdh1 : 1 / 2 ≤ val dh := by
    rw [vdh]
    have gh : OnGrid (1 / 2 : ℝ) := by rw [← vh]; exact onGrid_val fh
    exact Mathri.F64.rn_ge gh (by linarith only [e10])
  have hdh2 : val dh ≤ 1 := by
    rw [vdh]; exact Mathri.F64.rn_le Mathri.F64.onGrid_one (by linarith only [e11])
  have ade : |val (e.1 - (dh - d64 wHalf64))| ≤ 1 / 2 ^ 53 := by
    rw [vde, show 1 / 2 + val e.1 - val dh = -(val dh - (1 / 2 + val e.1)) by ring, abs_neg]
    linarith only [hd, e11]
  obtain ⟨fdl, edl, -⟩ := rn_add fde fe2 ade ae2 (by norm_num)
  have edl' := abs_le.1 (weaken_η edl)
  have ade' := abs_le.1 ade
  have bde : |val (e.1 - (dh - d64 wHalf64)) + val e.2| ≤ 3 / 2 ^ 54 := by
    have := abs_add_le (val (e.1 - (dh - d64 wHalf64))) (val e.2)
    linarith only [this, ade, ae2]
  have bde' := abs_le.1 bde
  have adl : |val (e.1 - (dh - d64 wHalf64) + e.2)| ≤ 1 / 2 ^ 52 := by
    rw [abs_le]; constructor <;> linarith only [edl'.1, edl'.2, bde'.1, bde'.2, bde]
  -- `N` and `D`
  have hN : |val nh + val (d64 wHalf64 - nh - e.1 - e.2) - (1 / 2 - A)| ≤
      60 / 2 ^ 69 * A + 1 / 2 ^ 105 := by
    rw [abs_le]; constructor <;>
      linarith only [enl'.1, enl'.2, vne, ve, hV'.1, hV'.2, hA1, hA0, bne]
  have hD : |val dh + val (e.1 - (dh - d64 wHalf64) + e.2) - (1 / 2 + A)| ≤
      60 / 2 ^ 69 * A + 1 / 2 ^ 105 := by
    rw [abs_le]; constructor <;>
      linarith only [edl'.1, edl'.2, vde, ve, hV'.1, hV'.2, hA1, hA0, bde]
  have hR := th_ratio hA0.le hA1 hN hD
  -- `tanh a`
  have hT : Real.tanh (val a) = (1 / 2 - A) / (1 / 2 + A) := by rw [tanh_exp, hAd]
  rw [hT]
  have hT9 : 1 / 9 ≤ (1 / 2 - A) / (1 / 2 + A) := by
    rw [le_div_iff₀ (by linarith only [hA0])]; linarith only [hA1]
  exact ⟨fnh, fnl, fdh, fdl, hdh1, hdh2, hnh0, hnh1, anl, adl, hR, hT9⟩

set_option maxRecDepth 10000 in
/-- **The numerator and the denominator of the exp path** on `1/8 ≤ a ≤ 20`, given the kernel's
promise on `-2a`. -/
theorem thExpND_spec {E : E64eWords} {a : Binary64} (h0 : 1 / 8 ≤ val a)
    (h1 : val a ≤ 20) (hK : E64KerOK (-(2 * val a) / Real.log 2) (efKer64F E (-(a + a)))) :
    ThND (thExpND E a).1 (thExpND E a).2.1 (thExpND E a).2.2.1 (thExpND E a).2.2.2
      (Real.tanh (val a)) :=
  thExpNDK_spec (ker := efKer64F E) h0 h1 hK

/-- What the exp path needs of its quotient: faithful on what the numerator and denominator
satisfy (`ThND`). -/
def ThDivGood (dv : Binary64 → Binary64 → Binary64 → Binary64 → Binary64) : Prop :=
  ∀ nh nl dh dl : Binary64, ∀ T : ℝ, ThND nh nl dh dl T →
    Fin64 (dv nh nl dh dl) ∧ |val (dv nh nl dh dl) - T| ≤ ulp T

/-- The quotient with FMA keeps it. -/
theorem thDivF_good : ThDivGood thDivF := by
  intro nh nl dh dl T ⟨fnh, fnl, fdh, fdl, hdh1, hdh2, hnh0, hnh1, anl, adl, hR, hT9⟩
  refine thDiv_spec fnh fnl fdh fdl hdh1 hdh2 hnh0 hnh1 anl adl hR ?_
  have hu := ulp_ge T
  rw [abs_of_pos (by linarith only [hT9]), show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  linarith only [hu, hT9]

/-- **The exp path is faithful** on `1/8 ≤ a ≤ 20`, around any kernel and quotient. -/
theorem thExpK_spec {ker : Ker64} {dv : Binary64 → Binary64 → Binary64 → Binary64 → Binary64}
    (hdv : ThDivGood dv) {a : Binary64} (h0 : 1 / 8 ≤ val a)
    (h1 : val a ≤ 20) (hK : E64KerOK (-(2 * val a) / Real.log 2) (ker (-(a + a)))) :
    Fin64 (thExpK ker dv a) ∧ |val (thExpK ker dv a) - Real.tanh (val a)| ≤
      ulp (Real.tanh (val a)) := by
  rw [thExpK_ND]
  exact hdv _ _ _ _ _ (thExpNDK_spec h0 h1 hK)

/-- **The exp path is faithful** on `1/8 ≤ a ≤ 20`, given the kernel's promise on `-2a`. -/
theorem thExp_spec {E : E64eWords} {a : Binary64} (h0 : 1 / 8 ≤ val a)
    (h1 : val a ≤ 20) (hK : E64KerOK (-(2 * val a) / Real.log 2) (efKer64F E (-(a + a)))) :
    Fin64 (thExpF E a) ∧ |val (thExpF E a) - Real.tanh (val a)| ≤ ulp (Real.tanh (val a)) := by
  rw [thExpF_eq]
  exact thExpK_spec thDivF_good h0 h1 hK

end Mathri.Sinh
