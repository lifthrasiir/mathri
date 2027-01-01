/-
`Mathri.Special.Dawson.F64.Fma.kerF` below `7/16` and from `10.0625` to `2^30`: within `2^-49·F(a)` in
every rounding mode, by the certificates of the program without FMA (`Mathri.Special.Dawson.F64.Kernel`).
-/
module

public import Mathri.Special.Dawson.F64.Fma.Fn
public import Mathri.Special.Dawson.F32.Data
public import Mathri.Special.Dawson.Spec
public import Mathri.Special.Dawson.F64.Fma.Poly
import Mathri.Special.Dawson.F64.Kernel
import all Mathri.Special.Dawson.F64.Kernel
import Mathri.Special.Dawson.F32.Kernel
import Mathri.Special.Dawson.F32.Poly
import Mathri.Special.Dawson.F32.Cert
import Mathri.Special.Erfcx.F64.Rel
import Mathri.Special.Erfcx.F32.Asym
import Mathri.Erf.F32.Kernel
import Mathri.F64.Word
import Mathri.F64.Scale
import Mathri.F64.ModeDiv

@[expose] public section

namespace Mathri.Special.Dawson.F64.Fma

open Mathri.F64 Mathri.Real Mathri.Special.Dawson FloatLib.Floats FloatLib.Numerics
open Mathri.IR (Mode)
open Mathri.Exp10m1 (hornerM hornerR hornerE)
open Mathri.Erf (dq isFinW forall₂_dq hornerR_eq_pv erfIdx erfTab erfIdx_toNat div_bracket)
open Mathri.Special.Erfcx (pvL)
open Mathri.Special.Dawson.F32.Data (V W Q words)

set_option exponentiation.threshold 1074

private theorem hu1 : u = 1 / 2 ^ 53 := by norm_num [u]

/-! ## The small path -/

/-- The roundings of `Q`. -/
private theorem Q_err (m : Mode) {w : Binary64} (fw : Fin64 w) (hw : |val w| ≤ ((1 / 5 : ℚ) : ℝ)) :
    Fin64 (poly13 m Q w) ∧ |val (poly13 m Q w) - pv (Q.map dq) (val w)| ≤ 3 / 2 ^ 52 := by
  obtain ⟨f, e⟩ := poly13_err m (R := 1 / 5) (P := Q) fw hw (by norm_num) (by norm_num) (by decide) (by decide +kernel)
  refine ⟨f, e.trans ?_⟩
  have h1 := abs_pv_le hw (Q.map dq)
  have h2 := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : pabs (Q.map dq) (1 / 5) ≤ 115 / 100)
  have h3 := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : e13 (1 / 5) Q ≤ 35 / 10 / 2 ^ 53)
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 1 + 2 * u)
  rw [hu1] at h4 ⊢
  push_cast at h1 h2 h4
  norm_num at h4 h1 h2 ⊢
  linarith only [h1, h2, h4]

private theorem small_encF : 3 / 2 ^ 52 +
    pabs (padd (Q.map dq) (psmul (-1) (smallL 13))) (1 / 5) +
    2 * |smallC 12| * (7 / 16) ^ (2 * 12 + 2) ≤ 7 / 2 / 2 ^ 52 := by decide +kernel

/-- **`2^-27 ≤ a ≤ 7/16`.** -/
theorem smallF_spec (m : Mode) {a : Binary64} (fa : Fin64 a) (hlo : 1 / 2 ^ 27 ≤ val a) (hhi : val a ≤ 7 / 16) :
    Fin64 (mul64M m a (poly13 m Q (mul64M m a a))) ∧
      |val (mul64M m a (poly13 m Q (mul64M m a a))) - dawsonR (val a)| ≤
        1 / 2 ^ 49 * dawsonR (val a) := by
  set A := val a with hA
  have hA0 : 0 < A := lt_of_lt_of_le (by positivity) hlo
  have hw0 : 0 ≤ A * A := mul_self_nonneg A
  have hw1 : A * A ≤ 49 / 256 := by nlinarith only [hhi, hA0]
  have hη := hη
  obtain ⟨wf, we⟩ := mulM_err m fa fa (by
    rw [← hA, abs_of_nonneg hw0]; exact hw1.trans (le_trans (by norm_num) one_le_big))
  rw [← hA, abs_of_nonneg hw0, hu] at we
  set w := ExecFloat.Binary.mul a a m
  have we' : |val w - A * A| ≤ 1 / 2 ^ 54 := by
    have : 2 * (1 / 2 ^ 53 : ℝ) * (49 / 256) + 2 * (1 / 2 ^ 200) ≤ 1 / 2 ^ 54 := by norm_num
    linarith only [we, hw1, hη, this]
  have hwR : |val w| ≤ ((1 / 5 : ℚ) : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val w) (A * A)
    rw [abs_of_nonneg hw0] at this
    push_cast; linarith only [this, we', hw1, show (1 : ℝ) / 2 ^ 54 ≤ 1 / 1000 by norm_num]
  have hAR : |A * A| ≤ ((1 / 5 : ℚ) : ℝ) := by
    rw [abs_of_nonneg hw0]; push_cast; linarith only [hw1]
  obtain ⟨Sf, Se⟩ := Q_err m wf hwR
  have hser := abs_small_sub_le 12 (X := 7 / 16) hA0.le (by push_cast; exact hhi)
  rw [pow_two] at hser
  have hc := abs_pv_le hAR (padd (Q.map dq) (psmul (-1) (smallL 13)))
  rw [pv_padd, pv_psmul] at hc
  have he := (Rat.cast_le (K := ℝ)).2 small_encF
  have hl := (Rat.cast_le (K := ℝ)).2 small_low
  have hl0 : (0 : ℝ) ≤ (pvL (1 / 5) (Q.map dq) : ℚ) := by
    exact_mod_cast (show (0 : ℚ) ≤ pvL (1 / 5) (Q.map dq) by decide +kernel)
  have hL := Mathri.Special.Erfcx.abs_pv_sub_le (R := 1 / 5) hwR hAR (Q.map dq)
  have hL2 := mul_le_mul we' hl hl0 (by positivity)
  have hQ := Mathri.Special.Erfcx.abs_pv_sub_le (R := 1 / 5) (a := A * A) (b := 0) hAR
    (by rw [abs_zero]; push_cast; norm_num) (Q.map dq)
  have e0 : pv (Q.map dq) 0 = 1 := by
    have : (Q.map dq).headD 0 = 1 := by decide +kernel
    obtain ⟨c, l, hc⟩ : ∃ c l, Q.map dq = c :: l := ⟨_, _, rfl⟩
    rw [hc] at this ⊢
    simp only [List.headD_cons] at this
    simp [this]
  rw [e0, sub_zero, abs_of_nonneg hw0] at hQ
  have hQ2 := mul_le_mul hw1 hl hl0 (by norm_num)
  have hhE : (0 : ℝ) ≤ pabs (padd (Q.map dq) (psmul (-1) (smallL 13))) (1 / 5) := by
    have : (0 : ℚ) ≤ pabs (padd (Q.map dq) (psmul (-1) (smallL 13))) (1 / 5) :=
      pabs_nonneg (by norm_num) _
    exact_mod_cast this
  have hc12 : (0 : ℝ) ≤ 2 * |(smallC 12 : ℝ)| * (7 / 16) ^ (2 * 12 + 2) := by positivity
  push_cast at he hser hc Se hL2 hQ2
  rw [neg_one_mul, ← sub_eq_add_neg] at hc
  set S := poly13 m Q w
  set F := dawsonR A
  have h1 : |A * val S - F| ≤ A * (15 / 4 / 2 ^ 52) := by
    have t1 := abs_sub_le (A * val S) (A * pv (smallL (12 + 1)) (A * A)) F
    have t2 : |A * val S - A * pv (smallL (12 + 1)) (A * A)| ≤
        A * (3 / 2 ^ 52 + 1 / 2 ^ 54 +
          pabs (padd (Q.map dq) (psmul (-1) (smallL 13))) (1 / 5)) := by
      rw [← mul_sub, abs_mul, abs_of_pos hA0]
      refine mul_le_mul_of_nonneg_left ?_ hA0.le
      have t3 := abs_sub_le (val S) (pv (Q.map dq) (val w)) (pv (smallL (12 + 1)) (A * A))
      have t4 := abs_sub_le (pv (Q.map dq) (val w)) (pv (Q.map dq) (A * A))
        (pv (smallL (12 + 1)) (A * A))
      norm_num at hL2 ⊢
      linarith only [t3, t4, Se, hc, hL, hL2]
    have t4 := mul_le_mul_of_nonneg_left he hA0.le
    norm_num at t2 t4 hser t1 ⊢
    linarith only [t1, t2, t4, hser, hA0]
  have hS : |val S - 1| ≤ 1 / 5 := by
    have t3 := abs_sub_le (val S) (pv (Q.map dq) (val w)) 1
    have t4 := abs_sub_le (pv (Q.map dq) (val w)) (pv (Q.map dq) (A * A)) 1
    norm_num at hL2 hQ2 he ⊢
    linarith only [t3, t4, Se, hL, hL2, hQ, hQ2, he, hhE, hc12]
  obtain ⟨s1, s2⟩ := abs_le.1 hS
  have hAS0 : 4 / 5 * A ≤ A * val S := by
    have := mul_le_mul_of_nonneg_left (show 4 / 5 ≤ val S by linarith only [s1]) hA0.le
    linarith only [this]
  have hAS1 : A * val S ≤ 6 / 5 * A := by
    have := mul_le_mul_of_nonneg_left (show val S ≤ 6 / 5 by linarith only [s2]) hA0.le
    linarith only [this]
  have hASa : |A * val S| = A * val S := abs_of_nonneg (by linarith only [hAS0, hA0])
  obtain ⟨yf, ye⟩ := mulM_err m fa Sf (by
    rw [← hA, hASa]
    exact le_trans (by linarith only [hAS1, hhi]) one_le_big)
  rw [← hA, hASa, hu] at ye
  refine ⟨yf, ?_⟩
  have t := abs_sub_le (val (mul64M m a S)) (A * val S) F
  have hF : 3 / 4 * A ≤ F := by
    have := (abs_le.1 h1).2; norm_num at this; linarith only [this, hAS0, hA0]
  have hη2 : η ≤ 1 / 2 ^ 60 * A := by
    have h3 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 60 * (1 / 2 ^ 27) := by norm_num
    have h4 := mul_le_mul_of_nonneg_left hlo (by positivity : (0 : ℝ) ≤ 1 / 2 ^ 60)
    linarith only [h3, h4, hη]
  generalize η = z at *
  norm_num at ye h1 hη2 ⊢
  linarith only [t, ye, h1, hη2, hAS1, hF, hA0]

/-! ## Large `a` -/

/-- The roundings of the expansion. -/
private theorem P_err (m : Mode) {w : Binary64} (fw : Fin64 w) (hw : |val w| ≤ ((318 / 1000 : ℚ) : ℝ)) :
    Fin64 (poly13 m asymP w) ∧ |val (poly13 m asymP w) - pv (asymP.map dq) (val w)| ≤ 5 / 4 / 2 ^ 52 := by
  obtain ⟨f, e⟩ := poly13_err m (R := 318 / 1000) (P := asymP) fw hw (by norm_num) (by norm_num) (by decide)
    (by decide +kernel)
  refine ⟨f, e.trans ?_⟩
  have h1 := abs_pv_le hw (asymP.map dq)
  have h2 := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : pabs (asymP.map dq) (318 / 1000) ≤ 102 / 100)
  have h3 := (Rat.cast_le (K := ℝ)).2 (by decide +kernel : e13 (318 / 1000) asymP ≤ 2 / 10 / 2 ^ 53)
  have h4 := mul_le_mul_of_nonneg_right h3 (by positivity : (0 : ℝ) ≤ 1 + 2 * u)
  rw [hu1] at h4 ⊢
  push_cast at h1 h2 h4
  norm_num at h4 h1 h2 ⊢
  linarith only [h1, h2, h4]

private theorem far_encF : 5 / 4 / 2 ^ 52 +
    pabs (padd (asymP.map dq) (psmul (-1) (asymL 13))) (318 / 1000) ≤ 5 / 2 / 2 ^ 52 := by
  decide +kernel

/-- **`10.0625 ≤ a ≤ 2^30`.** -/
theorem farF_spec (m : Mode) {x : Binary64} (fx : Fin64 x) (hlo : 161 / 16 ≤ val x) (hhi : val x ≤ 2 ^ 30) :
    Fin64 (farF m x) ∧
      |val (farF m x) - dawsonR (val x)| ≤ 1 / 2 ^ 49 * dawsonR (val x) := by
  obtain ⟨tf, te⟩ := half_div m fx (by linarith only [hlo])
  have hη := hη
  unfold farF
  set a := val x with ha
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) hlo
  have hsq : 0 < a * a := by positivity
  have hs1 : 101 ≤ a * a := by nlinarith only [hlo]
  have hs2 : a * a ≤ 2 ^ 60 := by
    have := mul_le_mul hhi hhi ha0.le (by positivity); norm_num at this ⊢; linarith only [this]
  have hv1 : 32 / (a * a) ≤ 317 / 1000 := by
    rw [div_le_iff₀ hsq]; nlinarith only [hlo]
  have hv0 : 0 < 32 / (a * a) := by positivity
  -- t
  have hT0 : 0 < 1 / 2 / a := by positivity
  have hTlo : 1 / 2 ^ 31 ≤ 1 / 2 / a := by
    calc (1 : ℝ) / 2 ^ 31 = 1 / 2 / 2 ^ 30 := by norm_num
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) ha0 hhi
  have hT1 : 1 / 2 / a ≤ 1 := by rw [div_le_one ha0]; linarith only [hlo]
  have te' : |val (div64M m (f64w wHalf) x) - 1 / 2 / a| ≤ 1 / 2 ^ 51 * (1 / 2 / a) := by
    generalize 1 / 2 / a = T at *
    generalize η = z at te hη ⊢
    norm_num at te hη hTlo ⊢; linarith only [te, hη, hTlo]
  have eY : 32 / (a * a) = 128 * (1 / 2 / a * (1 / 2 / a)) := by field_simp; norm_num
  have hY0 : 0 < 1 / 2 / a * (1 / 2 / a) := by positivity
  obtain ⟨cf, cv⟩ := of_decodes (w := w128) (q := 128) (by decide +kernel)
  have cv : val (f64w w128) = 128 := by rw [cv]; norm_num
  have ht2 := Erfcx.prod_near hT0 hT0 (by positivity) (by positivity) (by norm_num) (by norm_num) te' te'
  set t := div64M m (f64w wHalf) x
  rw [eY] at hv1
  set Y := 1 / 2 / a * (1 / 2 / a) with hY
  have hp0 : |val t * val t| ≤ 101 / 100 * Y := by
    have := abs_sub_abs_le_abs_sub (val t * val t) Y
    rw [abs_of_pos hY0] at this
    have h3 := ht2.trans (mul_le_mul_of_nonneg_right (by norm_num : _ ≤ (1 / 100 : ℝ)) hY0.le)
    linarith only [this, h3]
  obtain ⟨sf, se⟩ := mulM_err m tf tf (hp0.trans (le_trans (by linarith only [hv1]) one_le_big))
  rw [hu] at se
  have hs1 : |val (mul64M m t t) - Y| ≤ 51 / 10 / 2 ^ 52 * Y + 1 / 2 ^ 198 := by
    have h3 := abs_sub_le (val (mul64M m t t)) (val t * val t) Y
    have se' : |val (mul64M m t t) - val t * val t| ≤ _ :=
      se.trans (add_le_add (mul_le_mul_of_nonneg_left hp0 (by positivity)) le_rfl)
    generalize η = z at se' hη
    norm_num at h3 se' ht2 hη ⊢; linarith only [h3, se', ht2, hη, hY0]
  have hsa : |val (mul64M m t t) * 128| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (mul64M m t t)) Y
    rw [abs_of_pos hY0] at this
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
    norm_num at hs1 hv1; linarith only [this, hs1, hv1, hY0]
  have hsa' : |val (mul64M m t t) * 128| ≤ 129 * Y + 1 / 2 ^ 190 := by
    have := abs_sub_abs_le_abs_sub (val (mul64M m t t)) Y
    rw [abs_of_pos hY0] at this
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 128)]
    norm_num at hs1 ⊢; linarith only [this, hs1, hY0]
  obtain ⟨vf, ve⟩ := mulM_err m sf cf (by rw [cv]; exact hsa.trans one_le_big)
  rw [cv, hu] at ve
  change Fin64 (mul64M m (mul64M m t t) (f64w w128)) at vf
  change |val (mul64M m (mul64M m t t) (f64w w128)) - val (mul64M m t t) * 128| ≤ _ at ve
  set v := mul64M m (mul64M m t t) (f64w w128)
  have ve' : |val v - 32 / (a * a)| ≤ 2 / 2 ^ 52 := by
    rw [eY]
    have h3 := abs_sub_le (val v) (val (mul64M m t t) * 128) (128 * Y)
    rw [show val (mul64M m t t) * 128 - 128 * Y = 128 * (val (mul64M m t t) - Y) by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 128)] at h3
    have ve2 := ve.trans (add_le_add (mul_le_mul_of_nonneg_left hsa' (by positivity)) le_rfl)
    generalize η = z at ve2 hη
    norm_num at h3 hs1 ve2 hη ⊢; linarith only [h3, hs1, ve2, hη, hv1]
  rw [← eY] at hv1
  have hvR : |val v| ≤ ((318 / 1000 : ℚ) : ℝ) := by
    have := abs_sub_abs_le_abs_sub (val v) (32 / (a * a))
    rw [abs_of_pos hv0] at this
    push_cast; linarith only [this, ve', hv1, show (2 : ℝ) / 2 ^ 52 ≤ 1 / 1000 by norm_num]
  have hVR : |32 / (a * a)| ≤ ((318 / 1000 : ℚ) : ℝ) := by
    rw [abs_of_pos hv0]; push_cast; linarith only [hv1]
  obtain ⟨Sf, Se⟩ := P_err m vf hvR
  have hc := abs_pv_le hvR (padd (asymP.map dq) (psmul (-1) (asymL 13)))
  rw [pv_padd, pv_psmul] at hc
  have he := (Rat.cast_le (K := ℝ)).2 far_encF
  have hL := Mathri.Special.Erfcx.abs_pv_sub_le (R := 318 / 1000) hvR hVR (asymL 13)
  have hLb := (Rat.cast_le (K := ℝ)).2 far_low
  have hL2 := mul_le_mul ve' hLb far_low0 (by positivity)
  have hser := far_series hlo
  rw [pow_two] at hser
  set S := poly13 m asymP v
  set G := 2 * a * dawsonR a with hG
  have hSG : |val S - G| ≤ 3 / 2 ^ 52 := by
    have t1 := abs_sub_le (val S) (pv (asymL 13) (val v)) G
    have t2 := abs_sub_le (val S) (pv (asymP.map dq) (val v)) (pv (asymL 13) (val v))
    have t3 := abs_sub_le (pv (asymL 13) (val v)) (pv (asymL 13) (32 / (a * a))) G
    push_cast at he hc hL2
    rw [neg_one_mul, ← sub_eq_add_neg] at hc
    norm_num at he hL2 hser ⊢
    linarith only [t1, t2, t3, Se, hc, he, hL, hL2, hser]
  have hP1 := far_one hv0.le hv1
  obtain ⟨q1, q2⟩ := abs_le.1 hser
  obtain ⟨q3, q4⟩ := abs_le.1 hP1
  norm_num at q1 q2
  have hG1 : 97 / 100 ≤ G := by linarith only [q2, q3, hv1]
  have hG2 : G ≤ 103 / 100 := by linarith only [q1, q4, hv1]
  have hG0 : 0 < G := by linarith only [hG1]
  have hSrel : |val S - G| ≤ 31 / 10 / 2 ^ 52 * G := by
    have := mul_le_mul_of_nonneg_left hG1 (by positivity : (0 : ℝ) ≤ 31 / 10 / 2 ^ 52)
    exact hSG.trans (le_trans (by norm_num) this)
  have hpn := Erfcx.prod_near hT0 hG0 (by positivity) (by positivity) (by norm_num) (by norm_num) te'
    hSrel
  have h4 : 1 / 2 / a * G ≤ 1 * 2 := mul_le_mul hT1 (by linarith only [hG2]) hG0.le (by norm_num)
  have h5 : (1 / 2 ^ 51 + 31 / 10 / 2 ^ 52 + 1 / 2 ^ 98) * (1 / 2 / a * G) ≤
      11 / 2 / 2 ^ 52 * (1 / 2 / a * G) :=
    mul_le_mul_of_nonneg_right (by norm_num) (mul_pos hT0 hG0).le
  have h6 := hpn.trans h5
  have h3 : |val t * val S| ≤ (1 + 11 / 2 / 2 ^ 52) * (1 / 2 / a * G) := by
    have h := abs_sub_abs_le_abs_sub (val t * val S) (1 / 2 / a * G)
    rw [abs_of_pos (mul_pos hT0 hG0)] at h
    linarith only [h, h6]
  have h7 : (1 + 11 / 2 / 2 ^ 52 : ℝ) * (1 / 2 / a * G) ≤ 2 * (1 * 2) :=
    mul_le_mul (by norm_num) h4 (mul_pos hT0 hG0).le (by norm_num)
  obtain ⟨yf, ye⟩ := mulM_err m tf Sf (h3.trans (h7.trans (le_trans (by norm_num : (2 : ℝ) * (1 * 2) ≤
    2 ^ 2) (two_pow_le_big 2 (by norm_num)))))
  have e : 1 / 2 / a * G = dawsonR a := by rw [hG]; field_simp
  have hTG' : 1 / 2 ^ 32 ≤ 1 / 2 / a * G :=
    le_trans (by norm_num) (mul_le_mul hTlo hG1 (by norm_num) hT0.le)
  rw [e] at h3 h6 hTG'
  refine ⟨yf, ?_⟩
  have hF := dawsonR_pos ha0
  generalize dawsonR a = F at h3 h6 hTG' hF ⊢
  have hη2 : η ≤ 1 / 2 ^ 70 * F := by
    refine hη.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hTG' (by positivity)))
    norm_num
  have t := abs_sub_le (val (mul64M m t S)) (val t * val S) F
  have ye' := ye.trans (add_le_add (mul_le_mul_of_nonneg_left h3 (by positivity)) le_rfl)
  rw [hu] at ye'
  generalize η = z at *
  norm_num at ye' h6 hη2 ⊢
  linarith only [t, ye', h6, hη2, hF]

end Mathri.Special.Dawson.F64.Fma
