/-
Proof of the first stage of the correctly rounded binary64 `exp10` (`Mathri.Exp10.quick10Fn`): it
returns `RN(10^x)` whenever its rounding test passes, with no axiom (`quick10Fn_spec`, given a
correctly rounded second stage). `q` is within `4.32·2^-63` of `(10^z - 1) + tr`,
`z = x - k·log10 2/512` (`quick10Q_round`): `2.03` for the polynomial and the rounding of `D1`,
`1.21` for the roundings of `fma(r, D2, D1)` and `P`, `0.58` for that of `r`, half a unit for that
of `q`. Then `t + t·q` is within `5.02·2^-63·t` of `10^x` (`Mathri.Exp2.quickV_err`).
-/
module

public import Mathri.Exp10.F64.CR.QuickFn
public import Mathri.Exp10.Real
public import Mathri.Exp10.Spec
public import Mathri.Exp2.F64.CR.QuickTable
import Mathri.Exp.F64.CR.Quick
import Mathri.Exp.F64.CR.QuickRed
import Mathri.Exp.F64.Red
import Mathri.Exp2.F64.CR.Quick
import Mathri.Exp2.F64.CR.QuickPoly
import Mathri.Exp2.F64.Err
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Word
import Mathri.Real.Exp

@[expose] public section

namespace Mathri.Exp10

open Mathri.IR Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (wSH52 wSH52_spec stepRedH quickEE)

set_option exponentiation.threshold 2000

/-! ## The polynomial -/

private def d1 : ℚ := 2592480341699211 / 1125899906842624
private def d2 : ℚ := 5969406588676713 / 2251799813685248
private def d3 : ℚ := 2290844483125419 / 1125899906842624
private def d4 : ℚ := 1318716063049265 / 1125899906842624

private theorem quick10_poly {z : ℝ} (hz : |z| ≤ 293976 / 10 ^ 9) :
    |z * ((d1 : ℝ) + d2 * z + d3 * z ^ 2 + d4 * z ^ 3) - (Real.exp (z * Real.log 10) - 1)| ≤
      203 / 100 / 2 ^ 63 := by
  have h : quickPolyOK ln10Lo ln10Hi (293976 / 10 ^ 9) (203 / 100 / 2 ^ 63) d1 d2 d3 d4 = true := by
    decide +kernel
  have := quickApprox h ln10_mem (z := z) (by push_cast; exact hz)
  push_cast at this
  exact this

/-- Rounding below `4`. -/
private theorem rnd_4 {v : ℝ} (h : |v| ≤ 4) :
    |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 200 := by
  have := rnd_binade v 1 (by norm_num) (by norm_num; exact h)
  have := η_le
  norm_num at *; linarith

private theorem quick10Q_real {r z tr c1 c2 c3 c4 w a b p q E : ℝ} (hz : |z| ≤ 293976 / 10 ^ 9)
    (hrz : |r - z| ≤ 1 / 2 ^ 65 + 1 / 2 ^ 97) (hc2 : |c2| ≤ 27 / 10) (hc3 : |c3| ≤ 21 / 10)
    (hc1 : |c1| ≤ 2303 / 1000) (hc4 : |c4| ≤ 12 / 10)
    (ew : |w - r * r| ≤ 1 / 2 ^ 74 + 1 / 2 ^ 200) (ea : |a - (r * c4 + c3)| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 200)
    (eb : |b - (r * c2 + c1)| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 200)
    (ep : |p - (w * a + b)| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 200)
    (eq : |q - (r * p + tr)| ≤ 1 / 2 ^ 64 + 1 / 2 ^ 200)
    (hE : |z * (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - E| ≤ 203 / 100 / 2 ^ 63) :
    |q - (E + tr)| ≤ 432 / 100 / 2 ^ 63 := by
  have hr : |r| ≤ 293977 / 10 ^ 9 := by have := abs_le_of_sub hrz; linarith only [this, hz]
  have hrr : |r * r| ≤ 1 / 2 ^ 23 := (pm hr hr).trans (by norm_num)
  have ha0 : |r * c4 + c3| ≤ 22 / 10 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr hc4) hc3).trans (by norm_num))
  have ha : |a| ≤ 23 / 10 := by have := abs_le_of_sub ea; linarith only [this, ha0]
  have m1 := pm ew ha
  have m2 := pm hrr ea
  -- the polynomial at `r`
  have eP : |p - (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3)| ≤ 2 / 2 ^ 52 + 1 / 2 ^ 70 := by
    have e : p - (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3) =
        (p - (w * a + b)) + (w - r * r) * a + (r * r) * (a - (r * c4 + c3)) +
          (b - (r * c2 + c1)) := by ring
    rw [e]
    have a1 := abs_add4 (p - (w * a + b)) ((w - r * r) * a) ((r * r) * (a - (r * c4 + c3)))
      (b - (r * c2 + c1))
    linarith only [a1, ep, m1, m2, eb]
  have m3 := pm hr eP
  -- the polynomial at `r` against that at `z`
  have hsz : |r + z| ≤ 588 / 10 ^ 6 := (abs_add_le _ _).trans (by linarith only [hr, hz])
  have hq2 : |r ^ 2 + r * z + z ^ 2| ≤ 1 / 10 ^ 6 := by
    rw [show r ^ 2 + r * z + z ^ 2 = r * (r + z) + z * z by ring]
    exact (abs_add_le _ _).trans ((add_le_add (pm hr hsz) (pm hz hz)).trans (by norm_num))
  have hq3 : |(r + z) * (r * r + z * z)| ≤ 1 / 10 ^ 6 := by
    refine (pm hsz ((abs_add_le _ _).trans (add_le_add (pm hr hr) (pm hz hz)))).trans (by norm_num)
  have hD : |c1 + c2 * (r + z) + c3 * (r ^ 2 + r * z + z ^ 2) + c4 * ((r + z) * (r * r + z * z))| ≤
      2305 / 1000 := by
    refine (abs_add4 _ _ _ _).trans ?_
    have := pm hc2 hsz; have := pm hc3 hq2; have := pm hc4 hq3
    linarith only [hc1, ‹|c2 * (r + z)| ≤ _›, ‹|c3 * (r ^ 2 + r * z + z ^ 2)| ≤ _›,
      ‹|c4 * ((r + z) * (r * r + z * z))| ≤ _›]
  have m4 := pm hrz hD
  have e : q - (E + tr) = (q - (r * p + tr)) +
      r * (p - (c1 + c2 * r + c3 * r ^ 2 + c4 * r ^ 3)) +
      (r - z) * (c1 + c2 * (r + z) + c3 * (r ^ 2 + r * z + z ^ 2) + c4 * ((r + z) * (r * r + z * z))) +
      (z * (c1 + c2 * z + c3 * z ^ 2 + c4 * z ^ 3) - E) := by ring
  rw [e]
  refine (abs_add4 _ _ _ _).trans ?_
  linarith only [eq, m3, m4, hE]

private theorem quickW10_spec :
    (Fin64 (d64 quickW10.wC1) ∧ val (d64 quickW10.wC1) = d1) ∧
    (Fin64 (d64 quickW10.wC2) ∧ val (d64 quickW10.wC2) = d2) ∧
    (Fin64 (d64 quickW10.wC3) ∧ val (d64 quickW10.wC3) = d3) ∧
    (Fin64 (d64 quickW10.wC4) ∧ val (d64 quickW10.wC4) = d4) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel)⟩

/-- `q` against `(10^z - 1) + tr`, for `r` within its rounding of `z` and a tail `tr` as large as
`2^-41` (`exp10m1`). -/
theorem quick10Q_round {r tr : Binary64} {z : ℝ} (fr : Fin64 r) (ftr : Fin64 tr)
    (hz : |z| ≤ 293976 / 10 ^ 9) (hrz : |val r - z| ≤ 1 / 2 ^ 65 + 1 / 2 ^ 97)
    (htr : |val tr| ≤ 1 / 2 ^ 41) :
    Fin64 (ExecFloat.Binary.fma r (quickPF quickW10 r) tr) ∧
      |val (ExecFloat.Binary.fma r (quickPF quickW10 r) tr) -
        ((Real.exp (z * Real.log 10) - 1) + val tr)| ≤ 432 / 100 / 2 ^ 63 := by
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩, ⟨f4, v4⟩⟩ := quickW10_spec
  have hr : |val r| ≤ 293977 / 10 ^ 9 := by have := abs_le_of_sub hrz; linarith only [this, hz]
  have c1 : |(d1 : ℝ)| ≤ 2303 / 1000 := by unfold d1; norm_num [abs_le]
  have c2 : |(d2 : ℝ)| ≤ 27 / 10 := by unfold d2; norm_num [abs_le]
  have c3 : |(d3 : ℝ)| ≤ 21 / 10 := by unfold d3; norm_num [abs_le]
  have c4 : |(d4 : ℝ)| ≤ 12 / 10 := by unfold d4; norm_num [abs_le]
  have b1 := v1 ▸ c1
  have b2 := v2 ▸ c2
  have b3 := v3 ▸ c3
  have b4 := v4 ▸ c4
  obtain ⟨gw, -, aw⟩ := rn_mul fr fr hr hr (by norm_num)
  obtain ⟨ga, -, aa⟩ := rn_fma fr f4 f3 hr b4 b3 (by norm_num)
  obtain ⟨gb, -, ab⟩ := rn_fma fr f2 f1 hr b2 b1 (by norm_num)
  obtain ⟨gp, -, ap⟩ := rn_fma gw ga gb aw aa ab (by norm_num)
  obtain ⟨gq, -, -⟩ := rn_fma fr gp ftr hr ap htr (by norm_num)
  have ew := rnd_lt (v := val r * val r) 20 (by norm_num) ((pm hr hr).trans (by norm_num))
  rw [← mul_val gw] at ew
  have hA : |val r * val (d64 quickW10.wC4) + val (d64 quickW10.wC3)| ≤ 22 / 10 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr b4) b3).trans (by norm_num))
  have ea := rnd_4 (hA.trans (by norm_num))
  rw [← fma_val ga] at ea
  have hB : |val r * val (d64 quickW10.wC2) + val (d64 quickW10.wC1)| ≤ 2304 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr b2) b1).trans (by norm_num))
  have eb := rnd_4 (hB.trans (by norm_num))
  rw [← fma_val gb] at eb
  set a := ExecFloat.Binary.fma r (d64 quickW10.wC4) (d64 quickW10.wC3)
  set b := ExecFloat.Binary.fma r (d64 quickW10.wC2) (d64 quickW10.wC1)
  have hw : |val (r * r)| ≤ 1 / 2 ^ 19 := by
    have := abs_le_of_sub ew; have h2 := pm hr hr; norm_num at this h2 ⊢; linarith only [this, h2]
  have ha : |val a| ≤ 23 / 10 := by
    have := abs_le_of_sub ea; norm_num at this hA ⊢; linarith only [this, hA]
  have hb : |val b| ≤ 2305 / 1000 := by
    have := abs_le_of_sub eb; norm_num at this hB ⊢; linarith only [this, hB]
  have hP : |val (r * r) * val a + val b| ≤ 2306 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm hw ha) hb).trans (by norm_num))
  have ep := rnd_4 (hP.trans (by norm_num))
  rw [← fma_val gp] at ep
  set p := ExecFloat.Binary.fma (r * r) a b
  have hp : |val p| ≤ 2307 / 1000 := by
    have := abs_le_of_sub ep; norm_num at this hP ⊢; linarith only [this, hP]
  have hQ : |val r * val p + val tr| ≤ 1 / 2 ^ 10 :=
    (abs_add_le _ _).trans ((add_le_add (pm hr hp) htr).trans (by norm_num))
  have eq := rnd_lt 10 (by norm_num) hQ
  rw [← fma_val gq] at eq
  rw [v4, v3] at ea; rw [v2, v1] at eb
  exact ⟨gq, quick10Q_real hz hrz c2 c3 c1 c4 ew ea eb ep eq (quick10_poly hz)⟩

/-! ## The reduction -/

theorem wQ10_red :
    (Fin64 (d64 wQInv10) ∧ val (d64 wQInv10) = 7480317065143153 / 4398046511104) ∧
    (Fin64 (d64 wQL2H10) ∧ val (d64 wQL2H10) = ((5422874305198591 : ℕ) : ℝ) / 2 ^ (11 + 52)) ∧
    (Fin64 (d64 wQL2L10) ∧ val (d64 wQL2L10) = -(7278894375042337 / 2 ^ 120)) := by
  have h1 := of_decodes (w := wQInv10) (q := 7480317065143153 / 4398046511104) (by decide +kernel)
  have h2 := of_decodes (w := wQL2H10) (q := 5422874305198591 / 2 ^ 63) (by decide +kernel)
  have h3 := of_decodes (w := wQL2L10) (q := -(7278894375042337 / 2 ^ 120)) (by decide +kernel)
  push_cast at h1 h2 h3
  exact ⟨h1, ⟨h2.1, by rw [h2.2]; norm_num⟩, h3⟩

/-- `log10 2/512` and its inverse against the program's constants. -/
theorem step10 {L T : ℝ} (hL : L ∈ Set.Icc (Mathri.Real.ln2Lo : ℝ) Mathri.Real.ln2Hi)
    (hT : T ∈ Set.Icc (ln10Lo : ℝ) ln10Hi) :
    |((5422874305198591 : ℕ) : ℝ) / 2 ^ (11 + 52) + -(7278894375042337 / 2 ^ 120) - L / (512 * T)| ≤
      1 / 2 ^ 118 ∧
    |7480317065143153 / 4398046511104 - 1 / (L / (512 * T))| ≤ 1 / 2 ^ 40 ∧ 0 < L ∧ 0 < T := by
  obtain ⟨l1, l2⟩ := hL
  obtain ⟨t1, t2⟩ := hT
  unfold Mathri.Real.ln2Lo at l1; unfold Mathri.Real.ln2Hi at l2
  unfold ln10Lo at t1; unfold ln10Hi at t2
  push_cast at l1 l2 t1 t2
  have hL0 : 0 < L := lt_of_lt_of_le (by norm_num) l1
  have hT0 : 0 < T := lt_of_lt_of_le (by norm_num) t1
  have h512 : 0 < 512 * T := by positivity
  refine ⟨?_, ?_, hL0, hT0⟩
  · rw [abs_le]; constructor
    · have : L / (512 * T) ≤ ((5422874305198591 : ℕ) : ℝ) / 2 ^ (11 + 52) +
          -(7278894375042337 / 2 ^ 120) + 1 / 2 ^ 118 := by
        rw [div_le_iff₀ h512]; norm_num at l2 t1 ⊢; linarith only [l2, t1]
      linarith only [this]
    · have : ((5422874305198591 : ℕ) : ℝ) / 2 ^ (11 + 52) +
          -(7278894375042337 / 2 ^ 120) - 1 / 2 ^ 118 ≤ L / (512 * T) := by
        rw [le_div_iff₀ h512]; norm_num at l1 t2 ⊢; linarith only [l1, t2]
      linarith only [this]
  · rw [one_div_div, abs_le]; constructor
    · have : 512 * T / L ≤ 7480317065143153 / 4398046511104 + 1 / 2 ^ 40 := by
        rw [div_le_iff₀ hL0]; norm_num at l1 t2 ⊢; linarith only [l1, t2]
      linarith only [this]
    · have : 7480317065143153 / 4398046511104 - 1 / 2 ^ 40 ≤ 512 * T / L := by
        rw [le_div_iff₀ hL0]; norm_num at l2 t1 ⊢; linarith only [l2, t1]
      linarith only [this]

/-- The reduction, with the exact `x - n·H` before its last step (`Mathri.Exp.stepRedH`). -/
theorem quick10RedH {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 304) :
    let s := ExecFloat.Binary.fma x (d64 wQInv10) (d64 wSH52)
    let r := ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2L10)
      (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H10) x)
    ∃ n : ℤ, |(n : ℝ)| ≤ 517201 ∧ (Fin64 (-(s - d64 wSH52)) ∧ val (-(s - d64 wSH52)) = -n ∧
        Fin64 (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H10) x) ∧
        |val (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H10) x) -
          (val x - n * (Real.log 2 / (512 * Real.log 10))) - n * -(7278894375042337 / 2 ^ 120)| ≤
          1 / 2 ^ 98) ∧ Fin64 r ∧
      |val r - (val x - n * (Real.log 2 / (512 * Real.log 10)))| ≤ 1 / 2 ^ 65 + 1 / 2 ^ 97 ∧
      |val x - n * (Real.log 2 / (512 * Real.log 10))| ≤ 293976 / 10 ^ 9 ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  intro s r
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, ⟨f3, v3⟩⟩ := wQ10_red
  obtain ⟨fS, vS⟩ := wSH52_spec
  obtain ⟨hδ, hinv, hL0, hT0⟩ := step10 Mathri.Real.ln2_mem ln10_mem
  set Λ := Real.log 2 / (512 * Real.log 10) with hΛd
  have hΛ0 : 0 < Λ := by positivity
  obtain ⟨e1, e2⟩ := abs_le.1 hδ
  have hΛ1 : 58794920 / 10 ^ 11 ≤ Λ := by norm_num at e1 e2 ⊢; linarith only [e2]
  have hΛ2 : Λ ≤ 58794922 / 10 ^ 11 := by norm_num at e1 e2 ⊢; linarith only [e1]
  have hC : |val (d64 wQInv10)| ≤ 17009 / 10 := by rw [v1]; norm_num [abs_le]
  obtain ⟨n, hn, hH, fr, hrz, hz, hm⟩ := stepRedH (Λ := Λ) (N := 517200) (g := 11) (b := 0) hx f1 fS f2 f3
    (by rw [vS]; norm_num) v2 v3 (by norm_num) (by norm_num) hΛ0
    (by norm_num at hΛ1 ⊢; linarith only [hΛ1]) (by norm_num at hΛ2 ⊢; linarith only [hΛ2])
    ((pm hxa hC).trans (by norm_num)) (by norm_num)
    (by
      rw [show val x * val (d64 wQInv10) - val x / Λ =
        val x * (7480317065143153 / 4398046511104 - 1 / Λ) by rw [v1]; ring]
      exact (pm hxa hinv).trans (by norm_num))
    (by rw [abs_neg, abs_of_pos (by positivity)]; norm_num)
    ((mul_le_mul_of_nonneg_left hδ (by norm_num)).trans (by norm_num))
  rw [add_zero] at hm
  refine ⟨n, hn.trans (by norm_num), hH, fr, hrz, hz.trans ?_, hm⟩
  norm_num at hΛ2 ⊢; linarith only [hΛ2]

/-- The reduction by `log10 2/512`. -/
theorem quick10Red {x : Binary64} (hx : Fin64 x) (hxa : |val x| ≤ 304) :
    let s := ExecFloat.Binary.fma x (d64 wQInv10) (d64 wSH52)
    let r := ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2L10)
      (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H10) x)
    ∃ n : ℤ, |(n : ℝ)| ≤ 517201 ∧ Fin64 r ∧
      |val r - (val x - n * (Real.log 2 / (512 * Real.log 10)))| ≤ 1 / 2 ^ 65 + 1 / 2 ^ 97 ∧
      |val x - n * (Real.log 2 / (512 * Real.log 10))| ≤ 293976 / 10 ^ 9 ∧
      (ExecFloat.Binary.toNatBits s : ℤ) % 4503599627370496 = 2251799813685248 + n := by
  intro s r
  obtain ⟨n, h1, -, h2⟩ := quick10RedH hx hxa
  exact ⟨n, h1, h2⟩

/-! ## The kernel -/

/-- **The kernel**: `V = t + t·q` is within `5.02·2^-63·t` of `10^x`. -/
theorem quick10TQ_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {x : Binary64}
    (hx : Fin64 x) (hxa : |val x| < 304) :
    Fin64 (quick10TQ T x).1 ∧ Fin64 (quick10TQ T x).2 ∧
      (2 : ℝ) ^ (-1013 : ℤ) ≤ val (quick10TQ T x).1 ∧ val (quick10TQ T x).1 ≤ 2 ^ (1013 : ℤ) ∧
      |val (quick10TQ T x).2| ≤ 1 / 1000 ∧
      |val (quick10TQ T x).1 * val (quick10TQ T x).2 + val (quick10TQ T x).1 - (10 : ℝ) ^ val x| ≤
        502 / 100 / 2 ^ 63 * val (quick10TQ T x).1 := by
  obtain ⟨n, hn, fr, hrz, hz, hmod⟩ := quick10Red hx hxa.le
  have hnZ : |n| ≤ 517201 := by rw [← Int.cast_abs] at hn; exact_mod_cast hn
  obtain ⟨n1, n2⟩ := abs_le.1 hnZ
  obtain ⟨k, j, h, tr, hj, hnk, hk1, hk2, ft, ftr, vt, vtr, h1, h2, htr, hTj⟩ :=
    quickT_specW hT _ n (by omega) (by omega) hmod
  unfold quick10TQ
  dsimp only
  set s := ExecFloat.Binary.fma x (d64 wQInv10) (d64 wSH52)
  set r := ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2L10)
    (ExecFloat.Binary.fma (-(s - d64 wSH52)) (d64 wQL2H10) x)
  set v := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  set z := val x - n * (Real.log 2 / (512 * Real.log 10)) with hzd
  obtain ⟨fq, hq⟩ := quick10Q_round fr ftr hz hrz (by rw [vtr]; exact htr.trans (by norm_num))
  rw [vtr] at hq
  have hk := two_zpow_pos k
  have hT0 := log10_pos
  have hzT : |z * Real.log 10| ≤ 67691 / 10 ^ 8 := by
    have hT10 : |Real.log 10| ≤ 23025851 / 10 ^ 7 := by
      rw [abs_of_pos hT0]
      have := ln10_mem.2; unfold ln10Hi at this; push_cast at this
      norm_num at this ⊢; linarith only [this]
    exact (pm hz hT10).trans (by norm_num)
  obtain ⟨hqa, hV⟩ := quickV_err hk h1 htr hTj (quickEE hzT) hq (by norm_num)
  have hX : (10 : ℝ) ^ val x =
      2 ^ k * 2 ^ ((j : ℝ) / 512) * (1 + (Real.exp (z * Real.log 10) - 1)) := by
    have hxe : Real.log 10 * val x = ((k : ℝ) + (j : ℝ) / 512) * Real.log 2 + z * Real.log 10 := by
      have : (n : ℝ) = 512 * k + j := by rw [hnk]; push_cast; ring
      rw [hzd, this]; field_simp; ring
    rw [Real.rpow_def_of_pos (by norm_num), hxe, Real.exp_add, ← Mathri.Real.two_rpow_eq,
      Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_int]; ring
  have vt' : val (quickTF T v) = 2 ^ k * h := by rw [vt, mul_comm]
  refine ⟨ft, fq, ?_, ?_, hqa, ?_⟩
  · rw [vt']
    have : (2 : ℝ) ^ (-1013 : ℤ) ≤ 2 ^ k := zpow_le_zpow_right₀ (by norm_num) hk1
    nlinarith only [this, h1, hk]
  · rw [vt']
    have h3 : (2 : ℝ) ^ (k + 1) ≤ 2 ^ (1013 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    rw [zpow_add₀ (by norm_num), zpow_one] at h3
    nlinarith only [h3, h2, hk]
  · rw [vt', hX]
    refine hV.trans (le_of_eq ?_)
    norm_num

/-! ## The whole function -/

/-- `10^X` between powers of two, for `|X| < 297`. -/
private theorem ten_bounds {X : ℝ} (h : |X| < 297) :
    (2 : ℝ) ^ (-990 + 1 : ℤ) ≤ (10 : ℝ) ^ X ∧ (10 : ℝ) ^ X ≤ (2 : ℝ) ^ (1001 - 1 : ℤ) := by
  have h2 := Real.log_two_gt_d9
  have h3 := ln10_mem.2
  unfold ln10Hi at h3; push_cast at h3
  have h4 : Real.log 10 ≤ 23026 / 10000 := by norm_num at h3 ⊢; linarith only [h3]
  have h0 := log10_pos
  obtain ⟨a, b⟩ := abs_lt.1 h
  have m1 := mul_le_mul_of_nonneg_left b.le h0.le
  have m2 := mul_le_mul_of_nonneg_left a.le h0.le
  rw [Real.rpow_def_of_pos (by norm_num)]
  exact ⟨Mathri.Exp.zpow_le_exp (by push_cast; linarith only [m2, h2, h4]),
    Mathri.Exp.exp_le_zpow (by push_cast; linarith only [m1, h2, h4])⟩

private theorem wordAbs_quick10 : wordAbs wQuickHi10.toNat = 276 := by
  change wordAbs 0x4071400000000000 = 276
  unfold wordAbs; norm_num

/-- **`exp10` in two stages is correctly rounded**, given a correctly rounded second stage. -/
theorem quick10Fn_spec {T : List (BitVec 64)} (hT : quickTabOK (1 / 2 ^ 53) T = true) {slow : Fn1D}
    {rest : Fn1D} (hS : Exp10Spec64CR slow.run)
    (hR : Exp10Spec64CR rest.run) (slowName name : String) :
    Exp10Spec64CR (quick10Fn T slow slowName rest name).run := by
  rw [show (quick10Fn T slow slowName rest name).run = quick10F T slow.run rest.run from
    funext (quick10Fn_run T slow slowName rest name)]
  have hcr := hS.1
  obtain ⟨hcr', hhi, hlo, hnan, hinf, hninf⟩ := hR
  have hslow : ∀ x : Binary64, (Fin64 x → 276 ≤ |val x|) → quick10F T slow.run rest.run x = rest.run x :=
    fun x hx => quickShell_slow (by decide) (by decide) (by decide) wordAbs_quick10 _ _ hx
  obtain ⟨-, hA⟩ := log2_10_mem
  have hA0 : 0 < Real.log 10 / Real.log 2 := div_pos log10_pos Mathri.Real.log2_pos
  refine ⟨fun x hx h1024 => ?_, fun x hx h => ?_, fun x hx h => ?_, fun x hx => ?_, ?_, ?_⟩
  · unfold quick10F
    rcases quickShell_or (lo := wQuickLo10) (by decide) (by decide) (by decide) wordAbs_quick10
      (fun x => quickEndF wQuickC10 (quick10TQ T x).1 (quick10TQ T x).2 (slow.run x)) rest.run x with
      ⟨-, hxa, he⟩ | he
    · rw [he]
      obtain ⟨ft, fq, h1, -, hq, hV⟩ := quick10TQ_spec hT hx (hxa.trans (by norm_num))
      obtain ⟨h1, h2⟩ := quick_low (m := -990) (M := 1001) ((two_zpow_pos _).trans_le h1) hq hV
        (by norm_num) (ten_bounds (hxa.trans (by norm_num))).1 (ten_bounds (hxa.trans (by norm_num))).2
      exact quickEnd_spec (c := 21 / 2 ^ 11) (ε := 502 / 100 / 2 ^ 63) (by decide +kernel)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) ft fq h1 h2 hq
        (by push_cast; exact hV) (hcr x hx h1024)
    · rw [he]; exact hcr' x hx h1024
  · rw [hslow x (fun _ => le_abs.2 (.inl (by
      have := le_mul_log10_iff.1 h
      by_contra hc
      nlinarith only [this, hc, hA, hA0])))]
    exact hhi x hx h
  · rw [hslow x (fun _ => le_abs.2 (.inr (by
      have := mul_log10_le_iff.1 h
      by_contra hc
      nlinarith only [this, hc, hA, hA0])))]
    exact hlo x hx h
  · rw [hslow x (fun hf => absurd hf (not_fin_of_nan hx))]; exact hnan x hx
  · rw [hslow inf64 (fun hf => absurd hf (by decide))]; exact hinf
  · rw [hslow ninf64 (fun hf => absurd hf (by decide))]; exact hninf

end Mathri.Exp10
