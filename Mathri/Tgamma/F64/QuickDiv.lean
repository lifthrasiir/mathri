/-
The quotient of the quick kernel of the binary64 `tgamma` (`Mathri.Tgamma.qDiv`): of `h + l`, `l` up to
`2^-7·h` and not normalised, by `D + Dl`, with one reciprocal:

    r = 1/D,  q = h·r,  t = h - q·D        one FMA, exact up to 2^-106; TwoProduct without FMA
    q + ((t + (l - q·Dl))·r)

within `(62/10·λ·2^-53 + 2^-95)·|h/D|` of the quotient, `λ = |l/h|` (`qDiv_spec`).
-/
module

public import Mathri.Tgamma.F64.CR.FastDivR
import Mathri.F64.FastSum
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Lgamma (fw op_tp op_ma')

set_option exponentiation.threshold 2000

/-- `h - q·D`. -/
def qRes (nf : Bool) (q D h : Binary64) : Binary64 :=
  if nf then (h - q * D) - pdTP nf q D (q * D) else ExecFloat.Binary.fma (-q) D h

/-- The quotient of `h + l` by `D + Dl`. -/
def qDiv (nf : Bool) (h l D Dl : Binary64) : Binary64 × Binary64 :=
  let r := fw 0x3ff0000000000000 / D
  let q := h * r
  (q, (qRes nf q D h + pdMA nf (-q) Dl l) * r)

/-- The residual of a quotient `q` within `2^-51` of `h/D`. -/
theorem qRes_spec (nf : Bool) {q D h : Binary64} (fq : Fin64 q) (fD : Fin64 D) (fh : Fin64 h)
    (hq : |val q| ≤ 2 ^ 64) (hD : |val D| ≤ 2 ^ 64) (hh : |val h| ≤ 4) (hh0 : 1 / 4 ≤ |val h|)
    (hr : |val h - val q * val D| ≤ 3 / 2 ^ 53 * |val h|) :
    Fin64 (qRes nf q D h) ∧ |val (qRes nf q D h) - (val h - val q * val D)| ≤ 1 / 2 ^ 102 := by
  have H0 := abs_nonneg (val h)
  have hr' : |val h - val q * val D| ≤ 12 / 2 ^ 53 :=
    hr.trans (by linarith only [hh])
  cases nf
  · have fr : Fin64 (ExecFloat.Binary.fma (-q) D h) := fma_fin (neg_fin fq) fD fh (by
      rw [val_neg fq, show -val q * val D + val h = val h - val q * val D by ring]
      exact hr'.trans (by norm_num))
    refine ⟨fr, ?_⟩
    change |val (ExecFloat.Binary.fma (-q) D h) - _| ≤ _
    rw [fma_val fr, val_neg fq, show -val q * val D + val h = val h - val q * val D by ring]
    refine (rerr _).trans ?_
    have := mul_le_mul_of_nonneg_left hr' (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    exact (add_le_add this le_rfl).trans (by norm_num)
  · obtain ⟨fp, fe, he⟩ := op_tp true fq fD hq hD
    have qD : |val q * val D| ≤ 5 := by
      have := abs_sub_abs_le_abs_sub (val q * val D) (val h)
      rw [abs_sub_comm] at this
      have n : (12 : ℝ) / 2 ^ 53 ≤ 1 := by norm_num
      linarith only [this, hr', hh, n]
    have ep := rerr (val q * val D)
    rw [← mul_val fp] at ep
    set p := q * D with hp
    have ep' : |val p - val q * val D| ≤ 6 / 2 ^ 53 := by
      have := mul_le_mul_of_nonneg_left qD (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
      have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 := by norm_num
      linarith only [ep, this, n]
    have hp1 : |val h - val p| ≤ 18 / 2 ^ 53 := by
      have := abs_sub_le (val h) (val q * val D) (val p)
      rw [abs_sub_comm (val q * val D)] at this
      linarith only [this, hr', ep']
    have hg : OnGrid (val h - val p) := by
      obtain ⟨a1, a2⟩ := abs_le.1 hp1
      have n : (18 : ℝ) / 2 ^ 53 ≤ 1 / 100 := by norm_num
      rcases abs_cases (val h) with ⟨e, h0⟩ | ⟨e, h0⟩ <;> rw [e] at hh0
      · rw [← sterbenz (onGrid_val fh) (onGrid_val fp) (by linarith only [a2, n, hh0])
          (by linarith only [a1, n, hh0])]
        exact onGrid_roundAt _
      · rw [show val h - val p = -(-val h - -val p) by ring,
          ← sterbenz (onGrid_neg (onGrid_val fh)) (onGrid_neg (onGrid_val fp))
          (by linarith only [a1, n, hh0]) (by linarith only [a2, n, hh0])]
        exact onGrid_neg (onGrid_roundAt _)
    obtain ⟨f1, v1⟩ := sub_ex fh fp hg (hp1.trans (by norm_num))
    set e := pdTP true q D p with hed
    have e1 : val (h - p) - val e = (val h - val q * val D) -
        (val e - (val q * val D - val p)) := by rw [v1]; ring
    have b1 : |val (h - p) - val e| ≤ 13 / 2 ^ 53 := by
      rw [e1]
      refine (abs_sub _ _).trans ?_
      have n : (1 : ℝ) / 2 ^ 290 ≤ 1 / 2 ^ 53 := by norm_num
      linarith only [hr', he, n]
    have f2 := sub_fin f1 fe (b1.trans (by norm_num))
    refine ⟨f2, ?_⟩
    change |val (h - p - e) - _| ≤ _
    have r := rerr (val (h - p) - val e)
    rw [← sub_val f2] at r
    have t := abs_sub_le (val (h - p - e)) (val (h - p) - val e) (val h - val q * val D)
    have e2 : val (h - p) - val e - (val h - val q * val D) =
        -(val e - (val q * val D - val p)) := by rw [v1]; ring
    rw [e2, abs_neg] at t
    have m := mul_le_mul_of_nonneg_left b1 (show (0 : ℝ) ≤ 1 / 2 ^ 53 by norm_num)
    have n : (1 : ℝ) / 2 ^ 53 * (13 / 2 ^ 53) + 1 / 2 ^ 1000 + 1 / 2 ^ 290 ≤ 1 / 2 ^ 102 := by
      norm_num
    linarith only [r, t, he, m, n]

/-- The residual of `q` over the divisor's high part, against the exact quotient. -/
private theorem quot_real {h l D Dl q lam : ℝ} (B0 : 0 < |D|) (hDl : |Dl| ≤ |D| / 2 ^ 52)
    (hl : |l| ≤ lam * |h|) (hlam : lam ≤ 1 / 64)
    (eq : |q - h / D| ≤ 201 / 100 / 2 ^ 53 * |h / D|) :
    |q + (h - q * D + (l - q * Dl)) / D - (h + l) / (D + Dl)| ≤
      1 / 2 ^ 52 * (lam * |h / D| + 1 / 2 ^ 50 * |h / D|) := by
  have Bne : D ≠ 0 := abs_pos.1 B0
  set Q := |h / D| with hQ
  have Q0 : 0 ≤ Q := abs_nonneg _
  have dl1 : |Dl / D| ≤ 1 / 2 ^ 52 := by
    rw [abs_div, div_le_iff₀ B0]; linarith only [hDl]
  have Dne : D + Dl ≠ 0 := by
    intro h0
    have : |Dl| = |D| := by rw [show Dl = -D by linarith only [h0], abs_neg]
    rw [this] at hDl
    have n : |D| / 2 ^ 52 ≤ |D| * (1 / 2) := by
      rw [div_eq_mul_one_div]; exact mul_le_mul_of_nonneg_left (by norm_num) B0.le
    linarith only [hDl, n, B0]
  set Y := (h + l) / (D + Dl) with hY
  have eY : (h + l) / D = Y + Y * (Dl / D) := by rw [hY]; field_simp
  have lD : |l / D| ≤ lam * Q := by
    rw [hQ, abs_div, abs_div, div_eq_mul_one_div]
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans (le_of_eq (by ring))
  have Xu : lam * Q ≤ 1 / 64 * Q := mul_le_mul_of_nonneg_right hlam Q0
  have hYd : |Y * (Dl / D)| ≤ 1 / 2 ^ 52 * |Y| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right dl1 (abs_nonneg _)
  have eY' : Y = h / D + l / D - Y * (Dl / D) := by rw [← add_div, eY]; ring
  have hYb : |Y| ≤ 11 / 10 * Q := by
    have a1 := abs_sub (h / D + l / D) (Y * (Dl / D))
    rw [← eY'] at a1
    have a2 := abs_add_le (h / D) (l / D)
    have n : (1 : ℝ) / 2 ^ 52 * |Y| ≤ 1 / 100 * |Y| :=
      mul_le_mul_of_nonneg_right (by norm_num) (abs_nonneg _)
    linarith only [a1, a2, hYd, lD, Xu, n, hQ, Q0]
  have Yq : |Y - q| ≤ lam * Q + 1 / 2 ^ 50 * Q := by
    have e : Y - q = l / D - Y * (Dl / D) - (q - h / D) := by linarith only [eY']
    rw [e]
    have a1 := abs_sub (l / D - Y * (Dl / D)) (q - h / D)
    have a2 := abs_sub (l / D) (Y * (Dl / D))
    have n : (1 / 2 ^ 52 * (11 / 10) + 201 / 100 / 2 ^ 53 : ℝ) * Q ≤ 1 / 2 ^ 50 * Q :=
      mul_le_mul_of_nonneg_right (by norm_num) Q0
    linarith only [a1, a2, lD, hYd, hYb, eq, n]
  have e : q + (h - q * D + (l - q * Dl)) / D - Y = (Y - q) * (Dl / D) := by
    have h1 : q + (h - q * D + (l - q * Dl)) / D = (h + l) / D - q * (Dl / D) := by
      field_simp; ring
    rw [h1, eY]; ring
  rw [e, abs_mul, mul_comm]
  exact mul_le_mul dl1 Yq (abs_nonneg _) (by positivity)

/-- **The quotient.** -/
theorem qDiv_spec (nf : Bool) {h l D Dl : Binary64} (fh : Fin64 h) (fl : Fin64 l) (fD : Fin64 D)
    (fDl : Fin64 Dl) (hh : |val h| ≤ 4) (hh0 : 1 / 4 ≤ |val h|) (hD : |val D| ≤ 4)
    (hD0 : 1 / 2 ^ 60 ≤ |val D|) (hDl : |val Dl| ≤ |val D| / 2 ^ 52) {lam : ℝ} (hlam : lam ≤ 1 / 64)
    (hl : |val l| ≤ lam * |val h|) :
    Fin64 (qDiv nf h l D Dl).1 ∧ Fin64 (qDiv nf h l D Dl).2 ∧
      |val (qDiv nf h l D Dl).1 + val (qDiv nf h l D Dl).2 -
        (val h + val l) / (val D + val Dl)| ≤
          (62 / 10 * lam / 2 ^ 53 + 1 / 2 ^ 95) * |val h / val D| ∧
      |val (qDiv nf h l D Dl).1 - val h / val D| ≤ 201 / 100 / 2 ^ 53 * |val h / val D| ∧
      |val (qDiv nf h l D Dl).2| ≤ (1031 / 1000 * lam + 1 / 2 ^ 44) * |val h / val D| := by
  have H0 : 0 < |val h| := lt_of_lt_of_le (by norm_num) hh0
  have B0 : 0 < |val D| := lt_of_lt_of_le (by positivity) hD0
  have Bne : val D ≠ 0 := abs_pos.1 B0
  have lam0 : 0 ≤ lam := by
    by_contra c
    have := mul_neg_of_neg_of_pos (not_le.1 c) H0
    linarith only [this, hl, abs_nonneg (val l)]
  set H := |val h| with hH
  set K := |1 / val D| with hK
  have K0 : 0 < K := by rw [hK]; exact abs_pos.2 (one_div_ne_zero Bne)
  have BK : |val D| * K = 1 := by rw [hK, ← abs_mul, mul_one_div_cancel Bne, abs_one]
  have Ku : K ≤ 2 ^ 60 := by
    rw [hK, abs_div, abs_one, div_le_iff₀ B0]
    exact le_trans (by norm_num) (mul_le_mul_of_nonneg_left hD0 (by positivity))
  have Kl : 1 / 4 ≤ K := by
    rw [hK, abs_div, abs_one]; exact one_div_le_one_div_of_le B0 hD
  have eQ : |val h / val D| = H * K := by rw [div_eq_mul_one_div, abs_mul]
  rw [eQ]
  have HK : 1 / 16 ≤ H * K :=
    le_trans (by norm_num) (mul_le_mul hh0 Kl (by norm_num) H0.le)
  have HKu : H * K ≤ 2 ^ 62 :=
    (mul_le_mul hh Ku K0.le (by norm_num)).trans (by norm_num)
  have K4 : K ≤ 4 * (H * K) := by
    have := mul_le_mul_of_nonneg_right hh0 K0.le
    linarith only [this]
  -- `r`
  obtain ⟨fo, vo⟩ := fd_one
  obtain ⟨fr, er⟩ := fd_q fo fD Bne (by rw [vo]; exact Ku.trans (by norm_num))
  rw [vo] at er
  set r := fw 0x3ff0000000000000 / D with hrd
  have er' : |val r - 1 / val D| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) * K := by
    refine er.trans ?_
    have n : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 53 * (1 / 2 ^ 500) * (1 / 4) := by norm_num
    have := mul_le_mul_of_nonneg_left Kl (show (0 : ℝ) ≤ 1 / 2 ^ 53 * (1 / 2 ^ 500) by positivity)
    linarith only [n, this]
  have hr : |val r| ≤ 101 / 100 * K := by
    have h1 := abs_le_of_sub er'
    have : 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) * K ≤ 1 / 100 * K :=
      mul_le_mul_of_nonneg_right (by norm_num) K0.le
    linarith only [h1, this]
  -- `q`
  have hρ : |val h * val r| ≤ 101 / 100 * (H * K) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hr H0.le).trans (le_of_eq (by ring))
  have hρ' : |val h * val r| ≤ 2 ^ 1000 := by
    refine hρ.trans ((mul_le_mul_of_nonneg_left HKu (by norm_num)).trans (by norm_num))
  obtain ⟨fq, vq, eq0⟩ := op_mul fh fr hρ'
  set q := h * r with hqd
  have eq : |val q - val h / val D| ≤ 201 / 100 / 2 ^ 53 * (H * K) := by
    have := fd_qr (z := val h) (r := val r) (B := val D) (m := val q) er' eq0 (by
      rw [eQ]; exact le_trans (by norm_num) HK)
    rwa [eQ] at this
  have hq : |val q| ≤ 101 / 100 * (H * K) := by
    have h1 := abs_le_of_sub eq
    rw [eQ] at h1
    have : (201 : ℝ) / 100 / 2 ^ 53 * (H * K) ≤ 1 / 100 * (H * K) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    linarith only [h1, this]
  -- the residual
  have T0 : |val h - val q * val D| ≤ 201 / 100 / 2 ^ 53 * H := by
    have e : val h - val q * val D = -((val q - val h / val D) * val D) := by
      field_simp; ring
    rw [e, abs_neg, abs_mul]
    refine (mul_le_mul_of_nonneg_right eq B0.le).trans (le_of_eq ?_)
    calc 201 / 100 / 2 ^ 53 * (H * K) * |val D| = 201 / 100 / 2 ^ 53 * H * (|val D| * K) := by ring
      _ = _ := by rw [BK, mul_one]
  have qx : ∀ x : ℝ, |x| ≤ |val D| / 2 ^ 52 → |val q * x| ≤ 101 / 100 / 2 ^ 52 * H := by
    intro x hx
    rw [abs_mul]
    refine (mul_le_mul hq hx (abs_nonneg _) (by positivity)).trans (le_of_eq ?_)
    calc 101 / 100 * (H * K) * (|val D| / 2 ^ 52) = 101 / 100 / 2 ^ 52 * H * (|val D| * K) := by ring
      _ = _ := by rw [BK, mul_one]
  have hq104 : |val q| ≤ 2 ^ 64 := by
    have n : (101 : ℝ) / 100 * 2 ^ 62 ≤ 2 ^ 64 := by norm_num
    linarith only [hq, HKu, n]
  obtain ⟨ft, et⟩ := qRes_spec nf fq fD fh hq104 (hD.trans (by norm_num)) hh hh0
    (T0.trans (mul_le_mul_of_nonneg_right (by norm_num) H0.le))
  set t := qRes nf q D h with htd
  -- `l - q·Dl`
  have ab : |val (-q) * val Dl| ≤ 101 / 100 / 2 ^ 52 * H := by
    rw [val_neg fq, neg_mul, abs_neg]; exact qx _ hDl
  have l1 : lam * H ≤ 1 / 64 * H := mul_le_mul_of_nonneg_right hlam H0.le
  obtain ⟨fm, em⟩ := op_ma' nf (neg_fin fq) fDl fl
    (ab.trans (by
      have n : (101 : ℝ) / 100 / 2 ^ 52 * 4 ≤ 2 ^ 900 := by norm_num
      linarith only [n, hh])) (hl.trans (by
      have n : (1 : ℝ) / 64 * 4 ≤ 2 ^ 900 := by norm_num
      linarith only [n, hh, l1]))
  set m := pdMA nf (-q) Dl l with hmd
  have sl := abs_add_le (val (-q) * val Dl) (val l)
  have em' : |val m - (val (-q) * val Dl + val l)| ≤ 1 / 2 ^ 53 * (lam * H) + 1 / 2 ^ 101 := by
    have n : (1 : ℝ) / 2 ^ 53 * (101 / 100 / 2 ^ 52 * 4) +
      1 / 2 ^ 53 * (1 + 1 / 2 ^ 50) * (101 / 100 / 2 ^ 52 * 4) + 1 / 2 ^ 998 ≤ 1 / 2 ^ 101 := by
      norm_num
    linarith only [em, sl, ab, hl, hh, n]
  have w0 : |val t + val m| ≤ 101 / 100 * (lam * H) + 1 / 2 ^ 48 := by
    have a1 := abs_add_le (val t) (val m)
    have a2 := abs_le_of_sub et
    have a3 := abs_le_of_sub em'
    have n : (201 : ℝ) / 100 / 2 ^ 53 * 4 + 1 / 2 ^ 102 + 1 / 2 ^ 101 + 101 / 100 / 2 ^ 52 * 4 ≤
      1 / 2 ^ 48 := by norm_num
    have := mul_nonneg lam0 H0.le
    linarith only [a1, a2, a3, T0, sl, ab, hl, hh, n, this]
  have w01 : |val t + val m| ≤ 1 := by
    have n : (101 : ℝ) / 100 * (1 / 64 * 4) + 1 / 2 ^ 48 ≤ 1 := by norm_num
    linarith only [w0, l1, hh, n]
  obtain ⟨fw', vw, ew⟩ := op_add ft fm (w01.trans (by norm_num))
  set w := t + m with hwd
  have LH := mul_nonneg lam0 H0.le
  have hw : |val w| ≤ 102 / 100 * (lam * H) + 1 / 2 ^ 47 := by
    have a := abs_le_of_sub ew
    have n : (1 + 1 / 2 ^ 53) * (1 / 2 ^ 48) + 1 / 2 ^ 1000 ≤ (1 : ℝ) / 2 ^ 47 := by norm_num
    linarith only [a, w0, LH, n]
  set N := val h - val q * val D + (val l - val q * val Dl) with hN
  have wN : |val w - N| ≤ 202 / 100 / 2 ^ 53 * (lam * H) + 1 / 2 ^ 99 := by
    have e : val w - N = (val w - (val t + val m)) + (val t - (val h - val q * val D)) +
        (val m - (val (-q) * val Dl + val l)) := by rw [hN, val_neg fq]; ring
    rw [e]
    have a1 := abs_add_le ((val w - (val t + val m)) + (val t - (val h - val q * val D)))
      (val m - (val (-q) * val Dl + val l))
    have a2 := abs_add_le (val w - (val t + val m)) (val t - (val h - val q * val D))
    have n : (1 : ℝ) / 2 ^ 53 * (1 / 2 ^ 48) + 1 / 2 ^ 1000 + 1 / 2 ^ 102 + 1 / 2 ^ 101 ≤
      1 / 2 ^ 99 := by norm_num
    linarith only [a1, a2, ew, et, em', w0, LH, n]
  -- the last product
  have wr : |val w * val r| ≤ 101 / 100 * (|val w| * K) := by
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hr (abs_nonneg _)).trans (le_of_eq (by ring))
  have hwK : |val w| * K ≤ 102 / 100 * (lam * (H * K)) + 1 / 2 ^ 47 * K :=
    (mul_le_mul_of_nonneg_right hw K0.le).trans (le_of_eq (by ring))
  have X0 : 0 ≤ lam * (H * K) := mul_nonneg lam0 (by positivity)
  have Xu : lam * (H * K) ≤ 1 / 64 * (H * K) := mul_le_mul_of_nonneg_right hlam (by positivity)
  obtain ⟨fv, vv, ev⟩ := op_mul fw' fr (by
    refine wr.trans ?_
    have n : (101 : ℝ) / 100 * (102 / 100 * (1 / 64 * 2 ^ 62) + 1 / 2 ^ 47 * 2 ^ 60) ≤
      2 ^ 1000 := by norm_num
    linarith only [hwK, Xu, HKu, Ku, n])
  set o := w * r with hod
  have e2 : |val o - val w / val D| ≤ 202 / 100 / 2 ^ 53 * (|val w| * K) + 1 / 2 ^ 1000 := by
    have e : val o - val w / val D = (val o - val w * val r) + val w * (val r - 1 / val D) := by ring
    rw [e]
    have a1 := abs_add_le (val o - val w * val r) (val w * (val r - 1 / val D))
    have a2 : |val w * (val r - 1 / val D)| ≤ 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) * (|val w| * K) := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left er' (abs_nonneg _)).trans (le_of_eq (by ring))
    have wK0 : 0 ≤ |val w| * K := by positivity
    have n : 1 / 2 ^ 53 * (1 + 1 / 2 ^ 500) * (|val w| * K) + 1 / 2 ^ 53 * (101 / 100 *
        (|val w| * K)) ≤ 202 / 100 / 2 ^ 53 * (|val w| * K) := by
      have := mul_le_mul_of_nonneg_right (show (1 : ℝ) / 2 ^ 53 * (1 + 1 / 2 ^ 500) +
        1 / 2 ^ 53 * (101 / 100) ≤ 202 / 100 / 2 ^ 53 by norm_num) wK0
      linarith only [this]
    linarith only [a1, a2, ev, wr, n]
  have e3 : |val w / val D - N / val D| ≤ (202 / 100 / 2 ^ 53 * (lam * H) + 1 / 2 ^ 99) * K := by
    rw [← sub_div, div_eq_mul_one_div, abs_mul]
    exact mul_le_mul_of_nonneg_right wN K0.le
  have e4 := quot_real (q := val q) B0 hDl hl hlam (by rw [eQ]; exact eq)
  rw [← hN, eQ] at e4
  set Y := (val h + val l) / (val D + val Dl) with hY
  refine ⟨fq, fv, ?_, eq, ?_⟩
  · change |val q + val o - Y| ≤ _
    have e : val q + val o - Y = (val o - val w / val D) + (val w / val D - N / val D) +
        (val q + N / val D - Y) := by ring
    rw [e]
    have a1 := abs_add_le ((val o - val w / val D) + (val w / val D - N / val D))
      (val q + N / val D - Y)
    have a2 := abs_add_le (val o - val w / val D) (val w / val D - N / val D)
    have a3 := mul_le_mul_of_nonneg_left hwK (show (0 : ℝ) ≤ 202 / 100 / 2 ^ 53 by positivity)
    have n : (202 / 100 / 2 ^ 53 * (1 / 2 ^ 47) * 4 + 1 / 2 ^ 99 * 4 + 1 / 2 ^ 1000 * 16 +
        1 / 2 ^ 52 * (1 / 2 ^ 50) : ℝ) * (H * K) ≤ 1 / 2 ^ 95 * (H * K) :=
      mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have n' : (202 / 100 / 2 ^ 53 * (102 / 100) + 202 / 100 / 2 ^ 53 + 1 / 2 ^ 52 : ℝ) *
        (lam * (H * K)) ≤ 62 / 10 / 2 ^ 53 * (lam * (H * K)) :=
      mul_le_mul_of_nonneg_right (by norm_num) X0
    have k1 := mul_le_mul_of_nonneg_left K4
      (show (0 : ℝ) ≤ 202 / 100 / 2 ^ 53 * (1 / 2 ^ 47) + 1 / 2 ^ 99 by positivity)
    have k2 := mul_le_mul_of_nonneg_left HK (show (0 : ℝ) ≤ 1 / 2 ^ 1000 * 16 by positivity)
    linarith only [a1, a2, e2, e3, e4, a3, n, n', k1, k2]
  · change |val o| ≤ _
    have a1 := abs_le_of_sub ev
    have n : (1 + 1 / 2 ^ 53 : ℝ) * (101 / 100) * (102 / 100) * (lam * (H * K)) ≤
        1031 / 1000 * (lam * (H * K)) := mul_le_mul_of_nonneg_right (by norm_num) X0
    have n2 : ((1 + 1 / 2 ^ 53) * (101 / 100) * (1 / 2 ^ 47) * 4 + 1 / 2 ^ 1000 * 16 : ℝ) *
        (H * K) ≤ 1 / 2 ^ 44 * (H * K) := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
    have k1 := mul_le_mul_of_nonneg_left K4
      (show (0 : ℝ) ≤ (1 + 1 / 2 ^ 53) * (101 / 100) * (1 / 2 ^ 47) by positivity)
    have k2 := mul_le_mul_of_nonneg_left HK (show (0 : ℝ) ≤ 1 / 2 ^ 1000 * 16 by positivity)
    linarith only [a1, wr, hwK, n, n2, k1, k2]

end Mathri.Tgamma
