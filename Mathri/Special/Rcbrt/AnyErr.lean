/-
The error of the kernels of `rcbrtf` and `rcbrt` in any rounding mode (`Mathri.Special.Rcbrt.AnyKer`) on a
normal binary64 `x`: relative `2^-25` with the quadratic (`rV2M_err`), and, in the directed modes, within one ulp
of `1/∛x` with the sextic (`rV6M_err`).
-/
module

public import Mathri.Special.Rcbrt.AnyKer
public import Mathri.Special.Rcbrt.Red
import Mathri.Cbrt.F64.CR.FastNoFmaErr
import Mathri.Cbrt.Dec
import Mathri.Cbrt.F64.Tab
import Mathri.F64.EFT
import Mathri.F64.Err
import Mathri.F64.ModeDD

@[expose] public section

namespace Mathri.Special.Rcbrt

open Mathri.IR (Mode)
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Cbrt (cbQ cbQ_spec cbSig cbR)
open Mathri.Cbrt.F64 (dNormal wNeg1)

set_option exponentiation.threshold 2000

private theorem coef {w : ℕ} {q : ℚ} (h : cbQ w = some q) (B : ℚ) (hB : |q| ≤ B) :
    Fin64 (d64 w) ∧ |val (d64 w) - (q : ℝ)| ≤ 0 ∧ |(q : ℝ)| ≤ (B : ℝ) := by
  obtain ⟨f, v⟩ := cbQ_spec h
  refine ⟨f, by rw [show val (d64 w) = _ from v, sub_self, abs_zero], ?_⟩
  have := (Rat.cast_le (K := ℝ)).2 hB; push_cast at this; exact this

private theorem self (a : ℝ) : |a - a| ≤ 0 := by rw [sub_self, abs_zero]

private theorem neg1 : Fin64 (d64 wNeg1) ∧ val (d64 wNeg1) = -1 := by
  obtain ⟨f, v⟩ := of_decodes (show decodes wNeg1 (-1) = true by decide +kernel)
  exact ⟨f, (show val (d64 wNeg1) = _ from v).trans (by norm_num)⟩

/-- The roundings of the quadratic. -/
private theorem p2M_err (m : Mode) (b : Bool) {t : Binary64} (ft : Fin64 t) (ht : |val t| ≤ 1 / 200) :
    Fin64 (p2M m b t) ∧ |val (p2M m b t) - Data.poly2 (val t)| ≤ 1 / 2 ^ 51 := by
  obtain ⟨f1, q1, b1⟩ := coef Data.q2_1_ok (1 / 2) (by unfold Data.q2_1; norm_num [abs_le])
  obtain ⟨f2, q2, b2⟩ := coef Data.q2_2_ok (1 / 4) (by unfold Data.q2_2; norm_num [abs_le])
  push_cast at b1 b2
  unfold p2M
  obtain ⟨fc, hc⟩ := maME m b f2 ft f1 q2 (self _) q1 b2 ht b1 (by norm_num)
  replace hc := hc.trans (show _ ≤ (1 : ℝ) / 2 ^ 52 by norm_num)
  have kc : |val (maM m b (d64 Data.w2_2) t (d64 Data.w2_1))| ≤ 1 :=
    (abs_le_of_sub hc).trans ((add_le_add_left ((abs_add_le _ _).trans (add_le_add (pm b2 ht) b1))
      _).trans (by norm_num))
  generalize maM m b (d64 Data.w2_2) t (d64 Data.w2_1) = c at *
  obtain ⟨fP, eP, -⟩ := rm_mul m ft fc ht kc (by norm_num)
  refine ⟨fP, ?_⟩
  rw [show val (mul64M m t c) - Data.poly2 (val t) = (val (mul64M m t c) - val t * val c) +
    val t * (val c - ((Data.q2_2 : ℝ) * val t + Data.q2_1)) by unfold Data.poly2; ring]
  refine (abs_add_le _ _).trans ?_
  have k1 := mul_le_mul_of_nonneg_left (pm ht kc) (by norm_num [u] : (0 : ℝ) ≤ 2 * u)
  exact (add_le_add (eP.trans (add_le_add_left k1 _)) (pm ht hc)).trans (by norm_num [u, η])

/-- The roundings of the sextic. -/
private theorem p6M_err (m : Mode) (b : Bool) {t lam : Binary64} (ft : Fin64 t) (fl : Fin64 lam)
    (ht : |val t| ≤ 1 / 200) (hl : |val lam| ≤ 1 / 2 ^ 53) :
    Fin64 (p6M m b t lam) ∧ |val (p6M m b t lam) - (val lam + Data.poly6 (val t))| ≤ 1 / 30 / 2 ^ 53 := by
  obtain ⟨f1, e1, b1⟩ := coef Data.q6_1_ok (334 / 1000) (by unfold Data.q6_1; norm_num [abs_le])
  obtain ⟨f2, e2, b2⟩ := coef Data.q6_2_ok (1 / 4) (by unfold Data.q6_2; norm_num [abs_le])
  obtain ⟨f3, e3, b3⟩ := coef Data.q6_3_ok (1 / 4) (by unfold Data.q6_3; norm_num [abs_le])
  obtain ⟨f4, e4, b4⟩ := coef Data.q6_4_ok (1 / 4) (by unfold Data.q6_4; norm_num [abs_le])
  obtain ⟨f5, e5, b5⟩ := coef Data.q6_5_ok (1 / 4) (by unfold Data.q6_5; norm_num [abs_le])
  obtain ⟨f6, e6, b6⟩ := coef Data.q6_6_ok (1 / 4) (by unfold Data.q6_6; norm_num [abs_le])
  push_cast at b1 b2 b3 b4 b5 b6
  have k2 : |val t * val t| ≤ 1 / 40000 := (pm ht ht).trans (by norm_num)
  obtain ⟨g2, h2⟩ := mulM_err m ft ft (k2.trans (by norm_num))
  replace h2 := h2.trans ((add_le_add_left
    (mul_le_mul_of_nonneg_left k2 (by norm_num [u] : (0 : ℝ) ≤ 2 * u)) _).trans
      (show _ ≤ (1 : ℝ) / 2 ^ 67 by norm_num [u, η]))
  change Fin64 (mul64M m t t) at g2
  change |val (mul64M m t t) - _| ≤ _ at h2
  unfold p6M
  generalize mul64M m t t = s at *
  have ks : |val s| ≤ 1 / 30000 := (abs_le_of_sub h2).trans ((add_le_add_left k2 _).trans (by norm_num))
  -- `t⁴`
  obtain ⟨gq, hq, -⟩ := rm_mul m g2 g2 ks ks (by norm_num)
  have hq' : |val (mul64M m s s) - val t * val t * (val t * val t)| ≤ 1 / 2 ^ 78 := by
    rw [show val (mul64M m s s) - val t * val t * (val t * val t) =
      (val (mul64M m s s) - val s * val s) +
        (val s - val t * val t) * (val s - val t * val t) +
        2 * (val t * val t * (val s - val t * val t)) by ring]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul 2]
    have k1 := mul_le_mul_of_nonneg_left (pm ks ks) (by norm_num [u] : (0 : ℝ) ≤ 2 * u)
    exact (add_le_add (add_le_add (hq.trans (add_le_add_left k1 _)) (pm h2 h2))
      (mul_le_mul_of_nonneg_left (pm k2 h2) (abs_nonneg _))).trans (by norm_num [u, η])
  have kq : |val t * val t * (val t * val t)| ≤ 1 / 40000 * (1 / 40000) := pm k2 k2
  change Fin64 (mul64M m s s) at gq
  clear hq
  generalize mul64M m s s = q at *
  -- the coefficients in pairs
  obtain ⟨g3, h3⟩ := maME m b f3 ft f2 e3 (self _) e2 b3 ht b2 (by norm_num)
  replace h3 := h3.trans (show _ ≤ (1 : ℝ) / 2 ^ 53 by norm_num)
  have k3 : |(Data.q6_3 : ℝ) * val t + Data.q6_2| ≤ 252 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b3 ht) b2).trans (by norm_num))
  obtain ⟨g4, h4⟩ := maME m b f5 ft f4 e5 (self _) e4 b5 ht b4 (by norm_num)
  replace h4 := h4.trans (show _ ≤ (1 : ℝ) / 2 ^ 53 by norm_num)
  have k4 : |(Data.q6_5 : ℝ) * val t + Data.q6_4| ≤ 252 / 1000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b5 ht) b4).trans (by norm_num))
  obtain ⟨g5, h5⟩ := maME m b f6 g2 g4 e6 h2 h4 b6 k2 k4 (by norm_num)
  replace h5 := h5.trans (show _ ≤ (1 : ℝ) / 2 ^ 52 by norm_num)
  have k5 := (abs_add_le _ _).trans ((add_le_add (pm b6 k2) k4).trans
    (show _ ≤ (253 / 1000 : ℝ) by norm_num))
  obtain ⟨g6, h6⟩ := maME m b f1 ft fl e1 (self _) (self _) b1 ht hl (by norm_num)
  replace h6 := h6.trans (show _ ≤ (1 : ℝ) / 90 / 2 ^ 53 by norm_num)
  have k6 : |(Data.q6_1 : ℝ) * val t + val lam| ≤ 168 / 100000 :=
    (abs_add_le _ _).trans ((add_le_add (pm b1 ht) hl).trans (by norm_num))
  obtain ⟨g7, h7⟩ := maME m b g2 g3 g6 h2 h3 h6 k2 k3 k6 (by norm_num)
  replace h7 := h7.trans (show _ ≤ (1 : ℝ) / 50 / 2 ^ 53 by norm_num)
  have k7 := (abs_add_le _ _).trans ((add_le_add (pm k2 k3) k6).trans
    (show _ ≤ (169 / 100000 : ℝ) by norm_num))
  obtain ⟨g8, h8⟩ := maME m b gq g5 g7 hq' h5 h7 kq k5 k7 (by norm_num)
  refine ⟨g8, ?_⟩
  rw [show val lam + Data.poly6 (val t) = val t * val t * (val t * val t) *
      ((Data.q6_6 : ℝ) * (val t * val t) + ((Data.q6_5 : ℝ) * val t + Data.q6_4)) +
      (val t * val t * ((Data.q6_3 : ℝ) * val t + Data.q6_2) + ((Data.q6_1 : ℝ) * val t + val lam)) by
    unfold Data.poly6; ring]
  exact h8.trans (by norm_num)

/-- `|t|` of the reduction. -/
private theorem t_le {t X e : ℝ} (hX : |X - 1| ≤ 299 / 65536) (et : |t - (X - 1)| ≤ e) (he : e ≤ 1 / 2 ^ 49) :
    |t| ≤ 29901 / 6553600 :=
  (abs_le_of_sub et).trans ((add_le_add hX he).trans (by norm_num))

/-- `|h|` against `|1/∛x|`. -/
private theorem h_le {v h W : ℝ} (hv : v = h * (1 + W)) (hW : |W| ≤ 16 / 10000) : 998 / 1000 * |h| ≤ |v| := by
  have hW' := abs_le.1 hW
  rw [hv, abs_mul, abs_of_pos (show 0 < 1 + W by linarith only [hW'.1])]
  have := mul_le_mul_of_nonneg_left hW'.1 (abs_nonneg h)
  linarith only [this, abs_nonneg h]

private theorem eta_le {h : ℝ} (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |h|) : η ≤ 1 / 2 ^ 100 * |h| := by
  have : η ≤ 1 / 2 ^ 100 * (2 : ℝ) ^ (-900 : ℤ) := by norm_num [η]
  exact this.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))

/-- `h + h·p` in the mode `m`, relatively to `h`. -/
private theorem out_err (m : Mode) (b : Bool) {h p : Binary64} (fh : Fin64 h) (fp : Fin64 p)
    (h1 : (2 : ℝ) ^ (-900 : ℤ) ≤ |val h|) (h2 : |val h| ≤ 2 ^ (400 : ℤ)) (hp : |val p| ≤ 1 / 100) :
    Fin64 (maM m b h p h) ∧ |val (maM m b h p h) - val h * (1 + val p)| ≤ 1 / 2 ^ 51 * |val h| := by
  have g0 := abs_nonneg (val h)
  have hη := eta_le h1
  have hz : |val h * val p| ≤ |val h| * (1 / 100) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left hp g0
  have big : 4 * (2 : ℝ) ^ (400 : ℤ) ≤ 2 ^ (1023 : ℤ) := by norm_num
  have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
  generalize (2 : ℝ) ^ (400 : ℤ) = T at *
  cases b with
  | true =>
    obtain ⟨f, v⟩ := fmaM_val m fh fp fh (by
      linarith only [abs_add_le (val h * val p) (val h), hz, h2, big, g0])
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.fma h p h m) - _| ≤ _
    have e := roundAtM_err m (val h * val p + val h)
    rw [← v, hu] at e
    have s := (abs_add_le (val h * val p) (val h)).trans (add_le_add_left hz _)
    rw [show val h * (1 + val p) = val h * val p + val h by ring]
    linarith only [e, s, hη, g0]
  | false =>
    obtain ⟨f1, e1⟩ := mulM_err m fh fp (by linarith only [hz, h2, big, g0])
    rw [hu] at e1
    have a1 := abs_le_of_sub e1
    have s := abs_add_le (val (ExecFloat.Binary.mul h p m)) (val h)
    obtain ⟨f, e⟩ := addM_err m f1 fh (by linarith only [s, a1, hz, hη, h2, big, g0])
    rw [hu] at e
    refine ⟨f, ?_⟩
    change |val (ExecFloat.Binary.add (ExecFloat.Binary.mul h p m) h m) - _| ≤ _
    have t := abs_sub_le (val (ExecFloat.Binary.add (ExecFloat.Binary.mul h p m) h m))
      (val (ExecFloat.Binary.mul h p m) + val h) (val h * (1 + val p))
    rw [show val (ExecFloat.Binary.mul h p m) + val h - val h * (1 + val p) =
      val (ExecFloat.Binary.mul h p m) - val h * val p by ring] at t
    linarith only [t, e, e1, s, a1, hz, hη, g0]

/-- **The kernel of binary32** on a normal `x`, in any mode. -/
theorem rV2M_err (m : Mode) (b : Bool) {x : Binary64} (hn : dNormal (bits64 x)) :
    Fin64 (rV2M m b (bits64 x)) ∧
      |val (rV2M m b (bits64 x)) - rcbrtR (val x)| ≤ 1 / 2 ^ 25 * |rcbrtR (val x)| := by
  obtain ⟨-, -, W, V, R⟩ := red hn
  have hX := R.t
  have s1 : |val (cbSig (bits64 x)) * val (cbR (bits64 x))| ≤ 2 := by
    have := abs_add_le (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1) 1
    rw [sub_add_cancel, abs_one] at this
    linarith only [this, hX]
  have et : Fin64 (rTM m b (bits64 x)) ∧ |val (rTM m b (bits64 x)) -
      (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1)| ≤ 1 / 2 ^ 49 := by
    obtain ⟨fo, vo⟩ := neg1
    have hu : 2 * u = 1 / 2 ^ 52 := by norm_num [u]
    have hη : 2 * η ≤ 1 / 2 ^ 60 := by norm_num [η]
    unfold rTM
    cases b with
    | true =>
      have hz : |val (cbSig (bits64 x)) * val (cbR (bits64 x)) + val (d64 wNeg1)| ≤ 1 := by
        rw [vo, ← sub_eq_add_neg]; exact hX.trans (by norm_num)
      obtain ⟨f, v⟩ := fmaM_val m R.fs R.fr fo (hz.trans (by norm_num))
      have e := roundAtM_err m (val (cbSig (bits64 x)) * val (cbR (bits64 x)) + val (d64 wNeg1))
      rw [← v, hu] at e
      refine ⟨f, ?_⟩
      change |val (ExecFloat.Binary.fma (cbSig (bits64 x)) (cbR (bits64 x)) (d64 wNeg1) m) - _| ≤ _
      rw [show val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1 =
        val (cbSig (bits64 x)) * val (cbR (bits64 x)) + val (d64 wNeg1) by rw [vo]; ring]
      norm_num at e hη hz ⊢
      linarith only [e, hη, hz]
    | false =>
      obtain ⟨f1, e1⟩ := mulM_err m R.fs R.fr (s1.trans (by norm_num))
      rw [hu] at e1
      have a1 := abs_le_of_sub e1
      have s := abs_add_le (val (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m)) (val (d64 wNeg1))
      rw [show |val (d64 wNeg1)| = 1 by rw [vo]; norm_num] at s
      have s3 : |val (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m) + val (d64 wNeg1)| ≤ 2 := by
        have t := abs_add_le (val (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m) -
          val (cbSig (bits64 x)) * val (cbR (bits64 x))) (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1)
        rw [sub_add_sub_cancel, sub_eq_add_neg _ (1 : ℝ), ← vo] at t
        norm_num at e1 hη hX s1
        linarith only [t, e1, hη, hX, s1]
      obtain ⟨f, e⟩ := addM_err m f1 fo (s3.trans (by norm_num))
      rw [hu] at e
      refine ⟨f, ?_⟩
      change |val (ExecFloat.Binary.add (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m)
        (d64 wNeg1) m) - _| ≤ _
      refine (abs_sub_le _ (val (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m) +
        val (d64 wNeg1)) _).trans ?_
      rw [show val (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m) + val (d64 wNeg1) -
        (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1) =
        val (ExecFloat.Binary.mul (cbSig (bits64 x)) (cbR (bits64 x)) m) -
          val (cbSig (bits64 x)) * val (cbR (bits64 x)) by rw [vo]; ring]
      norm_num at e e1 hη s3 s1 ⊢
      linarith only [e, e1, hη, s3, s1]
  obtain ⟨ft, et⟩ := et
  have ht := t_le hX et (by norm_num)
  obtain ⟨fP, eP⟩ := p2M_err m b ft (ht.trans (by norm_num))
  have hP : |Data.poly2 (val (rTM m b (bits64 x)))| ≤ 1 / 100 := by
    unfold Data.poly2 Data.q2_1 Data.q2_2
    have := abs_le.1 ht
    have s' := abs_le.1 (pm ht ht)
    rw [pow_one, sq, abs_le]
    push_cast
    norm_num at this s' ⊢
    constructor <;> linarith only [this.1, this.2, s'.1, s'.2]
  -- the cube at the exact `t`
  have hc : |(1 + Data.poly2 (val (rTM m b (bits64 x)))) ^ 3 *
      (1 + (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1)) - 1| ≤ 15 / 2 ^ 29 := by
    have c := Data.cube2 ht
    generalize Data.poly2 (val (rTM m b (bits64 x))) = p at *
    generalize val (rTM m b (bits64 x)) = t at *
    generalize val (cbSig (bits64 x)) * val (cbR (bits64 x)) = X at *
    have hp' := abs_le.1 hP
    have p3 : |(1 + p) ^ 3| ≤ 2 := by
      rw [abs_of_pos (pow_pos (by linarith only [hp'.1]) 3)]
      exact (pow_le_pow_left₀ (by linarith only [hp'.1]) (show 1 + p ≤ 101 / 100 by linarith only [hp'.2])
        3).trans (by norm_num)
    rw [show (1 + p) ^ 3 * (1 + (X - 1)) - 1 = ((1 + p) ^ 3 * (1 + t) - 1) +
      -((1 + p) ^ 3 * (t - (X - 1))) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add c (pm p3 et)).trans (by norm_num)
  have e2 := near (R.vs.trans (by norm_num)) hX hP hc (by rw [sub_self, abs_zero]; positivity) R.vc
    (by norm_num)
  have eW : |val (p2M m b (rTM m b (bits64 x))) - W| ≤ 95 / 100 / 2 ^ 26 := by
    rw [show val (p2M m b (rTM m b (bits64 x))) - W = (val (p2M m b (rTM m b (bits64 x))) -
        Data.poly2 (val (rTM m b (bits64 x)))) + (Data.poly2 (val (rTM m b (bits64 x))) - V) +
      -(val (rL (bits64 x)) * (1 + V)) by linear_combination -R.wv]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    have hV := abs_le.1 R.vs
    exact (add_le_add (add_le_add eP e2) (pm R.l (show |1 + V| ≤ 2 by
      rw [abs_le]; constructor <;> linarith only [hV.1, hV.2]))).trans (by norm_num)
  have pW : |val (p2M m b (rTM m b (bits64 x)))| ≤ 1 / 100 :=
    (abs_le_of_sub eW).trans ((add_le_add_left R.w _).trans (by norm_num))
  unfold rV2M
  obtain ⟨f, e⟩ := out_err m b R.fh fP R.h1 R.h2 pW
  refine ⟨f, ?_⟩
  have hh := h_le R.v R.w
  have hg0 := abs_nonneg (val (rH (bits64 x)))
  have e3 : |val (rH (bits64 x)) * (1 + val (p2M m b (rTM m b (bits64 x)))) - rcbrtR (val x)| ≤
      |val (rH (bits64 x))| * (95 / 100 / 2 ^ 26) := by
    rw [R.v, show val (rH (bits64 x)) * (1 + val (p2M m b (rTM m b (bits64 x)))) -
      val (rH (bits64 x)) * (1 + W) = val (rH (bits64 x)) * (val (p2M m b (rTM m b (bits64 x))) - W) by ring,
      abs_mul]
    exact mul_le_mul_of_nonneg_left eW hg0
  refine (abs_sub_le _ (val (rH (bits64 x)) * (1 + val (p2M m b (rTM m b (bits64 x))))) _).trans ?_
  linarith only [e, e3, hh, hg0]

/-- **The kernel of binary64** on a normal `x`, in the directed modes. -/
theorem rV6M_err {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) (b : Bool) {x : Binary64}
    (hn : dNormal (bits64 x)) :
    Fin64 (rV6M m b (bits64 x)) ∧
      |val (rV6M m b (bits64 x)) - rcbrtR (val x)| ≤ ulp (rcbrtR (val x)) := by
  obtain ⟨-, -, W, V, R⟩ := red hn
  have hX := R.t
  obtain ⟨ft, et⟩ : Fin64 (Cbrt.F64.Directed.arg m b (bits64 x)) ∧
      |val (Cbrt.F64.Directed.arg m b (bits64 x)) -
        (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1)| ≤ 1 / 2 ^ 58 := by
    have h : Fin64 (Cbrt.F64.Directed.arg m b (bits64 x)) ∧ val (Cbrt.F64.Directed.arg m b (bits64 x)) =
        Model.roundAt fmt (val (cbSig (bits64 x)) * val (cbR (bits64 x)) - 1) m := by
      cases b
      · exact Cbrt.F64.nTM_spec m (toNatBits_lt64 x) R.fr R.r1 R.r2 R.rM hX
      obtain ⟨fo, vo⟩ := neg1
      have r := fmaM_val m R.fs R.fr fo (by rw [vo, ← sub_eq_add_neg]; exact hX.trans (by norm_num))
      rw [vo, ← sub_eq_add_neg] at r
      exact r
    refine ⟨h.1, ?_⟩
    rw [h.2]
    refine (roundAtM_err m _).trans ?_
    have := mul_le_mul_of_nonneg_left hX (by norm_num [u] : (0 : ℝ) ≤ 2 * u)
    exact (add_le_add_left this _).trans (by norm_num [u, η])
  have ht := t_le hX et (by norm_num)
  have ht' : |val (Cbrt.F64.Directed.arg m b (bits64 x))| ≤ 1 / 200 := ht.trans (by norm_num)
  obtain ⟨fP, eP⟩ := p6M_err m b ft R.fl ht' R.l
  change Fin64 (rPM m b (bits64 x)) at fP
  change |val (rPM m b (bits64 x)) - _| ≤ _ at eP
  have hP : |Data.poly6 (val (Cbrt.F64.Directed.arg m b (bits64 x)))| ≤ 1 / 100 := by
    generalize val (Cbrt.F64.Directed.arg m b (bits64 x)) = t at *
    unfold Data.poly6 Data.q6_1 Data.q6_2 Data.q6_3 Data.q6_4 Data.q6_5 Data.q6_6
    have a : ∀ n : ℕ, |t ^ (n + 1)| ≤ (1 / 200) ^ (n + 1) := fun n => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) ht' _
    have a1 := abs_le.1 (a 0)
    have a2 := abs_le.1 (a 1)
    have a3 := abs_le.1 (a 2)
    have a4 := abs_le.1 (a 3)
    have a5 := abs_le.1 (a 4)
    have a6 := abs_le.1 (a 5)
    rw [abs_le]
    push_cast
    norm_num at a1 a2 a3 a4 a5 a6 ⊢
    constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2, a5.1, a5.2, a6.1, a6.2]
  have e2 := near (R.vs.trans (by norm_num)) hX hP (Data.cube6 ht) (et.trans (by norm_num)) R.vc
    (by norm_num)
  have eW : |val (rPM m b (bits64 x)) - W| ≤ 42 / 100 / 2 ^ 53 := by
    rw [show val (rPM m b (bits64 x)) - W =
      (val (rPM m b (bits64 x)) -
        (val (rL (bits64 x)) + Data.poly6 (val (Cbrt.F64.Directed.arg m b (bits64 x))))) +
      (Data.poly6 (val (Cbrt.F64.Directed.arg m b (bits64 x))) - V) + -(val (rL (bits64 x)) * V) by
        linear_combination -R.wv]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg]
    exact (add_le_add (add_le_add eP e2) (pm R.l R.vs)).trans (by norm_num)
  have pW : |val (rPM m b (bits64 x))| ≤ 1 / 500 :=
    (abs_le_of_sub eW).trans ((add_le_add_left R.w _).trans (by norm_num))
  have hg0 := abs_nonneg (val (rH (bits64 x)))
  have hh := h_le R.v R.w
  have hη := eta_le R.h1
  have hz : |val (rH (bits64 x)) * val (rPM m b (bits64 x))| ≤ |val (rH (bits64 x))| * (1 / 500) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left pW hg0
  obtain ⟨fl, el⟩ := mulM_err m R.fh fP (hz.trans ((mul_le_mul_of_nonneg_right R.h2 (by norm_num)).trans
    (by norm_num)))
  rw [show 2 * u = 1 / 2 ^ 52 by norm_num [u]] at el
  have al := abs_le_of_sub el
  have e3 : |val (rH (bits64 x)) + val (rH (bits64 x)) * val (rPM m b (bits64 x)) - rcbrtR (val x)| ≤
      |val (rH (bits64 x))| * (42 / 100 / 2 ^ 53) := by
    rw [R.v, show val (rH (bits64 x)) + val (rH (bits64 x)) * val (rPM m b (bits64 x)) -
      val (rH (bits64 x)) * (1 + W) = val (rH (bits64 x)) * (val (rPM m b (bits64 x)) - W) by ring, abs_mul]
    exact mul_le_mul_of_nonneg_left eW hg0
  unfold rV6M
  have p1 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 998 / 1000 * 2 ^ (-900 : ℤ) := by norm_num
  refine fixDD_faithful hm R.fh fl (le_trans (by norm_num) R.h1) (R.h2.trans (by norm_num)) ?_ ?_ ?_
  · linarith only [al, hz, hη, hg0]
  · exact p1.trans ((mul_le_mul_of_nonneg_left R.h1 (by norm_num)).trans hh)
  · have t := abs_add_le (val (rH (bits64 x)) + val (rH (bits64 x)) * val (rPM m b (bits64 x)) -
      rcbrtR (val x)) (val (ExecFloat.Binary.mul (rH (bits64 x)) (rPM m b (bits64 x)) m) -
        val (rH (bits64 x)) * val (rPM m b (bits64 x)))
    rw [show val (rH (bits64 x)) + val (rH (bits64 x)) * val (rPM m b (bits64 x)) - rcbrtR (val x) +
      (val (ExecFloat.Binary.mul (rH (bits64 x)) (rPM m b (bits64 x)) m) -
        val (rH (bits64 x)) * val (rPM m b (bits64 x))) = val (rH (bits64 x)) +
      val (ExecFloat.Binary.mul (rH (bits64 x)) (rPM m b (bits64 x)) m) - rcbrtR (val x) by ring] at t
    linarith only [t, e3, el, hz, hη, hh, hg0]

end Mathri.Special.Rcbrt
