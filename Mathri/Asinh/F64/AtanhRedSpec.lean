/-
The reduction of the binary64 `atanh` (`Mathri.Asinh.F64.AtanhRed`) against `(1 + a)/(1 - a)`, for
`2^-26 ≤ a ≤ 1 - 2^-53`, from the real lemma `Mathri.Asinh.atanh_div_real`:

* `atr_one_sub_exact`: `1 - RN(1 - a)` is exact (Sterbenz, or `RN(1 - a) = 1 - a` from
  `a = 1/2` up);
* `atanhT_spec`: `q + ql` within `t/2^98` of `t`, `q ≥ 1`, `|ql| ≤ q/2^48`,
  and even `|ql| ≤ 13/4·2^-53·q` (`atanhT_tl`).
-/
module

public import Mathri.Asinh.F64.AtanhRed
import Mathri.Asinh.F64.AtanhRedErr
import Mathri.Asinh.F64.RedSpec
import Mathri.F64.FastSum
import Mathri.F64.FmaN

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

theorem atr_big {v : ℝ} (h : |v| ≤ 2 ^ 200) : |v| ≤ 2 ^ (1023 : ℤ) := h.trans (by norm_num)

private theorem atr_onGrid_one : OnGrid (1 : ℝ) := ⟨1, 0, by norm_num, by norm_num, by norm_num⟩

private theorem atr_rn_le_one {x : ℝ} (h : x ≤ 1) : Model.roundAt fmt x ≤ 1 := by
  have := Model.roundAt_mono fmt h
  rwa [roundAt_of_onGrid atr_onGrid_one] at this

private theorem atr_rn_half_le {x : ℝ} (h : 1 / 2 ≤ x) : 1 / 2 ≤ Model.roundAt fmt x := by
  have := Model.roundAt_mono fmt h
  have g : OnGrid (1 / 2 : ℝ) := ⟨1, -1, by norm_num, by norm_num, by norm_num⟩
  rwa [roundAt_of_onGrid g] at this

/-- `1 - RN(1 - a)` is exact, for `0 ≤ a ≤ 1`. -/
private theorem atr_one_sub_exact {A DH : ℝ} (hA : OnGrid A) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (gD : OnGrid DH)
    (hDH : DH = Model.roundAt fmt (1 - A)) : Model.roundAt fmt (1 - DH) = 1 - DH := by
  have g1 := atr_onGrid_one
  by_cases h : A ≤ 1 / 2
  · have d0 : 1 / 2 ≤ DH := by rw [hDH]; exact atr_rn_half_le (by linarith only [h])
    have d1 : DH ≤ 1 := by rw [hDH]; exact atr_rn_le_one (by linarith only [hA0])
    exact sterbenz g1 gD (by linarith only [d0]) (by linarith only [d1])
  · push Not at h
    rw [hDH, sterbenz g1 hA (by linarith only [h]) (by linarith only [hA1]),
      show (1 : ℝ) - (1 - A) = A by ring]
    exact roundAt_of_onGrid hA

set_option maxRecDepth 8000 in
/-- **`(1 + a)/(1 - a)`** as `q + ql`. -/
theorem atanhT_spec (nf : Bool) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a)
    (ha1 : val a ≤ 1 - 1 / 2 ^ 53) :
    Fin64 (atanhT nf a).1 ∧ Fin64 (atanhT nf a).2 ∧ 1 ≤ val (atanhT nf a).1 ∧
      val (atanhT nf a).1 ≤ 2 ^ 57 ∧ |val (atanhT nf a).2| ≤ val (atanhT nf a).1 / 2 ^ 48 ∧
      |val (atanhT nf a).1 + val (atanhT nf a).2 - (1 + val a) / (1 - val a)| ≤
        (1 + val a) / (1 - val a) / 2 ^ 98 := by
  obtain ⟨f1, v1⟩ := w1_spec
  set A := val a with hAd
  have hA : 0 ≤ A := le_trans (by norm_num) ha0
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have hη : η ≤ 1 / 2 ^ 1000 := by norm_num
  have hη0 : (0 : ℝ) ≤ η := by positivity
  have hη1 : η ≤ 1 := by norm_num
  set one := d64 wOne64
  -- `nh`, `nl`
  have fnh : Fin64 (one + a) := add_fin f1 fa (atr_big (by
    rw [v1, abs_of_nonneg (by linarith only [hA])]; linarith only [ha1]))
  have vnh : val (one + a) = Model.roundAt fmt (1 + A) := by rw [add_val fnh, v1]
  have eNH := roundAt_err (1 + A)
  rw [← vnh, hu] at eNH
  obtain ⟨fnl, vnl⟩ := f2s f1 fa fnh (by rw [vnh, v1]) hA (Or.inl (by rw [v1]; linarith only [ha1]))
    (by rw [v1]; norm_num) (by linarith only [ha1])
  rw [v1] at vnl
  set NH := val (one + a)
  set NL := val (a - (one + a - one))
  have hN : NH + NL = 1 + A := by rw [vnl]; ring
  -- `dh`, `dl`
  have fdh : Fin64 (one - a) := sub_fin f1 fa (atr_big (by
    rw [v1, abs_of_nonneg (by linarith only [ha1])]; linarith only [hA]))
  have vdh : val (one - a) = Model.roundAt fmt (1 - A) := by rw [sub_val fdh, v1]
  have eDH := roundAt_err (1 - A)
  rw [← vdh, hu] at eDH
  set DH := val (one - a)
  have bDH : |DH| ≤ 3 := by
    have := rn_abs eDH hη1
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 - A by linarith only [ha1])] at this
    linarith only [this, hA]
  have f1d : Fin64 (one - (one - a)) := sub_fin f1 fdh (atr_big (by
    rw [v1]; have := abs_sub (1 : ℝ) DH; rw [abs_one] at this; linarith only [this, bDH]))
  have v1d : val (one - (one - a)) = 1 - DH := by
    rw [sub_val f1d, v1]
    exact atr_one_sub_exact (onGrid_val fa) hA (by linarith only [ha1]) (onGrid_val fdh) vdh
  have fdl : Fin64 (one - (one - a) - a) := sub_fin f1d fa (atr_big (by
    rw [v1d]; have k1 := abs_sub (1 - DH) A; have k2 := abs_sub (1 : ℝ) DH
    rw [abs_of_nonneg hA] at k1; rw [abs_one] at k2; linarith only [k1, k2, bDH, ha1]))
  have eDL := roundAt_err (1 - DH - A)
  rw [← v1d, ← sub_val fdl, v1d, hu] at eDL
  set DL := val (one - (one - a) - a)
  obtain ⟨n1, n2, bNL, -, d0, d1⟩ := atr_nd hA ha1 eNH hN eDH hη
  have hD : 0 < DH := lt_of_lt_of_le (by norm_num) d0
  -- `q`
  have fq : Fin64 ((one + a) / (one - a)) := div_fin fnh fdh hD.ne' (atr_big (by
    rw [abs_div, abs_of_pos hD, abs_of_nonneg (by linarith only [n1]), div_le_iff₀ hD]
    linarith only [n2, d0]))
  have eQ := roundAt_err (NH / DH)
  rw [← div_val fdh fq, hu] at eQ
  set Q := val ((one + a) / (one - a))
  obtain ⟨-, -, -, hQ0, hQ57⟩ := atr_q n1 n2 d0 d1 eQ hη0 hη
  -- `r`, `s`
  obtain ⟨bX1, q1, q2, -, -⟩ := atr_q n1 n2 d0 d1 eQ hη0 hη
  have hQ1' : 1 / 2 ≤ Q := by nlinarith only [q1, d1, hQ0]
  have hQa : (2 : ℝ) ^ (-484 : ℤ) ≤ |Q| := by
    rw [abs_of_pos hQ0]; exact le_trans (by norm_num) hQ1'
  have hQb : |Q| ≤ 2 ^ (500 : ℤ) := by rw [abs_of_pos hQ0]; exact hQ57.trans (by norm_num)
  have hDa : (2 : ℝ) ^ (-484 : ℤ) ≤ |DH| := by
    rw [abs_of_pos hD]; exact le_trans (by norm_num) d0
  have hDb : |DH| ≤ 2 ^ (500 : ℤ) := by rw [abs_of_pos hD]; exact d1.trans (by norm_num)
  obtain ⟨fr, vr⟩ := resN_spec nf fq fdh fnh hQa hQb hDa hDb
    (by rw [abs_of_pos (mul_pos hQ0 hD)]; exact q2.trans (by norm_num))
    (le_trans (by norm_num) n1)
    (by rw [abs_sub_comm]; linarith only [bX1, n1])
  have eR := roundAt_err (NH - Q * DH)
  rw [← vr, hu, show NH - Q * DH = -Q * DH + NH by ring] at eR
  set R := val (resN nf ((one + a) / (one - a)) (one - a) (one + a))
  have bR : |R| ≤ 3 := by
    obtain ⟨k, -⟩ := atr_q n1 n2 d0 d1 eQ hη0 hη
    have := rn_abs eR hη1
    rw [show -Q * DH + NH = NH - Q * DH by ring] at this; linarith only [this, k]
  have fs : Fin64 (resN nf ((one + a) / (one - a)) (one - a) (one + a) +
      (a - (one + a - one))) := add_fin fr fnl (atr_big (by
    have := abs_add_le R NL; linarith only [this, bR, bNL]))
  have eS := roundAt_err (R + NL)
  rw [← add_val fs, hu] at eS
  set S := val (resN nf ((one + a) / (one - a)) (one - a) (one + a) +
      (a - (one + a - one)))
  have bS : |S| ≤ 8 := by
    have k1 := rn_abs eS hη1; have k2 := abs_add_le R NL
    linarith only [k1, k2, bR, bNL]
  -- `s2`, `ql`
  have bDL : |DL| ≤ 12 := by
    have k0 := rn_abs eDL hη1
    have k1 := abs_sub (1 - DH) A; have k2 := abs_sub (1 : ℝ) DH
    rw [abs_of_nonneg hA] at k1; rw [abs_one] at k2; linarith only [k0, k1, k2, bDH, ha1]
  have bQDL : |-Q * DL| ≤ 2 ^ 57 * 12 := by
    rw [abs_mul, abs_neg, abs_of_pos hQ0]
    exact mul_le_mul hQ57 bDL (abs_nonneg _) (by norm_num)
  obtain ⟨fs2, P, eP, eS2⟩ := fnmaN_spec nf fq fdl fs
    (by rw [← abs_neg, ← neg_mul]; exact bQDL.trans (by norm_num)) (bS.trans (by norm_num))
  rw [hu] at eP eS2
  change |P - Q * DL| ≤ 1 / 2 ^ 53 * |Q * DL| + η at eP
  change |_ - (S - P)| ≤ 1 / 2 ^ 53 * |S - P| + η at eS2
  have bQDL' : |Q * DL| ≤ 2 ^ 57 * 12 := by rw [← abs_neg, ← neg_mul]; exact bQDL
  set S2 := val (fnmaN nf ((one + a) / (one - a)) (one - (one - a) - a)
      (resN nf ((one + a) / (one - a)) (one - a) (one + a) +
        (a - (one + a - one))))
  have bS2 : |S2| ≤ 2 ^ 66 := by
    have k1 := rn_abs eS2 hη1; have k2 := abs_sub S P
    have k3 := rn_abs eP hη1
    linarith only [k1, k2, k3, bQDL', bS]
  have fql : Fin64 (atanhT nf a).2 := div_fin fs2 fdh hD.ne' (atr_big (by
    rw [abs_div, abs_of_pos hD, div_le_iff₀ hD]; linarith only [bS2, d0]))
  have eQL := roundAt_err (S2 / DH)
  rw [← div_val fdh fql, hu] at eQL
  obtain ⟨k1, k2⟩ := atanh_div_real hA ha1 eNH hN eDH eDL eQ eR eS eP eS2 eQL hη0 hη
  have hQ1 : 1 ≤ Q := by
    show 1 ≤ val ((one + a) / (one - a))
    rw [div_val fdh fq]
    refine rn_one_le ((one_le_div hD).2 ?_)
    have : 1 ≤ NH := by rw [vnh]; exact rn_one_le (by linarith only [hA])
    have : DH ≤ 1 := by rw [vdh]; exact atr_rn_le_one (by linarith only [hA])
    linarith
  exact ⟨fq, fql, hQ1, hQ57, k2, k1⟩

/-- `Q ≈ N/D` against `t` for `N` and `D` near those of `t`. -/
private theorem atr_tl {A NH DH Q QL E : ℝ} (hA : 0 ≤ A) (h1 : A ≤ 1 - 1 / 2 ^ 53)
    (eN : |NH - (1 + A)| ≤ 1 / 2 ^ 53 * |1 + A| + E) (eD : |DH - (1 - A)| ≤ 1 / 2 ^ 53 * |1 - A| + E)
    (eQ : |Q - NH / DH| ≤ 1 / 2 ^ 53 * |NH / DH| + E) (hE : E ≤ 1 / 2 ^ 1000)
    (hn : |Q + QL - (1 + A) / (1 - A)| ≤ (1 + A) / (1 - A) / 2 ^ 98) : |QL| ≤ 13 / 4 / 2 ^ 53 * Q := by
  have hd0 : 0 < 1 - A := by linarith only [h1]
  rw [abs_of_nonneg (by linarith only [hA] : (0 : ℝ) ≤ 1 + A)] at eN
  rw [abs_of_pos hd0] at eD
  obtain ⟨n1, n2⟩ := abs_le.1 eN
  obtain ⟨d1, d2⟩ := abs_le.1 eD
  have hD : 0 < DH := by linarith only [d1, h1, hE]
  set t := (1 + A) / (1 - A) with ht
  have t1 : 1 ≤ t := by rw [ht, one_le_div hd0]; linarith only [hA]
  have et : t * (1 - A) = 1 + A := div_mul_cancel₀ _ hd0.ne'
  have m1 := mul_le_mul_of_nonneg_left d1 (by linarith only [t1] : (0 : ℝ) ≤ t)
  have m2 := mul_le_mul_of_nonneg_left d2 (by linarith only [t1] : (0 : ℝ) ≤ t)
  have hE2 : E ≤ (1 - A) / 2 ^ 900 := by linarith only [hE, h1]
  have m3 := mul_le_mul_of_nonneg_left hE2 (by linarith only [t1] : (0 : ℝ) ≤ t)
  have k1 : NH / DH ≤ t + 2001 / 1000 * t / 2 ^ 53 := by
    rw [div_le_iff₀ hD]
    linarith only [m1, m2, m3, et, n2, hE, hA]
  have k2 : t - 2001 / 1000 * t / 2 ^ 53 ≤ NH / DH := by
    rw [le_div_iff₀ hD]
    linarith only [m1, m2, m3, et, n1, hE, hA]
  rw [abs_of_nonneg (by linarith only [k2, t1] : 0 ≤ NH / DH)] at eQ
  obtain ⟨q1, q2⟩ := abs_le.1 eQ
  obtain ⟨b1, b2⟩ := abs_le.1 hn
  rw [abs_le]; constructor <;> linarith only [q1, q2, b1, b2, k1, k2, t1, hE]

/-- **The tail** of `atanhT` is at most `13/4` half units of its head. -/
theorem atanhT_tl (nf : Bool) {a : Binary64} (fa : Fin64 a) (ha0 : 1 / 2 ^ 26 ≤ val a)
    (ha1 : val a ≤ 1 - 1 / 2 ^ 53) : |val (atanhT nf a).2| ≤ 13 / 4 / 2 ^ 53 * val (atanhT nf a).1 := by
  obtain ⟨f1, v1⟩ := w1_spec
  obtain ⟨fq, -, -, -, -, hn⟩ := atanhT_spec nf fa ha0 ha1
  have hA : 0 ≤ val a := le_trans (by norm_num) ha0
  have hu : u = 1 / 2 ^ 53 := by norm_num
  have fnh : Fin64 (d64 wOne64 + a) := add_fin f1 fa (atr_big (by
    rw [v1, abs_of_nonneg (by linarith only [hA])]; linarith only [ha1]))
  have fdh : Fin64 (d64 wOne64 - a) := sub_fin f1 fa (atr_big (by
    rw [v1, abs_of_nonneg (by linarith only [ha1])]; linarith only [hA]))
  have eN := roundAt_err (1 + val a)
  rw [show Model.roundAt fmt (1 + val a) = val (d64 wOne64 + a) by rw [add_val fnh, v1], hu] at eN
  have eD := roundAt_err (1 - val a)
  rw [show Model.roundAt fmt (1 - val a) = val (d64 wOne64 - a) by rw [sub_val fdh, v1], hu] at eD
  have eQ := roundAt_err (val (d64 wOne64 + a) / val (d64 wOne64 - a))
  replace fq : Fin64 ((d64 wOne64 + a) / (d64 wOne64 - a)) := fq
  rw [← div_val fdh fq, hu] at eQ
  exact atr_tl hA ha1 eN eD eQ (by norm_num) hn

end Mathri.Asinh
