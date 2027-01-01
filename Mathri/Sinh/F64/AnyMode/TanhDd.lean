/-
`Mathri.Sinh.tdQ` of the double-doubles of `sinh a` and `cosh a` within `30·2^-72` of `tanh a` in any rounding mode
(`tdQ_spec`), and one step towards zero in a directed mode, `fma(u, -2^-60, u)` (`stepDown_isRound`).
-/
module

public import Mathri.Sinh.F64.AnyMode.TanhDdFn
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Scale
import Mathri.F64.TinyStep

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

local notation "e₅₂" => (1 / 4503599627370496 : ℝ)

/-- The algebra, for `sinh` and `cosh` of size about 1. -/
private theorem quot_real {s l c k D i q ρ f g t S C : ℝ} (bs : |s| ≤ 102 / 100) (bl : |l| ≤ 97 / 10 ^ 8)
    (c0 : 98 / 100 ≤ c) (c1 : c ≤ 102 / 100) (bk : |k| ≤ 97 / 10 ^ 8) (hS : |s + l - S| ≤ 9 / 2 ^ 72)
    (hC : |c + k - C| ≤ 9 / 2 ^ 72) (C0 : 998 / 1000 ≤ C) (hSC : |S| ≤ C)
    (hD : |D - (c + k)| ≤ e₅₂ * |c + k| + 1 / 2 ^ 130) (hi : |i - 1 / D| ≤ e₅₂ * |1 / D| + 1 / 2 ^ 130)
    (hq : |q - s * i| ≤ e₅₂ * |s * i| + 1 / 2 ^ 130) (hρ : |ρ - (-q * c + s)| ≤ e₅₂ * |-q * c + s| + 1 / 2 ^ 130)
    (hf : |f - (-q * k + l)| ≤ e₅₂ * |-q * k + l| + 1 / 2 ^ 130) (hg : |g - (ρ + f)| ≤ e₅₂ * |ρ + f| + 1 / 2 ^ 130)
    (ht : |t - g * i| ≤ e₅₂ * |g * i| + 1 / 2 ^ 130) :
    |q + t - S / C| ≤ 30 / 2 ^ 72 ∧ |t| ≤ 11 / 10 ^ 7 ∧ |q| ≤ 11 / 10 := by
  obtain ⟨k0, k1⟩ := abs_le.1 bk
  set V := c + k with hV
  have V0 : 97 / 100 ≤ V := by linarith only [c0, k0, hV]
  have V1 : V ≤ 103 / 100 := by linarith only [c1, k1, hV]
  have Vp : 0 < V := by linarith only [V0]
  have Cp : 0 < C := by linarith only [C0]
  rw [abs_of_pos Vp] at hD
  obtain ⟨d0, d1⟩ := abs_le.1 hD
  have Dp : 0 < D := by norm_num at d0; linarith only [d0, V0]
  have D0 : 96 / 100 ≤ D := by norm_num at d0; linarith only [d0, V0]
  have D1 : 1 / D ≤ 105 / 100 := by rw [div_le_iff₀ Dp]; linarith only [D0]
  have iDp : 0 < 1 / D := by positivity
  rw [abs_of_pos iDp] at hi
  have hi' : |i - 1 / D| ≤ 106 / 100 / 2 ^ 52 := by norm_num [-one_div] at hi ⊢; linarith only [hi, D1]
  have bi : |i| ≤ 106 / 100 := by
    have := abs_le_of_sub hi'; rw [abs_of_pos iDp] at this; norm_num [-one_div] at this; linarith only [this, D1]
  -- `i` against `1/V`
  have iV : |i * V - 1| ≤ 22 / 10 / 2 ^ 52 := by
    have e : i * V - 1 = (i - 1 / D) * V - 1 / D * (D - V) := by
      have : 1 / D * D = 1 := by rw [one_div, inv_mul_cancel₀ Dp.ne']
      rw [mul_sub (1 / D), this]; ring
    rw [e]
    refine (abs_sub _ _).trans ?_
    have a1 := pm hi' (show |V| ≤ 103 / 100 by rw [abs_of_pos Vp]; exact V1)
    have a2 := pm (show |1 / D| ≤ 105 / 100 by rw [abs_of_pos iDp]; exact D1)
      (show |D - V| ≤ 1031 / 1000 / 2 ^ 52 by norm_num at hD ⊢; linarith only [hD, V1])
    norm_num [-abs_mul, -one_div] at a1 a2 ⊢; linarith only [a1, a2]
  have b1 := pm bs bi
  have bq : |q| ≤ 109 / 100 := by
    have := abs_le_of_sub hq; norm_num [-abs_mul] at this b1 ⊢; linarith only [this, b1]
  have b2 : |-q * k + l| ≤ 21 / 10 ^ 7 := by
    have a := abs_add_le (-q * k) l
    have b := pm (show |-q| ≤ 109 / 100 by rw [abs_neg]; exact bq) bk
    linarith only [a, b, bl]
  -- the whole remainder
  have hr : |s + l - q * V| ≤ 98 / 10 ^ 8 := by
    have e : s + l - q * V = l - (q - s * i) * V - s * (i * V - 1) := by ring
    rw [e]
    have a := abs_sub (l - (q - s * i) * V) (s * (i * V - 1))
    have b := abs_sub l ((q - s * i) * V)
    have c' := pm (show |q - s * i| ≤ 109 / 100 / 2 ^ 52 by norm_num [-abs_mul] at hq b1 ⊢; linarith only [hq, b1])
      (show |V| ≤ 103 / 100 by rw [abs_of_pos Vp]; exact V1)
    have d := pm bs iV
    norm_num [-abs_mul] at c' d ⊢; linarith only [a, b, c', d, bl]
  have b3 : |-q * c + s| ≤ 31 / 10 ^ 7 := by
    have a := abs_sub (s + l - q * V) (-q * k + l)
    rw [show s + l - q * V - (-q * k + l) = -q * c + s by rw [hV]; ring] at a
    linarith only [a, hr, b2]
  have hg' : |g - (s + l - q * V)| ≤ 66 / 10 ^ 7 / 2 ^ 52 := by
    have e : g - (s + l - q * V) = (g - (ρ + f)) + (ρ - (-q * c + s)) + (f - (-q * k + l)) := by rw [hV]; ring
    have b4 : |ρ + f| ≤ 99 / 10 ^ 8 := by
      have e' : ρ + f = (ρ - (-q * c + s)) + (f - (-q * k + l)) + (s + l - q * V) := by rw [hV]; ring
      rw [e']
      refine (abs_add_three _ _ _).trans ?_
      norm_num [-abs_mul, -neg_add_rev] at hρ b3 hf b2 ⊢; linarith only [hρ, b3, hf, b2, hr]
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    norm_num [-abs_mul, -neg_add_rev] at hρ b3 hf b2 hg b4 ⊢; linarith only [hρ, b3, hf, b2, hg, b4]
  have bg : |g| ≤ 99 / 10 ^ 8 := by
    have := abs_le_of_sub hg'; norm_num at this ⊢; linarith only [this, hr]
  have b5 := pm bg bi
  have bt : |t| ≤ 11 / 10 ^ 7 := by
    have := abs_le_of_sub ht; norm_num [-abs_mul] at this b5 ⊢; linarith only [this, b5]
  refine ⟨?_, bt, bq.trans (by norm_num)⟩
  -- against `(s + l)/V`, then against `S/C`
  have n1 : |(q + t) * V - (s + l)| ≤ 1040 / 10 ^ 8 / 2 ^ 52 := by
    have e : (q + t) * V - (s + l) = (t - g * i) * V + g * (i * V - 1) + (g - (s + l - q * V)) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have a1 := pm (show |t - g * i| ≤ 106 / 10 ^ 8 / 2 ^ 52 by norm_num [-abs_mul] at ht b5 ⊢; linarith only [ht, b5])
      (show |V| ≤ 103 / 100 by rw [abs_of_pos Vp]; exact V1)
    have a2 := pm bg iV
    norm_num [-abs_mul] at a1 a2 hg' ⊢; linarith only [a1, a2, hg']
  have e : q + t - S / C = (((q + t) * V - (s + l)) - (q + t) * (V - C) + (s + l - S)) / C := by
    rw [eq_div_iff Cp.ne', sub_mul, div_mul_cancel₀ _ Cp.ne']; ring
  have bqt : |q + t| ≤ 1001 / 1000 := by
    have a := abs_le_of_sub n1
    have b := abs_le_of_sub hS
    have c' := (abs_le.1 hC).1
    rw [abs_mul, abs_of_pos Vp] at a
    refine le_of_mul_le_mul_right (a := V) ?_ Vp
    norm_num [-abs_mul] at a b c' ⊢; linarith only [a, b, c', hSC, V0]
  rw [e, abs_div, abs_of_pos Cp, div_le_iff₀ Cp]
  refine (abs_add_le _ _).trans ?_
  have a1 := abs_sub ((q + t) * V - (s + l)) ((q + t) * (V - C))
  have a2 := pm bqt hC
  norm_num [-abs_mul] at a1 a2 n1 hS ⊢; linarith only [a1, a2, n1, hS, C0]

/-- **The quotient in any mode**: `tanh` from `sinh` and `cosh` of size `K`. -/
theorem tdQ_spec (m : Mode) {p d : Binary64 × Binary64} {S C K : ℝ} (fs : Fin64 p.1) (fl : Fin64 p.2)
    (fc : Fin64 d.1) (fk : Fin64 d.2) (K0 : 1 ≤ K) (K1 : K ≤ 2 ^ 60) (bs : |val p.1| ≤ 101 / 100 * K)
    (bl : |val p.2| ≤ 97 / 10 ^ 8 * K) (hS : |val p.1 + val p.2 - S| ≤ 9 / 2 ^ 72 * K)
    (bc : |val d.1| ≤ 101 / 100 * K) (bk : |val d.2| ≤ 97 / 10 ^ 8 * K)
    (hC : |val d.1 + val d.2 - C| ≤ 9 / 2 ^ 72 * K) (hKC : K ≤ 1002 / 1000 * C) (hSC : |S| ≤ C) :
    Fin64 (tdQ m p d).1 ∧ Fin64 (tdQ m p d).2 ∧ |val (tdQ m p d).1 + val (tdQ m p d).2 - S / C| ≤ 30 / 2 ^ 72 ∧
      |val (tdQ m p d).2| ≤ 11 / 10 ^ 7 ∧ |val (tdQ m p d).1| ≤ 11 / 10 := by
  have Kp : 0 < K := by linarith only [K0]
  have dv : ∀ {a b : ℝ}, |a| ≤ b * K → |a / K| ≤ b := fun h => by rwa [abs_div, abs_of_pos Kp, div_le_iff₀ Kp]
  have big : ∀ {a : ℝ}, |a| ≤ 8 * K → |a| ≤ 2 ^ (1023 : ℤ) := fun h => h.trans <| by
    have : (2 : ℝ) ^ 63 ≤ 2 ^ (1023 : ℤ) := by
      rw [← zpow_natCast]; exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    norm_num at K1; norm_num at this ⊢; linarith only [this, K1]
  have sm : ∀ {a b : ℝ}, |a - b| ≤ e₅₂ * |b| + 1 / 2 ^ 199 → |a / K - b / K| ≤ e₅₂ * |b / K| + 1 / 2 ^ 130 := by
    intro a b h
    rw [← sub_div, abs_div, abs_div, abs_of_pos Kp, div_le_iff₀ Kp, add_mul, mul_assoc, div_mul_cancel₀ _ Kp.ne']
    refine h.trans ?_
    norm_num; linarith only [K0]
  have sm1 : ∀ {a b : ℝ}, |a - b| ≤ e₅₂ * |b| + 1 / 2 ^ 199 → |a - b| ≤ e₅₂ * |b| + 1 / 2 ^ 130 := fun h =>
    h.trans (add_le_add_right (by norm_num) _)
  have c0 : 98 / 100 * K ≤ val d.1 := by
    obtain ⟨a1, a2⟩ := abs_le.1 hC
    obtain ⟨b1, b2⟩ := abs_le.1 bk
    norm_num at a1; linarith only [a1, b2, hKC, K0]
  have c1 := (abs_le.1 bc).2
  obtain ⟨k0, k1⟩ := abs_le.1 bk
  have V0 : 97 / 100 * K ≤ val d.1 + val d.2 := by linarith only [c0, k0, K0]
  have V1 : val d.1 + val d.2 ≤ 103 / 100 * K := by linarith only [c1, k1, K0]
  have Vp : 0 < val d.1 + val d.2 := by linarith only [V0, K0]
  obtain ⟨f1, v1⟩ : Fin64 (d64 wTd1) ∧ val (d64 wTd1) = 1 := by
    have := of_decodes (w := wTd1) (q := 1) (by decide +kernel); push_cast at this; exact this
  obtain ⟨fD, eD⟩ := addM_err m fc fk (big (by rw [abs_of_pos Vp]; linarith only [V1, K0]))
  have eD := weakM eD
  unfold tdQ
  dsimp only
  set D := ExecFloat.Binary.add d.1 d.2 m
  have D0 : 96 / 100 * K ≤ val D := by
    have a := (abs_le.1 eD).1; rw [abs_of_pos Vp] at a; norm_num at a; linarith only [a, V0, V1, K0]
  have Dp : 0 < val D := by linarith only [D0, K0]
  have Di : 1 / val D ≤ 105 / 100 / K := by
    rw [div_le_div_iff₀ Dp Kp]; linarith only [D0, K0]
  have Ki : 105 / 100 / K ≤ 105 / 100 := div_le_self (by norm_num) K0
  have bi0 : |1 / val D| ≤ 105 / 100 := by rw [abs_of_pos (by positivity)]; exact Di.trans Ki
  obtain ⟨fi, ei⟩ := divM_err m f1 fD Dp.ne' (big (by rw [v1]; linarith only [bi0, K0]))
  have ei := weakM ei
  rw [v1] at ei
  set i := ExecFloat.Binary.div (d64 wTd1) D m
  have ei' : |val i * K - 1 / (val D / K)| ≤ e₅₂ * |1 / (val D / K)| + 1 / 2 ^ 130 := by
    have e : 1 / (val D / K) = 1 / val D * K := by rw [one_div_div, one_div, inv_mul_eq_div]
    rw [e, ← sub_mul, abs_mul, abs_mul, abs_of_pos Kp, ← mul_assoc]
    refine (mul_le_mul_of_nonneg_right ei Kp.le).trans ?_
    rw [add_mul]
    refine add_le_add_right ?_ _
    norm_num at K1 ⊢; linarith only [K1]
  have bi : |val i * K| ≤ 106 / 100 := by
    have a := abs_le_of_sub ei'
    have b : |1 / (val D / K)| ≤ 105 / 100 := by
      rw [one_div_div, abs_of_pos (by positivity), div_le_iff₀ Dp]; linarith only [D0, Kp]
    norm_num [-abs_mul, -one_div] at a b ⊢; linarith only [a, b]
  have sK : ∀ a : ℝ, a * val i = a / K * (val i * K) := fun a => by
    rw [div_mul_eq_mul_div, eq_div_iff Kp.ne']; ring
  have b1 := pm (dv bs) bi
  obtain ⟨fq, eq⟩ := mulM_err m fs fi (big (by rw [sK]; linarith only [b1, K0]))
  have eq := weakM eq
  rw [sK] at eq
  set q := ExecFloat.Binary.mul p.1 i m
  have bq : |val q| ≤ 109 / 100 := by
    have := abs_le_of_sub eq; norm_num [-abs_mul] at this b1 ⊢; linarith only [this, b1]
  have vn : val (-q) = -val q := val_neg fq
  have bq' : |val (-q)| ≤ 109 / 100 := by rw [vn, abs_neg]; exact bq
  have h1 : |val (-q) * val d.1 + val p.1| ≤ 3 * K := by
    have a := abs_add_le (val (-q) * val d.1) (val p.1)
    have b := pm bq' bc
    linarith only [a, b, bs, K0]
  obtain ⟨fρ, vρ⟩ := fmaM_val m (neg_fin fq) fc fs (big (by linarith only [h1, K0]))
  have eρ := weakM (by have := roundAtM_err m (val (-q) * val d.1 + val p.1); rwa [← vρ] at this)
  set ρ := ExecFloat.Binary.fma (-q) d.1 p.1 m
  have h2 : |val (-q) * val d.2 + val p.2| ≤ K := by
    have a := abs_add_le (val (-q) * val d.2) (val p.2)
    have b := pm bq' bk
    linarith only [a, b, bl, K0]
  obtain ⟨ff, vf⟩ := fmaM_val m (neg_fin fq) fk fl (big (by linarith only [h2, K0]))
  have ef := weakM (by have := roundAtM_err m (val (-q) * val d.2 + val p.2); rwa [← vf] at this)
  set f := ExecFloat.Binary.fma (-q) d.2 p.2 m
  have h3 : |val ρ + val f| ≤ 5 * K := by
    have a := abs_add_le (val ρ) (val f)
    have b := abs_le_of_sub eρ
    have c := abs_le_of_sub ef
    norm_num [-abs_mul] at b c; linarith only [a, b, c, h1, h2, K0]
  obtain ⟨fg, eg⟩ := addM_err m fρ ff (big (by linarith only [h3, K0]))
  have eg := weakM eg
  set g := ExecFloat.Binary.add ρ f m
  have bg : |val g / K| ≤ 6 := dv (by
    have := abs_le_of_sub eg; norm_num at this; linarith only [this, h3, K0])
  have b4 := pm bg bi
  obtain ⟨ft, et⟩ := mulM_err m fg fi (big (by rw [sK]; linarith only [b4, K0]))
  have et := weakM et
  rw [sK] at et
  have hKC' : 998 / 1000 ≤ C / K := by rw [le_div_iff₀ Kp]; linarith only [hKC, K0]
  have dvs : ∀ a b c : ℝ, (a + b - c) / K = a / K + b / K - c / K := fun a b c => by ring
  have R := quot_real (s := val p.1 / K) (l := val p.2 / K) (c := val d.1 / K) (k := val d.2 / K) (D := val D / K)
    (i := val i * K) (q := val q) (ρ := val ρ / K) (f := val f / K) (g := val g / K)
    (t := val (ExecFloat.Binary.mul g i m)) (S := S / K) (C := C / K) ((dv bs).trans (by norm_num)) (dv bl)
    (by rw [le_div_iff₀ Kp]; exact c0) (by rw [div_le_iff₀ Kp]; linarith only [c1, K0]) (dv bk)
    (by rw [← dvs]; exact dv hS) (by rw [← dvs]; exact dv hC) hKC'
    (by rw [abs_div, abs_of_pos Kp]; exact div_le_div_of_nonneg_right hSC Kp.le)
    (by rw [← add_div]; exact sm eD) ei' (sm1 eq)
    (by rw [← vn, show val (-q) * (val d.1 / K) + val p.1 / K = (val (-q) * val d.1 + val p.1) / K by ring]; exact sm eρ)
    (by rw [← vn, show val (-q) * (val d.2 / K) + val p.2 / K = (val (-q) * val d.2 + val p.2) / K by ring]; exact sm ef)
    (by rw [← add_div]; exact sm eg) (sm1 et)
  rw [div_div_div_cancel_right₀ Kp.ne'] at R
  exact ⟨fq, ft, R.1, R.2.1, R.2.2⟩

/-! ## One step towards zero -/

/-- A real next to `u` towards zero, with no grid point between, rounds as `u - 2^-60·u`. -/
theorem stepDown_isRound {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {u : Binary64} (hu : Fin64 u)
    (h1 : (2 : ℝ) ^ (-1020 : ℤ) ≤ |val u|) (h2 : |val u| ≤ 2 ^ (900 : ℤ)) {v : ℝ} (hside : 0 < (val u - v) * val u)
    (hclose : |v - val u| < |val u| / 2 ^ 53) :
    IsRound m v (ExecFloat.Binary.fma u (d64 wTdStep) u m) := by
  obtain ⟨fs, vs⟩ : Fin64 (d64 wTdStep) ∧ val (d64 wTdStep) = -(1 / 2 ^ 60) := by
    obtain ⟨f, v⟩ := of_decodes (w := wTdStep) (q := -(1 / 2 ^ 60)) (by decide +kernel)
    exact ⟨f, by rw [v]; norm_num⟩
  have a0 : 0 < |val u| := (two_zpow_pos _).trans_le h1
  have h0 : val u ≠ 0 := abs_pos.1 a0
  have gu := onGrid_val hu
  have ew : val u * -(1 / 2 ^ 60) + val u = val u * (1 - 1 / 2 ^ 60) := by ring
  obtain ⟨fz, vz⟩ := fmaM_val m hu fs hu (by
    rw [vs, ew, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 - 1 / 2 ^ 60)]
    exact (mul_le_of_le_one_right a0.le (by norm_num)).trans
      (h2.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num))))
  rw [vs, ew] at vz
  have hr : Model.roundAt fmt (val u * (1 - 1 / 2 ^ 60)) m = Model.roundAt fmt v m := by
    refine roundAtM_gap hm fun g hg l1 l2 => ?_
    have far : ∀ h : g ≠ val u, |val u| / 2 ^ 53 ≤ |g - val u| := grid_dist gu hg h0
    rcases lt_or_gt_of_ne h0 with hn | hp
    · have hv : val u < v := by nlinarith only [hside, hn]
      have w : val u < val u * (1 - 1 / 2 ^ 60) := by linarith only [hn]
      have hgu : val u < g := lt_of_lt_of_le (lt_min w hv) l1
      have f := far hgu.ne'
      rw [abs_of_neg hn, abs_of_pos (by linarith only [hv])] at hclose
      rw [abs_of_neg hn, abs_of_pos (by linarith only [hgu])] at f
      rcases le_max_iff.1 l2 with h | h
      · linarith only [f, h, hn]
      · linarith only [f, h, hclose]
    · have hv : v < val u := by nlinarith only [hside, hp]
      have w : val u * (1 - 1 / 2 ^ 60) < val u := by linarith only [hp]
      have hgu : g < val u := lt_of_le_of_lt l2 (max_lt w hv)
      have f := far hgu.ne
      rw [abs_of_pos hp, abs_of_neg (by linarith only [hv])] at hclose
      rw [abs_of_pos hp, abs_of_neg (by linarith only [hgu])] at f
      rcases min_le_iff.1 l1 with h | h
      · linarith only [f, h, hp]
      · linarith only [f, h, hclose]
  rw [hr] at vz
  have hmax : |val (ExecFloat.Binary.fma u (d64 wTdStep) u m)| ≤ maxR :=
    Model.abs_toReal_le_posMaxFinite_of_isFinite _ fz
  have hne : Model.roundAt fmt v m ≠ 0 := by
    intro h
    have gp : OnGrid (1 / 2 ^ 1021 : ℝ) := onGrid_pow 1021 (by norm_num)
    have e : (2 : ℝ) ^ (-1020 : ℤ) = 2 * (1 / 2 ^ 1021) := by
      rw [zpow_neg, show (1020 : ℤ) = ((1020 : ℕ) : ℤ) by rfl, zpow_natCast, show 1021 = 1020 + 1 by rfl, pow_succ]
      field_simp
    have tp : (0 : ℝ) < 1 / 2 ^ 1021 := by positivity
    rw [e] at h1
    generalize (1 : ℝ) / 2 ^ 1021 = t at gp h1 tp
    rcases lt_or_gt_of_ne h0 with hn | hp
    · rw [abs_of_neg hn] at h1 hclose
      have := Model.roundAt_mono fmt (show v ≤ -t by linarith only [(abs_lt.1 hclose).2, h1, tp]) m
      rw [roundAtM_of_onGrid m (onGrid_neg gp), h] at this
      linarith only [this, tp]
    · rw [abs_of_pos hp] at h1 hclose
      have := Model.roundAt_mono fmt (show t ≤ v by linarith only [(abs_lt.1 hclose).1, h1, tp]) m
      rw [roundAtM_of_onGrid m gp, h] at this
      linarith only [this, tp]
  unfold IsRound
  rw [ite_eq_left (by rw [← vz]; exact hmax)]
  exact ⟨fz, vz, fun h => absurd h hne⟩

end Mathri.Sinh
