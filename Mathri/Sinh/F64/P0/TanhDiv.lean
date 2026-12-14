/-
The quotient of the binary64 `tanh`'s `p0` with one division (`Mathri.Sinh.thDiv1F`): for
`dh ∈ [1/2, 1]`, `nh ∈ [0, 1/2]` and `|nl|, |dl| ≤ 2^-52`, with `D = dh + dl`, `Q = (nh + nl)/D`
and a reciprocal `inv` with `|inv·D - 1| ≤ e ≤ 2^-28`, `q0 = RN(nh·inv)`,
`R = (nh - q0·dh) + (nl - q0·dl) = D·(Q - q0)` and `s` that sum rounded:

    s·inv + q0 - Q = (s - R)·inv + (Q - q0)·(inv·D - 1)

`|Q - q0|` is below `|Q|·(e + 2^-52) + 2^-48`, so `s·inv + q0` is within `|Q|·e·(e + 2^-52) + 2^-71`
of `Q` (`thDiv1_real`). With `inv = RN(1/dh)`, `e = 2^-49`, and the last FMA rounds faithfully
(`thDiv1F_good`).
-/
module

public import Mathri.Sinh.F64.P0.TanhFn
public import Mathri.Sinh.F64.TanhKernel
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Sinh

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `|Q - q0|`, from the reciprocal's error and `q0 = RN(nh·inv)`. -/
private theorem thDiv1_q0 {nh nl D inv q0 e Q : ℝ} (hD : 1 / 4 ≤ D) (hnl : |nl| ≤ 1 / 2 ^ 52)
    (he : e ≤ 1 / 2 ^ 28) (hinv : |inv * D - 1| ≤ e) (hQe : nh + nl = Q * D)
    (hq0 : |q0 - nh * inv| ≤ 1 / 9007199254740992 * |nh * inv| + 1 / 2 ^ 200) :
    |Q - q0| ≤ |Q| * e + |Q| / 2 ^ 52 + 1 / 2 ^ 48 := by
  have hD0 : 0 < D := by linarith only [hD]
  -- `a = nh·inv - Q`, `a·D = Q·η·D - nl·(1 + η)`
  have ha : (nh * inv - Q) * D = Q * (inv * D - 1) * D - nl * (1 + (inv * D - 1)) := by
    linear_combination (inv * D) * hQe
  have h1 : |Q * (inv * D - 1) * D| ≤ |Q| * e * D := by
    have h : |Q * (inv * D - 1)| ≤ |Q| * e := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hinv (abs_nonneg Q)
    rw [abs_mul, abs_of_pos hD0]
    exact mul_le_mul_of_nonneg_right h hD0.le
  have h1e : |1 + (inv * D - 1)| ≤ 1 + e := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hinv])
  have h2 : |nl * (1 + (inv * D - 1))| ≤ 1 / 2 ^ 52 * (1 + e) := pm hnl h1e
  have haD : |nh * inv - Q| * D ≤ (|Q| * e + 1 / 2 ^ 49) * D := by
    rw [← abs_of_pos hD0, ← abs_mul, abs_of_pos hD0, ha]
    have := abs_sub (Q * (inv * D - 1) * D) (nl * (1 + (inv * D - 1)))
    have h3 : 1 / 2 ^ 52 * (1 + e) ≤ 1 / 2 ^ 49 * D := by linarith only [he, hD]
    have h4 : |Q| * e * D + 1 / 2 ^ 49 * D = (|Q| * e + 1 / 2 ^ 49) * D := by ring
    linarith only [this, h1, h2, h3, h4]
  have aa : |nh * inv - Q| ≤ |Q| * e + 1 / 2 ^ 49 := le_of_mul_le_mul_right haD hD0
  have hni : |nh * inv| ≤ |Q| + (|Q| * e + 1 / 2 ^ 49) := by
    have := abs_le_of_sub aa; linarith only [this]
  have hQe1 : |Q| * e ≤ |Q| := by
    have := mul_le_mul_of_nonneg_left (show e ≤ 1 by linarith only [he]) (abs_nonneg Q)
    linarith only [this]
  have hq' := abs_le.1 hq0
  have aa' := abs_le.1 aa
  rw [abs_le]; constructor <;>
    linarith only [hq'.1, hq'.2, aa'.1, aa'.2, hni, hQe1, abs_nonneg (nh * inv)]

/-- The quotient is at most `2`. -/
private theorem thQ_le {nh nl dh dl : ℝ} (hdh1 : 1 / 2 ≤ dh) (hnh0 : 0 ≤ nh) (hnh1 : nh ≤ 1 / 2)
    (hnl : |nl| ≤ 1 / 2 ^ 52) (hdl : |dl| ≤ 1 / 2 ^ 52) : |(nh + nl) / (dh + dl)| ≤ 2 := by
  have hdl' := abs_le.1 hdl
  have hD0 : 0 < dh + dl := by linarith only [hdh1, hdl'.1]
  rw [abs_div, abs_of_pos hD0, div_le_iff₀ hD0]
  have : |nh + nl| ≤ 1 / 2 + 1 / 2 ^ 52 :=
    (abs_add_le _ _).trans (by rw [abs_of_nonneg hnh0]; linarith only [hnh1, hnl])
  linarith only [this, hdh1, hdl'.1]

/-- **The quotient with one division** on reals: each hypothesis is one operation. -/
theorem thDiv1_real {nh nl dh dl inv q0 r k s e : ℝ} (hdh1 : 1 / 2 ≤ dh) (hdh2 : dh ≤ 1)
    (hnh0 : 0 ≤ nh) (hnh1 : nh ≤ 1 / 2) (hnl : |nl| ≤ 1 / 2 ^ 52) (hdl : |dl| ≤ 1 / 2 ^ 52)
    (he0 : 0 ≤ e) (he : e ≤ 1 / 2 ^ 28) (hinv : |inv * (dh + dl) - 1| ≤ e)
    (hq0 : |q0 - nh * inv| ≤ 1 / 9007199254740992 * |nh * inv| + 1 / 2 ^ 200)
    (hr : |r - (-q0 * dh + nh)| ≤ 1 / 9007199254740992 * |-q0 * dh + nh| + 1 / 2 ^ 200)
    (hk : |k - (-q0 * dl + nl)| ≤ 1 / 9007199254740992 * |-q0 * dl + nl| + 1 / 2 ^ 200)
    (hs : |s - (r + k)| ≤ 1 / 9007199254740992 * |r + k| + 1 / 2 ^ 200) :
    |s * inv + q0 - (nh + nl) / (dh + dl)| ≤
      |(nh + nl) / (dh + dl)| * (e * (e + 1 / 2 ^ 52)) + 1 / 2 ^ 71 := by
  have hdl' := abs_le.1 hdl
  have hnl' := abs_le.1 hnl
  set D := dh + dl with hDd
  have hD : 1 / 4 ≤ D := by linarith only [hdh1, hdl'.1]
  have hD0 : 0 < D := by linarith only [hD]
  have hD2 : D ≤ 2 := by linarith only [hdh2, hdl'.2]
  set Q := (nh + nl) / D with hQd
  have hQe : nh + nl = Q * D := by rw [hQd]; field_simp
  have aQ : |Q| ≤ 2 := thQ_le hdh1 hnh0 hnh1 hnl hdl
  have hQq := thDiv1_q0 hD hnl he hinv hQe hq0
  have hQe2 : |Q| * e ≤ 2 * (1 / 2 ^ 28) := mul_le_mul aQ he he0 (by norm_num)
  have hQq' := abs_le.1 hQq
  -- `R = D·(Q - q0)`
  have hR : -q0 * dh + nh + (-q0 * dl + nl) = D * (Q - q0) := by linear_combination hQe
  have aR : |D * (Q - q0)| ≤ 1 / 2 ^ 25 := by
    rw [abs_mul, abs_of_pos hD0]
    have : |Q - q0| ≤ 1 / 2 ^ 26 := by linarith only [hQq, hQe2, aQ]
    calc D * |Q - q0| ≤ 2 * (1 / 2 ^ 26) := mul_le_mul hD2 this (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 25 := by norm_num
  have aq0 : |q0| ≤ 3 := by
    rw [abs_le]; constructor <;> linarith only [hQq'.1, hQq'.2, hQe2, aQ, le_abs_self Q, neg_abs_le Q]
  have aY : |-q0 * dl + nl| ≤ 1 / 2 ^ 50 := by
    have := pm (show |-q0| ≤ 3 by rw [abs_neg]; exact aq0) hdl
    have := abs_add_le (-q0 * dl) nl
    linarith only [this, hnl, ‹|-q0 * dl| ≤ 3 * (1 / 2 ^ 52)›]
  have aX : |-q0 * dh + nh| ≤ 1 / 2 ^ 24 := by
    have h := congrArg (fun t => t - (-q0 * dl + nl)) hR
    simp only [add_sub_cancel_right] at h
    rw [h]
    have := abs_sub (D * (Q - q0)) (-q0 * dl + nl)
    linarith only [this, aR, aY]
  have hr' := abs_le.1 hr
  have hk' := abs_le.1 hk
  have aX' := abs_le.1 aX
  have aY' := abs_le.1 aY
  have ark : |r + k| ≤ 1 / 2 ^ 23 := by
    rw [abs_le]; constructor <;>
      linarith only [hr'.1, hr'.2, hk'.1, hk'.2, aX'.1, aX'.2, aY'.1, aY'.2, aX, aY]
  have hs' := abs_le.1 hs
  have hsR : |s - D * (Q - q0)| ≤ 1 / 2 ^ 75 := by
    rw [← hR, abs_le]; constructor <;>
      linarith only [hs'.1, hs'.2, ark, hr'.1, hr'.2, hk'.1, hk'.2, aX, aY]
  have ainv : |inv| ≤ 8 := by
    have h := abs_le.1 hinv
    have h8 : |inv| * D ≤ 8 * D := by
      rw [← abs_of_pos hD0, ← abs_mul, abs_of_pos hD0, abs_le]
      constructor <;> linarith only [h.1, h.2, he, hD]
    exact le_of_mul_le_mul_right h8 hD0
  have key : s * inv + q0 - Q = (s - D * (Q - q0)) * inv + (Q - q0) * (inv * D - 1) := by ring
  have t1 : |(s - D * (Q - q0)) * inv| ≤ 1 / 2 ^ 75 * 8 := pm hsR ainv
  have t2 : |(Q - q0) * (inv * D - 1)| ≤ (|Q| * e + |Q| / 2 ^ 52 + 1 / 2 ^ 48) * e := pm hQq hinv
  have t3 : (|Q| * e + |Q| / 2 ^ 52 + 1 / 2 ^ 48) * e =
      |Q| * (e * (e + 1 / 2 ^ 52)) + 1 / 2 ^ 48 * e := by ring
  rw [key]
  have := abs_add_le ((s - D * (Q - q0)) * inv) ((Q - q0) * (inv * D - 1))
  linarith only [this, t1, t2, t3, he]

/-- **The quotient with one division rounds faithfully** on the exp path's numerator and
denominator. -/
theorem thDiv1F_good : ThDivGood thDiv1F := by
  intro nh nl dh dl T ⟨fnh, fnl, fdh, fdl, hdh1, hdh2, hnh0, hnh1, anl, adl, hR, hT9⟩
  obtain ⟨f1, v1⟩ := F64.wOne64_spec
  have ann : |val nh| ≤ 1 / 2 := by rw [abs_of_nonneg hnh0]; exact hnh1
  have adh : |val dh| ≤ 1 := by rw [abs_of_pos (by linarith only [hdh1])]; exact hdh2
  obtain ⟨fi, ei, ai⟩ := Mathri.F64.rn_div f1 fdh (A := 1) (by rw [v1]; norm_num) hdh1 (by norm_num)
  rw [v1] at ei
  have hdh0 : 0 < val dh := by linarith only [hdh1]
  have a1d : |1 / val dh| ≤ 2 := by
    rw [abs_div, abs_one, abs_of_pos hdh0, div_le_iff₀ hdh0]; linarith only [hdh1]
  have hinv : |val (d64 wOne64 / dh) * (val dh + val dl) - 1| ≤ 1 / 2 ^ 49 := by
    have e' := abs_le.1 (weaken_η ei)
    have h1 : val (d64 wOne64 / dh) * (val dh + val dl) - 1 =
        (val (d64 wOne64 / dh) - 1 / val dh) * val dh + val (d64 wOne64 / dh) * val dl := by
      field_simp; ring
    have h2 : |(val (d64 wOne64 / dh) - 1 / val dh) * val dh| ≤
        (1 / 9007199254740992 * 2 + 1 / 2 ^ 200) * 1 := by
      refine pm ?_ adh
      rw [abs_le]; constructor <;> linarith only [e'.1, e'.2, a1d]
    have h3 : |val (d64 wOne64 / dh) * val dl| ≤ 5 * (1 / 2 ^ 52) := pm (ai.trans (by norm_num)) adl
    rw [h1]
    have := abs_add_le ((val (d64 wOne64 / dh) - 1 / val dh) * val dh) (val (d64 wOne64 / dh) * val dl)
    linarith only [this, h2, h3]
  replace ai : |val (d64 wOne64 / dh)| ≤ 5 := ai.trans (by norm_num)
  obtain ⟨fq, eq, aq⟩ := rn_mul fnh fi ann ai (by norm_num)
  have fnq := neg_fin fq
  have anq : |val (-(nh * (d64 wOne64 / dh)))| ≤ 2 * (1 / 2 * 5) + 1 := by
    rw [val_neg fq, abs_neg]; exact aq
  obtain ⟨fr, er, ar⟩ := rn_fma fnq fdh fnh anq adh ann (by norm_num)
  obtain ⟨fk, ek, ak⟩ := rn_fma fnq fdl fnl anq adl anl (by norm_num)
  obtain ⟨fs, es, as⟩ := rn_add fr fk ar ak (by norm_num)
  obtain ⟨fy, -, -⟩ := rn_fma fs fi fq as ai aq (by norm_num)
  rw [val_neg fq] at er ek
  have key := thDiv1_real hdh1 hdh2 hnh0 hnh1 anl adl (e := 1 / 2 ^ 49) (by norm_num) (by norm_num)
    hinv (weaken_η eq) (weaken_η er) (weaken_η ek) (weaken_η es)
  refine ⟨fy, ?_⟩
  simp only [thDiv1F]
  rw [fma_val fy]
  apply faithful
  have hT0 : 0 < T := by linarith only [hT9]
  have hu := ulp_ge T
  rw [abs_of_pos hT0, show (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 by norm_num] at hu
  have hQ := thQ_le hdh1 hnh0 hnh1 anl adl
  have hQe : |(val nh + val nl) / (val dh + val dl)| * (1 / 2 ^ 49 * (1 / 2 ^ 49 + 1 / 2 ^ 52)) ≤
      2 * (1 / 2 ^ 49 * (1 / 2 ^ 49 + 1 / 2 ^ 52)) :=
    mul_le_mul_of_nonneg_right hQ (by norm_num)
  have := abs_sub_le (val (ExecFloat.Binary.fma (-(nh * (d64 wOne64 / dh))) dh nh +
      ExecFloat.Binary.fma (-(nh * (d64 wOne64 / dh))) dl nl) * val (d64 wOne64 / dh) +
      val (nh * (d64 wOne64 / dh))) ((val nh + val nl) / (val dh + val dl)) T
  linarith only [this, key, hR, hu, hT9, hQe]

end Mathri.Sinh
