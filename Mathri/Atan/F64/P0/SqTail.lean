/-
The tail of the binary64 `asin_p0` and `acos_p0` (`Mathri.Atan.sqTail`): from `w`, `zh`, `ku`,
`(ch, cl)` and `kq`, the result is `RN(v)` with `v` within `0.7·2^-53·|ku·w| + 2^-98` of

    ch + cl + ku + D·H + ku·w·P(w),      D = w - zh²,  H = zh·kq

(`sqTail_err`), given that `ch - RN(ch + ku)` is exact (`sq_sub0`, `sq_sub1`). Then
`s + e = ch + ku` exactly (Fast2Sum), and every other rounding error is either relative to
`ku·w·P(w)` or below `2^-100`.
-/
module

public import Mathri.Atan.F64.P0.SqPoly
public import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.Split

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Sinh Mathri.NoFma
  Mathri.Atan.F64.P0.SqData

set_option exponentiation.threshold 2000

/-- One rounding in round-to-nearest, with `u` and `η` as numerals. -/
abbrev SqRE (x X : ℝ) : Prop := |x - X| ≤ 1 / 9007199254740992 * |X| + 1 / 2 ^ 200

theorem sq_err {x X M : ℝ} (h : SqRE x X) (hM : |X| ≤ M) :
    |x - X| ≤ 1 / 9007199254740992 * M + 1 / 2 ^ 200 ∧
      |x| ≤ M + 1 / 9007199254740992 * M + 1 / 2 ^ 200 := by
  have h1 : |x - X| ≤ 1 / 9007199254740992 * M + 1 / 2 ^ 200 := by
    have := mul_le_mul_of_nonneg_left hM (by norm_num : (0 : ℝ) ≤ 1 / 9007199254740992)
    linarith only [this, h]
  exact ⟨h1, by have := abs_le_of_sub h1; linarith only [this, h1, hM]⟩

/-- `d·h` against `D·H`: the error of each factor times the other, without bounding `|D|·|H|`
by the product of the bounds. -/
private theorem sq_dh {d D h H : ℝ} (ed : SqRE d D) (eh : SqRE h H) (hD : |D| ≤ 2)
    (hH : |H| ≤ 2 ^ 30) (hDH : |D * H| ≤ 1 / 2 ^ 50) : |d * h - D * H| ≤ 1 / 2 ^ 101 := by
  set a := |d - D|
  set b := |h - H|
  have ha0 : 0 ≤ a := abs_nonneg _
  have hb0 : 0 ≤ b := abs_nonneg _
  have hD0 : 0 ≤ |D| := abs_nonneg _
  have hH0 : 0 ≤ |H| := abs_nonneg _
  have e : d * h - D * H = (d - D) * H + D * (h - H) + (d - D) * (h - H) := by ring
  have t1 : |(d - D) * H| ≤ (1 / 9007199254740992 * |D| + 1 / 2 ^ 200) * |H| := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_right ed hH0
  have t2 : |D * (h - H)| ≤ |D| * (1 / 9007199254740992 * |H| + 1 / 2 ^ 200) := by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left eh hD0
  have t3 : |(d - D) * (h - H)| ≤
      (1 / 9007199254740992 * |D| + 1 / 2 ^ 200) * (1 / 9007199254740992 * |H| + 1 / 2 ^ 200) := by
    rw [abs_mul]; exact mul_le_mul ed eh hb0 (by positivity)
  have hP : |D| * |H| ≤ 1 / 2 ^ 50 := by rw [← abs_mul]; exact hDH
  rw [e]
  have s := abs_add_le ((d - D) * H + D * (h - H)) ((d - D) * (h - H))
  have s' := abs_add_le ((d - D) * H) (D * (h - H))
  have q1 : (1 / 9007199254740992 * |D| + 1 / 2 ^ 200) * |H| =
      1 / 9007199254740992 * (|D| * |H|) + 1 / 2 ^ 200 * |H| := by ring
  have q2 : |D| * (1 / 9007199254740992 * |H| + 1 / 2 ^ 200) =
      1 / 9007199254740992 * (|D| * |H|) + 1 / 2 ^ 200 * |D| := by ring
  have q3 : (1 / 9007199254740992 * |D| + 1 / 2 ^ 200) * (1 / 9007199254740992 * |H| + 1 / 2 ^ 200) =
      1 / 9007199254740992 ^ 2 * (|D| * |H|) + 1 / 9007199254740992 / 2 ^ 200 * |D| +
        1 / 9007199254740992 / 2 ^ 200 * |H| + 1 / 2 ^ 400 := by ring
  linarith only [s, s', t1, t2, t3, q1, q2, q3, hP, hD, hH, hD0, hH0]

/-- **The tail on real numbers.** -/
theorem sq_tail_real {s e d h c1 c2 m p t CH CL KU W D H P : ℝ} (hse : s + e = CH + KU)
    (he : |e| ≤ 1 / 2 ^ 50) (hcl : |CL| ≤ 1 / 2 ^ 52) (ed : SqRE d D) (eh : SqRE h H)
    (hD : |D| ≤ 2) (hH : |H| ≤ 2 ^ 30) (hDH : |D * H| ≤ 1 / 2 ^ 50) (ec1 : SqRE c1 (d * h + CL))
    (ec2 : SqRE c2 (c1 + e)) (em : SqRE m (KU * W))
    (ep : |p - P| ≤ 36427 / 2 ^ 70) (hP : |P| ≤ 19 / 100) (et : SqRE t (m * p + c2)) :
    |s + t - (CH + CL + KU + D * H + KU * W * P)| ≤ 7 / 10 / 2 ^ 53 * |KU * W| + 1 / 2 ^ 98 := by
  set V := |KU * W| with hVd
  have hV0 : 0 ≤ V := abs_nonneg _
  have hdh := sq_dh ed eh hD hH hDH
  -- `c1`, `c2`
  have b1 : |d * h + CL| ≤ 1 / 2 ^ 50 + 1 / 2 ^ 101 + 1 / 2 ^ 52 := by
    have := abs_le_of_sub hdh
    exact (abs_add_le _ _).trans (by linarith only [this, hDH, hcl])
  obtain ⟨e1, b1'⟩ := sq_err ec1 b1
  have b2 : |c1 + e| ≤ (1 / 2 ^ 50 + 1 / 2 ^ 101 + 1 / 2 ^ 52) + 1 / 9007199254740992 *
      (1 / 2 ^ 50 + 1 / 2 ^ 101 + 1 / 2 ^ 52) + 1 / 2 ^ 200 + 1 / 2 ^ 50 :=
    (abs_add_le _ _).trans (add_le_add b1' he)
  obtain ⟨e2, b2'⟩ := sq_err ec2 b2
  -- `m`, `p`
  have hm := abs_le_of_sub em
  have hp := abs_le_of_sub ep
  have hm' : |m| ≤ V + 1 / 9007199254740992 * V + 1 / 2 ^ 200 := by linarith only [hm, em]
  have hp' : |p| ≤ 19 / 100 + 36427 / 2 ^ 70 := by linarith only [hp, hP]
  have hmp : |m * p - KU * W * P| ≤
      (1 / 9007199254740992 * V + 1 / 2 ^ 200) * (19 / 100 + 36427 / 2 ^ 70) +
        V * (36427 / 2 ^ 70) := by
    rw [show m * p - KU * W * P = (m - KU * W) * p + KU * W * (p - P) by ring]
    exact (abs_add_le _ _).trans (add_le_add (pm em hp') (pm (le_refl V) ep))
  -- `t`
  have bt : |m * p + c2| ≤ (V + 1 / 9007199254740992 * V + 1 / 2 ^ 200) *
      (19 / 100 + 36427 / 2 ^ 70) + ((1 / 2 ^ 50 + 1 / 2 ^ 101 + 1 / 2 ^ 52) +
        1 / 9007199254740992 * (1 / 2 ^ 50 + 1 / 2 ^ 101 + 1 / 2 ^ 52) + 1 / 2 ^ 200 + 1 / 2 ^ 50 +
          1 / 9007199254740992 * ((1 / 2 ^ 50 + 1 / 2 ^ 101 + 1 / 2 ^ 52) + 1 / 9007199254740992 *
            (1 / 2 ^ 50 + 1 / 2 ^ 101 + 1 / 2 ^ 52) + 1 / 2 ^ 200 + 1 / 2 ^ 50) + 1 / 2 ^ 200) :=
    (abs_add_le _ _).trans (add_le_add (pm hm' hp') b2')
  obtain ⟨et', -⟩ := sq_err et bt
  have eT : s + t - (CH + CL + KU + D * H + KU * W * P) = (t - (m * p + c2)) +
      (m * p - KU * W * P) + (c2 - (c1 + e)) + (c1 - (d * h + CL)) + (d * h - D * H) := by
    linear_combination hse
  rw [eT]
  have s1 := abs_add4 (t - (m * p + c2)) (m * p - KU * W * P) (c2 - (c1 + e)) (c1 - (d * h + CL))
  have s2 := abs_add_le ((t - (m * p + c2)) + (m * p - KU * W * P) + (c2 - (c1 + e)) +
    (c1 - (d * h + CL))) (d * h - D * H)
  linarith only [s1, s2, et', hmp, e2, e1, hdh, hV0]

/-! ## Fast2Sum -/

/-- `e = (ch - s) + ku` once `ch - s` is exact: `s + e = ch + ku`. -/
theorem sq_f2s {ch ku : Binary64} (fch : Fin64 ch) (fku : Fin64 ku) (hch : |val ch| ≤ 4)
    (hku : |val ku| ≤ 1) (hsub : Fin64 (ch - (ch + ku)) ∧ val (ch - (ch + ku)) = val ch - val (ch + ku)) :
    Fin64 (ch + ku) ∧ Fin64 (ch - (ch + ku) + ku) ∧
      val (ch + ku) + val (ch - (ch + ku) + ku) = val ch + val ku ∧
      |val (ch - (ch + ku) + ku)| ≤ 1 / 2 ^ 50 := by
  obtain ⟨fs, es⟩ := add_ok fch fku (by
    have := abs_add_le (val ch) (val ku); linarith only [this, hch, hku])
  obtain ⟨fd, ed⟩ := hsub
  have hg : OnGrid (val (ch - (ch + ku)) + val ku) := by
    rw [ed, es, show val ch - Model.roundAt fmt (val ch + val ku) + val ku =
      val ch + val ku - Model.roundAt fmt (val ch + val ku) by ring]
    exact add_err_onGrid (onGrid_val fch) (onGrid_val fku)
  have hr := rn_err (val ch + val ku)
  have hb : |val ch + val ku| ≤ 5 := by
    have := abs_add_le (val ch) (val ku); linarith only [this, hch, hku]
  have hE : |val (ch - (ch + ku)) + val ku| ≤ 1 / 2 ^ 50 := by
    rw [ed, es, show val ch - Model.roundAt fmt (val ch + val ku) + val ku =
      -(Model.roundAt fmt (val ch + val ku) - (val ch + val ku)) by ring, abs_neg]
    linarith only [hr, hb]
  obtain ⟨fe, ee⟩ := add_ex fd fku hg (hE.trans (by norm_num))
  refine ⟨fs, fe, ?_, by rw [ee]; exact hE⟩
  rw [ee, ed]; ring

/-- `ch - RN(ch + ku)` is exact for `ch = 0`. -/
theorem sq_sub0 {ch ku : Binary64} (fch : Fin64 ch) (fku : Fin64 ku) (h0 : val ch = 0)
    (hku : |val ku| ≤ 1) :
    Fin64 (ch - (ch + ku)) ∧ val (ch - (ch + ku)) = val ch - val (ch + ku) := by
  obtain ⟨fs, es⟩ := add_ok fch fku (by rw [h0, zero_add]; linarith only [hku])
  have hs : val (ch + ku) = val ku := by
    rw [es, h0, zero_add]; exact roundAt_of_onGrid (onGrid_val fku)
  refine sub_ex fch fs ?_ ?_
  · rw [h0, hs, zero_sub]; exact onGrid_neg (onGrid_val fku)
  · rw [h0, hs, zero_sub, abs_neg]; linarith only [hku]

/-- `ch - RN(ch + ku)` is exact for `ch ≥ 3/2` with `ch ± 1` on the grid and `|ku| ≤ 1`: both
are multiples of `2^-53`, at most `1` apart. -/
theorem sq_sub1 {ch ku : Binary64} (fch : Fin64 ch) (fku : Fin64 ku) (h0 : 3 / 2 ≤ val ch)
    (h1 : val ch ≤ 4) (g1 : OnGrid (val ch - 1)) (g2 : OnGrid (val ch + 1)) (hku : |val ku| ≤ 1) :
    Fin64 (ch - (ch + ku)) ∧ val (ch - (ch + ku)) = val ch - val (ch + ku) := by
  have k := abs_le.1 hku
  obtain ⟨fs, es⟩ := add_ok fch fku (by
    have := abs_add_le (val ch) (val ku)
    rw [abs_of_pos (by linarith only [h0] : (0 : ℝ) < val ch)] at this
    linarith only [this, h1, hku])
  have hlo : val ch - 1 ≤ val (ch + ku) := by
    rw [es]; exact rn_ge g1 (by linarith only [k])
  have hhi : val (ch + ku) ≤ val ch + 1 := by
    rw [es]; exact rn_le g2 (by linarith only [k])
  have m1 := isMul_half (onGrid_val fch) (by rw [abs_of_pos (by linarith only [h0])]; linarith only [h0])
  have m2 := isMul_half (onGrid_val fs) (by
    rw [abs_of_pos (by linarith only [h0, hlo])]; linarith only [h0, hlo])
  obtain ⟨n, hn⟩ := m1.sub m2
  have hd : |val ch - val (ch + ku)| ≤ 1 := abs_le.2 ⟨by linarith only [hhi], by linarith only [hlo]⟩
  refine sub_ex fch fs ?_ (hd.trans (by norm_num))
  rw [hn]
  refine onGrid_of_int_le n (-53) ?_ (by norm_num)
  have hp : (0 : ℝ) < 2 ^ (-53 : ℤ) := zpow_pos (by norm_num) _
  rw [hn, abs_mul, abs_of_pos hp] at hd
  have : |(n : ℝ)| ≤ 2 ^ 53 := by
    have e : (2 : ℝ) ^ (-53 : ℤ) = 1 / 2 ^ 53 := by norm_num
    rw [e] at hd hp
    have := (le_div_iff₀ hp).2 hd
    linarith only [this]
  rw [← Int.cast_abs] at this; exact_mod_cast this

/-! ## The tail on binary64 -/

set_option maxRecDepth 4000 in
/-- **The tail**: the result is `RN(v)`, `v` within `0.7·2^-53·|ku·w| + 2^-98` of
`ch + cl + ku + (w - zh²)·(zh·kq) + ku·w·P(w)`. -/
theorem sqTail_err {w zh ku ch cl kq : Binary64} (fw : Fin64 w) (fzh : Fin64 zh) (fku : Fin64 ku)
    (fch : Fin64 ch) (fcl : Fin64 cl) (fkq : Fin64 kq) (hw0 : 0 ≤ val w) (hw1 : val w ≤ 1 / 4)
    (hku : |val ku| ≤ 1) (hch : |val ch| ≤ 4) (hcl : |val cl| ≤ 1 / 2 ^ 52)
    (hsub : Fin64 (ch - (ch + ku)) ∧ val (ch - (ch + ku)) = val ch - val (ch + ku))
    (hzh : |val zh| ≤ 1) (hkq : |val kq| ≤ 2 ^ 60) (hH : |val zh * val kq| ≤ 2 ^ 30)
    (hDH : |(val w - val zh * val zh) * (val zh * val kq)| ≤ 1 / 2 ^ 50) :
    Fin64 (sqTail w zh ku ch cl kq) ∧ ∃ v : ℝ, val (sqTail w zh ku ch cl kq) = Model.roundAt fmt v ∧
      |v - (val ch + val cl + val ku + (val w - val zh * val zh) * (val zh * val kq) +
        val ku * val w * hb sqP (val w))| ≤ 7 / 10 / 2 ^ 53 * |val ku * val w| + 1 / 2 ^ 98 := by
  have bw : |val w| ≤ 1 / 4 := by rw [abs_of_nonneg hw0]; exact hw1
  obtain ⟨fs, fe, hse, he⟩ := sq_f2s fch fku hch hku hsub
  -- `h`, `d`
  obtain ⟨fh, eh, bh⟩ := rn_mul fzh fkq hzh hkq (by norm_num)
  have fnz := neg_fin fzh
  have vnz := val_neg fzh
  have bnz : |val (-zh)| ≤ 1 := by rw [vnz, abs_neg]; exact hzh
  obtain ⟨fd, ed, bd⟩ := rn_fma fnz fzh fw bnz hzh bw (by norm_num)
  rw [vnz] at ed
  have hD : |val w - val zh * val zh| ≤ 2 := by
    have := abs_sub (val w) (val zh * val zh)
    have := pm hzh hzh
    linarith
  have ed' : SqRE (val (ExecFloat.Binary.fma (-zh) zh w)) (val w - val zh * val zh) := by
    have := weaken_η ed
    rwa [show -val zh * val zh + val w = val w - val zh * val zh by ring] at this
  have eh' : SqRE (val (zh * kq)) (val zh * val kq) := weaken_η eh
  -- `c1`, `c2`
  have bd' : |val (ExecFloat.Binary.fma (-zh) zh w)| ≤ 3 := by
    have := abs_le_of_sub ed'; linarith only [this, ed', hD]
  have bh' : |val (zh * kq)| ≤ 2 ^ 31 := by
    have := abs_le_of_sub eh'; linarith only [this, eh', hH]
  obtain ⟨fc1, ec1, -⟩ := rn_fma fd fh fcl bd' bh' hcl (by norm_num)
  have ec1' := weaken_η ec1
  have hdh := sq_dh ed' eh' hD hH hDH
  have bc1 : |val (ExecFloat.Binary.fma (ExecFloat.Binary.fma (-zh) zh w) (zh * kq) cl)| ≤ 1 := by
    have h1 := abs_le_of_sub ec1'
    have h2 := abs_le_of_sub hdh
    have h3 := abs_add_le (val (ExecFloat.Binary.fma (-zh) zh w) * val (zh * kq)) (val cl)
    have h4 : 1 / 9007199254740992 * |val (ExecFloat.Binary.fma (-zh) zh w) * val (zh * kq) +
        val cl| ≤ 1 / 9007199254740992 * (1 / 2 ^ 50 + 1 / 2 ^ 101 + 1 / 2 ^ 52) :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, h3, hDH, hcl]) (by norm_num)
    linarith only [h1, h2, h3, h4, hDH, hcl]
  obtain ⟨fc2, ec2, -⟩ := rn_add fc1 fe bc1 he (by norm_num)
  -- `m`, `p`, `t`
  obtain ⟨fm, em, bm⟩ := rn_mul fku fw hku bw (by norm_num)
  obtain ⟨fp, ep⟩ := sqPoly_err fw hw0 hw1
  have hP := sqP_le hw0 hw1
  have bp : |val (sqPoly w)| ≤ 1 := by have := abs_le_of_sub ep; linarith only [this, hP]
  have bc2 : |val (ExecFloat.Binary.fma (ExecFloat.Binary.fma (-zh) zh w) (zh * kq) cl +
      (ch - (ch + ku) + ku))| ≤ 3 := by
    have ec2' := weaken_η ec2
    have h1 := abs_le_of_sub ec2'
    have h2 := abs_add_le (val (ExecFloat.Binary.fma (ExecFloat.Binary.fma (-zh) zh w) (zh * kq) cl))
      (val (ch - (ch + ku) + ku))
    have h3 : 1 / 9007199254740992 * |val (ExecFloat.Binary.fma (ExecFloat.Binary.fma (-zh) zh w)
        (zh * kq) cl) + val (ch - (ch + ku) + ku)| ≤ 1 / 9007199254740992 * 2 :=
      mul_le_mul_of_nonneg_left (by linarith only [h2, bc1, he]) (by norm_num)
    linarith only [h1, h2, h3, bc1, he]
  have bm' : |val (ku * w)| ≤ 2 := by norm_num at bm ⊢; linarith only [bm]
  obtain ⟨ft, et, bt⟩ := rn_fma fm fp fc2 bm' bp bc2 (by norm_num)
  have hR := sq_tail_real hse he hcl ed' eh' hD hH hDH ec1' (weaken_η ec2) (weaken_η em) ep hP
    (weaken_η et)
  -- the final sum
  have bs : |val (ch + ku)| ≤ 6 := by
    have := abs_le_of_sub (weaken_η (rn_add fch fku hch hku (by norm_num)).2.1)
    have := abs_add_le (val ch) (val ku)
    linarith
  obtain ⟨fy, ey⟩ := add_ok fs ft (by
    have := abs_add_le (val (ch + ku)) (val (ExecFloat.Binary.fma (ku * w) (sqPoly w)
      (ExecFloat.Binary.fma (ExecFloat.Binary.fma (-zh) zh w) (zh * kq) cl + (ch - (ch + ku) + ku))))
    norm_num at bt
    linarith)
  exact ⟨fy, _, ey, hR⟩

end Mathri.Atan
