/-
The faithful kernel of the binary64 `sin` and `cos` for the shell of `Mathri.Sin.F64.Short`:

    p2 = k·P2H;  r = rh - p2;  rl = fma(k, -P3H, (rh - r) - p2)       k·P2H exact
    z = r·r;  sn = fma(r·z, fma(z, S5, S3), rl);  q = fma(z, fma(z, C6, C4), -1/2)
    y = s + fma(c, r, fma(c, sn, fma(s·z, q, fma(cl, r, sl))))

Only the outer `fma` (`M`) and the last sum round something of the size of the result. With `v` the exact
value under `M`, `s + v` is within `3.1e-17·|ρ| + 1e-18·|sin a|` of `sin x`. Where `sin a = 0`, `s + M` is `M`,
one rounding. Otherwise `|v| < 2^-6`, and

* `|sin x| ≥ 2^-6`: `M` errs by at most `2^-60`, half of the half ulp that a faithful sum allows;
* `|sin x| < 2^-6`, `|v| < 2^-7`: `M` errs by at most `2^-61`, again half;
* `|sin x| < 2^-6`, `|v| ≥ 2^-7`: `s` and `M` are multiples of `2^-59`, and `s + M` is exact.
-/
module

public import Mathri.Sin.F64.P0.ShortFn
import Mathri.Sin.F64.P2.Short
import Mathri.Sin.F64.ShortLow
import Mathri.Sin.F64.Core
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The polynomials -/

/-- What a row asks of `(r, sn, z, q)`: `r + sn` against `sin ρ`. -/
structure Sh0OK (r sn z q : Binary64) (ρ k : ℝ) : Prop where
  fr : Fin64 r
  fs : Fin64 sn
  fz : Fin64 z
  fq : Fin64 q
  bz : |val z| ≤ 1
  bq : |val q| ≤ 1
  br : |val r| ≤ 1001 / 1000 * |ρ| + 15 / 10 ^ 20
  bs : |val sn| ≤ 253 / 10 ^ 7 * |ρ| + 15 / 10 ^ 20
  er : |val r + val sn - Real.sin ρ| ≤ 292 / 10 ^ 19 * |ρ| + 2 / 10 ^ 36 + 2 / 10 ^ 42 * |k|
  hc : ∀ s sz : ℝ, |sz - s * val z| ≤ 1 / 9007199254740992 * |s * val z| + 1 / 2 ^ 200 →
    |sz * val q - s * (Real.cos ρ - 1)| ≤ 5 / 10 ^ 20 * |s| + 1 / 2 ^ 200 ∧
      |sz * val q| ≤ 76 / 10 ^ 6 * |s| + 1 / 2 ^ 200

theorem sh0P_ok {i : BitVec 32} {kf rh : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShIn i kf rh K k ρ) :
    Sh0OK (sh0P kf rh).1 (sh0P kf rh).2.1 (sh0P kf rh).2.2.1 (sh0P kf rh).2.2.2 ρ k := by
  obtain ⟨⟨f4, v4, b4⟩, ⟨f6, v6, b6⟩, ⟨fN, vN, bN⟩, ⟨f3, v3, b3⟩, ⟨f5, v5, b5⟩⟩ := shQ_vals
  have hρ := h.bρ
  have ha := abs_nonneg ρ
  obtain ⟨f1, fl, hr, hrl, bl⟩ := shRH_spec h
  have hbk := h.bk
  have hk0 := abs_nonneg (k : ℝ)
  unfold sh0P
  dsimp only
  generalize (shRH kf rh).1 = r at *
  generalize (shRH kf rh).2 = rl at *
  have hr' : |val r - ρ| ≤ _ := hr
  have br : |val r| ≤ 1001 / 1000 * |ρ| + 15 / 10 ^ 20 := by
    have := abs_le_of_sub hr'; linarith only [this, ha]
  have b1 : |val r| ≤ 1 := by linarith only [br, hρ]
  have bl1 : |val rl| ≤ 1 := by linarith only [bl, hρ, hbk]
  obtain ⟨fz, ez, bz⟩ := rn_mul f1 f1 b1 b1 (by norm_num)
  obtain ⟨g3, e3, c3⟩ := rn_mul f1 fz b1 bz (by norm_num)
  obtain ⟨gp, ep, cp⟩ := rn_fma fz f5 f3 bz b5 b3 (by norm_num)
  obtain ⟨gs, es, -⟩ := rn_fma g3 gp fl c3 cp bl1 (by norm_num)
  obtain ⟨gc, ec, cc⟩ := rn_fma fz f6 f4 bz b6 b4 (by norm_num)
  obtain ⟨gq, eq, -⟩ := rn_fma fz gc fN bz cc bN (by norm_num)
  replace ez := weaken_η ez; replace e3 := weaken_η e3
  rw [v5, v3] at ep; rw [v6, v4] at ec; rw [vN] at eq
  obtain ⟨hs, hsb⟩ := shHi_sin hρ hr ez e3 (weaken_21 ep)
  have hz2 : |val (r * r)| ≤ 1 / 6000 := by
    have p := pm (br.trans (show _ ≤ (12286 / 10 ^ 6 : ℝ) by linarith only [hρ]))
      (br.trans (show _ ≤ (12286 / 10 ^ 6 : ℝ) by linarith only [hρ]))
    have := abs_le_of_sub ez; linarith only [this, p]
  have cc' : |val (ExecFloat.Binary.fma (r * r) (ExecFloat.Binary.ofNatBits wqC6)
      (ExecFloat.Binary.ofNatBits wqC4))| ≤ 1 / 2 := by
    have k4 : |(qkC4 : ℝ)| ≤ 1 / 10 := by unfold qkC4; push_cast; norm_num [abs_le]
    have k6 : |(qkC6 : ℝ)| ≤ 1 / 10 := by unfold qkC6; push_cast; norm_num [abs_le]
    have m := pm hz2 k6
    have m2 := abs_add_le (val (r * r) * (qkC6 : ℝ)) qkC4
    have := abs_le_of_sub (weaken_η ec)
    linarith only [this, m, m2, k4]
  refine ⟨f1, gs, fz, gq, hz2.trans (by norm_num), ?_, br, ?_, ?_, fun s sz he =>
    shHi_cos (s := s) (sz := sz) hρ hr ez e3 (weaken_21 ec) (weaken_21 eq) he⟩
  · have m := pm hz2 cc'
    have m2 := abs_add_le (val (r * r) * val (ExecFloat.Binary.fma (r * r)
      (ExecFloat.Binary.ofNatBits wqC6) (ExecFloat.Binary.ofNatBits wqC4))) (-1 / 2)
    have := abs_le_of_sub (weaken_η eq)
    rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num [abs_of_neg]] at m2
    linarith only [this, m, m2]
  all_goals
    replace es := weaken_η es
    have m := abs_add_le (val (r * (r * r)) * val (ExecFloat.Binary.fma (r * r)
      (ExecFloat.Binary.ofNatBits wsS5) (ExecFloat.Binary.ofNatBits wsS3))) (val rl)
    generalize val (r * (r * r)) * val (ExecFloat.Binary.fma (r * r)
      (ExecFloat.Binary.ofNatBits wsS5) (ExecFloat.Binary.ofNatBits wsS3)) = T at *
    generalize val (ExecFloat.Binary.fma (r * (r * r)) _ rl) = sn at *
  · have := abs_le_of_sub es; linarith only [this, m, hsb, bl, ha, hbk]
  · rw [show val r + sn - Real.sin ρ = (sn - (T + val rl)) + (T - (Real.sin ρ - ρ)) +
      (val r + val rl - ρ) by ring]
    refine (abs_add_three _ _ _).trans ?_
    linarith only [es, m, hs, hsb, bl, hrl, ha, hk0]

/-! ## A row -/

/-- `ulp v ≥ 2^-53·|v|`, halved, and by the binade. -/
private theorem half_ulp_ge (v : ℝ) : 1 / 2 ^ 54 * |v| ≤ ulp v / 2 := half_ulp64 v

/-- The last two roundings of a row with `sin a ≠ 0`: `v` is the exact value under the outer `fma`. -/
private theorem sh0_round {sh : Binary64} {S ρ v Y : ℝ} (fs : Fin64 sh) (h0 : 2454 / 100000 ≤ |val sh|)
    (hρ : |ρ| ≤ 12273 / 1000000) (hl : 122 / 10000 ≤ |Y|) (hYS : |S| ≤ 2011 / 1000 * |Y|)
    (hvb : |v| ≤ 1 / 2 ^ 6)
    (hsv : |val sh + v - Y| ≤ 302 / 10 ^ 19 * |ρ| + 97 / 10 ^ 20 * |S| + 1 / 10 ^ 22) :
    |Model.roundAt fmt (val sh + Model.roundAt fmt v) - Y| ≤ ulp Y := by
  have hMe : |Model.roundAt fmt v - v| ≤ 1 / 2 ^ 60 := rn_6 hvb
  have e : val sh + Model.roundAt fmt v - Y = (Model.roundAt fmt v - v) + (val sh + v - Y) := by ring
  by_cases hY6 : 1 / 2 ^ 6 ≤ |Y|
  · refine faithful ?_
    have u1 : 1 / 2 ^ 58 ≤ ulp Y := by
      have := ulp_ge_pow (v := Y) (E := -6) (by norm_num at hY6 ⊢; exact hY6)
      norm_num at this ⊢; exact this
    have u2 := half_ulp_ge Y
    rw [e]; refine (abs_add_le _ _).trans ?_
    linarith only [u1, u2, hMe, hsv, hρ, hYS]
  · rw [not_le] at hY6
    have u1 : 1 / 2 ^ 59 ≤ ulp Y := by
      have := ulp_ge_pow (v := Y) (E := -7) (by norm_num; linarith only [hl])
      norm_num at this ⊢; exact this
    by_cases hv7 : |v| ≤ 1 / 2 ^ 7
    · refine faithful ?_
      have hMe' := rn_7 hv7
      rw [e]; refine (abs_add_le _ _).trans ?_
      linarith only [u1, hMe', hsv, hρ, hYS, hY6]
    · rw [not_le] at hv7
      have hM7 : (2 : ℝ) ^ (-7 : ℤ) ≤ |Model.roundAt fmt v| := by
        have g7 : OnGrid ((2 : ℝ) ^ (-7 : ℤ)) := by
          simpa using onGrid_of_int 1 (-7) (by norm_num) (by norm_num)
        rcases le_total 0 v with h0 | h0
        · rw [abs_of_nonneg h0] at hv7
          exact (rn_ge g7 (by norm_num at hv7 ⊢; exact hv7.le)).trans (le_abs_self _)
        · rw [abs_of_nonpos h0] at hv7
          have g7' : OnGrid (-((2 : ℝ) ^ (-7 : ℤ))) := by
            have := onGrid_of_int (-1) (-7) (by norm_num) (by norm_num)
            simpa using this
          have := rn_le (z := v) g7' (by norm_num at hv7 ⊢; linarith only [hv7])
          rw [abs_of_nonpos (this.trans (by norm_num))]; linarith only [this]
      obtain ⟨m, hm⟩ := exists_int_of_le (onGrid_roundAt v) (-7) hM7
      obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val fs) (-6) (by norm_num at h0 ⊢; linarith only [h0])
      have es : val sh + Model.roundAt fmt v = ((2 * n + m : ℤ) : ℝ) * 2 ^ (-59 : ℤ) := by
        rw [hm, hn]; push_cast; norm_num; ring
      have hb : |2 * n + m| ≤ 2 ^ 53 := by
        have h2 : |val sh + Model.roundAt fmt v| < 1 / 2 ^ 6 + 1 / 2 ^ 59 := by
          have h3 := abs_le_of_sub (x := val sh + Model.roundAt fmt v) (y := Y) (le_of_eq (congrArg abs e))
          have h4 := abs_add_le (Model.roundAt fmt v - v) (val sh + v - Y)
          linarith only [h3, h4, hMe, hsv, hρ, hYS, hY6]
        rw [es, abs_mul, abs_of_pos (two_zpow_pos _)] at h2
        have h3 : |((2 * n + m : ℤ) : ℝ)| < 2 ^ 53 + 1 := by
          norm_num at h2 ⊢; linarith only [h2]
        have h4 : |2 * n + m| < 2 ^ 53 + 1 := by exact_mod_cast h3
        omega
      rw [roundAt_of_onGrid (by rw [es]; exact onGrid_le hb (by norm_num)), e]
      refine (abs_add_le _ _).trans ?_
      linarith only [u1, hMe, hsv, hρ, hYS, hY6]

/-- **A row is faithful** for `Y = S·cos ρ + C·sin ρ`. -/
theorem sh0Row_spec {sh sl ch cl r sn z q : Binary64} {S C ρ k : ℝ} (h : ShRow sh sl ch cl S C)
    (h1 : S * S + C * C = 1) (hρ : |ρ| ≤ 12273 / 1000000) (hp : Sh0OK r sn z q ρ k)
    (hY : 1 / 2 ^ 61 ≤ |S * Real.cos ρ + C * Real.sin ρ|)
    (hYρ : 99 / 100 * |ρ| ≤ |S * Real.cos ρ + C * Real.sin ρ|)
    (hYS : |S| ≤ 2011 / 1000 * |S * Real.cos ρ + C * Real.sin ρ|)
    (hYk : |k| ≤ 2 ^ 80 * |S * Real.cos ρ + C * Real.sin ρ|) (hk : |k| ≤ 42800000) :
    Fin64 (sh0Row sh sl ch cl r sn z q) ∧
      |val (sh0Row sh sl ch cl r sn z q) - (S * Real.cos ρ + C * Real.sin ρ)| ≤
        ulp (S * Real.cos ρ + C * Real.sin ρ) := by
  obtain ⟨fr, fs, fz, fq, bz, bq, br, bs, er, hc⟩ := hp
  have ha := abs_nonneg ρ
  have hS0 := abs_nonneg S
  have br1 : |val r| ≤ 1 := by linarith only [br, hρ]
  have bs1 : |val sn| ≤ 1 := by linarith only [bs, hρ]
  have bsl : |val sl| ≤ 1 := h.bsl.trans (by norm_num)
  have bcl : |val cl| ≤ 1 := h.bcl.trans (by norm_num)
  obtain ⟨g0, e0, b0⟩ := rn_fma h.f3 fr h.f1 bcl br1 bsl (by norm_num)
  obtain ⟨g1, e1, b1⟩ := rn_mul h.f0 fz h.bs bz (by norm_num)
  obtain ⟨g2, e2, b2⟩ := rn_fma g1 fq g0 b1 bq b0 (by norm_num)
  obtain ⟨g3, e3, b3⟩ := rn_fma h.f2 fs g2 h.bc bs1 b2 (by norm_num)
  obtain ⟨g4, e4, b4⟩ := rn_fma h.f2 fr g3 h.bc br1 b3 (by norm_num)
  obtain ⟨g5, -, -⟩ := rn_add h.f0 g4 h.bs b4 (by norm_num)
  refine ⟨g5, ?_⟩
  unfold sh0Row
  obtain ⟨c1, c2⟩ := hc _ _ (weaken_η e1)
  rcases h.pS with h0 | h0
  · -- `S = 0`
    obtain ⟨hS, hC⟩ := h.zero h1 h0
    obtain ⟨a0, a1, a2, a3⟩ := h0
    have gz : OnGrid 0 := by simpa using onGrid_int 0 (by norm_num)
    have v0 : val (ExecFloat.Binary.fma cl r sl) = 0 := by
      rw [fma_exact g0 (by rw [a3, a1, zero_mul, add_zero]; exact gz), a3, a1, zero_mul, add_zero]
    have v1 : val (sh * z) = 0 := by
      rw [mul_exact g1 (by rw [a0, zero_mul]; exact gz), a0, zero_mul]
    have v2 : val (ExecFloat.Binary.fma (sh * z) q (ExecFloat.Binary.fma cl r sl)) = 0 := by
      rw [fma_exact g2 (by rw [v1, v0, zero_mul, add_zero]; exact gz), v1, v0, zero_mul, add_zero]
    have gp : OnGrid (val ch * val sn) := by
      rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).1 a2 with hv | hv
      · rw [hv, one_mul]; exact onGrid_val fs
      · rw [hv, neg_one_mul, ← val_neg fs]; exact onGrid_val (neg_fin fs)
    have v3 : val (ExecFloat.Binary.fma ch sn (ExecFloat.Binary.fma (sh * z) q
        (ExecFloat.Binary.fma cl r sl))) = val ch * val sn := by
      rw [fma_exact g3 (by rw [v2, add_zero]; exact gp), v2, add_zero]
    rw [add_exact g5 (by rw [a0, zero_add]; exact onGrid_val g4), a0, zero_add, fma_val g4, v3]
    refine faithful ?_
    refine le_trans ?_ (half_ulp_ge _)
    have e : val ch * val r + val ch * val sn - (S * Real.cos ρ + C * Real.sin ρ) =
        val ch * (val r + val sn - Real.sin ρ) := by rw [hS, hC]; ring
    rw [e, abs_mul, a2, one_mul]
    linarith only [er, hY, hYρ, hYk]
  · have hl := h.large h0 hρ
    -- the exact value under the last two roundings
    obtain ⟨v, hv⟩ : ∃ v, v = val ch * val r + val (ExecFloat.Binary.fma ch sn
      (ExecFloat.Binary.fma (sh * z) q (ExecFloat.Binary.fma cl r sl))) := ⟨_, rfl⟩
    have hM : val (ExecFloat.Binary.fma ch r (ExecFloat.Binary.fma ch sn
      (ExecFloat.Binary.fma (sh * z) q (ExecFloat.Binary.fma cl r sl)))) = Model.roundAt fmt v := by
      rw [fma_val g4, hv]
    obtain ⟨l1, -⟩ := h.lead
    have bsS := abs_le_of_sub l1
    have hsS : |val sh| ≤ 1001 / 1000 * |S| := by linarith only [bsS, hS0]
    have hsl := h.bsl
    have hcl := h.bcl
    have tS := h.tS
    have tC := h.tCa
    have hρ1 : |val r| ≤ 1 / 80 := by linarith only [br, hρ]
    have m0 := pm hcl hρ1
    have m0' := abs_add_le (val cl * val r) (val sl)
    have m2 := abs_add_le (val (sh * z) * val q) (val (ExecFloat.Binary.fma cl r sl))
    have p3 : |val ch * val sn| ≤ |val sn| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h.bc
    have p4 : |val ch * val r| ≤ |val r| := by
      rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) h.bc
    have m3 := abs_add_le (val ch * val sn) (val (ExecFloat.Binary.fma (sh * z) q
      (ExecFloat.Binary.fma cl r sl)))
    replace e0 := weaken_η e0; replace e2 := weaken_η e2; replace e3 := weaken_η e3
    have q0 := abs_le_of_sub e0
    have q2 := abs_le_of_sub e2
    have q3 := abs_le_of_sub e3
    have hbS := h.bS
    have hvb : |v| ≤ 1 / 2 ^ 6 := by
      have := abs_add_le (val ch * val r) (val (ExecFloat.Binary.fma ch sn
        (ExecFloat.Binary.fma (sh * z) q (ExecFloat.Binary.fma cl r sl))))
      rw [← hv] at this
      linarith only [this, p4, q3, m3, p3, q2, m2, q0, m0, m0', c2, hsS, hsl, br, bs, hρ, hbS]
    have hsv : |val sh + v - (S * Real.cos ρ + C * Real.sin ρ)| ≤ 302 / 10 ^ 19 * |ρ| +
        97 / 10 ^ 20 * |S| + 1 / 10 ^ 22 := by
      have t1 : |C * (val r + val sn - Real.sin ρ)| ≤ 292 / 10 ^ 19 * |ρ| + 1 / 10 ^ 34 := by
        rw [abs_mul]
        exact ((mul_le_of_le_one_left (abs_nonneg _) h.bC).trans er).trans (by linarith only [hk])
      have t2 := pm tC br
      have hCc : |val ch - C| ≤ 1 / 2 ^ 53 := by
        have a := abs_sub (val ch + val cl - C) (val cl)
        rw [show val ch + val cl - C - val cl = val ch - C by ring] at a
        linarith only [a, hcl, tC]
      have t3 := pm hCc bs
      have t4 : |(val sh - S) * (Real.cos ρ - 1)| ≤ 24 / 10 ^ 21 * |S| := by
        have hc1 : |Real.cos ρ - 1| ≤ 1 / 10 ^ 4 := by
          have h2 : ρ ^ 2 ≤ 16 / 10 ^ 5 := by
            rw [← sq_abs, sq]
            exact (mul_le_mul hρ hρ (abs_nonneg _) (by norm_num)).trans (by norm_num)
          have := Real.one_sub_sq_div_two_le_cos (x := ρ)
          rw [abs_le]; constructor <;> linarith only [this, h2, Real.cos_le_one ρ]
        have := pm l1 hc1; linarith only [this, hS0]
      rw [hv]
      generalize val (ExecFloat.Binary.fma ch sn (ExecFloat.Binary.fma (sh * z) q
        (ExecFloat.Binary.fma cl r sl))) = w3 at *
      generalize val (ExecFloat.Binary.fma (sh * z) q (ExecFloat.Binary.fma cl r sl)) = w2 at *
      generalize val (ExecFloat.Binary.fma cl r sl) = w0 at *
      have e : val sh + (val ch * val r + w3) - (S * Real.cos ρ + C * Real.sin ρ) =
          ((w3 - (val ch * val sn + w2)) + (w2 - (val (sh * z) * val q + w0)) +
            (w0 - (val cl * val r + val sl)) + (val (sh * z) * val q - val sh * (Real.cos ρ - 1))) +
          ((val sh + val sl - S) + (val sh - S) * (Real.cos ρ - 1) + (val ch + val cl - C) * val r +
            (val ch - C) * val sn) + C * (val r + val sn - Real.sin ρ) := by ring
      rw [e]; refine (abs_add_three _ _ _).trans ?_
      have u1 := abs_add4 (w3 - (val ch * val sn + w2)) (w2 - (val (sh * z) * val q + w0))
        (w0 - (val cl * val r + val sl)) (val (sh * z) * val q - val sh * (Real.cos ρ - 1))
      have u2 := abs_add4 (val sh + val sl - S) ((val sh - S) * (Real.cos ρ - 1))
        ((val ch + val cl - C) * val r) ((val ch - C) * val sn)
      linarith only [u1, u2, t1, t2, t3, t4, tS, c1, c2, e0, e2, e3, m0, m0', m2, m3, p3, bs, q0, q2,
        hsS, hsl, ha, hS0, hρ]
    rw [add_val g5, hM]
    exact sh0_round h.f0 h0 hρ hl hYS hvb hsv

/-- **The kernel is faithful.** -/
theorem sh0Ker_ok {T : D1Tab} (hT : ShTab T) :
    ShKerOK (sh0Ker T.ws) 0 := fun {i kf rh K k ρ} h hY => by
  obtain ⟨g1, g2⟩ := sh_rel K h.hρ
  rw [Real.sin_add] at hY g1 g2 ⊢
  rw [zpow_zero, one_mul]
  exact sh0Row_spec (sh_row hT h.idx) (by
    have := Real.sin_sq_add_cos_sq (K * Real.pi / 128); rw [sq, sq] at this; exact this) h.bρ (sh0P_ok h)
    hY g1 g2 (by
      have := h.rel
      rw [Real.sin_add] at this
      exact this.trans (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _)
        (Real.abs_cos_le_one _)) (by positivity))) h.bk

end Mathri.Sin
