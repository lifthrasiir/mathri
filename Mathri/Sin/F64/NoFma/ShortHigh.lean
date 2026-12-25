/-
The higher terms of the `p0` and `p2` kernels of the binary64 `sin` and `cos` without FMA, for the shell of
`Mathri.Sin.F64.NoFma.Short`: those of `Mathri.Sin.F64.ShortHigh` in products and sums,

    z = r·r;  T = (r·z)·(z·S5 + S3);  q = z·(z·C6 + C4) - 1/2

(`shnHi_ok`), and the reduction of `p0`, with the rounding error of `r` in its tail (`shnRH_spec`):

    w = k·M2;  r = r1 - w;  rl = ((r1 - r) - w) - k·M3        only the last subtraction rounds
-/
module

public import Mathri.Sin.F64.NoFma.ShortLow
public import Mathri.Sin.F64.P2.Short
import Mathri.Sin.F64.CR.QuickReal
import Mathri.Sin.F64.Core
import Mathri.F64.Exact
import Mathri.F64.EFT
import Mathri.F64.MagExact

@[expose] public section

namespace Mathri.Sin

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option maxRecDepth 20000
set_option exponentiation.threshold 2000

/-! ## The polynomials -/

/-- `(r·z)·(z·S5 + S3) + t`, for a tail `t`. -/
def shnHiS (r t : Binary64) : Binary64 :=
  r * (r * r) * (r * r * ExecFloat.Binary.ofNatBits wsS5 + ExecFloat.Binary.ofNatBits wsS3) + t

/-- `z·(z·C6 + C4) - 1/2`. -/
def shnHiQ (r : Binary64) : Binary64 :=
  r * r * (r * r * ExecFloat.Binary.ofNatBits wqC6 + ExecFloat.Binary.ofNatBits wqC4) +
    ExecFloat.Binary.ofNatBits wNH

/-- What `z = r·r` and `q` give: the cosine term for every factor `s`. -/
structure ShnQOK (z q : Binary64) (ρ : ℝ) : Prop where
  fz : Fin64 z
  fq : Fin64 q
  bz : |val z| ≤ 1
  bq : |val q| ≤ 1
  hc : ∀ s sz : ℝ, |sz - s * val z| ≤ 1 / 9007199254740992 * |s * val z| + 1 / 2 ^ 200 →
    |sz * val q - s * (Real.cos ρ - 1)| ≤ 5 / 10 ^ 20 * |s| + 1 / 2 ^ 200 ∧
      |sz * val q| ≤ 76 / 10 ^ 6 * |s| + 1 / 2 ^ 200

theorem shnHi_ok {r : Binary64} {ρ : ℝ} (f1 : Fin64 r) (hr : ShNear (val r) ρ) (b0 : |val r| ≤ 12274 / 10 ^ 6)
    (hρ : |ρ| ≤ 12273 / 1000000) :
    ShnQOK (r * r) (shnHiQ r) ρ ∧
      ∃ T : ℝ, |T - (Real.sin ρ - ρ)| ≤ 2754 / 10 ^ 20 * |ρ| + 1 / 10 ^ 38 ∧
        |T| ≤ 252 / 10 ^ 7 * |ρ| + 1 / 10 ^ 38 ∧
        ∀ {t : Binary64}, Fin64 t → |val t| ≤ 1 → Fin64 (shnHiS r t) ∧
          |val (shnHiS r t) - (T + val t)| ≤ 1 / 9007199254740992 * |T + val t| +
            1001 / 1000 / 9007199254740992 * |T| + 3 / 2 ^ 200 ∧
          ∃ X : ℝ, val (shnHiS r t) = Model.roundAt fmt (X + val t) ∧
            |X - T| ≤ 1 / 9007199254740992 * |T| + 1 / 2 ^ 200 := by
  obtain ⟨⟨f4, v4, b4⟩, ⟨f6, v6, b6⟩, ⟨fN, vN, bN⟩, ⟨f3, v3, b3⟩, ⟨f5, v5, b5⟩⟩ := shQ_vals
  have b1 : |val r| ≤ 1 := b0.trans (by norm_num)
  obtain ⟨fz, ez, bz⟩ := rn_mul f1 f1 b1 b1 (by norm_num)
  obtain ⟨g3, e3, c3⟩ := rn_mul f1 fz b1 bz (by norm_num)
  obtain ⟨gp, ep, cp⟩ := rn_ma fz f5 f3 bz b5 b3 (by norm_num)
  obtain ⟨gc, ec, cc⟩ := rn_ma fz f6 f4 bz b6 b4 (by norm_num)
  obtain ⟨gq, eq, -⟩ := rn_ma fz gc fN bz cc bN (by norm_num)
  replace ez := weaken_η ez; replace e3 := weaken_η e3
  have hz2 : |val (r * r)| ≤ 1 / 6000 := by
    have p := pm b0 b0
    have := abs_le_of_sub ez; linarith only [this, p]
  have k4 : |(qkC4 : ℝ)| ≤ 42 / 1000 := by unfold qkC4; push_cast; norm_num [abs_le]
  have k6 : |(qkC6 : ℝ)| ≤ 14 / 10000 := by unfold qkC6; push_cast; norm_num [abs_le]
  have k5 : |(shS5 : ℝ)| ≤ 84 / 10000 := by unfold shS5; push_cast; norm_num [abs_le]
  rw [v5, v3] at ep; rw [v6, v4] at ec; rw [vN] at eq
  have m6 := pm hz2 k6
  have m5 := pm hz2 k5
  have cc' : |val (r * r * ExecFloat.Binary.ofNatBits wqC6 + ExecFloat.Binary.ofNatBits wqC4)| ≤ 43 / 1000 := by
    have m2 := abs_add_le (val (r * r) * (qkC6 : ℝ)) qkC4
    have := abs_le_of_sub ec
    linarith only [this, m6, m2, k4]
  have mc := pm hz2 cc'
  obtain ⟨hs, hsb⟩ := shHi_sin hρ hr ez e3 (ep.trans (by linarith only [m5]))
  refine ⟨⟨fz, gq, hz2.trans (by norm_num), ?_, fun s sz he =>
    shHi_cos (s := s) (sz := sz) hρ hr ez e3 (ec.trans (by linarith only [m6]))
      (eq.trans (by linarith only [mc])) he⟩, _, hs, hsb, fun {t} ft bt => ?_⟩
  · have m2 := abs_add_le (val (r * r) * val (r * r * ExecFloat.Binary.ofNatBits wqC6 +
      ExecFloat.Binary.ofNatBits wqC4)) (-1 / 2)
    have := abs_le_of_sub eq
    rw [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num [abs_of_neg]] at m2
    unfold shnHiQ
    linarith only [this, mc, m2]
  · obtain ⟨gs, es, -⟩ := rn_ma g3 gp ft c3 cp bt (by norm_num)
    obtain ⟨g4, e4, -⟩ := rn_mul g3 gp c3 cp (by norm_num)
    exact ⟨gs, es, _, add_val gs, weaken_η e4⟩

/-! ## The reduction of `p0` -/

/-- `(r, rl)`. -/
def shnRH (kf r1 : Binary64) : Binary64 × Binary64 :=
  let w := kf * ExecFloat.Binary.ofNatBits wM2
  let r := r1 - w
  (r, r1 - r - w - kf * ExecFloat.Binary.ofNatBits wM3)

/-- `(r1 - r) - w` is the rounding error of `r = RN(r1 - w)`, for `|w| ≤ 2^-28`, `r1` a multiple of
`2^-59` and `w` one of `2^-79`, or `w = 0`. -/
private theorem shn_tail {r1 w r : Binary64} (f1 : Fin64 r1) (fw : Fin64 w) (fr : Fin64 r)
    (hr : val r = Model.roundAt fmt (val r1 - val w)) (b1 : |val r| ≤ 1) (bw : |val w| ≤ 1 / 2 ^ 28)
    (hg : (∃ n : ℤ, val r1 - val w = n * 2 ^ (-79 : ℤ)) ∨ val w = 0) :
    Fin64 (r1 - r - w) ∧ val (r1 - r - w) = val r1 - val w - val r := by
  have g1 := onGrid_val f1
  have gw := onGrid_val fw
  have er := weaken_η (roundAt_err (val r1 - val w))
  rw [← hr] at er
  have e : val r1 - val r = val w - (val r - (val r1 - val w)) := by ring
  have hgr : OnGrid (val r1 - val r) := by
    by_cases hc : |val r1 - val w| < 1 / 2 ^ 26
    · have : OnGrid (val r1 - val w) := by
        rcases hg with ⟨n, hn⟩ | h0
        · rw [hn] at hc ⊢
          refine onGrid_of_int _ _ ?_ (by norm_num)
          rw [abs_mul, abs_of_pos (two_zpow_pos _)] at hc
          have : |(n : ℝ)| < 2 ^ 53 := by norm_num at hc ⊢; linarith only [hc]
          exact_mod_cast this
        · rwa [h0, sub_zero]
      rw [hr, roundAt_of_onGrid this, sub_sub_cancel]; exact gw
    · rw [not_lt] at hc
      have b0 : |val r1 - val r| ≤ |val r| / 2 := by
        have m := abs_sub (val w) (val r - (val r1 - val w))
        rw [← e] at m
        have g := abs_sub_abs_le_abs_sub (val r1 - val w) (val r)
        rw [abs_sub_comm _ (val r)] at g
        linarith only [m, g, er, bw, hc]
      have hr0 : 0 < |val r| := by
        have g := abs_sub_abs_le_abs_sub (val r1 - val w) (val r)
        rw [abs_sub_comm _ (val r)] at g
        linarith only [hc, g, er]
      have hpos : 0 < val r1 * val r := by
        have e' : val r1 * val r = val r * val r + (val r1 - val r) * val r := by ring
        have g := neg_abs_le ((val r1 - val r) * val r)
        rw [abs_mul] at g
        have g2 := mul_le_mul_of_nonneg_right b0 (abs_nonneg (val r))
        have g3 : |val r| * |val r| = val r * val r := abs_mul_abs_self _
        have g4 := mul_pos hr0 hr0
        rw [e']; linarith only [g, g2, g3, g4]
      have g := abs_sub_abs_le_abs_sub (val r) (val r1)
      have g' := abs_sub_abs_le_abs_sub (val r1) (val r)
      rw [abs_sub_comm (val r)] at g
      rw [← sterbenz_of_mul_pos g1 (onGrid_val fr) hpos
        (by linarith only [g', b0, abs_nonneg (val r)]) (by linarith only [g, b0, abs_nonneg (val r)])]
      exact onGrid_roundAt _
  have b2 : |val r1 - val r| ≤ 2 := by
    have m := abs_sub (val w) (val r - (val r1 - val w))
    rw [← e] at m
    have g := abs_sub_abs_le_abs_sub (val r1 - val w) (val r)
    rw [abs_sub_comm _ (val r)] at g
    linarith only [m, g, er, bw, b1]
  have fd1 : Fin64 (r1 - r) := sub_fin f1 fr (fin_le (b2.trans (by norm_num)))
  have vd1 := sub_exact fd1 hgr
  have b3 : |val (r1 - r) - val w| ≤ 3 := by
    refine (abs_sub _ _).trans ?_; rw [vd1]; linarith only [b2, bw]
  have fd : Fin64 (r1 - r - w) := sub_fin fd1 fw (fin_le (b3.trans (by norm_num)))
  refine ⟨fd, ?_⟩
  have ge : OnGrid (val (r1 - r) - val w) := by
    have := add_err_onGrid g1 (onGrid_neg gw)
    rw [← sub_eq_add_neg, ← hr] at this
    rw [vd1]; convert this using 1; ring
  rw [sub_exact fd ge, vd1]; ring

/-- **The reduction of `p0`**: `r` one rounding from `ρ`, and `r + rl` almost `ρ`. -/
theorem shnRH_spec {i : BitVec 32} {kf r1 : Binary64} {K k : ℤ} {ρ : ℝ} (h : ShInN i kf r1 K k ρ) :
    Fin64 (shnRH kf r1).1 ∧ Fin64 (shnRH kf r1).2 ∧ ShNear (val (shnRH kf r1).1) ρ ∧
      |val (shnRH kf r1).1| ≤ 12274 / 10 ^ 6 ∧
      |val (shnRH kf r1).1 + val (shnRH kf r1).2 - ρ| ≤ 13 / 10 ^ 33 * |ρ| + 46 / 10 ^ 42 * |(k : ℝ)| +
        1 / 10 ^ 55 ∧
      |val (shnRH kf r1).2| ≤ 112 / 10 ^ 18 * |ρ| + 166 / 10 ^ 27 * |(k : ℝ)| + 1 / 10 ^ 55 := by
  obtain ⟨fw, vw, fr, a, ha, had, hv⟩ := h.r
  obtain ⟨hn, hrb⟩ := h.r_err
  obtain ⟨fP, hP, -⟩ := h.r'
  have hk := h.bk
  have hk0 := abs_nonneg (k : ℝ)
  have hρ0 := abs_nonneg ρ
  have hρ := h.bρ
  have e1 : val r1 - val (kf * ExecFloat.Binary.ofNatBits wM2) = a := by rw [vw, h.vr, ha]; ring
  have hq2 : |(qM2 : ℝ)| ≤ 41 / 10 ^ 15 := by unfold qM2; push_cast; norm_num [abs_le]
  have bw : |val (kf * ExecFloat.Binary.ofNatBits wM2)| ≤ 1 / 2 ^ 28 := by
    rw [vw]; exact (pm hk hq2).trans (by norm_num)
  obtain ⟨fd, vd⟩ := shn_tail (r := shnR kf r1) h.fr fw fr (by rw [e1, hv]) (hrb.trans (by norm_num)) bw (by
    rcases h.gr with ⟨j, hj⟩ | h0
    · left; refine ⟨j * 2 ^ 20 - k * 24210101011, ?_⟩
      rw [hj, vw]; unfold qM2; push_cast; norm_num; ring
    · right; rw [vw, h0]; simp)
  rw [e1] at vd
  have ea := weaken_η (roundAt_err a)
  rw [← hv] at ea
  have ba := abs_le_of_sub had
  have bP : |(k : ℝ) * (Real.pi / 128 - (qM1 + qM2))| ≤ 16505 / 10 ^ 29 * |(k : ℝ)| := by
    rw [show (k : ℝ) * (Real.pi / 128 - (qM1 + qM2)) = a - ρ by rw [ha]; ring]; exact had
  have bP' := abs_le_of_sub hP
  have m := abs_sub (a - val (shnR kf r1)) (val (kf * ExecFloat.Binary.ofNatBits wM3))
  rw [abs_sub_comm a] at m
  have fl : Fin64 (r1 - shnR kf r1 - kf * ExecFloat.Binary.ofNatBits wM2 - kf * ExecFloat.Binary.ofNatBits wM3) :=
    sub_fin fd fP (fin_le (by rw [vd]; linarith only [m, ea, ba, bP, bP', hk, hρ]))
  have el := weaken_η (roundAt_err (val (r1 - shnR kf r1 - kf * ExecFloat.Binary.ofNatBits wM2) -
    val (kf * ExecFloat.Binary.ofNatBits wM3)))
  rw [← sub_val fl, vd] at el
  refine ⟨fr, fl, hn, hrb, ?_, ?_⟩
  · change |val (shnR kf r1) + val (r1 - shnR kf r1 - kf * ExecFloat.Binary.ofNatBits wM2 -
      kf * ExecFloat.Binary.ofNatBits wM3) - ρ| ≤ _
    generalize val (r1 - shnR kf r1 - kf * ExecFloat.Binary.ofNatBits wM2 -
      kf * ExecFloat.Binary.ofNatBits wM3) = L at *
    have e : val (shnR kf r1) + L - ρ = (L - (a - val (shnR kf r1) - val (kf * ExecFloat.Binary.ofNatBits wM3))) -
        (val (kf * ExecFloat.Binary.ofNatBits wM3) - k * (Real.pi / 128 - (qM1 + qM2))) := by
      have : a - k * (Real.pi / 128 - (qM1 + qM2)) = ρ := by rw [ha]; ring
      linear_combination this
    rw [e]; refine (abs_sub _ _).trans ?_
    linarith only [el, m, ea, ba, bP, bP', hP, hρ0, hk0]
  · have := abs_le_of_sub el
    change |val (r1 - shnR kf r1 - kf * ExecFloat.Binary.ofNatBits wM2 - kf * ExecFloat.Binary.ofNatBits wM3)| ≤ _
    linarith only [this, m, ea, ba, bP, bP', hρ0, hk0]

end Mathri.Sin
