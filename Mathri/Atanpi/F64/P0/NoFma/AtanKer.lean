/-
The core of the FMA-free binary64 `atanpi_p0` (`Mathri.Atanpi.atanN`) as a binary64 program: faithful on
`2^-60 ≤ a < 2^54` (`atanN_ok`). The polynomial (`atanNQ_near`), the quotient without FMA (`quot_near`), and the
three ranges: the table, by `Mathri.Atanpi.zq_realX`; from `255` on, from `t = 254`; below the table.
-/
module

public import Mathri.Atanpi.F64.QuickShell
public import Mathri.Atanpi.F64.P0.NoFma.AtanFn
public import Mathri.Atanpi.F64.CR.ZData
import Mathri.Atan.F64.CR.XKerR
import Mathri.Atan.F64.CR.ZRed
import Mathri.Atan.F64.CoreW
import Mathri.Atan.F64.P0.SqPoly
import Mathri.Atan.F64.PnEst
import Mathri.Atan.F64.SpecWord
import Mathri.Atan.F64.XTab
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.CR.ZKerR
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.MulReal
import Mathri.Atanpi.F64.P0.NoFma.ArcKer
import Mathri.Atanpi.F64.P0.ZKerF
import Mathri.Atanpi.F64.P0.ZKerR
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.Exact
import Mathri.F64.Split
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi

open Mathri.IR Mathri.F64 Mathri.Atan FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The polynomial -/

/-- `arctan z` to the seventh power. -/
private theorem ser7 {z : ℝ} (hz : |z| ≤ 1 / 127) :
    |Real.arctan z - z - z * (z * z * (-1 / 3 + z * z * (1 / 5) + z * z * (z * z) * (-1 / 7)))| ≤
      |z| * (1001 / 1000 * (z * z) ^ 4) := by
  have e := Mathri.Real.atan_series_err (show |z| < 1 by linarith only [hz]) 4
  have hsum : ∑ i ∈ Finset.range 4, (-1 : ℝ) ^ i * z ^ (2 * i + 1) / (2 * i + 1) =
      z + z * (z * z * (-1 / 3 + z * z * (1 / 5) + z * z * (z * z) * (-1 / 7))) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
  rw [hsum] at e
  have hs1 : z ^ 2 ≤ 1 / 16129 := by
    rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) hz 2).trans (by norm_num)
  rw [show ∀ s : ℝ, Real.arctan z - z - s = Real.arctan z - (z + s) by intro s; ring]
  refine e.trans ?_
  have h0 : 0 ≤ |z| * (z ^ 2) ^ 4 := by positivity
  rw [div_le_iff₀ (by linarith only [hs1]), ← sq]
  have k := mul_le_mul_of_nonneg_left hs1 h0
  linarith only [k, h0]

/-- **`z·(k + z²·Q(z²))`** against `z·k + (arctan(z) - z)/π`. -/
private theorem atanNQ_near {z k : Binary64} (gz : Fin64 z) (hz : |val z| ≤ 1 / 127) (fk : Fin64 k)
    (hk : |val k| ≤ 1 / 3) : Fin64 (atanNQ z k) ∧ |val (atanNQ z k)| ≤ 4 ∧
      |val (atanNQ z k) - (val z * val k + 1 / Real.pi * (Real.arctan (val z) - val z))| ≤
        |val z| * (|val k| / 2 ^ 51 + 1 / 2 ^ 64 + (val z * val z) ^ 4 / 3) + 1 / 2 ^ 199 := by
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨⟨f3, h3⟩, ⟨f5, h5⟩, ⟨f7, h7⟩, -⟩ := ap64_coef
  have hκ : |1 / Real.pi| ≤ 319 / 1000 := by rw [abs_of_nonneg (by linarith only [i0])]; exact i1
  have b3 : |1 / Real.pi * (-1 / 3)| ≤ 107 / 1000 := (pm hκ (le_refl |(-1 / 3 : ℝ)|)).trans (by norm_num [abs_of_neg])
  have b5 : |1 / Real.pi * (1 / 5)| ≤ 64 / 1000 := (pm hκ (le_refl |(1 / 5 : ℝ)|)).trans (by norm_num [abs_of_pos])
  have b7 : |1 / Real.pi * (-1 / 7)| ≤ 46 / 1000 := (pm hκ (le_refl |(-1 / 7 : ℝ)|)).trans (by norm_num [abs_of_neg])
  unfold atanNQ
  obtain ⟨fS, eS, bS⟩ := sq_mulB gz gz (sq_self _) (sq_self _) hz hz (M := 1 / 16129) (E := 1 / 2 ^ 66)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fp, ep, bp⟩ := sq_mulB fS f5 eS h5 bS b5 (M := 1 / 2 ^ 17) (E := 1 / 2 ^ 68)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fa, ea, ba⟩ := sq_addB f3 fp h3 ep b3 bp (M := 108 / 1000) (E := 1 / 2 ^ 54)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fS2, eS2, bS2⟩ := sq_mulB fS fS eS eS bS bS (M := 1 / 2 ^ 27) (E := 1 / 2 ^ 78)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fq, eq, bq⟩ := sq_mulB fS2 f7 eS2 h7 bS2 b7 (M := 1 / 2 ^ 31) (E := 1 / 2 ^ 80)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fb, eb, bb⟩ := sq_addB fa fq ea eq ba bq (M := 109 / 1000) (E := 1 / 2 ^ 53)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨fw, ew, bw⟩ := sq_mulB fS fb eS eb bS bb (M := 1 / 2 ^ 17) (E := 1 / 2 ^ 66)
    (by norm_num) (by norm_num) (by norm_num)
  generalize z * z * ((d64 F64.CR.ZData.wC3 + z * z * d64 F64.CR.ZData.wC5) +
    z * z * (z * z) * d64 F64.CR.ZData.wC7) = w at *
  have bw' : |val w| ≤ 1 / 2 ^ 16 := by have := abs_le_of_sub ew; linarith only [this, bw]
  obtain ⟨fs, es, bs⟩ := rn_add fk fw hk bw' (by norm_num)
  obtain ⟨fy, ey, by'⟩ := rn_mul gz fs hz (bs.trans (show _ ≤ 2 by norm_num)) (by norm_num)
  refine ⟨fy, by'.trans (by norm_num), ?_⟩
  replace es := weaken_η es; replace ey := weaken_η ey
  have hs := ser7 hz
  generalize val (z * (k + w)) = Y at *
  generalize val (k + w) = X at *
  have h0 := abs_nonneg (val z)
  have kX := abs_add_le (val k) (val w)
  have bX : |X| ≤ |val k| * (1001 / 1000) + 1 / 2 ^ 15 := by
    have := abs_le_of_sub es; linarith only [this, kX, bw', abs_nonneg (val k)]
  set W := val z * val z * ((1 / Real.pi * (-1 / 3) + val z * val z * (1 / Real.pi * (1 / 5))) +
    val z * val z * (val z * val z) * (1 / Real.pi * (-1 / 7))) with hW
  have x1 : |X - (val k + W)| ≤ |val k| / 2 ^ 53 + 1 / 2 ^ 65 * (9 / 10) := by
    have := abs_sub_le X (val k + val w) (val k + W)
    rw [show val k + val w - (val k + W) = val w - W by ring] at this
    linarith only [this, es, ew, kX, bw']
  have x2 := pm (le_refl |val z|) x1
  have x3 : |val z * X| ≤ |val z| * (|val k| * (1001 / 1000) + 1 / 2 ^ 15) := pm (le_refl _) bX
  have x4 := pm hκ hs
  have e : Y - (val z * val k + 1 / Real.pi * (Real.arctan (val z) - val z)) =
      (Y - val z * X) + val z * (X - (val k + W)) - 1 / Real.pi * (Real.arctan (val z) - val z -
        val z * (val z * val z * (-1 / 3 + val z * val z * (1 / 5) +
          val z * val z * (val z * val z) * (-1 / 7)))) := by
    rw [hW]; ring
  rw [e]
  have t1 := abs_sub ((Y - val z * X) + val z * (X - (val k + W))) (1 / Real.pi * (Real.arctan (val z) -
    val z - val z * (val z * val z * (-1 / 3 + val z * val z * (1 / 5) +
      val z * val z * (val z * val z) * (-1 / 7)))))
  have t2 := abs_add_le (Y - val z * X) (val z * (X - (val k + W)))
  have hq : 0 ≤ |val z| * (val z * val z) ^ 4 := by positivity
  have hr : 0 ≤ |val z| * |val k| := mul_nonneg h0 (abs_nonneg _)
  linarith only [t1, t2, x2, x3, x4, ey, hq, hr, h0]

/-! ## The quotient -/

/-- `n/d` for `n ≈ N` and `d ≈ D`. -/
private theorem quot_near {N D n d z : ℝ} (hD : 1 ≤ D) (en : |n - N| ≤ |N| / 2 ^ 52)
    (ed : |d - D| ≤ D / 2 ^ 51) (ez : |z - n / d| ≤ u * |n / d| + η) :
    |z - N / D| ≤ |N / D| / 2 ^ 50 + 1 / 2 ^ 200 := by
  replace ez := weaken_η ez
  have hD0 : 0 < D := by linarith only [hD]
  obtain ⟨d1, d2⟩ := abs_le.1 ed
  have hd0 : D * (999 / 1000) ≤ d := by linarith only [d1, hD0]
  have hdp : 0 < d := by linarith only [hd0, hD0]
  have eH : |N| = |N / D| * D := by rw [abs_div, abs_of_pos hD0]; field_simp
  have hH := abs_nonneg (N / D)
  have k : |n / d - N / D| ≤ |N / D| * (76 / 100 / 2 ^ 50) := by
    rw [show n / d - N / D = ((n - N) - N / D * (d - D)) / d by field_simp; ring, abs_div, abs_of_pos hdp,
      div_le_iff₀ hdp]
    have t := abs_sub (n - N) (N / D * (d - D))
    have t2 := pm (le_refl |N / D|) ed
    have t3 := mul_le_mul_of_nonneg_left hd0 (show 0 ≤ |N / D| * (76 / 100 / 2 ^ 50) by positivity)
    rw [eH] at en
    have t4 : 0 ≤ |N / D| * D := mul_nonneg hH hD0.le
    linarith only [t, t2, t3, t4, en]
  have k' := abs_le_of_sub k
  have := abs_sub_le z (n / d) (N / D)
  linarith only [this, k, k', ez, hH]

/-- `RN(RN(a·t) + 1)`. -/
private theorem den_near {a t : Binary64} {A : ℝ} (fa : Fin64 a) (ft : Fin64 t) (a0 : 0 ≤ val a) (hA : val a ≤ A)
    (hA2 : A ≤ 2 ^ 54) (t0 : 0 ≤ val t) (ht : val t ≤ 2 ^ 8) :
    Fin64 (a * t + d64 wOne64) ∧ 1 / 2 ≤ val (a * t + d64 wOne64) ∧
      |val (a * t + d64 wOne64) - (1 + val a * val t)| ≤ (1 + val a * val t) / 2 ^ 51 := by
  obtain ⟨fo, vo⟩ := F64.wOne64_spec
  have h0 : 0 ≤ val a * val t := mul_nonneg a0 t0
  obtain ⟨fp, ep, bp⟩ := rn_mul fa ft (A := 2 ^ 54) (B := 2 ^ 8) (by rw [abs_of_nonneg a0]; linarith only [hA, hA2])
    (by rw [abs_of_nonneg t0]; exact ht) (by norm_num)
  obtain ⟨fd, ed, -⟩ := rn_add fp fo bp (B := 1) (by rw [vo]; norm_num) (by norm_num)
  rw [vo] at ed
  replace ep := weaken_η ep; replace ed := weaken_η ed
  rw [abs_of_nonneg h0] at ep
  have k : |val (a * t) + 1| ≤ (1 + val a * val t) * (1001 / 1000) := by
    have e := abs_add_le (val (a * t) - val a * val t) (val a * val t + 1)
    rw [show val (a * t) - val a * val t + (val a * val t + 1) = val (a * t) + 1 by ring,
      abs_of_nonneg (show 0 ≤ val a * val t + 1 by linarith only [h0])] at e
    linarith only [e, ep, h0]
  have tr := abs_sub_le (val (a * t + d64 wOne64)) (val (a * t) + 1) (1 + val a * val t)
  rw [show val (a * t) + 1 - (1 + val a * val t) = val (a * t) - val a * val t by ring] at tr
  have r : |val (a * t + d64 wOne64) - (1 + val a * val t)| ≤ (1 + val a * val t) / 2 ^ 51 := by
    linarith only [tr, ed, k, ep, h0]
  refine ⟨fd, ?_, r⟩
  have := (abs_le.1 r).1
  linarith only [this, h0]

/-! ## The three ranges -/

/-- The last sums: `h + (l + q)`. -/
private theorem last_sum {h l q : Binary64} (fh : Fin64 h) (fl : Fin64 l) (fq : Fin64 q) (hh : |val h| ≤ 1)
    (hl : |val l| ≤ 1) (hq : |val q| ≤ 4) :
    Fin64 (h + (l + q)) ∧ |val (l + q) - (val l + val q)| ≤ u * |val l + val q| + η ∧
      ∀ f : ℝ, |val h + val (l + q) - f| ≤ |f| / 2 ^ 55 → |val (h + (l + q)) - f| ≤ ulp f := by
  obtain ⟨fr, er, br⟩ := rn_add fl fq hl hq (by norm_num)
  obtain ⟨fy, -, -⟩ := rn_add fh fr hh br (by norm_num)
  exact ⟨fy, er, fun f hf => by rw [add_val fy]; exact faithful_rel55 hf⟩

private theorem K_near : |val (d64 wIPh) - 1 / Real.pi| ≤ 1 / 2 ^ 53 := by
  obtain ⟨-, -, -, h1, h2⟩ := ap64_K
  rw [show val (d64 wIPh) - 1 / Real.pi =
    (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) - val (d64 wIPl) by ring]
  have := abs_sub (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) (val (d64 wIPl))
  linarith only [this, h1, h2]

/-- The polynomial with `k = RN(1/π)`, against `arctan(z)/π`. -/
private theorem atanNQ_K {z : Binary64} (gz : Fin64 z) (hz : |val z| ≤ 1 / 127) :
    Fin64 (atanNQ z (d64 wIPh)) ∧ |val (atanNQ z (d64 wIPh))| ≤ 4 ∧
      |val (atanNQ z (d64 wIPh)) - 1 / Real.pi * Real.arctan (val z)| ≤ |val z| / 2 ^ 51 + 1 / 2 ^ 199 := by
  obtain ⟨fK, -, bK, -, -⟩ := ap64_K
  obtain ⟨fq, bq, eq⟩ := atanNQ_near gz hz fK bK
  refine ⟨fq, bq, ?_⟩
  have k := pm (le_refl |val z|) K_near
  have e : val (atanNQ z (d64 wIPh)) - 1 / Real.pi * Real.arctan (val z) =
      (val (atanNQ z (d64 wIPh)) - (val z * val (d64 wIPh) + 1 / Real.pi * (Real.arctan (val z) - val z))) +
        val z * (val (d64 wIPh) - 1 / Real.pi) := by ring
  rw [e]
  have t := abs_add_le (val (atanNQ z (d64 wIPh)) - (val z * val (d64 wIPh) +
    1 / Real.pi * (Real.arctan (val z) - val z))) (val z * (val (d64 wIPh) - 1 / Real.pi))
  have hs1 : val z * val z ≤ 1 / 16129 := by
    rw [← abs_mul_abs_self]; exact (mul_le_mul hz hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_self_nonneg (val z)) hs1 4) (abs_nonneg (val z))
  have k2 := mul_le_mul_of_nonneg_left bK (abs_nonneg (val z))
  linarith only [t, k, eq, h4, k2, abs_nonneg (val z)]

/-- `atanpi` as the kernels have it. -/
private theorem atR (a : ℝ) : atanpiR a = Real.arctan a * (1 / Real.pi) := by unfold atanpiR; ring

/-- **On the table**. -/
private theorem table_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 56 ≤ val a)
    (hb : ¬ (bits64 a).toNat < wTay2) (hb1 : (bits64 a).toNat < wX255) :
    let y := a64Tab F64.CR.ZData.Th ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) +
      (a64Tab F64.CR.ZData.Tl ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) +
        atanNQ ((a - d64 (a64TW a).toNat) / (a * d64 (a64TW a).toNat + d64 wOne64)) (d64 wIPh))
    Fin64 y ∧ |val y - atanpiR (val a)| ≤ ulp (atanpiR (val a)) := by
  obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, hQ0, hq1⟩ := a64TWX_spec fa h0 hb hb1
  obtain ⟨fTh, fTl, -, hTl, hTab⟩ := piSlot_spec hk (F64.CR.ZData.slots hk)
  have eH : a64Tab F64.CR.ZData.Th ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.CR.ZData.Th.getD k 0).toNat := hidx _ F64.CR.ZData.lenH
  have eL : a64Tab F64.CR.ZData.Tl ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.CR.ZData.Tl.getD k 0).toNat := hidx _ F64.CR.ZData.lenL
  rw [eH, eL]
  generalize d64 (F64.CR.ZData.Th.getD k 0).toNat = Th at *
  generalize d64 (F64.CR.ZData.Tl.getD k 0).toNat = Tl at *
  rw [← htv] at hQt hg ht0 ht1 hTab
  generalize d64 (a64TW a).toNat = t at *
  have hQp : 0 < val a := by linarith only [hQ0]
  have htp : 0 < val t := by linarith only [ht0]
  obtain ⟨fn, vn⟩ := sub_ex fa ft hg (hQt.trans (by linarith only [hq1]))
  obtain ⟨fd, hd, ed⟩ := den_near fa ft hQp.le hq1.le (by norm_num) htp.le (ht1.trans (by norm_num))
  obtain ⟨gz, ez, -⟩ := rn_div fn fd (A := 2) (by rw [vn]; exact hQt.trans (by linarith only [hq1])) hd (by norm_num)
  rw [vn] at ez
  have hz := quot_near (by linarith only [mul_pos hQp htp]) (by rw [sub_self, abs_zero]; positivity) ed ez
  generalize (a - t) / (a * t + d64 wOne64) = z at *
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨hTh0, hTh1, -, hz1, hA0, -⟩ := kp_pre i0 i1 hQ0 hQt hTab hTl hz
  have hTla : |val Tl| ≤ 1 / 2 ^ 52 := by linarith only [hTl, hTh1]
  obtain ⟨fq, bq, eq⟩ := atanNQ_K gz hz1
  have hp : 0 ≤ Real.arctan (val a) * (1 / Real.pi) :=
    mul_nonneg (by linarith only [hA0]) (by linarith only [i0])
  obtain ⟨fy, er, hy⟩ := last_sum fTh fTl fq (by rw [abs_of_nonneg (by linarith only [hTh0])]; exact hTh1)
    (hTla.trans (by norm_num)) bq
  refine ⟨fy, hy _ ?_⟩
  rw [atR, abs_of_nonneg hp]
  refine zq_realX i0 i1 hQ0 hQt hTab hTla hz (X := val Tl + val (atanNQ z (d64 wIPh))) ?_ ?_ (zq_rn er) hz1
  · rw [show val Tl + val (atanNQ z (d64 wIPh)) - (1 / Real.pi * Real.arctan (val z) + val Tl) =
      val (atanNQ z (d64 wIPh)) - 1 / Real.pi * Real.arctan (val z) by ring]
    linarith only [eq]
  · have k1 := pm (show |1 / Real.pi| ≤ 319 / 1000 by rw [abs_of_nonneg (by linarith only [i0])]; exact i1)
      (Mathri.Real.abs_arctan_le (val z))
    have k2 := abs_le_of_sub eq
    have k3 := abs_add_le (val Tl) (val (atanNQ z (d64 wIPh)))
    linarith only [k1, k2, k3, abs_nonneg (val z), abs_nonneg (val Tl)]

/-- From `t = 254`, on real numbers. -/
private theorem big_real {κ Q Th Tl z X r : ℝ} (hκ0 : 318 / 1000 ≤ κ) (hκ1 : κ ≤ 319 / 1000) (hQ : 255 ≤ Q)
    (hTab : |Th + Tl - Real.arctan 254 * κ| ≤ Real.arctan 254 / 2 ^ 100) (hTl : |Tl| ≤ 1 / 2 ^ 52)
    (hz : |z - (Q - 254) / (1 + Q * 254)| ≤ |(Q - 254) / (1 + Q * 254)| / 2 ^ 50 + 1 / 2 ^ 200)
    (hH : |(Q - 254) / (1 + Q * 254)| ≤ 1 / 254)
    (hX : |X - (κ * Real.arctan z + Tl)| ≤ |z| / 2 ^ 51 + 1 / 2 ^ 199) (er : |r - X| ≤ u * |X| + η) :
    |Th + r - Real.arctan Q * κ| ≤ |Real.arctan Q * κ| / 2 ^ 55 := by
  replace er := weaken_η er
  have e := Mathri.Real.arctan_sub_eq (q := Q) (t := 254) (by linarith only [hQ])
  have hz1 : |z| ≤ 1 / 250 := by have := abs_le_of_sub hz; linarith only [this, hH]
  have k := kx_atan_pert (hz1.trans (by norm_num)) (hH.trans (by norm_num))
    (hz.trans (by linarith only [hH]))
  rw [← e] at k
  have k' := abs_le_of_sub k
  have hq0 : 0 < Q := by linarith only [hQ]
  have hA0 : 1 ≤ Real.arctan Q := by
    have k1 := Real.arctan_inv_of_pos hq0
    have k2 := (le_abs_self _).trans (Mathri.Real.abs_arctan_le Q⁻¹)
    have k3 : |Q⁻¹| ≤ 1 / 255 := by
      rw [abs_of_pos (inv_pos.2 hq0), inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) hQ
    linarith only [k1, k2, k3, Real.pi_gt_d2]
  have hA2 : Real.arctan 254 ≤ 2 := by
    have := (Real.arctan_lt_pi_div_two 254).le; linarith only [this, Real.pi_lt_d2]
  have hf : 3 / 10 ≤ Real.arctan Q * κ := by
    have := mul_le_mul hA0 hκ0 (by norm_num) (by linarith only [hA0]); linarith only [this]
  rw [abs_of_nonneg (a := Real.arctan Q * κ) (by linarith only [hf])]
  have hκa : |κ| ≤ 319 / 1000 := by rw [abs_of_nonneg (by linarith only [hκ0])]; exact hκ1
  have p := pm hκa k'
  have q := pm hκa (Mathri.Real.abs_arctan_le z)
  have bX := abs_le_of_sub hX
  have bX' := abs_add_le (κ * Real.arctan z) Tl
  rw [show Th + r - Real.arctan Q * κ = (r - X) + (X - (κ * Real.arctan z + Tl)) +
    (Th + Tl - Real.arctan 254 * κ) + κ * (Real.arctan z - (Real.arctan Q - Real.arctan 254)) by ring]
  have t := abs_add4 (r - X) (X - (κ * Real.arctan z + Tl)) (Th + Tl - Real.arctan 254 * κ)
    (κ * (Real.arctan z - (Real.arctan Q - Real.arctan 254)))
  linarith only [t, er, hX, hTab, p, q, bX, bX', hz, hH, hz1, hTl, hA2, hf]

/-- **From `255` on**. -/
private theorem big_spec {a : Binary64} (fa : Fin64 a) (h0 : 255 ≤ val a) (h1 : val a ≤ 2 ^ 54) :
    let y := a64Tab F64.CR.ZData.Th ((0x406fc00000000000#64 - BitVec.ofNat 64 wT02) >>> 46) +
      (a64Tab F64.CR.ZData.Tl ((0x406fc00000000000#64 - BitVec.ofNat 64 wT02) >>> 46) +
        atanNQ ((a - d64 (0x406fc00000000000#64).toNat) / (a * d64 (0x406fc00000000000#64).toNat + d64 wOne64))
          (d64 wIPh))
    Fin64 y ∧ |val y - atanpiR (val a)| ≤ ulp (atanpiR (val a)) := by
  obtain ⟨ft, htv⟩ : Fin64 (d64 (0x406fc00000000000#64).toNat) ∧ val (d64 (0x406fc00000000000#64).toNat) = 254 := by
    obtain ⟨f, v⟩ := of_decodes (w := 0x406fc00000000000) (q := 254) (by decide +kernel)
    exact ⟨f, by rw [show val (d64 (0x406fc00000000000#64).toNat) = _ from v]; norm_num⟩
  obtain ⟨fTh, fTl, hTh0, hTl, hTab⟩ := piSlot_spec (k := 1023) (by norm_num) (F64.CR.ZData.slots (by norm_num))
  have eT : ((a64T2 1023 : ℚ) : ℝ) = 254 := by unfold a64T2; norm_num
  rw [eT] at hTab
  have idx : ∀ T : List (BitVec 64), T.length = 1024 →
      a64Tab T ((0x406fc00000000000#64 - BitVec.ofNat 64 wT02) >>> 46) = d64 (T.getD 1023 0).toNat := by
    intro T hT
    unfold a64Tab
    rw [hT]
    have : (((0x406fc00000000000#64 - BitVec.ofNat 64 wT02) >>> 46).setWidth 32).toNat % 1024 = 1023 := by
      decide
    rw [this]
  rw [idx _ F64.CR.ZData.lenH, idx _ F64.CR.ZData.lenL]
  generalize d64 (F64.CR.ZData.Th.getD 1023 0).toNat = Th at *
  generalize d64 (F64.CR.ZData.Tl.getD 1023 0).toNat = Tl at *
  generalize d64 (0x406fc00000000000#64).toNat = t at *
  obtain ⟨-, i0, i1⟩ := ip_close
  have hTh1 : val Th ≤ 1 := by
    have b1 := (abs_le.1 hTab).2
    have b3 := (abs_le.1 hTl).1
    have hA2 : Real.arctan 254 ≤ 2 := by
      have := (Real.arctan_lt_pi_div_two 254).le; linarith only [this, Real.pi_lt_d2]
    have b4 : Real.arctan 254 * (1 / Real.pi) ≤ 2 * (319 / 1000) :=
      mul_le_mul hA2 i1 (by linarith only [i0]) (by norm_num)
    linarith only [b1, b3, b4, hA2]
  have hTla : |val Tl| ≤ 1 / 2 ^ 52 := by linarith only [hTl, hTh1]
  have a0 : 0 < val a := by linarith only [h0]
  obtain ⟨fn, en, bn⟩ := rn_sub fa ft (A := 2 ^ 54) (B := 2 ^ 8) (by rw [abs_of_pos a0]; exact h1)
    (by rw [htv]; norm_num) (by norm_num)
  obtain ⟨fd, hd, ed⟩ := den_near fa ft a0.le h1 le_rfl (by rw [htv]; norm_num) (by rw [htv]; norm_num)
  rw [htv] at en ed
  replace en := weaken_η en
  have hN : |val a - 254| = val a - 254 := abs_of_pos (by linarith only [h0])
  obtain ⟨gz, ez, -⟩ := rn_div fn fd bn hd (by norm_num)
  have hz := quot_near (N := val a - 254) (D := 1 + val a * 254) (n := val (a - t)) (by linarith only [h0])
    (by rw [hN] at en ⊢; linarith only [en, h0]) ed ez
  generalize (a - t) / (a * t + d64 wOne64) = z at *
  have hH : |(val a - 254) / (1 + val a * 254)| ≤ 1 / 254 := by
    rw [abs_of_pos (div_pos (by linarith only [h0]) (by linarith only [h0])),
      div_le_iff₀ (by linarith only [h0])]
    linarith only [h0]
  have hz1 : |val z| ≤ 1 / 127 := by have := abs_le_of_sub hz; linarith only [this, hH]
  obtain ⟨fq, bq, eq⟩ := atanNQ_K gz hz1
  obtain ⟨fy, er, hy⟩ := last_sum fTh fTl fq (by rw [abs_of_pos hTh0]; exact hTh1)
    (hTla.trans (by norm_num)) bq
  refine ⟨fy, hy _ ?_⟩
  rw [atR]
  refine big_real i0 i1 h0 hTab hTla hz hH (X := val Tl + val (atanNQ z (d64 wIPh))) ?_ er
  rw [show val Tl + val (atanNQ z (d64 wIPh)) - (1 / Real.pi * Real.arctan (val z) + val Tl) =
    val (atanNQ z (d64 wIPh)) - 1 / Real.pi * Real.arctan (val z) by ring]
  exact eq

/-- Below the table, on real numbers. -/
private theorem small_real {κ K D a h l q r : ℝ} (hκ0 : 318 / 1000 ≤ κ) (hκ1 : κ ≤ 319 / 1000)
    (hK0 : 0 ≤ K) (hK1 : K ≤ 319 / 1000) (hKD : |K + D - κ| ≤ 1 / 2 ^ 80) (hD : |D| ≤ 1 / 2 ^ 28)
    (h0 : 1 / 2 ^ 60 ≤ a) (h1 : a ≤ 1 / 252) (hh : |a - h| ≤ 1 / 2 ^ 25 * |a|)
    (el : |l - (a - h) * K| ≤ u * |(a - h) * K| + η)
    (eq : |q - (a * D + κ * (Real.arctan a - a))| ≤ |a| * (|D| / 2 ^ 51 + 1 / 2 ^ 64 + (a * a) ^ 4 / 3) + 1 / 2 ^ 199)
    (er : |r - (l + q)| ≤ u * |l + q| + η) :
    |h * K + r - Real.arctan a * κ| ≤ |Real.arctan a * κ| / 2 ^ 55 := by
  replace el := weaken_η el; replace er := weaken_η er
  have a0 : 0 < a := lt_of_lt_of_le (by positivity) h0
  rw [abs_of_pos a0] at hh eq
  have hs : a * a ≤ 1 / 63504 := (mul_le_mul h1 h1 a0.le (by norm_num)).trans (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_self_nonneg a) hs 4) a0.le
  have hup : Real.arctan a ≤ a := by
    have := Mathri.Real.abs_arctan_le a; rw [abs_of_pos a0] at this; exact (le_abs_self _).trans this
  have hlo : a * (63503 / 63504) ≤ Real.arctan a := by
    refine le_trans ?_ (Mathri.Real.div_one_add_sq_le_arctan a0.le)
    rw [le_div_iff₀ (by positivity), sq]
    have := mul_le_mul_of_nonneg_left hs a0.le
    linarith only [this, a0]
  have hc : |κ * (Real.arctan a - a)| ≤ 319 / 1000 * (a / 63504) :=
    pm (by rw [abs_of_nonneg (by linarith only [hκ0])]; exact hκ1)
      (by rw [abs_le]; constructor <;> linarith only [hup, hlo, a0])
  have hf : a * (3 / 10) ≤ Real.arctan a * κ := by
    have := mul_le_mul hlo hκ0 (by norm_num) (by linarith only [hlo, a0]); linarith only [this, a0]
  rw [abs_of_nonneg (a := Real.arctan a * κ) (by linarith only [hf, a0])]
  have b1 : |(a - h) * K| ≤ 1 / 2 ^ 25 * a * (319 / 1000) := pm hh (by rw [abs_of_nonneg hK0]; exact hK1)
  have b2 : |a * D| ≤ a * (1 / 2 ^ 28) := pm (abs_of_pos a0).le hD
  have b3 : |a * (K + D - κ)| ≤ a * (1 / 2 ^ 80) := pm (abs_of_pos a0).le hKD
  have eq' : |q - (a * D + κ * (Real.arctan a - a))| ≤ a * (1 / 2 ^ 62) := by
    have k := mul_le_mul_of_nonneg_left hD a0.le
    linarith only [eq, k, h4, h0]
  have bl : |l| ≤ a * (1 / 2 ^ 26) := by have := abs_le_of_sub el; linarith only [this, b1, h0]
  have bq : |q| ≤ a * (1 / 2 ^ 17) := by
    have k1 := abs_le_of_sub eq'
    have k2 := abs_add_le (a * D) (κ * (Real.arctan a - a))
    linarith only [k1, k2, b2, hc, a0]
  have blq := abs_add_le l q
  rw [show h * K + r - Real.arctan a * κ = (r - (l + q)) + (l - (a - h) * K) +
    (q - (a * D + κ * (Real.arctan a - a))) + a * (K + D - κ) by ring]
  have t := abs_add4 (r - (l + q)) (l - (a - h) * K) (q - (a * D + κ * (Real.arctan a - a))) (a * (K + D - κ))
  linarith only [t, er, el, eq', b1, b3, bl, bq, blq, hf, h0]

/-- **Below the table**. -/
private theorem small_spec {a : Binary64} (fa : Fin64 a) (h0 : 1 / 2 ^ 60 ≤ val a) (h1 : val a ≤ 1 / 252) :
    let y := hi26 a * d64 wIPn + ((a - hi26 a) * d64 wIPn +
      atanNQ (a / d64 wOne64) (d64 F64.P0.NoFma.AsinPoly.wD0))
    Fin64 y ∧ |val y - atanpiR (val a)| ≤ ulp (atanpiR (val a)) := by
  have a0 : 0 < val a := lt_of_lt_of_le (by positivity) h0
  have haa : |val a| = val a := abs_of_pos a0
  have hz1 : |val a| ≤ 1 / 127 := by rw [haa]; linarith only [h1]
  obtain ⟨fo, vo⟩ := F64.wOne64_spec
  obtain ⟨gz, vz⟩ := div_ok fa fo (by rw [vo]; norm_num) (by
    rw [vo, div_one]; exact hz1.trans (by norm_num))
  rw [vo, div_one, roundAt_of_onGrid (onGrid_val fa)] at vz
  generalize a / d64 wOne64 = z at *
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fK, vK, hKD, hD⟩ := kn_split
  obtain ⟨fD, -⟩ := F64.P0.NoFma.AsinPoly.d0_spec
  have bK : 0 ≤ val (d64 wIPn) ∧ val (d64 wIPn) ≤ 319 / 1000 := by rw [vK]; constructor <;> norm_num
  have bK' : |val (d64 wIPn)| ≤ 1 := by rw [abs_of_nonneg bK.1]; linarith only [bK.2]
  obtain ⟨fh, ⟨H, e, hH, hHb⟩, gd, hdl, hb, hl⟩ := hi26_spec fa (by rw [haa]; exact h0)
  generalize hi26 a = ah at *
  have bh : |val ah| ≤ 1 := hb.trans (hz1.trans (by norm_num))
  obtain ⟨fp, -, bp⟩ := rn_mul fh fK bh bK' (by norm_num)
  have vp : val (ah * d64 wIPn) = val ah * val (d64 wIPn) := mul_exact fp (head_exact vK hH hHb hl)
  obtain ⟨fd, vd⟩ := sub_ex fa fh gd (hdl.trans (by linarith only [hz1]))
  have bd : |val (a - ah)| ≤ 1 := by rw [vd]; exact hdl.trans (by linarith only [hz1])
  obtain ⟨fl, el, bl⟩ := rn_mul fd fK bd bK' (by norm_num)
  rw [vd] at el
  obtain ⟨fq, bq, eq⟩ := atanNQ_near gz (by rw [vz]; exact hz1) fD (hD.trans (by norm_num))
  rw [vz] at eq
  obtain ⟨fy, er, hy⟩ := last_sum fp fl fq (by
      rw [vp]; exact (pm bh bK').trans (by norm_num))
    (by
      have := abs_le_of_sub (weaken_η el)
      have k := pm hdl bK'
      linarith only [this, k, hz1]) bq
  refine ⟨fy, hy _ ?_⟩
  rw [atR, vp]
  exact small_real i0 i1 bK.1 bK.2 hKD hD h0 h1 hdl el eq er

/-- **The core** is within one ulp on `2^-60 ≤ a < 2^54`. -/
theorem atanN_ok : QuickCoreOK atanpiR 0x3c30000000000000#64 0x0720000000000000#64
    (atanN F64.CR.ZData.Th F64.CR.ZData.Tl) 0 := by
  intro a w fa ta hw0 hw1 va
  rw [zpow_zero, one_mul]
  have h0' : 0x3c30000000000000 ≤ w := hw0
  have h1' : w < 0x4350000000000000 := hw1
  have l1 : (0x3f70200000000000#64).toNat = 0x3f70200000000000 := rfl
  have l2 : (0x406fe00000000000#64).toNat = 0x406fe00000000000 := rfl
  unfold atanN
  dsimp only
  by_cases h : (bits64 a).toNat < (0x3f70200000000000#64).toNat
  · rw [ite_eq_left h]
    rw [l1, sp64_bits, ta] at h
    refine small_spec fa ?_ ?_ <;> rw [va]
    · refine le_trans (by unfold wordAbs; norm_num) (sp64_le (a := 0x3c30000000000000) (by norm_num) h0')
    · refine (wordAbs_lt (c := 0x3f70200000000000) (by omega) h).le.trans ?_
      unfold wordAbs; norm_num
  rw [ite_eq_right h]
  have h2 : 1 / 2 ^ 56 ≤ val a := by
    have h := h
    rw [l1, sp64_bits, ta] at h
    rw [va]
    refine le_trans ?_ (sp64_le (a := 0x3f70200000000000) (by norm_num) (not_lt.1 h))
    unfold wordAbs; norm_num
  unfold atanNW
  by_cases h1 : (bits64 a).toNat < (0x406fe00000000000#64).toNat
  · rw [ite_eq_left h1]
    exact table_spec fa h2 h h1
  · rw [ite_eq_right h1]
    rw [l2, sp64_bits, ta] at h1
    refine big_spec fa ?_ ?_ <;> rw [va]
    · refine le_trans (by unfold wordAbs; norm_num) (sp64_le (a := 0x406fe00000000000) (by norm_num) (not_lt.1 h1))
    · refine (sp64_lt (by omega) h1').le.trans ?_
      unfold wordAbs; norm_num

end Mathri.Atanpi
