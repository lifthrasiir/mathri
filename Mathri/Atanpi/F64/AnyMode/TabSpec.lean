/-
`Mathri.Atanpi.F64.AnyMode.atwF` is faithful in the directed modes (`atwF_spec`). On the table and beyond
it the pair `(h, l)` is within `2^-55` of `arctan(a)/π`, relative (`zq_real`, `zq_big` of
`Mathri.Atanpi.F64.P0.ZKerR`, which hold for the rounding of any mode), and `|l| ≤ h/4`, as
`Mathri.F64.fixDD` needs. Elsewhere `atwF` is `atqF`.
-/
module

public import Mathri.Atanpi.F64.AnyMode.TabFn
public import Mathri.Atanpi.Spec
public import Mathri.F64.Mode
import Mathri.Atanpi.F64.AnyMode.FlatSpec
import Mathri.Atanpi.F64.P0.ZKerR
import Mathri.Atanpi.F64.CR.ZKerF
import Mathri.Atanpi.F64.CR.ZKerR
import Mathri.Atanpi.F64.CR.ZTab
import Mathri.Atanpi.F64.MulReal
import Mathri.Atan.F64.XTab
import Mathri.Atan.F64.CoreW
import Mathri.Atan.F64.CR.XKerR
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.F64.Abs
import Mathri.F64.Sign
import Mathri.F64.ModeDD
import Mathri.F64.ModeDiv
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

private theorem K_near : |val (d64 wIPh) - 1 / Real.pi| ≤ 1 / 2 ^ 53 := by
  obtain ⟨-, -, -, h1, h2⟩ := ap64_K
  rw [show val (d64 wIPh) - 1 / Real.pi =
    (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) - val (d64 wIPl) by ring]
  have := abs_sub (val (d64 wIPh) + val (d64 wIPl) - 1 / Real.pi) (val (d64 wIPl))
  linarith only [this, h1, h2]

private theorem coef_le : |val (d64 F64.CR.ZData.wC3)| ≤ 1 ∧ |val (d64 F64.CR.ZData.wC5)| ≤ 1 := by
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨⟨-, h3⟩, ⟨-, h5⟩, -, -⟩ := ap64_coef
  constructor
  · have := abs_le_of_sub h3
    have k : |1 / Real.pi * (-1 / 3)| ≤ 319 / 1000 * (1 / 3) :=
      pm (by rw [abs_of_pos (by linarith only [i0])]; exact i1) (by norm_num [abs_le])
    linarith only [this, k]
  · have := abs_le_of_sub h5
    have k : |1 / Real.pi * (1 / 5)| ≤ 319 / 1000 * (1 / 5) :=
      pm (by rw [abs_of_pos (by linarith only [i0])]; exact i1) (by norm_num [abs_le])
    linarith only [this, k]

/-- `fma(z, Q(z²), l)`, as the real lemmas take it. -/
private theorem atw_poly (m : Mode) {z l : Binary64} (fz : Fin64 z) (fl : Fin64 l)
    (hz : |val z| ≤ 1 / 250) (hl : |val l| ≤ 1) :
    let r := ExecFloat.Binary.fma z (ExecFloat.Binary.fma (ExecFloat.Binary.mul z z m)
      (ExecFloat.Binary.fma (ExecFloat.Binary.mul z z m) (d64 F64.CR.ZData.wC5)
        (d64 F64.CR.ZData.wC3) m) (d64 wIPh) m) l m
    Fin64 r ∧ ∃ q : ℝ, |val z * q - 1 / Real.pi * Real.arctan (val z)| ≤ |val z| / 2 ^ 51 ∧
      |q| ≤ 1 / 3 ∧
      |val r - (val z * q + val l)| ≤ |val z * q + val l| / 2 ^ 52 + 1 / 2 ^ 200 := by
  intro r
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨⟨f3, h3⟩, ⟨f5, h5⟩, -, -⟩ := ap64_coef
  obtain ⟨fK, -, bK, -, -⟩ := ap64_K
  have hK := K_near
  obtain ⟨b3, b5⟩ := coef_le
  obtain ⟨fS, eS, bS⟩ := am_mulM m fz fz hz hz (by norm_num)
  obtain ⟨fa, ea, ba⟩ := am_fmaM m fS f5 f3 bS b5 b3 (by norm_num)
  obtain ⟨fQ, eQ, -⟩ := am_fmaM m fS fa fK bS ba bK (by norm_num)
  obtain ⟨hq, hqb⟩ := zq_poly i0 i1 hz h3 h5 hK (zq_dir eS) (zq_dir ea) (zq_dir eQ)
  obtain ⟨fr, er, -⟩ := am_fmaM m fz fQ fl hz hqb hl (by norm_num)
  exact ⟨fr, _, hq, hqb, zq_dir er⟩

/-- A quotient by a rounded denominator. -/
private theorem atw_div {N D d z : ℝ} (hD : 1 ≤ D) (hd : |d - D| ≤ |D| / 2 ^ 52 + 1 / 2 ^ 1000)
    (hz : |z - N / d| ≤ |N / d| / 2 ^ 52 + 1 / 2 ^ 1000) :
    |z - N / D| ≤ |N / D| / 2 ^ 50 + 1 / 2 ^ 200 := by
  have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
  have t2 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 200 := by norm_num
  have D0 : 0 < D := by linarith only [hD]
  rw [abs_of_pos D0] at hd
  have hd' : |d - D| ≤ D * (1 / 2 ^ 52 + 1 / 2 ^ 60) := by linarith only [hd, t1, hD]
  have d1 : D * (9 / 10) ≤ d := by
    have := (abs_le.1 hd').1
    linarith only [this, D0]
  have d0 : 0 < d := by linarith only [d1, D0]
  have e : N / d - N / D = N / D * ((D - d) / d) := by field_simp
  have q : |(D - d) / d| ≤ 6 / 5 / 2 ^ 52 := by
    rw [abs_div, abs_of_pos d0, div_le_iff₀ d0, abs_sub_comm]
    linarith only [hd', d1, D0]
  have k : |N / d - N / D| ≤ |N / D| * (6 / 5 / 2 ^ 52) := by
    rw [e, abs_mul]; exact mul_le_mul_of_nonneg_left q (abs_nonneg _)
  have s1 := abs_sub_abs_le_abs_sub (N / d) (N / D)
  have s2 := abs_sub_le z (N / d) (N / D)
  linarith only [s1, s2, k, hz, t2, abs_nonneg (N / D)]

private theorem big1000 : (1 : ℝ) ≤ 2 ^ (1000 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)

private theorem low1000 : (2 : ℝ) ^ (-1000 : ℤ) ≤ 1 / 2 ^ 100 := by
  rw [show (-1000 : ℤ) = -((1000 : ℕ) : ℤ) by norm_num, zpow_neg, zpow_natCast]
  norm_num

/-- The ending, for a pair within `2^-55` of `v`. -/
private theorem atw_end {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {h l : Binary64}
    {v : ℝ} (fh : Fin64 h) (fl : Fin64 l) (h0 : 1 / 2 ^ 100 ≤ val h) (h1 : val h ≤ 1)
    (hl : |val l| ≤ val h / 4) (v0 : 1 / 2 ^ 100 ≤ v) (e : |val h + val l - v| ≤ v / 2 ^ 55) :
    Fin64 (fixDD m h l) ∧ |val (fixDD m h l) - v| ≤ ulp v := by
  have hp : 0 < val h := lt_of_lt_of_le (by positivity) h0
  have vp : 0 < v := lt_of_lt_of_le (by positivity) v0
  refine fixDD_faithful hm fh fl ?_ ?_ ?_ ?_ ?_
  · rw [abs_of_pos hp]; exact low1000.trans h0
  · rw [abs_of_pos hp]; exact h1.trans big1000
  · rw [abs_of_pos hp]; exact hl
  · rw [abs_of_pos vp]; exact low1000.trans v0
  · rw [abs_of_pos vp]; linarith only [e, vp]

/-- **The table.** -/
private theorem atwT_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {a : Binary64}
    (fa : Fin64 a) (h0 : 1 / 2 ^ 56 ≤ val a) (hb : ¬ (bits64 a).toNat < wTay2)
    (hb1 : (bits64 a).toNat < wX255) :
    Fin64 (atwK m F64.CR.ZData.Th F64.CR.ZData.Tl a) ∧
      |val (atwK m F64.CR.ZData.Th F64.CR.ZData.Tl a) - atanpiR (val a)| ≤
        ulp (atanpiR (val a)) := by
  obtain ⟨k, hk, ft, htv, hidx, hQt, hg, ht0, ht1, hQ0, hq1⟩ := a64TWX_spec fa h0 hb hb1
  obtain ⟨fTh, fTl, -, hTl, hTab⟩ := piSlot_spec hk (F64.CR.ZData.slots hk)
  have eH : a64Tab F64.CR.ZData.Th ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.CR.ZData.Th.getD k 0).toNat := hidx _ F64.CR.ZData.lenH
  have eL : a64Tab F64.CR.ZData.Tl ((a64TW a - BitVec.ofNat 64 wT02) >>> 46) =
      d64 (F64.CR.ZData.Tl.getD k 0).toNat := hidx _ F64.CR.ZData.lenL
  unfold atwK atwL
  rw [ite_eq_left hb1]
  dsimp only
  rw [eH, eL]
  generalize d64 (F64.CR.ZData.Th.getD k 0).toNat = Th at *
  generalize d64 (F64.CR.ZData.Tl.getD k 0).toNat = Tl at *
  rw [← htv] at hQt hg ht0 ht1 hTab
  generalize d64 (a64TW a).toNat = t at *
  have hq : 0 < val a := by linarith only [hQ0]
  have htp : 0 < val t := by linarith only [ht0]
  obtain ⟨f1, v1⟩ := wOne64_spec
  have b1 : |val (d64 wOne64)| ≤ 1 := by rw [v1]; norm_num
  have bq : |val a| ≤ 255 := by rw [abs_of_pos hq]; exact hq1.le
  have bt : |val t| ≤ 256 := by rw [abs_of_pos htp]; exact ht1
  have big : (2 : ℝ) ^ 64 ≤ 2 ^ (1023 : ℤ) := by
    rw [show (2 : ℝ) ^ 64 = 2 ^ (64 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨fn, vn⟩ := subM_exact m fa ft
    (((abs_sub _ _).trans (add_le_add bq bt)).trans (le_trans (by norm_num) big)) hg
  obtain ⟨fd, ed, -⟩ := am_fmaM m fa ft f1 bq bt b1 (by norm_num)
  have at0 : 0 < val a * val t := mul_pos hq htp
  have D1 : 1 ≤ 1 + val a * val t := by linarith only [at0]
  rw [v1, add_comm (val a * val t) 1] at ed
  generalize ExecFloat.Binary.fma a t (d64 wOne64) m = d at *
  generalize ExecFloat.Binary.sub a t m = n at *
  have d1 : 1 / 2 ≤ val d := by
    have := (abs_le.1 ed).1
    rw [abs_of_pos (by linarith only [D1])] at this
    have t1 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 60 := by norm_num
    linarith only [this, D1, t1]
  have dp : 0 < val d := by linarith only [d1]
  have bn : |val n / val d| ≤ 4 := by
    rw [abs_div, abs_of_pos dp, div_le_iff₀ dp, vn]
    linarith only [hQt, hq1, d1]
  obtain ⟨fz, ez⟩ := divM_err m fn fd dp.ne' (bn.trans (le_trans (by norm_num) big))
  have hz := atw_div D1 ed (am_weaken ez)
  rw [vn] at hz
  generalize ExecFloat.Binary.div n d m = z at *
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨hTh0, hTh1, hz16, hz1, hA0, -⟩ := kp_pre i0 i1 hQ0 hQt hTab hTl hz
  have hz2 : |val z| ≤ 1 / 250 := by
    have := abs_le_of_sub hz
    linarith only [this, (kx_Hb hq hQt).2]
  have hTla : |val Tl| ≤ 1 / 2 ^ 52 := by linarith only [hTl, hTh1]
  obtain ⟨fr, q, hq2, hqb, er⟩ := atw_poly m fz fTl hz2 (hTla.trans (by norm_num))
  have hv := zq_real i0 i1 hQ0 hQt hTab hTla hz hq2 hqb er hz1
  have hR : atanpiR (val a) = Real.arctan (val a) * (1 / Real.pi) := by unfold atanpiR; ring
  have v0 : 1 / 2 ^ 100 ≤ Real.arctan (val a) * (1 / Real.pi) := by
    have := mul_le_mul hA0 i0 (by norm_num) (by linarith only [hA0])
    linarith only [this]
  rw [hR]
  refine atw_end hm fTh fr hTh0 hTh1 ?_ v0 hv
  have p := pm (le_refl |val z|) hqb
  have s := abs_add_le (val z * q) (val Tl)
  have := abs_le_of_sub er
  linarith only [p, s, this, hz16, hTl, hTh0]

private theorem half_val : Fin64 (d64 wHalf64) ∧ val (d64 wHalf64) = 1 / 2 :=
  of_decodes (w := wHalf64) (q := 1 / 2) (by decide +kernel) |>.imp id
    (fun h => by rw [h]; push_cast; ring)

/-- **Beyond the table.** -/
private theorem atwB_spec {m : Mode} (hm : m = .down ∨ m = .up ∨ m = .towardZero) {a : Binary64}
    (Th Tl : List (BitVec 64)) (fa : Fin64 a) (h0 : 255 ≤ val a)
    (hb1 : ¬ (bits64 a).toNat < wX255) :
    Fin64 (atwK m Th Tl a) ∧
      |val (atwK m Th Tl a) - atanpiR (val a)| ≤ ulp (atanpiR (val a)) := by
  unfold atwK atwL
  rw [ite_eq_right hb1]
  dsimp only
  have hq0 : 0 < val a := by linarith only [h0]
  have hM : Fin64 (d64 wMOneW) ∧ val (d64 wMOneW) = -1 :=
    of_decodes (w := wMOneW) (q := -1) (by decide +kernel) |>.imp id
      (fun h => by rw [h]; push_cast; ring)
  have hH : |-1 / val a| ≤ 1 / 255 := by
    rw [abs_div, abs_neg, abs_one, abs_of_pos hq0]
    exact one_div_le_one_div_of_le (by norm_num) h0
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  obtain ⟨fz, ez⟩ := divM_err m hM.1 fa hq0.ne' (by
    rw [hM.2]; exact hH.trans (le_trans (by norm_num) big))
  replace ez := zq_dir (am_weaken ez)
  rw [hM.2] at ez
  generalize ExecFloat.Binary.div (d64 wMOneW) a m = z at *
  have hz2 : |val z| ≤ 1 / 250 := by
    have := abs_le_of_sub ez
    linarith only [this, hH]
  obtain ⟨-, i0, i1⟩ := ip_close
  obtain ⟨fl, vl⟩ := sp64_zero64
  obtain ⟨fh, vh⟩ := half_val
  obtain ⟨fr, q, hq, hqb, er⟩ := atw_poly m fz fl hz2 (by rw [vl]; norm_num)
  rw [vl, add_zero] at er
  have p := pm (le_refl |val z|) hqb
  have kpi : 1 / Real.pi * (Real.pi / 2) = 1 / 2 := by have := Real.pi_pos; field_simp
  have hv := zq_big i0 i1 kpi h0 ez (X := val z * q) (by linarith only [hq])
    (by linarith only [p, abs_nonneg (val z)]) er
  have hR : atanpiR (val a) = Real.arctan (val a) * (1 / Real.pi) := by unfold atanpiR; ring
  have v0 : 1 / 2 ^ 100 ≤ Real.arctan (val a) * (1 / Real.pi) := by
    have h1 : Real.pi / 4 ≤ Real.arctan (val a) := by
      rw [← Real.arctan_one]; exact Real.arctan_strictMono.monotone (by linarith only [h0])
    have := mul_le_mul_of_nonneg_right h1 (by linarith only [i0] : 0 ≤ 1 / Real.pi)
    linarith only [this, kpi]
  rw [hR]
  refine atw_end hm fh fr (by rw [vh]; norm_num) (by rw [vh]; norm_num) ?_ v0 (by rw [vh]; exact hv)
  have := abs_le_of_sub er
  rw [vh]
  linarith only [this, p, hz2]

/-- **`atwF` is faithful** on the finite inputs, and keeps a zero. -/
theorem atwF_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) :
    Fin64 (atwF m x) ∧ |val (atwF m x) - atanpiR (val x)| ≤ F64.ulp (atanpiR (val x)) ∧
      (val x = 0 → atwF m x = x) := by
  unfold atwF
  split_ifs with a b
  · exact atqF_spec hm hx
  swap
  · exact atqF_spec hm hx
  have ea : d64 (absW x).toNat = ExecFloat.Binary.abs x := by rw [abs_eq_word, sp64_absW]
  have fa := abs_fin hx
  have va := val_abs hx
  have wa : (bits64 (ExecFloat.Binary.abs x)).toNat =
      (bits64 x &&& 0x7fffffffffffffff#64).toNat := by
    rw [sp64_bits, toNatBits_abs64]; exact (sp64_absW x).symm
  have lo : 1 / 2 ^ 9 ≤ val (ExecFloat.Binary.abs x) := by
    rw [val_eq_wordVal fa (by rw [← sp64_bits, wa]; unfold wIvBig at b; omega), ← sp64_bits, wa]
    refine le_trans (le_of_eq ?_) (wordVal_le (le_trans (show 0x3f60000000000000 ≤ wTay2 by decide)
      (not_lt.1 a)))
    unfold wordVal wordAbs; norm_num
  have core : Fin64 (atwK m F64.CR.ZData.Th F64.CR.ZData.Tl (ExecFloat.Binary.abs x)) ∧
      |val (atwK m F64.CR.ZData.Th F64.CR.ZData.Tl (ExecFloat.Binary.abs x)) -
        atanpiR (|val x|)| ≤ ulp (atanpiR (|val x|)) := by
    rw [← va]
    by_cases c : (bits64 (ExecFloat.Binary.abs x)).toNat < wX255
    · exact atwT_spec hm fa (le_trans (by norm_num) lo) (by rw [wa]; exact a) c
    · refine atwB_spec hm _ _ fa ?_ c
      rw [val_eq_wordVal fa (by rw [← sp64_bits, wa]; unfold wIvBig at b; omega), ← sp64_bits]
      refine le_trans (le_of_eq ?_) (wordVal_le (not_lt.1 c))
      unfold wX255 wordVal wordAbs; norm_num
  have nz : val x ≠ 0 := by
    intro h; rw [va, h, abs_zero] at lo; exact absurd lo (not_le.2 (by norm_num))
  obtain ⟨f, e⟩ := core
  unfold atwS
  rw [ea, sp64_sgn]
  split
  next hp =>
    rw [abs_of_nonneg ((val_word_sign x hx).1 hp)] at e
    exact ⟨f, e, fun z => absurd z nz⟩
  next hn =>
    refine ⟨neg_fin f, ?_, fun z => absurd z nz⟩
    have odd : atanpiR (-val x) = -atanpiR (val x) := by
      unfold atanpiR; rw [Real.arctan_neg, neg_div]
    rw [abs_of_nonpos ((val_word_sign x hx).2.1 (not_lt.1 hn)), odd, ulp_neg] at e
    rw [val_neg f, neg_sub_left, abs_neg]
    rwa [sub_neg_eq_add, add_comm] at e

end Mathri.Atanpi.F64.AnyMode
