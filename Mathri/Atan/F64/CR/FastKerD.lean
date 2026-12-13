/-
The denominator of the table branch of the binary64 `atan` fast-path core
(`Mathri.Atan.a64K2D`): `D = 1 + qh·t + ql·t` as `(dh, dl)` from the split product
`p + e ≈ qh·t` (`a64_prod_big`). `d0 = RN(1 + p)` lies in `[1, 2]`, so `1 - d0` is exact
(Sterbenz) and `(1 - d0) + p` is the rounding error of `1 + p`, exact; `m` adds `e` with a
rounding of `2^-76`; `dh = RN(d0 + m)`, `dh - d0` exact (Sterbenz) and `m - (dh - d0)` the
rounding error of `d0 + m`, exact; `dl` adds `ql·t`. In all, `dh + dl` is `1 + (qh + ql)·t`
within `2^-72`, with `|dl| ≤ 21·2^-54` (`a64K2D_spec`).
-/
module

import Mathri.Atan.F64.CR.FastKerP
import Mathri.Atan.F64.RedEFT
public import Mathri.Atan.F64.CR.Fast
import Mathri.F64.Err
import Mathri.F64.Exact

@[expose] public section

namespace Mathri.Atan

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

private theorem onGrid_two : OnGrid 2 := by simpa using onGrid_int 2 (by norm_num)

set_option maxHeartbeats 400000 in
/-- The denominator on the values of the split product. -/
private theorem a64K2D_core {qh ql t p e one d0 a1 a2 m dh a3 a4 a5 dl : Binary64} (fql : Fin64 ql)
    (ft : Fin64 t) (fp : Fin64 p) (fe : Fin64 e) (fone : Fin64 one) (vone : val one = 1)
    (hx0 : 129 / 32768 ≤ val qh) (hx1 : val qh ≤ 1) (hl : |val ql| ≤ val qh / 2 ^ 50)
    (ht0 : 1 / 256 ≤ val t) (ht1 : val t ≤ 1)
    (hp : |val qh * val t - val p| ≤ 1 / 2 ^ 23 * (|val qh| * |val t|))
    (he : |val e - (val qh * val t - val p)| ≤ 1 / 2 ^ 73 * (|val qh| * |val t|) + 1 / 2 ^ 190)
    (hpb : |val p| ≤ |val qh| * |val t|) (gd0 : d0 = one + p) (ga1 : a1 = one - d0)
    (ga2 : a2 = a1 + p) (gm : m = a2 + e) (gdh : dh = d0 + m) (ga3 : a3 = dh - d0)
    (ga4 : a4 = m - a3) (ga5 : a5 = ql * t) (gdl : dl = a4 + a5) :
    Fin64 dh ∧ Fin64 dl ∧ 1 - 1 / 2 ^ 20 ≤ val dh ∧ val dh ≤ 3 ∧ |val dl| ≤ 21 / 2 ^ 54 ∧
      |val dh + val dl - (1 + (val qh + val ql) * val t)| ≤ 1 / 2 ^ 72 := by
  have hxp : 0 < val qh := lt_of_lt_of_le (by norm_num) hx0
  have htp : 0 < val t := lt_of_lt_of_le (by norm_num) ht0
  rw [abs_of_pos hxp, abs_of_pos htp] at hp he hpb
  have hxt : val qh * val t ≤ 1 := by
    have := mul_le_mul hx1 ht1 htp.le (by norm_num); linarith only [this]
  have hxt0 : 0 < val qh * val t := mul_pos hxp htp
  have hp' := abs_le.1 hp
  have hP0 : 0 ≤ val p := by linarith only [hp'.2, hxt0]
  rw [abs_of_nonneg hP0] at hpb
  -- `d0 = RN(1 + p) ∈ [1, 2]`
  obtain ⟨fd0, vd0⟩ := add_ok fone fp (by
    rw [vone, abs_of_nonneg (by linarith only [hP0])]; linarith only [hpb, hxt])
  rw [← gd0] at fd0 vd0
  have hd01 : 1 ≤ val d0 := by rw [vd0, vone]; exact rn_ge onGrid_one (by linarith only [hP0])
  have hd02 : val d0 ≤ 2 := by
    rw [vd0, vone]; exact rn_le onGrid_two (by linarith only [hpb, hxt])
  -- `1 - d0` exact, `(1 - d0) + p` exact
  obtain ⟨fa1, va1⟩ := sub_sterb fone fd0 (by linarith only [vone, hd01])
    (by linarith only [vone, hd02]) (by rw [vone]; norm_num)
  rw [← ga1] at fa1 va1
  have hr := rn_err (val one + val p)
  rw [← vd0] at hr
  have hg : OnGrid (val a1 + val p) := by
    rw [va1, show val one - val d0 + val p = val one + val p - val d0 by ring, vd0]
    exact add_err_onGrid (onGrid_val fone) (onGrid_val fp)
  obtain ⟨fa2, va2⟩ := add_ex fa1 fp hg (by
    rw [va1, vone]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hd01, hd02, hP0, hpb, hxt])
  rw [← ga2] at fa2 va2
  rw [vone, abs_of_nonneg (show (0 : ℝ) ≤ 1 + val p by linarith only [hP0])] at hr
  have hr' : |val a2| ≤ 1 / 2 ^ 51 := by
    rw [va2, va1, vone, show 1 - val d0 + val p = -(val d0 - (1 + val p)) by ring, abs_neg]
    linarith only [hr, hpb, hxt]
  -- `m`
  have he' := abs_le.1 he
  have hE : |val e| ≤ 1 / 2 ^ 22 := abs_le.2 ⟨by linarith only [he'.1, hp'.1, hp'.2, hxt, hxt0],
    by linarith only [he'.2, hp'.1, hp'.2, hxt, hxt0]⟩
  obtain ⟨fm, vm⟩ := add_ok fa2 fe (by
    have := abs_add_le (val a2) (val e); linarith only [this, hr', hE])
  rw [← gm] at fm vm
  have hmr := rn_err (val a2 + val e)
  rw [← vm] at hmr
  have hae : |val a2 + val e| ≤ 1 / 2 ^ 51 + 1 / 2 ^ 22 :=
    (abs_add_le _ _).trans (by linarith only [hr', hE])
  have hm : |val m| ≤ 1 / 2 ^ 21 := by
    have := abs_le_of_sub hmr; linarith only [this, hae]
  -- `dh = RN(d0 + m)`
  have hm' := abs_le.1 hm
  obtain ⟨fdh, vdh⟩ := add_ok fd0 fm (by
    refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hd01, hd02, hm'.1, hm'.2])
  rw [← gdh] at fdh vdh
  have hdr := rn_err (val d0 + val m)
  rw [← vdh, abs_of_pos (show (0 : ℝ) < val d0 + val m by linarith only [hd01, hm'.1])] at hdr
  have hdr' := abs_le.1 hdr
  obtain ⟨fa3, va3⟩ := sub_sterb fdh fd0 (by linarith only [hdr'.2, hd01, hm'.2, hd02])
    (by linarith only [hdr'.1, hd01, hm'.1, hd02]) (by linarith only [hdr'.2, hd02, hm'.2])
  rw [← ga3] at fa3 va3
  have hg4 : OnGrid (val m - val a3) := by
    rw [va3, show val m - (val dh - val d0) = val d0 + val m - val dh by ring, vdh]
    exact add_err_onGrid (onGrid_val fd0) (onGrid_val fm)
  obtain ⟨fa4, va4⟩ := sub_ex fm fa3 hg4 (by
    rw [va3]; refine abs_le.2 ⟨?_, ?_⟩ <;> linarith only [hdr'.1, hdr'.2, hd01, hd02, hm'.1, hm'.2])
  rw [← ga4] at fa4 va4
  have ha4 : |val a4| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 72 := by
    rw [va4, va3, show val m - (val dh - val d0) = -(val dh - (val d0 + val m)) by ring, abs_neg]
    rw [abs_le]; constructor <;> linarith only [hdr'.1, hdr'.2, hd01, hd02, hm'.1, hm'.2]
  -- `ql·t`, `dl`
  have hla : |val ql| ≤ 1 / 2 ^ 50 := hl.trans (by linarith only [hx1])
  have hlt : |val ql * val t| ≤ val qh / 2 ^ 50 := by
    rw [abs_mul, abs_of_pos htp]
    have := mul_le_mul hl ht1 htp.le (by positivity); linarith only [this]
  obtain ⟨fa5, va5⟩ := mul_ok fql ft (by linarith only [hlt, hx1])
  rw [← ga5] at fa5 va5
  have h5 := rn_err (val ql * val t)
  rw [← va5] at h5
  have ha5 : |val a5| ≤ 1 / 2 ^ 50 + 1 / 2 ^ 100 := by
    have := abs_le_of_sub h5; linarith only [this, hlt, hx1]
  obtain ⟨fdl, vdl⟩ := add_ok fa4 fa5 (by
    have := abs_add_le (val a4) (val a5); linarith only [this, ha4, ha5])
  rw [← gdl] at fdl vdl
  have h6 := rn_err (val a4 + val a5)
  rw [← vdl] at h6
  have h45 : |val a4 + val a5| ≤ 1 / 2 ^ 52 + 1 / 2 ^ 72 + (1 / 2 ^ 50 + 1 / 2 ^ 100) :=
    (abs_add_le _ _).trans (by linarith only [ha4, ha5])
  refine ⟨fdh, fdl, by linarith only [hdr'.1, hd01, hm'.1, hae, hmr], by
    linarith only [hdr'.2, hd02, hm'.2], ?_, ?_⟩
  · have := abs_le_of_sub h6; linarith only [this, h45]
  · -- `dh + dl = d0 + m + a5 + err = 1 + p + e + a5 + errs`
    have e1 : val dh + val dl - (1 + (val qh + val ql) * val t) =
        (val dl - (val a4 + val a5)) + (val a5 - val ql * val t) +
        (val m - (val a2 + val e)) + (val e - (val qh * val t - val p)) := by
      rw [va4, va3, va2, va1, vone]; ring
    rw [e1]
    have k1 := abs_add_le ((val dl - (val a4 + val a5)) + (val a5 - val ql * val t) +
      (val m - (val a2 + val e))) (val e - (val qh * val t - val p))
    have k2 := abs_add_le ((val dl - (val a4 + val a5)) + (val a5 - val ql * val t))
      (val m - (val a2 + val e))
    have k3 := abs_add_le (val dl - (val a4 + val a5)) (val a5 - val ql * val t)
    linarith only [k1, k2, k3, h6, h45, h5, hlt, hx1, hmr, hae, he, hxt]

/-- **The denominator** `a64K2D qh ql t`. -/
theorem a64K2D_spec {qh ql t : Binary64} (fqh : Fin64 qh) (fql : Fin64 ql) (ft : Fin64 t)
    (hx0 : 129 / 32768 ≤ val qh) (hx1 : val qh ≤ 1) (hl : |val ql| ≤ val qh / 2 ^ 50)
    (ht0 : 1 / 256 ≤ val t) (ht1 : val t ≤ 1) :
    Fin64 (a64K2D qh ql t).1 ∧ Fin64 (a64K2D qh ql t).2 ∧ 1 - 1 / 2 ^ 20 ≤ val (a64K2D qh ql t).1 ∧
      val (a64K2D qh ql t).1 ≤ 3 ∧ |val (a64K2D qh ql t).2| ≤ 21 / 2 ^ 54 ∧
      |val (a64K2D qh ql t).1 + val (a64K2D qh ql t).2 - (1 + (val qh + val ql) * val t)| ≤
        1 / 2 ^ 72 := by
  have hxp : 0 < val qh := lt_of_lt_of_le (by norm_num) hx0
  have htp : 0 < val t := lt_of_lt_of_le (by norm_num) ht0
  obtain ⟨fp, fe, hp, he, hpb⟩ := a64_prod_big fqh ft
    (by rw [abs_of_pos hxp]; linarith only [hx0]) (by rw [abs_of_pos hxp]; linarith only [hx1])
    (Or.inr (by rw [abs_of_pos htp]; linarith only [ht0])) (by rw [abs_of_pos htp]; linarith only [ht1])
  obtain ⟨fone, vone⟩ := wOne64_spec
  unfold a64K2D a64Prod
  dsimp only
  exact a64K2D_core fql ft fp fe fone vone hx0 hx1 hl ht0 ht1 hp he hpb rfl rfl rfl rfl rfl rfl rfl
    rfl rfl

end Mathri.Atan
