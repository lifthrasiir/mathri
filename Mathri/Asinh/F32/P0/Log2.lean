/-
The binary64 `log2` kernel with FMA in any rounding mode (`l64fKerM`): the FMA-free kernel
`Mathri.Asinh.l64nKerM` (the same reduction, tables and sums) with the polynomial and `lo` of
`Mathri.Asinh.bodyCoreFmaM`. On a normal `x ≥ 1`, `h + l` is within `2^-47` of `log2 x`,
absolutely, and exactly `0` at `x = 1` (`l64fKerM_spec`, as `l64nKerM_spec` has it without FMA).
-/
module

import Mathri.Asinh.F32.P0.Body
public import Mathri.Asinh.F32.AnyMode.Fn
import Mathri.Log2.F64.Spec

@[expose] public section

namespace Mathri.Asinh

open Mathri.F64 Mathri.Log2 Mathri.NoFma FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- The body with FMA in the mode `m`: `(h, l)`. -/
def l64fBodyM (m : Mode) (W : L64Words) (z r s0 ll : Binary64) : Binary64 × Binary64 :=
  let wh := (l64nRedM m z r).1
  let zl := (l64nRedM m z r).2
  let w1 := hi wh 27
  let th := mul64M m w1 (F64.d64 (wC1a W))
  let t1 := mul64M m (sub64M m wh w1) (F64.d64 (wC1a W))
  let w2 := mul64M m wh wh
  let q := fma64M m w2 (fma64M m w2 (fma64M m wh (F64.d64 W.wC7) (F64.d64 W.wC6))
      (fma64M m wh (F64.d64 W.wC5) (F64.d64 W.wC4)))
    (fma64M m wh (F64.d64 W.wC3) (F64.d64 W.wC2h))
  let lo := fma64M m (mul64M m wh (add64M m wh (add64M m zl zl))) q
    (fma64M m wh (F64.d64 (wC1b W)) (mul64M m zl (F64.d64 W.wC1h)))
  let h := add64M m s0 th
  let e := add64M m (sub64M m s0 h) th
  (h, add64M m (add64M m (add64M m e t1) lo) ll)

/-- The kernel with FMA in the mode `m`. -/
abbrev l64fKerM (m : Mode) (W : L64Words) : Binary64 → Binary64 → Binary64 × Binary64 :=
  l64KerBM m (l64fBodyM m W) W

set_option maxRecDepth 8000 in
/-- A word below `2^53` converts exactly in every mode. -/
private theorem cvtM_small (m : Mode) {a : BitVec 64} (h : a.toNat < 2 ^ 53) :
    Fin64 (cvt64M m a) ∧ val (cvt64M m a) = a.toNat := by
  have hn : a.toInt = (a.toNat : ℤ) := BitVec.toInt_eq_toNat_of_lt (by omega)
  set d : FloatLib.Numerics.Dyadic :=
    { negative := decide (a.toInt < 0), significand := a.toInt.natAbs, exponent := 0 } with hdd
  have hd : d.toReal = (a.toNat : ℝ) := by rw [hdd, hn]; simp [FloatLib.Numerics.Dyadic.toReal]
  have hb : |d.toReal| ≤ (Model.posMaxFinite fmt).toReal := by
    rw [hd, posMax_eq, abs_of_nonneg (by positivity)]
    have : (a.toNat : ℝ) < 2 ^ 53 := by exact_mod_cast h
    have : (2 : ℝ) ^ 53 ≤ 9007199254740991 * 2 ^ (971 : ℤ) := by norm_num
    linarith
  obtain ⟨h1, h2⟩ := Model.Internal.Directed.roundDyadic_finite_roundAt fmt fmt_ieee m d hb
  have hg : OnGrid (a.toNat : ℝ) := by
    have := onGrid_int (a.toNat : ℤ) (by rw [abs_lt]; constructor <;> omega); exact_mod_cast this
  have e : cvt64M m a =
      ExecFloat.Binary.ofModel (Model.Internal.Directed.roundDyadic fmt m d) := rfl
  refine ⟨?_, ?_⟩
  · rw [e]; unfold Fin64
    exact (congrArg Model.isFinite (ExecFloat.Binary.toModel_ofModel _)).trans h1
  · rw [e]; unfold val
    exact (ExecFloat.Binary.toReal_ofModel _).trans (h2.trans (by rw [hd, roundAtM_of_onGrid m hg]))

set_option maxRecDepth 8000 in
/-- **The body with FMA in any mode** from the instance's coefficients. -/
private theorem l64fBodyM_spec (m : Mode) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    {z r s0 ll : Binary64} (fz : Fin64 z) (fr : Fin64 r) (fs0 : Fin64 s0) (fll : Fin64 ll)
    (hz7 : 7 / 10 ≤ val z) (hz15 : val z ≤ 3 / 2) (hr0 : 0 < val r)
    (hnr : ∃ n : ℤ, val r = n / 2 ^ 28) (hwb : |val z * val r - 1| ≤ 1 / 256)
    (hsb : |val s0| ≤ 1100) (hll : |val ll| ≤ 1 / 2 ^ 43) :
    Fin64 (l64fBodyM m W z r s0 ll).1 ∧ Fin64 (l64fBodyM m W z r s0 ll).2 ∧
      |val (l64fBodyM m W z r s0 ll).1 + val (l64fBodyM m W z r s0 ll).2 -
        (val s0 + val ll + Real.logb 2 (val z * val r))| ≤ 1 / 2 ^ 48 ∧
      |val (l64fBodyM m W z r s0 ll).1 - val s0| ≤ 1 / 64 ∧
      |val (l64fBodyM m W z r s0 ll).2| ≤ 1 / 64 ∧
      (val z = 1 → val r = 1 →
        val (l64fBodyM m W z r s0 ll).1 = val s0 ∧ val (l64fBodyM m W z r s0 ll).2 = val ll) := by
  obtain ⟨hc1h0, hc1h, hc1l, -, hc2h, -, hc3, hc4, hc5, hc6, hc7, -, -⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d1h, d1l⟩, d2h⟩, -⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, -⟩, -⟩ := hdec
  obtain ⟨f1h, v1h⟩ := F64.of_decodes d1h
  obtain ⟨f1l, v1l⟩ := F64.of_decodes d1l
  obtain ⟨f2h, v2h⟩ := F64.of_decodes d2h
  obtain ⟨f3, v3⟩ := F64.of_decodes d3
  obtain ⟨f4, v4⟩ := F64.of_decodes d4
  obtain ⟨f5, v5⟩ := F64.of_decodes d5
  obtain ⟨f6, v6⟩ := F64.of_decodes d6
  obtain ⟨f7, v7⟩ := F64.of_decodes d7
  have r1h0 : (1 : ℝ) ≤ c1h := by exact_mod_cast hc1h0
  have r1h : (c1h : ℝ) ≤ 1443 / 1000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1h; push_cast at this; exact this
  have r1l := cast_abs_le' hc1l
  have r2h := cast_abs_le' hc2h
  have r3 := cast_abs_le' hc3
  have r4 := cast_abs_le' hc4
  have r5 := cast_abs_le' hc5
  have r6 := cast_abs_le' hc6
  have r7 := cast_abs_le' hc7
  push_cast at r1l r2h r3 r4 r5 r6 r7
  have b1h : |val (d64 W.wC1h)| ≤ 1443 / 1000 := by
    rw [v1h, abs_of_pos (by linarith only [r1h0])]; exact r1h
  have b1l : |val (d64 W.wC1l)| ≤ 1 / 2 ^ 54 := by rw [v1l]; exact r1l
  have b2h : |val (d64 W.wC2h)| ≤ 3 / 4 := by rw [v2h]; exact r2h
  have b3 : |val (d64 W.wC3)| ≤ 1 / 2 := by rw [v3]; exact r3
  have b4 : |val (d64 W.wC4)| ≤ 1 / 2 := by rw [v4]; exact r4
  have b5 : |val (d64 W.wC5)| ≤ 1 / 2 := by rw [v5]; exact r5
  have b6 : |val (d64 W.wC6)| ≤ 1 / 2 := by rw [v6]; exact r6
  have b7 : |val (d64 W.wC7)| ≤ 1 / 2 := by rw [v7]; exact r7
  obtain ⟨fc1, -, hc1lo, hc1hi', fcl', rcl, bcl, hK⟩ :=
    l64n_c1 (W := W) f1h f1l (by rw [v1h]; exact r1h0) (by rw [v1h]; exact r1h) b1l
  obtain ⟨fwh, fzl, hwh, hzl, hwh0, h11⟩ := l64nRedM_spec m fz fr hz7 hz15 hr0 hnr hwb
  have hA := l64Approx7 (cs := [c1h + c1l, c2h, c3, c4, c5, c6, c7]) rfl hP hwb
  simp only [List.map_cons, List.map_nil, hornR, Rat.cast_add, mul_zero, add_zero] at hA
  rw [← v1h, ← v1l, ← v2h, ← v3, ← v4, ← v5, ← v6, ← v7] at hA
  rw [show val z * val r = 1 + (val z * val r - 1) by ring]
  simp only [l64fBodyM, add64M, sub64M, mul64M]
  obtain ⟨E1, E2, E3, E4, E5, E6⟩ := bodyCoreFmaM m fwh fzl fc1 fcl' f1h f2h f3 f4 f5 f6 f7 fs0 fll
    hwb hwh hzl hwh0 hc1lo hc1hi' bcl rcl hK b1h b1l b2h b3 b4 b5 b6 b7 hsb hll hA
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact ⟨E1, E2, E3, E4, E5, fun hz hr => E6 (h11 hz hr).1 (h11 hz hr).2⟩

set_option maxRecDepth 8000 in
/-- **The kernel with FMA in any mode** on a finite `x ≥ 1`, with `a = 1024`: `h + l` within
`2^-47` of
`log2 x`, and `0` at `x = 1`. -/
theorem l64fKerM_spec (m : Mode) {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    (hP : l64PolyOK7 [c1h + c1l, c2h, c3, c4, c5, c6, c7] = true)
    {x : Binary64} (hx : Fin64 x) (h1 : 1 ≤ val x) :
    Fin64 (l64fKerM m W x (d64 w1024)).1 ∧ Fin64 (l64fKerM m W x (d64 w1024)).2 ∧
      |val (l64fKerM m W x (d64 w1024)).1 + val (l64fKerM m W x (d64 w1024)).2 -
        Real.logb 2 (val x)| ≤ 1 / 2 ^ 47 ∧
      |val (l64fKerM m W x (d64 w1024)).1| ≤ Real.logb 2 (val x) + 2 ∧
      |val (l64fKerM m W x (d64 w1024)).2| ≤ 1 / 64 ∧
      (val x = 1 → val (l64fKerM m W x (d64 w1024)).1 = 0 ∧
        val (l64fKerM m W x (d64 w1024)).2 = 0) := by
  have hlo : (2 : ℝ) ^ (-1022 : ℤ) ≤ val x := le_trans (by norm_num) h1
  obtain ⟨q, j, zw, hq2, hq3, hj, hz1, hz2, hkk, hjj, hzw, hzx⟩ := l64_red hx hlo
  obtain ⟨hRl, hLhl, hLll, hT⟩ := l2TabP_spec hI.tab
  obtain ⟨r, lh, ll, fR, vR, fLh, vLh, fLl, vLl, hE⟩ := hT j hj
  obtain ⟨zl7, zh141, hr0, hr1, ⟨nr, hnr⟩, ⟨nl, hnl⟩, hlh, hll, hwb, hlam, hone, hother⟩ :=
    l2EntryG_spec hE
  push_cast at hll hlam
  obtain ⟨fa, va⟩ := F64.of_decodes (w := w1024) (q := 1024) (by decide +kernel)
  push_cast at va
  have hTab : ∀ T : List (BitVec 64), T.length = 128 →
      l64Tab T ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 45) =
        ExecFloat.Binary.ofNatBits (T.getD j 0).toNat := by
    intro T hTl; unfold l64Tab; rw [hTl, hjj]
  unfold l64fKerM l64KerBM
  rw [hTab _ hRl, hTab _ hLhl, hTab _ hLll, hzw]
  -- `z`
  have hzwlo : 2 ^ 52 ≤ zw := by unfold wOff at hz1; omega
  have hzwhi : zw < 2 ^ 62 := by unfold wOff at hz2; omega
  obtain ⟨fZ, vZ⟩ := f64_word hzwlo hzwhi
  set z := wordAbs zw with hzd
  have hzlo : (zLo j : ℝ) ≤ z := by
    unfold zLo; rw [← wordAbs_eq]
    rcases Nat.lt_or_ge (wOff + j * 2 ^ 45) zw with h | h
    · exact (wordAbs_lt (by unfold wOff; omega) h).le
    · rw [hzd, show zw = wOff + j * 2 ^ 45 by omega]
  have hzhi : z ≤ (zHi j : ℝ) := by
    unfold zHi; rw [← wordAbs_eq]; exact (wordAbs_lt hzwlo hz2).le
  have hz7 : (7 : ℝ) / 10 ≤ z := zl7.trans hzlo
  have hz0 : (0 : ℝ) < z := by linarith only [hz7]
  -- `s0 = k - 1024 + Lh`, exact in every mode
  have hkn : ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52).toNat < 2 ^ 53 := by
    omega
  obtain ⟨fkd, vkd⟩ := cvtM_small m hkn
  rw [hkk] at vkd
  have hkb : |(((q : ℤ) - 1024 : ℤ) : ℝ)| ≤ 1074 := by
    rw [← Int.cast_abs]
    have : |(q : ℤ) - 1024| ≤ 1074 := by rw [abs_le]; constructor <;> omega
    exact_mod_cast this
  have hKe : (q : ℝ) - 1024 = (((q : ℤ) - 1024 : ℤ) : ℝ) := by push_cast; ring
  obtain ⟨fkf, hkv⟩ := subE m fkd fa (by rw [vkd, va, hKe]; exact hkb.trans (by norm_num)) (by
    rw [vkd, va, hKe]; exact onGrid_int _ (by rw [abs_lt]; constructor <;> omega))
  rw [vkd, va, hKe] at hkv
  set Kr : ℝ := (((q : ℤ) - 1024 : ℤ) : ℝ) with hKr
  obtain ⟨hs0f, hs0v⟩ := l2_s0 fkf hkv (K := 1074) (G := 42) hkb (by norm_num) fLh vLh hlh hnl
  have gs0 : OnGrid (Kr + lh) := by rw [← hs0v]; exact onGrid_val hs0f
  obtain ⟨fs0, vs0⟩ := addE m fkf fLh (by
    rw [hkv, vLh]; have := abs_add_le Kr (lh : ℝ); linarith only [this, hkb, hlh]) (by
    rw [hkv, vLh]; exact gs0)
  rw [hkv, vLh] at vs0
  have hs0b : |val (ExecFloat.Binary.add (ExecFloat.Binary.sub (cvt64M m
      ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) + wAdd) >>> 52)) (d64 w1024) m)
      (ExecFloat.Binary.ofNatBits (W.Lh.getD j 0).toNat) m)| ≤ 1100 := by
    rw [vs0]; have := abs_add_le Kr (lh : ℝ); linarith only [this, hkb, hlh]
  -- the body
  have hwb' := hwb z hzlo hzhi
  obtain ⟨fh, fl, E1, E2, E3, Ez⟩ := l64fBodyM_spec m hI hP fZ fR fs0 fLl
    (by rw [vZ]; exact hz7) (by rw [vZ]; linarith only [hzhi.trans zh141])
    (by rw [vR]; exact_mod_cast hr0) ⟨nr, by rw [vR]; exact hnr⟩
    (by rw [vZ, vR]; exact hwb') hs0b (by rw [vLl]; exact hll)
  simp only [add64M, sub64M] at E1 E2 E3 Ez fh fl ⊢
  rw [vZ, vR, vLl, vs0] at E1 Ez
  rw [vs0] at E2
  refine ⟨fh, fl, ?_, ?_, E3, ?_⟩
  · -- `log2 x = k + λ + log2 (z·R)`
    have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
    have hdec := l2_decomp hz0 hr0' hzx (w := z * r - 1) rfl
    rw [show 1 + (z * r - 1) = z * r by ring] at hdec
    rw [hdec]
    have key : ∀ a b : ℝ, |a + b - (Kr + lh + ll + Real.logb 2 (z * r))| ≤ 1 / 2 ^ 48 →
        |a + b - (Kr + -Real.log r / Real.log 2 + Real.logb 2 (z * r))| ≤ 1 / 2 ^ 47 := by
      intro a b h
      have k := abs_add_le (a + b - (Kr + lh + ll + Real.logb 2 (z * r)))
        ((lh : ℝ) + ll - (-Real.log r / Real.log 2))
      rw [show a + b - (Kr + lh + ll + Real.logb 2 (z * r)) + (lh + ll - (-Real.log r / Real.log 2))
        = a + b - (Kr + -Real.log r / Real.log 2 + Real.logb 2 (z * r)) by ring] at k
      linarith only [k, h, hlam]
    exact key _ _ E1
  · have hr0' : (0 : ℝ) < r := by exact_mod_cast hr0
    have hdec := l2_decomp hz0 hr0' hzx (w := z * r - 1) rfl
    rw [show 1 + (z * r - 1) = z * r by ring] at hdec
    have hell := Mathri.Real.abs_logb2_one_add_le hwb'
    rw [show 1 + (z * r - 1) = z * r by ring] at hell
    have hY0 : 0 ≤ Real.logb 2 (val x) := Real.logb_nonneg (by norm_num) h1
    have hlh' := abs_le.1 hlh
    have hll' := abs_le.1 hll
    have hlam' := abs_le.1 hlam
    have hell' := abs_le.1 hell
    have hwb'' := abs_le.1 hwb'
    have E2' := abs_le.1 E2
    rw [abs_le]
    constructor <;> linarith only [hdec, hY0, hlh'.1, hlh'.2, hll'.1, hll'.2, hlam'.1, hlam'.2,
      hell'.1, hell'.2, hwb', E2'.1, E2'.2]
  · intro hx1
    have hk0 := l2_k0 hzx hz7 (hzhi.trans zh141) (by rw [hx1, sub_self, abs_zero]; norm_num)
    have hK0 : Kr = 0 := by rw [hKr, hk0]; simp
    have hz1 : z = 1 := by
      have := hzx; rw [hk0, zpow_zero, mul_one, hx1] at this; exact this
    have hjo : j = iOne := by
      by_contra hjo
      have := (hother hjo z hzlo hzhi).2
      rw [hz1, sub_self, abs_zero] at this; norm_num at this
    obtain ⟨hr1', hlh0, hll0⟩ := hone hjo
    have := Ez hz1 (by rw [hr1']; norm_num)
    rw [this.1, this.2, hK0, hlh0, hll0]
    norm_num

end Mathri.Asinh
