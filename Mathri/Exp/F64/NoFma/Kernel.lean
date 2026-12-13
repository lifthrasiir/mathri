/-
The kernel of the binary64 `exp` without FMA (`Mathri.Exp.efnKer64`): `efKer64` with

* the reduction of `Mathri.Exp.F64.NoFma.Red` (`ef64n_red`), within `2^-67 + 2^-72`;
* the table product of `exp2` without FMA (`Mathri.Exp2.e64nTT`), within `2^-70`;
* `m = tz + RN(tz·q)` in place of `fma(tz, q, tz)`: `tz·q` is below `2^-26`, so its rounding adds
  under `2^-79` (`ef64nFl`).

`ef64Main_real` takes all three, and the kernel keeps the bound `44·2^-69` (`efnKer64_spec`).
-/
module

public import Mathri.Exp.F64.Kernel
public import Mathri.Exp.F64.NoFma.Red
import Mathri.Exp.F64.Err
import Mathri.Exp2.F64.Err
public import Mathri.Exp2.F64.NoFma.Kernel

@[expose] public section

namespace Mathri.Exp

open Mathri.F64 Mathri.Exp2 Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The kernel without FMA: `(th, fl, sb)`. -/
def efnKer64 (En : E64enWords) (x : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let s := x * d64 En.E.wInv + d64 wSH52
  let z := efnZ En x
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t := e64nTT (tabF En.E.W.T0h (sb >>> 6)) (tabF En.E.W.T0l (sb >>> 6)) (tabF En.E.W.T1h sb)
    (tabF En.E.W.T1l sb)
  let q := z * (d64 En.E.wC2 + z * (d64 En.E.wC3 + z * d64 En.E.wC4))
  let tz := t.1 * z
  (t.1, (tz + tz * q) + t.2, sb)

set_option maxHeartbeats 1000000 in
/-- The last operations without FMA: `tz = th·z`, `m = tz + RN(tz·q)`, `fl = m + tl`, and the
kernel's error. -/
private theorem ef64nFl {th tl z q : Binary64} {T sex Ez : ℝ} (fth : Fin64 th) (ftl : Fin64 tl)
    (fz : Fin64 z) (fq : Fin64 q) (h1 : 1 ≤ val th) (h2 : val th ≤ 2)
    (htl : |val tl| ≤ (1 + 2 * val th) / 2 ^ 53 + 1 / 2 ^ 100)
    (hH : |val th + val tl - T| ≤ 1 / 2 ^ 70) (hz : |val z| ≤ 7 / 81920)
    (hss : |val q - sex| ≤ 1 / 2 ^ 66) (hsa : |sex| ≤ 1 / 20000)
    (hE : |val z * (1 + sex) - Ez| ≤ 3 / 2 ^ 68) :
    Fin64 ((th * z + th * z * q) + tl) ∧
      |val th + val ((th * z + th * z * q) + tl) - T * (1 + Ez)| ≤ 44 / 2 ^ 69 * (T * (1 + Ez)) ∧
      |val ((th * z + th * z * q) + tl)| ≤ T * (1 + Ez) / 2 ^ 12 := by
  have htha : |val th| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < val th by linarith only [h1])]; exact h2
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  have hqa : |val q| ≤ 1 / 19999 := by
    have := abs_le_of_sub hss; linarith only [this, hsa]
  have htla : |val tl| ≤ 1 := by linarith only [htl, h2]
  obtain ⟨g1, e1, -⟩ := rn_mul fth fz htha hz1 (by norm_num)
  have hthz : |val th * val z| ≤ 2 * (7 / 81920) := pm htha hz
  have e1' : |val (th * z) - val th * val z| ≤ 1 / 2 ^ 66 + 1 / 2 ^ 200 := by
    rw [mul_val g1]; exact rnd_m12 (hthz.trans (by norm_num))
  have htz : |val (th * z)| ≤ 7 / 40000 := by
    have := abs_le_of_sub e1'; linarith only [this, hthz]
  -- w = RN(tz·q)
  obtain ⟨gw, ew, -⟩ := rn_mul g1 fq htz hqa (by norm_num)
  have htzq : |val (th * z) * val q| ≤ 7 / 40000 * (1 / 19999) := pm htz hqa
  have ew' : |val (th * z * q) - val (th * z) * val q| ≤ 1 / 2 ^ 79 := by
    have h1' : u * |val (th * z) * val q| ≤ u * (7 / 40000 * (1 / 19999)) :=
      mul_le_mul_of_nonneg_left htzq (by rw [u_val]; norm_num)
    rw [u_val] at ew h1'
    linarith only [ew, h1', η_le]
  have hwa : |val (th * z * q)| ≤ 1 := by
    have := abs_le_of_sub ew'; linarith only [this, htzq]
  -- m = RN(tz + w)
  obtain ⟨gm, em, -⟩ := rn_add g1 gw (htz.trans (show (7 : ℝ) / 40000 ≤ 1 by norm_num)) hwa
    (by norm_num)
  have ed : |val (th * z) + val (th * z * q) - val (th * z) * (1 + val q)| ≤ 1 / 2 ^ 79 := by
    rw [show val (th * z) + val (th * z * q) - val (th * z) * (1 + val q) =
      val (th * z * q) - val (th * z) * val q by ring]; exact ew'
  have eC : |val (th * z + th * z * q) - val (th * z) * (1 + val q)| ≤
      1 / 9007199254740992 * |val (th * z) * (1 + val q)| + 1 / 2 ^ 78 := by
    have a := abs_le_of_sub ed
    have := abs_sub_le (val (th * z + th * z * q)) (val (th * z) + val (th * z * q))
      (val (th * z) * (1 + val q))
    rw [u_val] at em
    linarith only [this, em, a, ed, η_le]
  have eC' : |val (th * z) * (1 + val q)| ≤ 1 / 8192 - 1 / 2 ^ 70 →
      |val (th * z + th * z * q) - val (th * z) * (1 + val q)| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 78 := by
    intro h
    have a := abs_le_of_sub ed
    have hr := rnd_m13 (show |val (th * z) + val (th * z * q)| ≤ 1 / 8192 by linarith only [a, h])
    rw [← add_val gm] at hr
    have := abs_sub_le (val (th * z + th * z * q)) (val (th * z) + val (th * z * q))
      (val (th * z) * (1 + val q))
    linarith only [this, hr, ed]
  have hma : |val (th * z + th * z * q)| ≤ 1 := by
    have := abs_le_of_sub eC
    have h3 : |val (th * z) * (1 + val q)| ≤ 7 / 40000 * 2 := pm htz ((abs_add_le _ _).trans (by
      rw [abs_one]; linarith only [hqa]))
    linarith only [this, h3]
  obtain ⟨g3, e3, -⟩ := rn_add gm ftl hma htla (by norm_num)
  have e3' : |val (th * z + th * z * q) + val tl| ≤ 1 / 8192 →
      |val ((th * z + th * z * q) + tl) - (val (th * z + th * z * q) + val tl)| ≤
        1 / 2 ^ 67 + 1 / 2 ^ 200 :=
    fun h => by rw [add_val g3]; exact rnd_m13 h
  obtain ⟨r1, r2⟩ := ef64Main_real h1 htl hH hz hss hsa hE (weaken_η e1) e1' eC eC'
    (weaken_η e3) e3'
  exact ⟨g3, r1, r2⟩

set_option maxHeartbeats 1000000 in
/-- **The kernel without FMA** keeps the promise of `exp2`'s kernels on `x/log 2`. -/
theorem efnKer64_spec {En : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hI : Ef64Inst En.E inv M l2l c3 c4) (hN : Ef64nRedInst En N l2ln) {x : Binary64}
    (hx : Fin64 x) (hlo : -1075 * Real.log 2 < val x) (hhi : val x < 1024 * Real.log 2) :
    E64KerOK (val x / Real.log 2) (efnKer64 En x) := by
  obtain ⟨a1, a2, a3, a4, hB⟩ := hI.base
  obtain ⟨k, hk1, hk2, hka, hkdf, hkdv, hzt, hbig, hkY, hmod⟩ := ef64_k hI.red hx hlo hhi
  obtain ⟨hzf, hzz⟩ := ef64n_z hN hx hkdf hkdv hka hzt hbig
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (x * d64 En.E.wInv + d64 wSH52)) k hk1 hk2 hmod
  obtain ⟨hl0, hl1, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨hl0', hl1', -⟩ := e64Tab_spec (by norm_num) hB.tab1
  set z := efnZ En x with hzd
  replace hzf : Fin64 z := hzf
  replace hzz : |val z - (val x - k * Real.log 2 / 4096)| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 72 := hzz
  set sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x * d64 En.E.wInv + d64 wSH52))
    with hsbd
  have t0 : tabF En.E.W.T0h (sb >>> 6) = tabW En.E.W.T0h i0 := by unfold tabF; rw [hl0, hx0]
  have t0' : tabF En.E.W.T0l (sb >>> 6) = tabW En.E.W.T0l i0 := by unfold tabF; rw [hl1, hx0]
  have t1 : tabF En.E.W.T1h sb = tabW En.E.W.T1h i1 := by unfold tabF; rw [hl0', hx1]
  have t1' : tabF En.E.W.T1l sb = tabW En.E.W.T1l i1 := by unfold tabF; rw [hl1', hx1]
  set t := e64nTT (tabW En.E.W.T0h i0) (tabW En.E.W.T0l i0) (tabW En.E.W.T1h i1)
    (tabW En.E.W.T1l i1) with htd
  set q := z * (d64 En.E.wC2 + z * (d64 En.E.wC3 + z * d64 En.E.wC4)) with hqd
  have hK : efnKer64 En x = (t.1, (t.1 * z + t.1 * z * q) + t.2, sb) := by
    simp only [efnKer64]; rw [t0, t0', t1, t1']
  rw [hK]
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ := e64nTab_prod hB hi0 hi1
  set zt := val x - k * Real.log 2 / 4096 with hztd
  have hz : |val z| ≤ 7 / 81920 := by
    have := abs_le_of_sub hzz; linarith only [this, hzt]
  have hzt' : |zt| ≤ 1 / 8192 := by linarith only [hzt]
  obtain ⟨fq, hss, hsa, hE⟩ := ef64Poly hI.dec hI.c3 hI.c4 hzf hz hzz hzt'
  obtain ⟨ffl, hfl, hfla⟩ := ef64nFl fth ftl hzf fq h1 h2 htl hH hz hss hsa hE
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have hX : val x / Real.log 2 - ie = (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + zt / Real.log 2 := by
    rw [hztd, hkr]; field_simp; ring
  have h2X : (2 : ℝ) ^ (val x / Real.log 2 - ie) =
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * (1 + (Real.exp zt - 1)) := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, Mathri.Real.exp_eq_two_rpow zt]
    ring
  have hi0r : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
  have hi1r : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
  have hi0p : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  have hi1p : (0 : ℝ) ≤ i1 := Nat.cast_nonneg _
  obtain ⟨hk3, hk4⟩ := abs_le.1 hkY
  refine ⟨ie, ?_, ?_, hsc, fth, ffl, ?_, ?_⟩
  · linarith only [hk3, hkr, hi0r, hi1r]
  · linarith only [hk4, hkr, hi0p, hi1p]
  · rw [h2X]; exact hfl
  · rw [h2X]; exact hfla

end Mathri.Exp
