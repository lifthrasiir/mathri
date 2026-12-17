/-
The kernel of the binary64 `exp10` without FMA (`Mathri.Exp10.e10nKer64`): `e10Ker64` with

* the reduction of `Mathri.Exp10.F64.NoFma.Red` (`e10n_z`), within `2^-68 + 2^-72`;
* the table product of `exp2` without FMA (`Mathri.Exp2.e64nTT`), within `2^-70`;
* `w = z·p` and `fl = th·w + (tl + tl·w)` in place of `fma(th·z, p, tl)`: the low part `tl` is
  multiplied by `1 + w` too, which pays for the roundings the FMA saved (`e10nMain_real`).

The kernel keeps the bound `44·2^-69` of `exp2`'s kernels (`e10nKer64_spec`).
-/
module

public import Mathri.Exp10.F64.Kernel
public import Mathri.Exp10.F64.NoFma.Red
public import Mathri.Exp2.F64.NoFma.Kernel
import Mathri.Exp10.F64.Err
import Mathri.Exp2.F64.Err

@[expose] public section

namespace Mathri.Exp10

open Mathri.F64 Mathri.Exp2 Mathri.NoFma FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Exp (wSH52)

set_option exponentiation.threshold 2000

/-- The kernel without FMA: `(th, fl, sb)`. -/
def e10nKer64 (En : E10nWords) (x : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  let s := x * d64 En.E.wInv + d64 wSH52
  let z := e10nZ En x
  let sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits s)
  let t := e64nTT (tabF En.E.W.T0h (sb >>> 6)) (tabF En.E.W.T0l (sb >>> 6)) (tabF En.E.W.T1h sb)
    (tabF En.E.W.T1l sb)
  let p := d64 En.E.wC1 + z * (d64 En.E.wC2 + z * (d64 En.E.wC3 + z * d64 En.E.wC4))
  let w := z * p
  (t.1, t.1 * w + (t.2 + t.2 * w), sb)

set_option maxHeartbeats 1000000 in
/-- **The kernel's error without FMA**, on real numbers: `T` is `T0·T1`, `Ez` is `10^zt - 1`,
`Pex` the exact polynomial; each `e…` is one rounding. -/
theorem e10nMain_real {th tl T z p Pex Ez w a b c fl : ℝ}
    (h1 : 1 ≤ th) (h2 : th ≤ 2)
    (htl : |tl| ≤ (1 + 2 * th) / 2 ^ 53 + 1 / 2 ^ 100)
    (hH : |th + tl - T| ≤ 1 / 2 ^ 70)
    (hz : |z| ≤ 3675 / 10 ^ 8)
    (hpp : |p - Pex| ≤ 256 / 10 ^ 18)
    (hPa : |Pex| ≤ 23027 / 10000)
    (hE : |z * Pex - Ez| ≤ 166 / 10 ^ 22)
    (eW : |w - z * p| ≤ 1 / 9007199254740992 * |z * p| + 1 / 2 ^ 200)
    (eA : |a - th * w| ≤ 1 / 9007199254740992 * |th * w| + 1 / 2 ^ 200)
    (eB : |b - tl * w| ≤ 1 / 9007199254740992 * |tl * w| + 1 / 2 ^ 200)
    (eC : |c - (tl + b)| ≤ 1 / 9007199254740992 * |tl + b| + 1 / 2 ^ 200)
    (eF : |fl - (a + c)| ≤ 1 / 9007199254740992 * |a + c| + 1 / 2 ^ 200) :
    |th + fl - T * (1 + Ez)| ≤ 44 / 2 ^ 69 * (T * (1 + Ez)) ∧
      |fl| ≤ T * (1 + Ez) / 2 ^ 12 := by
  have hth0 : (0 : ℝ) < th := by linarith only [h1]
  have hpa : |p| ≤ 23028 / 10000 := by
    have := abs_le_of_sub hpp; linarith only [this, hPa]
  have hzp : |z * p| ≤ 3675 / 10 ^ 8 * (23028 / 10000) := pm hz hpa
  have hwa : |w| ≤ 85 / 10 ^ 6 := by
    have := abs_le_of_sub eW; linarith only [this, hzp]
  have hthw : |th * w| ≤ th * (85 / 10 ^ 6) := by
    rw [abs_mul, abs_of_pos hth0]; exact mul_le_mul_of_nonneg_left hwa hth0.le
  have htlb : |tl| ≤ th * (3 / 2 ^ 53) + 1 / 2 ^ 100 := by
    have e : (1 + 2 * th) / 2 ^ 53 = 1 / 2 ^ 53 + th * (2 / 2 ^ 53) := by ring
    have := mul_le_mul_of_nonneg_right h1 (by norm_num : (0 : ℝ) ≤ 3 / 2 ^ 53 - 2 / 2 ^ 53)
    linarith only [htl, e, this]
  have hta : |tl| ≤ 1 := by linarith only [htlb, h2]
  have htw : |tl * w| ≤ 1 * (85 / 10 ^ 6) := pm hta hwa
  have hb : |b| ≤ 1 / 2 ^ 10 := by
    have := abs_le_of_sub eB; linarith only [this, htw]
  have htw' : |tl * w| ≤ (th * (3 / 2 ^ 53) + 1 / 2 ^ 100) * (85 / 10 ^ 6) := pm htlb hwa
  have hb' : |b| ≤ 1 / 2 ^ 60 := by
    have := abs_le_of_sub eB
    have : (th * (3 / 2 ^ 53) + 1 / 2 ^ 100) * (85 / 10 ^ 6) ≤ 1 / 2 ^ 61 := by
      nlinarith only [h2]
    linarith only [this, ‹|b| ≤ |tl * w| + _›, htw', hb]
  have hcb : |tl + b| ≤ th * (3 / 2 ^ 53) + 1 / 2 ^ 100 + 1 / 2 ^ 60 :=
    (abs_add_le _ _).trans (by linarith only [htlb, hb'])
  have hc : |c| ≤ 2 := by have := abs_le_of_sub eC; linarith only [this, hcb, h2]
  have ha : |a| ≤ th * (85 / 10 ^ 6) * (1 + 1 / 9007199254740992) + 1 / 2 ^ 200 := by
    have := abs_le_of_sub eA; linarith only [this, hthw]
  have hac : |a + c| ≤ th * (85 / 10 ^ 6) * (1 + 1 / 9007199254740992) + 1 / 2 ^ 200 +
      (1 / 9007199254740992 * (th * (3 / 2 ^ 53) + 1 / 2 ^ 100 + 1 / 2 ^ 60) + 1 / 2 ^ 200 +
        (th * (3 / 2 ^ 53) + 1 / 2 ^ 100 + 1 / 2 ^ 60)) := by
    refine (abs_add_le _ _).trans ?_
    have := abs_le_of_sub eC; linarith only [this, ha, hcb]
  -- w against Ez
  have hzP : |z * Pex| ≤ 3675 / 10 ^ 8 * (23027 / 10000) := pm hz hPa
  have hEz : |Ez| ≤ 84625 / 10 ^ 9 := by
    have := abs_le_of_sub (show |Ez - z * Pex| ≤ 166 / 10 ^ 22 by rw [abs_sub_comm]; exact hE)
    linarith only [this, hzP]
  have hzpp : |z * (p - Pex)| ≤ 3675 / 10 ^ 8 * (256 / 10 ^ 18) := pm hz hpp
  have hwE : |w - Ez| ≤ 1 / 9007199254740992 * (3675 / 10 ^ 8 * (23028 / 10000)) + 1 / 2 ^ 200 +
      3675 / 10 ^ 8 * (256 / 10 ^ 18) + 166 / 10 ^ 22 := by
    have e : w - Ez = (w - z * p) + z * (p - Pex) + (z * Pex - Ez) := by ring
    rw [e]
    have t1 := abs_add_le ((w - z * p) + z * (p - Pex)) (z * Pex - Ez)
    have t2 := abs_add_le (w - z * p) (z * (p - Pex))
    linarith only [t1, t2, eW, hzp, hzpp, hE]
  have hTa : |T| ≤ th + (th * (3 / 2 ^ 53) + 1 / 2 ^ 100) + 1 / 2 ^ 70 := by
    have := abs_le_of_sub (show |T - (th + tl)| ≤ 1 / 2 ^ 70 by rw [abs_sub_comm]; exact hH)
    have h2 : |th + tl| ≤ th + (th * (3 / 2 ^ 53) + 1 / 2 ^ 100) :=
      (abs_add_le _ _).trans (by rw [abs_of_pos hth0]; linarith only [htlb])
    linarith only [this, h2]
  have XT := pm hTa hwE
  have hw1 : |1 + w| ≤ 1 + 85 / 10 ^ 6 := (abs_add_le _ _).trans (by rw [abs_one]; linarith only [hwa])
  have XE : |(th + tl - T) * (1 + w)| ≤ 1 / 2 ^ 70 * (1 + 85 / 10 ^ 6) := pm hH hw1
  have e : th + fl - T * (1 + Ez) = (fl - (a + c)) + (a - th * w) + (c - (tl + b)) + (b - tl * w) +
      (th + tl - T) * (1 + w) + T * (w - Ez) := by ring
  have hT : th - (1 + 2 * th) / 2 ^ 53 - 1 / 2 ^ 100 - 1 / 2 ^ 70 ≤ T := by
    have a1 := (abs_le.1 hH).2; have a2 := (abs_le.1 htl).1; linarith only [a1, a2]
  have hT0 : 0 ≤ T := by linarith only [hT, h1]
  have hTE : T * (1 - 84625 / 10 ^ 9) ≤ T * (1 + Ez) := by
    apply mul_le_mul_of_nonneg_left _ hT0
    have := (abs_le.1 hEz).1; linarith only [this]
  have hsum : |th + fl - T * (1 + Ez)| ≤ |fl - (a + c)| + |a - th * w| + |c - (tl + b)| +
      |b - tl * w| + |(th + tl - T) * (1 + w)| + |T * (w - Ez)| := by
    rw [e]
    have a1 := abs_add_le ((fl - (a + c)) + (a - th * w) + (c - (tl + b)) + (b - tl * w) +
      (th + tl - T) * (1 + w)) (T * (w - Ez))
    have a2 := abs_add_le ((fl - (a + c)) + (a - th * w) + (c - (tl + b)) + (b - tl * w))
      ((th + tl - T) * (1 + w))
    have a4 := abs_add4 (fl - (a + c)) (a - th * w) (c - (tl + b)) (b - tl * w)
    linarith only [a1, a2, a4]
  constructor
  · linarith only [hsum, eF, hac, eA, hthw, eC, hcb, eB, htw', XE, XT, hTE, hT, h1]
  · have := abs_le_of_sub eF
    linarith only [this, hac, hTE, hT, h1]

set_option maxHeartbeats 1000000 in
/-- The last operations without FMA: `w = z·p`, `fl = th·w + (tl + tl·w)`, and the kernel's
error. -/
private theorem e10nFl {th tl z p : Binary64} {T Pex Ez : ℝ} (fth : Fin64 th) (ftl : Fin64 tl)
    (fz : Fin64 z) (fp : Fin64 p) (h1 : 1 ≤ val th) (h2 : val th ≤ 2)
    (htl : |val tl| ≤ (1 + 2 * val th) / 2 ^ 53 + 1 / 2 ^ 100)
    (hH : |val th + val tl - T| ≤ 1 / 2 ^ 70) (hz : |val z| ≤ 3675 / 10 ^ 8)
    (hpp : |val p - Pex| ≤ 256 / 10 ^ 18) (hPa : |Pex| ≤ 23027 / 10000)
    (hE : |val z * Pex - Ez| ≤ 166 / 10 ^ 22) :
    Fin64 (th * (z * p) + (tl + tl * (z * p))) ∧
      |val th + val (th * (z * p) + (tl + tl * (z * p))) - T * (1 + Ez)| ≤
        44 / 2 ^ 69 * (T * (1 + Ez)) ∧
      |val (th * (z * p) + (tl + tl * (z * p)))| ≤ T * (1 + Ez) / 2 ^ 12 := by
  have htha : |val th| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < val th by linarith only [h1])]; exact h2
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  have hpa : |val p| ≤ 3 := by
    have := abs_le_of_sub hpp; linarith only [this, hPa]
  have htla : |val tl| ≤ 1 := by linarith only [htl, h2]
  obtain ⟨gw, ew, aw⟩ := rn_mul fz fp hz1 hpa (by norm_num)
  obtain ⟨ga, ea, aa⟩ := rn_mul fth gw htha aw (by norm_num)
  obtain ⟨gb, eb, ab⟩ := rn_mul ftl gw htla aw (by norm_num)
  obtain ⟨gc, ec, ac⟩ := rn_add ftl gb htla ab (by norm_num)
  obtain ⟨gf, ef, -⟩ := rn_add ga gc aa ac (by norm_num)
  obtain ⟨r1, r2⟩ := e10nMain_real h1 h2 htl hH hz hpp hPa hE (weaken_η ew) (weaken_η ea)
    (weaken_η eb) (weaken_η ec) (weaken_η ef)
  exact ⟨gf, r1, r2⟩

set_option maxHeartbeats 1000000 in
/-- **The kernel without FMA** keeps the promise of `exp2`'s kernels on `x·log2 10`. -/
theorem e10nKer64_spec {En : E10nWords} {inv : ℚ} {M : ℕ} {l2l c1 c2 c3 c4 : ℚ} {N : ℕ}
    {l2ln : ℚ} (hI : E10Inst64 En.E inv M l2l c1 c2 c3 c4) (hN : E10nRedInst En N l2ln)
    {x : Binary64} (hx : Fin64 x) (hlo : -1075 < val x * (Real.log 10 / Real.log 2))
    (hhi : val x * (Real.log 10 / Real.log 2) < 1024) :
    E64KerOK (val x * (Real.log 10 / Real.log 2)) (e10nKer64 En x) := by
  obtain ⟨a1, a2, a3, a4, hB⟩ := hI.base
  obtain ⟨k, hk1, hk2, hka, hkdf, hkdv, hzt, hbig, hkY, hmod⟩ := e10_k64 hI.red hx hlo hhi
  obtain ⟨hzf, hzz⟩ := e10n_z hN hx hkdf hkdv hka hzt hbig
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (x * d64 En.E.wInv + d64 wSH52)) k hk1 hk2 hmod
  obtain ⟨hl0, hl1, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨hl0', hl1', -⟩ := e64Tab_spec (by norm_num) hB.tab1
  set z := e10nZ En x with hzd
  replace hzf : Fin64 z := hzf
  replace hzz : |val z - (val x - k * (Real.log 2 / Real.log 10) / 4096)| ≤
      1 / 2 ^ 68 + 1 / 2 ^ 72 := hzz
  set sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x * d64 En.E.wInv + d64 wSH52))
    with hsbd
  have t0 : tabF En.E.W.T0h (sb >>> 6) = tabW En.E.W.T0h i0 := by unfold tabF; rw [hl0, hx0]
  have t0' : tabF En.E.W.T0l (sb >>> 6) = tabW En.E.W.T0l i0 := by unfold tabF; rw [hl1, hx0]
  have t1 : tabF En.E.W.T1h sb = tabW En.E.W.T1h i1 := by unfold tabF; rw [hl0', hx1]
  have t1' : tabF En.E.W.T1l sb = tabW En.E.W.T1l i1 := by unfold tabF; rw [hl1', hx1]
  set t := e64nTT (tabW En.E.W.T0h i0) (tabW En.E.W.T0l i0) (tabW En.E.W.T1h i1)
    (tabW En.E.W.T1l i1) with htd
  set p := d64 En.E.wC1 + z * (d64 En.E.wC2 + z * (d64 En.E.wC3 + z * d64 En.E.wC4)) with hpd
  have hK : e10nKer64 En x = (t.1, t.1 * (z * p) + (t.2 + t.2 * (z * p)), sb) := by
    simp only [e10nKer64]; rw [t0, t0', t1, t1']
  rw [hK]
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ := e64nTab_prod hB hi0 hi1
  set zt := val x - k * (Real.log 2 / Real.log 10) / 4096 with hztd
  have hz : |val z| ≤ 3675 / 10 ^ 8 := by
    have := abs_le_of_sub hzz; linarith only [this, hzt]
  have hzt' : |zt| ≤ 3675 / 10 ^ 8 := by linarith only [hzt]
  obtain ⟨fp, hpp, hPa, hE⟩ := e10Poly64 hI.dec (e10_coeffs hI.c1 hI.c2 hI.c3 hI.c4) hzf hz hzz
    hzt'
  obtain ⟨ffl, hfl, hfla⟩ := e10nFl fth ftl hzf fp h1 h2 htl hH hz hpp hPa hE
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hT0 : 0 < Real.log 10 := log10_pos
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have hX : val x * (Real.log 10 / Real.log 2) - ie =
      (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + zt * (Real.log 10 / Real.log 2) := by
    rw [hztd, hkr]; field_simp; ring
  have h2X : (2 : ℝ) ^ (val x * (Real.log 10 / Real.log 2) - ie) =
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * (1 + ((10 : ℝ) ^ zt - 1)) := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add, ← exp10_eq_two_rpow zt]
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

end Mathri.Exp10
