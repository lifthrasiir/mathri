/-
`e^(Yh + Yl)` of a double-double exponent that a binary64 `a ≥ 0` determines, faithfully rounded in
round-to-nearest: the main path of `expx2`, `expmx2` and `npdf` (`_p0`).

The FMA-free kernel of `exp_p0` on `Yh` (`Mathri.Exp.efnKer64`) gives
`th + fl ≈ 2^(Yh/log 2 - ie)`; the kernel here (`ddKer`) returns `(th, fl + th·Yl, ie)`, within
`13·2^-58` of `2^(Z/log 2 - ie)`, relatively, for `Z ≈ Yh + Yl` (`ddKer_spec`). `exp2`'s main path
(`Mathri.Exp2.e64MainG`) scales the rounded sum, the only rounding that matters (`main_spec`): it
takes the subnormal branch from the word `sub` of `a` on.

`shellF` is the function around it, on `a = |x|`: `c0` below the word `lo`, the main path below
`hi`, `ci` from there to `+∞`, NaN for NaN.
-/
module

public import Mathri.Exp.F64.Inst
import all Mathri.Exp2.F64.Spec
import all Mathri.Exp.F64.NoFma.Kernel
import all Mathri.Exp.F64.Kernel
import all Mathri.Exp.F64.Spec
import Mathri.F64.EFT
import Mathri.F64.Sign
import Mathri.F64.Scale
import Mathri.F64.SignBit
import Mathri.F64.Special
import Mathri.F64.TwoSum
import Mathri.F64.Abs
import Mathri.F64.Bits
import Mathri.F64.Word

@[expose] public section

namespace Mathri.Special.Ndtr

open Mathri.IR Mathri.F64 Mathri.Exp2 Mathri.Exp FloatLib.Floats
  FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The words of `exp`'s FMA-free kernel. -/
abbrev En : E64enWords := Mathri.Exp.F64.Inst.En

/-- A kernel's result `(th, fl, sb)` with the low part `yl` of the exponent: `fl + th·yl`. -/
def corr (r : Binary64 × Binary64 × BitVec 64) (yl : Binary64) : Binary64 × Binary64 × BitVec 64 :=
  (r.1, r.2.1 + r.1 * yl, r.2.2)

/-- The kernel of `e^(Yh + Yl)` for the exponent `Y a = (Yh, Yl)`, on the words `W`. -/
def ddKer (W : E64enWords) (Y : Binary64 → Binary64 × Binary64) : Ker64 := fun a =>
  corr (efnKer64 W (Y a).1) (Y a).2

/-- `E64KerOK` with the bound `ε`. -/
def KerOK' (ε X : ℝ) (r : Binary64 × Binary64 × BitVec 64) : Prop :=
  ∃ ie : ℤ, X - 1 + 1 / 16384 ≤ ie ∧ ie ≤ X + 1 / 4096 ∧
    (r.2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧ Fin64 r.1 ∧ Fin64 r.2.1 ∧
    |val r.1 + val r.2.1 - (2 : ℝ) ^ (X - ie)| ≤ ε * (2 : ℝ) ^ (X - ie)

/-- **`exp2`'s main path** for a kernel within `ε ≤ 7·2^-57`. -/
theorem main_spec {sub : BitVec 64} {ker : Ker64} {x : Binary64} {X ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε ≤ 7 / 2 ^ 57) (hK : KerOK' ε X (ker x)) (hlo : -1075 < X)
    (hhi : X ≤ 1024 - 1 / 2 ^ 45) (hsub : ExecFloat.Binary.toNatBits x < sub.toNat ↔ -1022 ≤ X) :
    Fin64 (e64MainG sub ker x) ∧ |val (e64MainG sub ker x) - (2 : ℝ) ^ X| ≤ ulp ((2 : ℝ) ^ X) := by
  obtain ⟨ie, h1, h2, hsb, fth, ffl, herr⟩ := hK
  unfold e64MainG scaleF
  simp only [word64_toNat, hsb]
  by_cases hs : ExecFloat.Binary.toNatBits x < sub.toNat
  · simp only [hs, ite_true]
    exact p0_normal hhi (hsub.1 hs) h1 h2 hε0 hε fth ffl herr
  · simp only [hs, ite_false]
    exact p0_sub hlo (lt_of_not_ge (mt hsub.2 hs)) h1 h2 hε0 hε fth ffl herr

set_option maxHeartbeats 1000000 in
/-- `efnKer64_spec` with the slack of its reduction kept in the range of `ie`, and `1 ≤ th`,
`|fl|` in the bounds. -/
private theorem ker_slack {Eg : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hI : Ef64Inst Eg.E inv M l2l c3 c4) (hN : Ef64nRedInst Eg N l2ln) {x : Binary64}
    (hx : Fin64 x) (hlo : -1075 * Real.log 2 < val x) (hhi : val x < 1024 * Real.log 2) :
    ∃ ie : ℤ, val x / Real.log 2 - 1 + 1 / 15000 ≤ ie ∧ ie ≤ val x / Real.log 2 + 1 / 8000 ∧
      ((efnKer64 Eg x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (efnKer64 Eg x).1 ∧ Fin64 (efnKer64 Eg x).2.1 ∧
      |val (efnKer64 Eg x).1 + val (efnKer64 Eg x).2.1 - (2 : ℝ) ^ (val x / Real.log 2 - ie)| ≤
        44 / 2 ^ 69 * (2 : ℝ) ^ (val x / Real.log 2 - ie) ∧
      |val (efnKer64 Eg x).2.1| ≤ (2 : ℝ) ^ (val x / Real.log 2 - ie) / 2 ^ 12 := by
  obtain ⟨a1, a2, a3, a4, hB⟩ := hI.base
  obtain ⟨k, hk1, hk2, hka, hkdf, hkdv, hzt, hbig, hkY, hmod⟩ := ef64_k hI.red hx hlo hhi
  obtain ⟨hzf, hzz⟩ := ef64n_z hN hx hkdf hkdv hka hzt hbig
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (x * d64 Eg.E.wInv + d64 wSH52)) k hk1 hk2 hmod
  obtain ⟨hl0, hl1, -⟩ := e64Tab_spec (by norm_num) hB.tab0
  obtain ⟨hl0', hl1', -⟩ := e64Tab_spec (by norm_num) hB.tab1
  set z := efnZ Eg x with hzd
  replace hzf : Fin64 z := hzf
  replace hzz : |val z - (val x - k * Real.log 2 / 4096)| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 72 := hzz
  set sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x * d64 Eg.E.wInv + d64 wSH52))
    with hsbd
  have t0 : tabF Eg.E.W.T0h (sb >>> 6) = tabW Eg.E.W.T0h i0 := by unfold tabF; rw [hl0, hx0]
  have t0' : tabF Eg.E.W.T0l (sb >>> 6) = tabW Eg.E.W.T0l i0 := by unfold tabF; rw [hl1, hx0]
  have t1 : tabF Eg.E.W.T1h sb = tabW Eg.E.W.T1h i1 := by unfold tabF; rw [hl0', hx1]
  have t1' : tabF Eg.E.W.T1l sb = tabW Eg.E.W.T1l i1 := by unfold tabF; rw [hl1', hx1]
  set t := e64nTT (tabW Eg.E.W.T0h i0) (tabW Eg.E.W.T0l i0) (tabW Eg.E.W.T1h i1)
    (tabW Eg.E.W.T1l i1) with htd
  set q := z * (d64 Eg.E.wC2 + z * (d64 Eg.E.wC3 + z * d64 Eg.E.wC4)) with hqd
  have hK : efnKer64 Eg x = (t.1, (t.1 * z + t.1 * z * q) + t.2, sb) := by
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

/-- The correction by `Yl`, on reals: `T' = T·e^d`, `d ≈ yl`. -/
private theorem corr_real {T T' th fl yl p s d : ℝ} (hT0 : 1 / 2 ≤ T)
    (hT' : T' = T * Real.exp d) (hyl : |yl| ≤ 3 / 2 ^ 44) (hd : |d - yl| ≤ 1 / 2 ^ 60)
    (h : |th + fl - T| ≤ 44 / 2 ^ 69 * T) (hfl : |fl| ≤ T / 2 ^ 12)
    (hp : |p - th * yl| ≤ 1 / 2 ^ 53 * |th * yl| + 1 / 2 ^ 1000)
    (hs : |s - (fl + p)| ≤ 1 / 2 ^ 53 * |fl + p| + 1 / 2 ^ 1000) :
    |th + s - T'| ≤ 13 / 2 ^ 58 * T' := by
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 / 2 ^ 90 := by norm_num
  have hT : 0 < T := by linarith only [hT0]
  have hda : |d| ≤ 1 / 2 ^ 42 := by
    have := abs_sub_abs_le_abs_sub d yl; linarith only [this, hyl, hd]
  -- e^d = 1 + d + O(d²)
  have he : |Real.exp d - 1 - d| ≤ 1 / 2 ^ 84 := by
    have h1 := Real.abs_exp_sub_one_sub_id_le (x := d) (by linarith only [hda])
    have h2 : d ^ 2 ≤ (1 / 2 ^ 42) ^ 2 := by
      rw [← sq_abs d]; exact pow_le_pow_left₀ (abs_nonneg _) hda 2
    refine h1.trans (h2.trans (by norm_num))
  have hTd : |T' - (T + T * yl)| ≤ T * (1 / 2 ^ 59) := by
    rw [hT', show T * Real.exp d - (T + T * yl) = T * ((Real.exp d - 1 - d) + (d - yl)) by ring,
      abs_mul, abs_of_pos hT]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans ?_) hT.le
    linarith only [he, hd]
  have hthT : |th - T| ≤ T * (1 / 2 ^ 12 + 1 / 2 ^ 40) := by
    have := abs_sub_le (th - T) (th + fl - T) 0
    rw [show th - T - (th + fl - T) = -fl by ring, abs_neg, sub_zero, sub_zero] at this
    linarith only [this, h, hfl, hT]
  have hth : |th| ≤ 2 * T := by
    have := abs_sub_abs_le_abs_sub th T
    rw [abs_of_pos hT] at this; linarith only [this, hthT, hT]
  have hty : |th * yl| ≤ 2 * T * (3 / 2 ^ 44) := by
    rw [abs_mul]; exact mul_le_mul hth hyl (abs_nonneg _) (by positivity)
  have hdy : |(th - T) * yl| ≤ T * (1 / 2 ^ 12 + 1 / 2 ^ 40) * (3 / 2 ^ 44) := by
    rw [abs_mul]; exact mul_le_mul hthT hyl (abs_nonneg _) (by positivity)
  have hflp : |fl + p| ≤ T / 2 ^ 11 := by
    have a1 := abs_add_le fl p
    have a2 := abs_sub_abs_le_abs_sub p (th * yl)
    linarith only [a1, a2, hp, hty, hfl, h1000, hT0]
  have hsum : |th + s - (T + T * yl)| ≤ T * (49 / 2 ^ 60) := by
    rw [show th + s - (T + T * yl) =
      (th + fl - T) + (s - (fl + p)) + (p - th * yl) + (th - T) * yl by ring]
    have a1 := abs_add_le ((th + fl - T) + (s - (fl + p)) + (p - th * yl)) ((th - T) * yl)
    have a2 := abs_add_le ((th + fl - T) + (s - (fl + p))) (p - th * yl)
    have a3 := abs_add_le (th + fl - T) (s - (fl + p))
    linarith only [a1, a2, a3, h, hs, hp, hdy, hflp, hty, h1000, hT0]
  have hfin := abs_sub_le (th + s) (T + T * yl) T'
  rw [abs_sub_comm (T + T * yl) T'] at hfin
  have hTl : T * (1 - 1 / 2 ^ 40) ≤ T' := by
    have b1 := (abs_le.1 hTd).1
    have b2 := mul_le_mul_of_nonneg_left (abs_le.1 hyl).1 hT.le
    linarith only [b1, b2, hT]
  linarith only [hfin, hsum, hTd, hTl, hT]

/-- The correction of any kernel's result: `r` on `yh`, `yl` within `2^-60` of `Z - yh`. -/
private theorem corr_spec {r : Binary64 × Binary64 × BitVec 64} {l : Binary64} {yh Z : ℝ} {ie : ℤ}
    (h1 : yh / Real.log 2 - 1 + 1 / 15000 ≤ ie) (h2 : ie ≤ yh / Real.log 2 + 1 / 8000)
    (h3 : (r.2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52)) (f1 : Fin64 r.1)
    (f2 : Fin64 r.2.1)
    (h4 : |val r.1 + val r.2.1 - (2 : ℝ) ^ (yh / Real.log 2 - ie)| ≤
      44 / 2 ^ 69 * (2 : ℝ) ^ (yh / Real.log 2 - ie))
    (h5 : |val r.2.1| ≤ (2 : ℝ) ^ (yh / Real.log 2 - ie) / 2 ^ 12) (fl : Fin64 l)
    (hl : |val l| ≤ 3 / 2 ^ 44) (hZ : |yh + val l - Z| ≤ 1 / 2 ^ 60) :
    KerOK' (13 / 2 ^ 58) (Z / Real.log 2) (corr r l) := by
  obtain ⟨th, f, sb⟩ := r
  dsimp only at h3 f1 f2 h4 h5
  have hL0 : 0 < Real.log 2 := Mathri.Real.log2_pos
  have hL1 : 6931 / 10000 < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith only [this]
  have hd : |Z - yh - val l| ≤ 1 / 2 ^ 60 := by
    rw [show Z - yh - val l = -(yh + val l - Z) by ring, abs_neg]; exact hZ
  have hda : |Z - yh| ≤ 1 / 2 ^ 42 := by
    have := abs_sub_abs_le_abs_sub (Z - yh) (val l); linarith only [this, hl, hd]
  have hq : |Z / Real.log 2 - yh / Real.log 2| ≤ 1 / 2 ^ 41 := by
    rw [← sub_div, abs_div, abs_of_pos hL0, div_le_iff₀ hL0]
    linarith only [hda, hL1]
  obtain ⟨q1, q2⟩ := abs_le.1 hq
  have hT : (2 : ℝ) ^ (Z / Real.log 2 - ie) =
      (2 : ℝ) ^ (yh / Real.log 2 - ie) * Real.exp (Z - yh) := by
    rw [Mathri.Real.exp_eq_two_rpow, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have hT1 : 1 / 2 ≤ (2 : ℝ) ^ (yh / Real.log 2 - ie) := by
    have := Mathri.Real.two_rpow_le (x := ((-1 : ℤ) : ℝ)) (y := yh / Real.log 2 - ie)
      (by push_cast; linarith only [h2])
    rw [Mathri.Real.two_rpow_int] at this
    norm_num at this ⊢; exact this
  have hT2 : (2 : ℝ) ^ (yh / Real.log 2 - ie) ≤ 4 := by
    have := Mathri.Real.two_rpow_le (x := yh / Real.log 2 - ie) (y := ((2 : ℤ) : ℝ))
      (by push_cast; linarith only [h1])
    rw [Mathri.Real.two_rpow_int] at this
    norm_num at this ⊢; exact this
  have big : (100 : ℝ) ≤ 2 ^ 1000 := by norm_num
  have h1000 : (1 : ℝ) / 2 ^ 1000 ≤ 1 := by norm_num
  have hth : |val th| ≤ 9 := by
    have a1 := abs_le.1 h4
    have a2 := abs_le.1 h5
    rw [abs_le]; constructor <;> linarith only [a1.1, a1.2, a2.1, a2.2, hT1, hT2]
  have hpb : |val th * val l| ≤ 9 := by
    rw [abs_mul]
    have := mul_le_mul hth hl (abs_nonneg _) (by norm_num)
    linarith only [this]
  obtain ⟨p1, -, p3⟩ := op_mul f1 fl (hpb.trans (by linarith only [big]))
  have hfl1 : |val f| ≤ 1 := by linarith only [h5, hT2]
  have hpp : |val (th * l)| ≤ 11 := by
    have := abs_sub_abs_le_abs_sub (val (th * l)) (val th * val l)
    linarith only [this, p3, hpb, h1000]
  obtain ⟨s1, -, s3⟩ := op_add f2 p1 (by
    have := abs_add_le (val f) (val (th * l))
    linarith only [this, hfl1, hpp, big])
  exact ⟨ie, by linarith only [h1, q2], by linarith only [h2, q1], h3, f1, s1,
    corr_real hT1 hT hl hd h4 h5 p3 s3⟩

/-- **The kernel** on an exponent `Yh + Yl` within `2^-60` of `Z`. -/
theorem ddKer_spec {W : E64enWords} {inv : ℚ} {M : ℕ} {l2l c3 c4 : ℚ} {N : ℕ} {l2ln : ℚ}
    (hI : Ef64Inst W.E inv M l2l c3 c4) (hN : Ef64nRedInst W N l2ln)
    {Y : Binary64 → Binary64 × Binary64} {a : Binary64} {Z : ℝ}
    (fh : Fin64 (Y a).1) (fl : Fin64 (Y a).2) (hlo : -1075 * Real.log 2 < val (Y a).1)
    (hhi : val (Y a).1 < 1024 * Real.log 2) (hl : |val (Y a).2| ≤ 3 / 2 ^ 44)
    (hZ : |val (Y a).1 + val (Y a).2 - Z| ≤ 1 / 2 ^ 60) :
    KerOK' (13 / 2 ^ 58) (Z / Real.log 2) (ddKer W Y a) := by
  obtain ⟨ie, h1, h2, h3, f1, f2, h4, h5⟩ := ker_slack hI hN fh hlo hhi
  exact corr_spec h1 h2 h3 f1 f2 h4 h5 fl hl hZ

/-! ## The shell -/

/-- The function on `a = |x|`. -/
def shellF (lo hi sub : BitVec 64) (c0 : Nat) (ci : BitVec 64) (Y : Binary64 → Binary64 × Binary64)
    (x : Binary64) : Binary64 :=
  let ax := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64
  if ax.toNat < hi.toNat then
    if ax.toNat < lo.toNat then f64w c0 else e64MainG sub (ddKer En Y) (f64w ax.toNat)
  else if ax.toNat < (0x7ff0000000000001#64).toNat then f64w ci.toNat
  else f64w (0x7ff8000000000000#64).toNat

/-- The exponent programs: `a` on top of the context, the pair `(Yh, Yl)`. -/
abbrev PairIR := {Γ : List Ty} → Exp (.f64 :: Γ) (.tup [.f64, .f64])

/-- `YI` computes `Y`. -/
def PairIR.Eval (YI : PairIR) (Y : Binary64 → Binary64 × Binary64) : Prop :=
  ∀ (pool : Nat → Binary32) {Γ : List Ty} (a : Binary64) (ρ : Env Γ),
    YI.evalP pool (.cons a ρ) = ((Y a).1, (Y a).2, ())

/-- `ddKer`, as a program. -/
def ddKerIR (YI : PairIR) : Ker64IR := fun {_} =>
  .unpack YI
  -- [yl, yh, a, …]
  (.unpack (names := ["th", "fl", "sb"]) (.let_ "" (v# 1) (efnKer64IR En))
  -- [sb, fl, th, yl, yh, a, …]
  (.tcons (v# 2) (.tcons (.add64 (v# 1) (.mul64 (v# 2) (v# 3))) (.tcons (v# 0) .tnil))))

theorem ddKerIR_Eval {YI : PairIR} {Y : Binary64 → Binary64 × Binary64} (h : PairIR.Eval YI Y) :
    Ker64IR.Eval (ddKerIR YI) (ddKer En Y) := by
  intro pool Γ a ρ
  unfold PairIR.Eval at h
  have hk := efnKer64IR_Eval En
  unfold Ker64IR.Eval at hk
  simp only [ddKerIR, Exp.evalP, h, hk, Env.pushT, List.reverseAux, Env.get]
  rfl

/-- `shellF`, as a program. -/
def shellIR (lo hi sub : BitVec 64) (c0 : Nat) (ci : BitVec 64) (YI : PairIR) : Exp [.f64] .f64 :=
  -- ax: [ax, x]
  .let_ "ax" (.and (.bits64 (v# 0)) (.word 0x7fffffffffffffff#64))
  (.ite (.ult (v# 0) (.word hi))
    (.ite (.ult (v# 0) (.word lo)) (.f64 c0)
      -- [y, sb, fl, th, a, ax, x]
      (.let_ "y" (.ofBits64 (v# 0))
        (.unpack (ddKerIR YI)
          (.let_ "" (.add64 (v# 2) (v# 1))
            (.ite (.ult (v# 5) (.word sub))
              (scaleIR (v# 0) (v# 1))
              (.mul64 (.ofBits64 (.iadd (.iadd (.bits64 (v# 0)) (.shl (.shr (v# 1) 12) 52))
                (.word 0x0400000000000000#64))) (.f64 wM64)))))))
    (.ite (.ult (v# 0) (.word 0x7ff0000000000001#64))
      (.ofBits64 (.word ci)) (.ofBits64 (.word 0x7ff8000000000000#64))))

/-- The word of the binary64 of a word. -/
private theorem word_f64w {w : ℕ} (hw : w < 2 ^ 64) :
    ExecFloat.Binary.toNatBits (f64w w) = w := by
  exact toNatBits_ofNatBits64 w hw

/-- **The program is the model.** -/
theorem shellIR_run (lo hi sub : BitVec 64) (c0 : Nat) (ci : BitVec 64) {YI : PairIR}
    {Y : Binary64 → Binary64 × Binary64} (h : PairIR.Eval YI Y) (name : String) (x : Binary64) :
    (⟨name, shellIR lo hi sub c0 ci YI⟩ : Fn1D).run x = shellF lo hi sub c0 ci Y x := by
  have hk := ddKerIR_Eval h
  unfold Ker64IR.Eval at hk
  unfold Fn1D.run shellIR shellF e64MainG scaleF
  simp only [Exp.evalP, scaleIR, hk, Env.pushT, List.reverseAux, Env.get, decide_eq_true_eq]
  rw [show (ExecFloat.Binary.toNatBits (f64w (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&&
    0x7fffffffffffffff#64).toNat)) = _ from word_f64w (BitVec.isLt _), BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

/-! ## The finite inputs -/

/-- The word of `|x|`, as the model uses it. -/
theorem ax_toNat (x : Binary64) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits x) &&& 0x7fffffffffffffff#64).toNat =
      ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  rw [BitVec.toNat_and, show (0x7fffffffffffffff#64).toNat = 2 ^ 63 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (toNatBits_lt64 x)]

/-- `|x|` as the main path reads it: finite, of the word of `x` without its sign. -/
theorem mag_spec {x : Binary64} (hx : Fin64 x) :
    Fin64 (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63)) ∧
      val (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63)) = |val x| ∧
      ExecFloat.Binary.toNatBits (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63)) =
        ExecFloat.Binary.toNatBits x % 2 ^ 63 := by
  have hw : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 2 ^ 63 := Nat.mod_lt _ (by norm_num)
  have e : f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63) = ExecFloat.Binary.abs x := by
    rw [← ExecFloat.Binary.ofNatBits_toNatBits (ExecFloat.Binary.abs x), toNatBits_abs64]
  exact ⟨e ▸ abs_fin hx, e ▸ val_abs hx, word_f64w (by omega)⟩

/-- NaN and the infinities. -/
theorem shellF_special (lo hi sub : BitVec 64) (c0 : Nat) (ci : BitVec 64) (Y : Binary64 → Binary64 × Binary64)
    (hhi : hi.toNat ≤ 0x7ff0000000000000) :
    (∀ x : Binary64, ExecFloat.Binary.isNaN x = true →
      ExecFloat.Binary.isNaN (shellF lo hi sub c0 ci Y x) = true) ∧
    shellF lo hi sub c0 ci Y inf64 = f64w ci.toNat ∧ shellF lo hi sub c0 ci Y ninf64 = f64w ci.toNat := by
  have c : (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 := rfl
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hn := sp64_nan_word hx
    unfold shellF
    dsimp only
    rw [ax_toNat, c, ite_eq_right (by omega), ite_eq_right (by omega)]
    decide
  · unfold shellF inf64
    have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (ExecFloat.Binary.ofNatBits 0x7ff0000000000000 : Binary64)) &&&
        0x7fffffffffffffff#64).toNat = 0x7ff0000000000000 := by decide
    dsimp only
    rw [e, c, ite_eq_right (by omega), ite_eq_left (by omega)]
  · unfold shellF ninf64
    have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits
        (ExecFloat.Binary.ofNatBits 0xfff0000000000000 : Binary64)) &&&
        0x7fffffffffffffff#64).toNat = 0x7ff0000000000000 := by decide
    dsimp only
    rw [e, c, ite_eq_right (by omega), ite_eq_left (by omega)]

/-- The three cases of a finite input. -/
theorem shellF_fin (lo hi sub : BitVec 64) (c0 : Nat) (ci : BitVec 64) (Y : Binary64 → Binary64 × Binary64)
    {x : Binary64} (hx : Fin64 x) :
    (ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat ∧ shellF lo hi sub c0 ci Y x = f64w c0) ∨
    (lo.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧
      ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat ∧
      shellF lo hi sub c0 ci Y x =
        e64MainG sub (ddKer En Y) (f64w (ExecFloat.Binary.toNatBits x % 2 ^ 63))) ∨
    (hi.toNat ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 ∧ shellF lo hi sub c0 ci Y x = f64w ci.toNat) := by
  have hf : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by
    have := (fin_iff_word64 x).1 hx
    have := toNatBits_lt64 x
    omega
  have c : (0x7ff0000000000001#64).toNat = 0x7ff0000000000001 := rfl
  unfold shellF
  dsimp only
  rw [ax_toNat, c]
  by_cases h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < hi.toNat
  · rw [ite_eq_left h1]
    by_cases h2 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < lo.toNat
    · exact .inl ⟨h2, by rw [ite_eq_left h2]⟩
    · exact .inr (.inl ⟨by omega, h1, by rw [ite_eq_right h2]⟩)
  · exact .inr (.inr ⟨by omega, by rw [ite_eq_right h1, ite_eq_left (by omega)]⟩)

end Mathri.Special.Ndtr
