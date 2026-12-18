/-
The kernel of `exp2_cr`'s fast path in the caller's mode (`Mathri.Exp2.a2Ker`) and the fast path
(`a2F_isRound`): for a finite binary64 `x` with `|x| < 1021` and any mode `m`, the kernel returns
`(th, fl, sb)` with `sb` encoding `ie` in `[-1022, 1021]`, `1 ≤ th ≤ 2`, `|fl| ≤ th/2^12` and
`th + fl` within `27·th/2^66` of `2^(x - ie)` (`a2Ker_spec`); the test of `exp_cr`'s fast path
(`Mathri.Exp.acTest_spec`) then gives NaN or `2^x` rounded in the mode `m`.
-/
module

public import Mathri.Exp2.F64.CR.AnyFn
public import Mathri.Exp2.F64.CR.AnyErr
public import Mathri.Exp2.F64.Kernel
public import Mathri.F64.Directed
import Mathri.Exp.F64.CR.AnyKer
import Mathri.Exp.F64.CR.AnySpec
import Mathri.Exp2.F64.CR.AnyRed
import Mathri.Exp2.F64.AnyMode.Poly
import Mathri.F64.Bits
import Mathri.F64.Err
public import Mathri.F64.Mode
import Mathri.Real.Exp2

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open Mathri.Exp (acTT acTab_prod acTest_spec isRound_of_normal)

set_option exponentiation.threshold 2000

set_option maxHeartbeats 1000000 in
/-- **The kernel in any mode.** -/
theorem a2Ker_spec {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4)
    (hQ : a2PolyOK c1 c2 c3 c4 = true) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 1021) :
    ∃ ie : ℤ, -1022 ≤ ie ∧ ie ≤ 1021 ∧
      ((a2Ker W m x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (a2Ker W m x).1 ∧ Fin64 (a2Ker W m x).2.1 ∧
      1 ≤ val (a2Ker W m x).1 ∧ val (a2Ker W m x).1 ≤ 2 ∧
      |val (a2Ker W m x).2.1| ≤ val (a2Ker W m x).1 / 2 ^ 12 ∧
      |val (a2Ker W m x).1 + val (a2Ker W m x).2.1 - (2 : ℝ) ^ (val x - ie)| ≤
        27 * val (a2Ker W m x).1 / 2 ^ 66 := by
  obtain ⟨k, hk1, hk2, hmod, hzf, hzz, hzt⟩ := a2Red_spec m hx hxa
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (a2S m x)) k hk1 hk2 hmod
  obtain ⟨hl0, -, -⟩ := e64Tab_spec (by norm_num) hI.tab0
  obtain ⟨hl0', -, -⟩ := e64Tab_spec (by norm_num) hI.tab1
  obtain ⟨-, hl1, -⟩ := e64Tab_spec (by norm_num) hI.tab0
  obtain ⟨-, hl1', -⟩ := e64Tab_spec (by norm_num) hI.tab1
  have t0 : tabF W.T0h (a2SB m x >>> 6) = tabW W.T0h i0 := by unfold tabF a2SB; rw [hl0, hx0]
  have t0' : tabF W.T0l (a2SB m x >>> 6) = tabW W.T0l i0 := by unfold tabF a2SB; rw [hl1, hx0]
  have t1 : tabF W.T1h (a2SB m x) = tabW W.T1h i1 := by unfold tabF a2SB; rw [hl0', hx1]
  have t1' : tabF W.T1l (a2SB m x) = tabW W.T1l i1 := by unfold tabF a2SB; rw [hl1', hx1]
  set tt := acTT m (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1) with httd
  set z := a2Z m x with hzd
  have hK : a2Ker W m x = (tt.1, a2Fl m tt.1 tt.2 z (a2P W m z), a2SB m x) := by
    simp only [a2Ker]; rw [t0, t0', t1, t1']
  rw [hK]
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ := acTab_prod hI m hi0 hi1
  rw [← httd] at fth ftl h1 h2 htl hH
  set th := tt.1
  set tl := tt.2
  set zt := val x - k / 4096 with hztd
  have hz : |val z| ≤ 1 / 4095 := by
    have := abs_le_of_sub hzz; linarith only [this, hzt]
  -- the polynomial
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hI.bnd
  have hdec := hI.dec
  simp only [Bool.and_eq_true] at hdec
  obtain ⟨⟨⟨d1, d2⟩, d3⟩, d4⟩ := hdec
  obtain ⟨f1, v1⟩ := of_decodes d1
  obtain ⟨f2, v2⟩ := of_decodes d2
  obtain ⟨f3, v3⟩ := of_decodes d3
  obtain ⟨f4, v4⟩ := of_decodes d4
  have r1 : |(c1 : ℝ)| ≤ 6931472 / 10000000 := by
    have := (Rat.cast_le (K := ℝ)).2 hc1; push_cast at this; exact this
  have r2 : |(c2 : ℝ)| ≤ 1 / 4 := by
    have := (Rat.cast_le (K := ℝ)).2 hc2; push_cast at this; exact this
  have r3 : |(c3 : ℝ)| ≤ 1 / 16 := by
    have := (Rat.cast_le (K := ℝ)).2 hc3; push_cast at this; exact this
  have r4 : |(c4 : ℝ)| ≤ 1 / 64 := by
    have := (Rat.cast_le (K := ℝ)).2 hc4; push_cast at this; exact this
  have b1 : |val (d64 W.wC1)| ≤ 1 := by rw [v1]; linarith only [r1]
  have b2 : |val (d64 W.wC2)| ≤ 1 := by rw [v2]; linarith only [r2]
  have b3 : |val (d64 W.wC3)| ≤ 1 := by rw [v3]; linarith only [r3]
  have b4 : |val (d64 W.wC4)| ≤ 1 := by rw [v4]; linarith only [r4]
  have hz1 : |val z| ≤ 1 := by linarith only [hz]
  obtain ⟨g4, e4, a4⟩ := rm_mul m hzf f4 hz1 b4 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rm_add m f3 g4 b3 a4 (by norm_num)
  obtain ⟨gzz, ezz, azz⟩ := rm_mul m hzf hzf hz1 hz1 (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rm_mul m gzz g3 azz a3 (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rm_mul m hzf f2 hz1 b2 (by norm_num)
  obtain ⟨gs, es, as⟩ := rm_add m g1 g2 a1 a2 (by norm_num)
  obtain ⟨gP, eP, aP⟩ := rm_add m f1 gs b1 as (by norm_num)
  rw [v4] at e4; rw [v3] at e3; rw [v2] at e1; rw [v1] at eP
  have hPd : a2P W m z = ExecFloat.Binary.add (d64 W.wC1)
      (ExecFloat.Binary.add (ExecFloat.Binary.mul z (d64 W.wC2) m)
        (ExecFloat.Binary.mul (ExecFloat.Binary.mul z z m)
          (ExecFloat.Binary.add (d64 W.wC3) (ExecFloat.Binary.mul z (d64 W.wC4) m) m) m) m) m := rfl
  rw [← hPd] at gP eP aP
  obtain ⟨hPP, hPa⟩ := a2P_real hz r1 r2 r3 r4 (weakM e4) (weakM e3) (weakM ezz) (weakM e2)
    (weakM e1) (weakM es) (weakM eP)
  have hE := a2Approx hQ hz
  -- the last operations
  have htha : |val th| ≤ 2 := by rw [abs_of_pos (by linarith only [h1])]; exact h2
  have hPb : |val (a2P W m z)| ≤ 1 := by
    have := abs_le_of_sub hPP; linarith only [this, hPa]
  have htla : |val tl| ≤ 1 := by
    have : (2 + val th) / 2 ^ 52 + 1 / 2 ^ 98 ≤ 1 := by
      rw [div_add_div _ _ (by norm_num) (by norm_num), div_le_one (by norm_num)]
      linarith only [h2]
    linarith only [htl, this]
  obtain ⟨gtz, etz, atz⟩ := rm_mul m fth hzf htha hz1 (by norm_num)
  obtain ⟨gw, ew, aw⟩ := rm_mul m gtz gP atz hPb (by norm_num)
  obtain ⟨gfl, efl, -⟩ := rm_add m gw ftl aw htla (by norm_num)
  have hfl : a2Fl m th tl z (a2P W m z) = ExecFloat.Binary.add (ExecFloat.Binary.mul
      (ExecFloat.Binary.mul th z m) (a2P W m z) m) tl m := rfl
  rw [← hfl] at gfl efl
  have hzt' : |zt| ≤ 1 / 4096 := hzt
  obtain ⟨hm1, hm2⟩ := a2Main_real h1 htl hH hz hzz hzt' hPP hPa hE (weakM etz) (weakM ew)
    (weakM efl)
  -- `x - ie = i0/64 + i1/4096 + zt`
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have hX : val x - ie = (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + zt := by
    rw [hztd, hkr]; ring
  have h2X : (2 : ℝ) ^ (val x - ie) =
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * (2 : ℝ) ^ zt := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add]
  have hi0r : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
  have hi1r : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
  have hi0p : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  have hi1p : (0 : ℝ) ≤ i1 := Nat.cast_nonneg _
  obtain ⟨hz3, hz4⟩ := abs_le.1 hzt'
  obtain ⟨hXa1, hXa2⟩ := abs_lt.1 hxa
  refine ⟨ie, ?_, ?_, hsc, fth, gfl, h1, h2, hm2, ?_⟩
  · have : (-1023 : ℝ) < ie := by linarith only [hX, hXa1, hi0r, hi1r, hz4]
    have : (-1023 : ℤ) < ie := by exact_mod_cast this
    omega
  · have : (ie : ℝ) < 1022 := by linarith only [hX, hXa2, hi0p, hi1p, hz3]
    have : ie < (1022 : ℤ) := by exact_mod_cast this
    omega
  · rw [h2X]; exact hm1

set_option maxHeartbeats 1000000 in
/-- **The fast path in any mode**, as `Mathri.F64.IsRound`: NaN, or `2^x` rounded in the mode `m`. -/
theorem a2F_isRound {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4)
    (hQ : a2PolyOK c1 c2 c3 c4 = true) (m : Mode) {x : Binary64} (hx : Fin64 x)
    (hxa : |val x| < 1021) :
    a2F W m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      F64.IsRound m ((2 : ℝ) ^ val x) (a2F W m x) := by
  obtain ⟨ie, -, hie2, hsc, fth, ffl, h1, h2, hfl, hv⟩ := a2Ker_spec hI hQ m hx hxa
  have hVe : (2 : ℝ) ^ (val x - ie) * (2 : ℝ) ^ ie = (2 : ℝ) ^ val x := by
    rw [← Real.rpow_intCast, ← Mathri.Real.two_rpow_add]; congr 1; ring
  have hexp : (2 : ℝ) ^ (-1022 : ℤ) ≤ (2 : ℝ) ^ val x := by
    rw [← Real.rpow_intCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (by push_cast; linarith only [(abs_lt.1 hxa).1])
  rcases acTest_spec m hie2 hsc fth ffl h1 h2 hfl hv hVe hexp with h | ⟨hf, hv', hb1, hb2⟩
  · exact Or.inl h
  · exact Or.inr (isRound_of_normal hf hv' hb1 hb2)

end Mathri.Exp2
