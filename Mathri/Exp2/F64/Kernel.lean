/-
The fast kernel of the binary64 `exp2` (`Mathri.Exp2.e64Ker`) against `2^x`: for a finite binary64
`x` with `-1075 < x < 1024`, the kernel returns `(th, fl, sb)` with `th + fl` within
`37·2^-69·2^(x - ie)` of `2^(x - ie)`, `ie = ⌊k/4096⌋` encoded in `sb` (`e64Ker_spec`), under the
obligations of an instance (`E64Inst`), all decided by the kernel: the coefficient words, the two
double-double tables (against 64th and 4096th powers) and the polynomial (a rational bound over the
enclosure of `log 2`).
-/
module

public import Mathri.Exp2.F64.Red
public import Mathri.Exp2.F64.Table
import Mathri.Exp2.F64.Err
import Mathri.Sin.F64.Kernel
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Exp2

open Mathri.F64 Mathri.Sin FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- The obligations of an instance, with the values `c1 … c4` of the coefficient words. -/
structure E64Inst (W : E64Words) (c1 c2 c3 c4 : ℚ) : Prop where
  dec : (decodes W.wC1 c1 && decodes W.wC2 c2 && decodes W.wC3 c3 && decodes W.wC4 c4) = true
  bnd : |c1| ≤ 6931472 / 10000000 ∧ |c2| ≤ 1 / 4 ∧ |c3| ≤ 1 / 16 ∧ |c4| ≤ 1 / 64
  tab0 : e64TabOK W.T0h W.T0l 64 (19785 / 10000) = true
  tab1 : e64TabOK W.T1h W.T1l 4096 (101072 / 100000) = true
  poly : e64PolyOK c1 c2 c3 c4 = true

/-! ## The table product -/

/-- The product of two double-doubles within `2^-100` (relative, `≤ 2`) of `T0` and `T1`. -/
theorem e64TT {A B T0 T1 : ℝ} (hA0 : 0 ≤ A) (hA : A ≤ 2) (hB0 : 0 ≤ B) (hB : B ≤ 2)
    (h0 : |A - T0| ≤ A / 2 ^ 100) (h1 : |B - T1| ≤ B / 2 ^ 100) :
    |A * B - T0 * T1| ≤ 10 / 2 ^ 100 := by
  have h0' : |A - T0| ≤ 2 / 2 ^ 100 := h0.trans (by linarith only [hA])
  have h1' : |B - T1| ≤ 2 / 2 ^ 100 := h1.trans (by linarith only [hB])
  have hT0 : |T0| ≤ 3 := by
    have := abs_le_of_sub (show |T0 - A| ≤ 2 / 2 ^ 100 by rw [abs_sub_comm]; exact h0')
    rw [abs_of_nonneg hA0] at this; linarith only [this, hA]
  have := err_mul h0' h1' hT0 (show |B| ≤ 2 by rw [abs_of_nonneg hB0]; exact hB)
  linarith only [this]

/-- The low part of the table product `T0·T1`. -/
abbrev e64TlF (a al b bl : Binary64) : Binary64 :=
  ExecFloat.Binary.fma a b (-(a * b)) + (a * bl + al * b)

set_option maxHeartbeats 1000000 in
/-- **The table product** `th + tl ≈ T0[i0]·T1[i1] = 2^(i0/64)·2^(i1/4096)`. -/
theorem e64Tab_prod {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4) {i0 i1 : ℕ}
    (hi0 : i0 < 64) (hi1 : i1 < 64) :
    Fin64 (tabW W.T0h i0 * tabW W.T1h i1) ∧
      Fin64 (e64TlF (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)) ∧
      1 ≤ val (tabW W.T0h i0 * tabW W.T1h i1) ∧ val (tabW W.T0h i0 * tabW W.T1h i1) ≤ 2 ∧
      |val (e64TlF (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1))| ≤
        (1 + 2 * val (tabW W.T0h i0 * tabW W.T1h i1)) / 2 ^ 53 + 1 / 2 ^ 100 ∧
      |val (tabW W.T0h i0 * tabW W.T1h i1) +
        val (e64TlF (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1)) -
        (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096)| ≤ 1 / 2 ^ 96 := by
  obtain ⟨-, -, hT0⟩ := e64Tab_spec (by norm_num) hI.tab0
  obtain ⟨-, -, hT1⟩ := e64Tab_spec (by norm_num) hI.tab1
  obtain ⟨fa, fal, ha1, ha2, hal, hA⟩ := hT0 i0 hi0
  obtain ⟨fb, fbl, hb1, hb2, hbl, hB⟩ := hT1 i1 hi1
  push_cast at ha2 hb2 hA hB
  set t0h := tabW W.T0h i0
  set t0l := tabW W.T0l i0
  set t1h := tabW W.T1h i1
  set t1l := tabW W.T1l i1
  set a := val t0h with had
  set al := val t0l with hald
  set b := val t1h with hbd
  set bl := val t1l with hbld
  have hab : a * b ≤ 19785 / 10000 * (101072 / 100000) :=
    mul_le_mul ha2 hb2 (by linarith only [hb1]) (by norm_num)
  have hab1 : 1 ≤ a * b := by nlinarith only [ha1, hb1]
  have haa : |a| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < a by linarith only [ha1])]; linarith only [ha2]
  have hba : |b| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < b by linarith only [hb1])]; linarith only [hb2]
  have hala : |al| ≤ 1 := hal.trans (by linarith only [ha2])
  have hbla : |bl| ≤ 1 := hbl.trans (by linarith only [hb2])
  -- th
  have hab2 : |a * b| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < a * b by linarith only [hab1])]; linarith only [hab]
  have fth : Fin64 (t0h * t1h) := mul_fin fa fb (hab2.trans (by norm_num))
  have eth : |val (t0h * t1h) - a * b| ≤ 1 / 2 ^ 53 + 1 / 2 ^ 200 := by
    rw [mul_val fth]; exact rnd_1 hab2
  have hth1 : 1 ≤ val (t0h * t1h) := by
    have := round_nearest (onGrid_int 1 (by norm_num)) (a * b)
    rw [← mul_val fth, Int.cast_one,
      abs_of_nonpos (show (1 : ℝ) - a * b ≤ 0 by linarith only [hab1])] at this
    have := neg_abs_le (val (t0h * t1h) - a * b)
    linarith
  have hth2 : val (t0h * t1h) ≤ 2 := by
    have := round_nearest (onGrid_int 2 (by norm_num)) (a * b)
    rw [← mul_val fth, Int.cast_ofNat,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 - a * b by linarith only [hab])] at this
    have := le_abs_self (val (t0h * t1h) - a * b)
    linarith
  set th := t0h * t1h with hthd
  have htha : |val th| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < val th by linarith only [hth1])]; exact hth2
  -- tl
  have fnth : Fin64 (-th) := neg_fin fth
  have hnth : |val (-th)| ≤ 2 := by rw [val_neg fth, abs_neg]; exact htha
  obtain ⟨g1, e1, a1⟩ := rn_fma fa fb fnth haa hba hnth (by norm_num)
  rw [val_neg fth] at e1
  obtain ⟨g2, e2, a2⟩ := rn_mul fa fbl haa hbla (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rn_mul fal fb hala hba (by norm_num)
  obtain ⟨g4, e4, a4⟩ := rn_add g2 g3 a2 a3 (by norm_num)
  obtain ⟨g5, e5, -⟩ := rn_add g1 g4 a1 a4 (by norm_num)
  obtain ⟨htl, hH⟩ := e64Tl_real ha1 ha2 hb1 hb2 hal hbl eth (weaken_η e1) (weaken_η e2)
    (weaken_η e3) (weaken_η e4) (weaken_η e5)
  refine ⟨fth, g5, hth1, hth2, htl, ?_⟩
  have hTT := e64TT (by linarith only [ha1, abs_le.1 hala])
    (by linarith only [ha2, abs_le.1 hal, ha1]) (by linarith only [hb1, abs_le.1 hbla])
    (by linarith only [hb2, abs_le.1 hbl, hb1]) hA hB
  have e : val th + val (e64TlF t0h t0l t1h t1l) -
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) =
      (val th + val (e64TlF t0h t0l t1h t1l) - (a + al) * (b + bl)) +
        ((a + al) * (b + bl) - (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  linarith only [hH, hTT]

/-! ## The polynomial -/

set_option maxHeartbeats 1000000 in
/-- **The polynomial** `P = C1 + (z·C2 + z·z·(C3 + z·C4))` against the exact one, and that against
`(2^z - 1)/z`. -/
theorem e64Poly_round {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4) {z : Binary64}
    (hzf : Fin64 z) (hz : |val z| ≤ 1 / 8192) :
    Fin64 (d64 W.wC1 + (z * d64 W.wC2 + z * z * (d64 W.wC3 + z * d64 W.wC4))) ∧
      |val (d64 W.wC1 + (z * d64 W.wC2 + z * z * (d64 W.wC3 + z * d64 W.wC4))) -
        ((c1 : ℝ) + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 65 ∧
      |(c1 : ℝ) + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3| ≤ 69318 / 100000 ∧
      |val z * ((c1 : ℝ) + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3) - ((2 : ℝ) ^ val z - 1)| ≤
        1 / 2 ^ 68 := by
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
  have b1 : |val (d64 W.wC1)| ≤ 6931472 / 10000000 := by rw [v1]; exact r1
  have b2 : |val (d64 W.wC2)| ≤ 1 / 4 := by rw [v2]; exact r2
  have b3 : |val (d64 W.wC3)| ≤ 1 / 16 := by rw [v3]; exact r3
  have b4 : |val (d64 W.wC4)| ≤ 1 / 64 := by rw [v4]; exact r4
  obtain ⟨g4, e4, a4⟩ := rn_mul hzf f4 hz b4 (by norm_num)
  obtain ⟨g3, e3, a3⟩ := rn_add f3 g4 b3 a4 (by norm_num)
  obtain ⟨gzz, ezz, azz⟩ := rn_mul hzf hzf hz hz (by norm_num)
  obtain ⟨g2, e2, a2⟩ := rn_mul gzz g3 azz a3 (by norm_num)
  obtain ⟨g1, e1, a1⟩ := rn_mul hzf f2 hz b2 (by norm_num)
  obtain ⟨gs, es, hsb⟩ := rn_add g1 g2 a1 a2 (by norm_num)
  obtain ⟨gP, -, -⟩ := rn_add f1 gs b1 hsb (by norm_num)
  rw [v4] at e4; rw [v3] at e3; rw [v2] at e1
  obtain ⟨hs, hsa⟩ := e64P_real hz r2 r3 r4 (weaken_η e4) (weaken_η e3) (weaken_η ezz)
    (weaken_η e2) (weaken_η e1) (weaken_η es)
  set s := z * d64 W.wC2 + z * z * (d64 W.wC3 + z * d64 W.wC4)
  have hc1s : |(c1 : ℝ) + val s| ≤ 1 := (abs_add_le _ _).trans (by linarith only [r1, hsa])
  have eP : |val (d64 W.wC1 + s) - ((c1 : ℝ) + val s)| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 200 := by
    rw [add_val gP, v1]; exact rnd_0 hc1s
  refine ⟨gP, ?_, ?_, e64Approx hI.poly hz⟩
  · have e : val (d64 W.wC1 + s) - ((c1 : ℝ) + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3) =
        (val (d64 W.wC1 + s) - ((c1 : ℝ) + val s)) +
          (val s - (c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)) := by ring
    rw [e]; refine (abs_add_le _ _).trans ?_; linarith only [eP, hs]
  · have e : (c1 : ℝ) + c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3 =
        c1 + val s - (val s - (c2 * val z + c3 * val z ^ 2 + c4 * val z ^ 3)) := by ring
    rw [e]
    refine (abs_sub _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
    linarith only [r1, hsa, hs]

/-! ## The last operations -/

set_option maxHeartbeats 1000000 in
/-- `fl = (th·z)·P + tl` and the kernel's error, from the table product and the polynomial. -/
theorem e64Fl {th tl z P : Binary64} {T Pex Ez : ℝ} (fth : Fin64 th) (ftl : Fin64 tl)
    (fz : Fin64 z) (fP : Fin64 P) (h1 : 1 ≤ val th) (h2 : val th ≤ 2)
    (htl : |val tl| ≤ (1 + 2 * val th) / 2 ^ 53 + 1 / 2 ^ 100)
    (hH : |val th + val tl - T| ≤ 1 / 2 ^ 70) (hz : |val z| ≤ 1 / 8192)
    (hPP : |val P - Pex| ≤ 1 / 2 ^ 54 + 1 / 2 ^ 65) (hPa : |Pex| ≤ 69318 / 100000)
    (hE : |val z * Pex - Ez| ≤ 1 / 2 ^ 68) :
    Fin64 (th * z * P + tl) ∧
      |val th + val (th * z * P + tl) - T * (1 + Ez)| ≤ 37 / 2 ^ 69 * (T * (1 + Ez)) ∧
      |val (th * z * P + tl)| ≤ T * (1 + Ez) / 2 ^ 12 := by
  have htha : |val th| ≤ 2 := by
    rw [abs_of_pos (show (0 : ℝ) < val th by linarith only [h1])]; exact h2
  have hPa' : |val P| ≤ 1 := by have := abs_le_of_sub hPP; linarith only [this, hPa]
  have htla : |val tl| ≤ 1 := by linarith only [htl, h2]
  obtain ⟨g1, e1, a1⟩ := rn_mul fth fz htha hz (by norm_num)
  have hthz : |val th * val z| ≤ 1 / 4096 := (pm htha hz).trans (by norm_num)
  have e1' : |val (th * z) - val th * val z| ≤ 1 / 2 ^ 66 + 1 / 2 ^ 200 := by
    rw [mul_val g1]; exact rnd_m12 hthz
  obtain ⟨g2, e2, a2⟩ := rn_mul g1 fP a1 hPa' (by norm_num)
  have e2' : |val (th * z) * val P| ≤ 1 / 8192 →
      |val (th * z * P) - val (th * z) * val P| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 200 := fun h => by
    rw [mul_val g2]; exact rnd_m13 h
  obtain ⟨g3, e3, -⟩ := rn_add g2 ftl a2 htla (by norm_num)
  have e3' : |val (th * z * P) + val tl| ≤ 1 / 8192 →
      |val (th * z * P + tl) - (val (th * z * P) + val tl)| ≤ 1 / 2 ^ 67 + 1 / 2 ^ 200 :=
    fun h => by rw [add_val g3]; exact rnd_m13 h
  obtain ⟨r1, r2⟩ := e64Main_real h1 htl hH hz hPP hPa hE (weaken_η e1) e1' (weaken_η e2) e2'
    (weaken_η e3) e3'
  exact ⟨g3, r1, r2⟩

/-! ## The kernel -/

set_option maxHeartbeats 1000000 in
/-- **The kernel** is within `37·2^-69·2^(x - ie)` of `2^(x - ie)`. -/
theorem e64Ker_spec {W : E64Words} {c1 c2 c3 c4 : ℚ} (hI : E64Inst W c1 c2 c3 c4) {x : Binary64}
    (hx : Fin64 x) (hlo : -1075 < val x) (hhi : val x < 1024 + 1 / 8192) :
    ∃ ie : ℤ, val x - 1 + 1 / 8192 ≤ ie ∧ ie ≤ val x + 1 / 8192 ∧
      ((e64Ker W x).2.2 >>> 12) <<< 52 = BitVec.ofInt 64 (ie * 2 ^ 52) ∧
      Fin64 (e64Ker W x).1 ∧ Fin64 (e64Ker W x).2.1 ∧
      |val (e64Ker W x).1 + val (e64Ker W x).2.1 - (2 : ℝ) ^ (val x - ie)| ≤
        37 / 2 ^ 69 * (2 : ℝ) ^ (val x - ie) ∧
      |val (e64Ker W x).2.1| ≤ (2 : ℝ) ^ (val x - ie) / 2 ^ 12 := by
  obtain ⟨k, hk1, hk2, hzf, hzv, hkX, hmod⟩ := e64_red hx hlo hhi
  obtain ⟨ie, i0, i1, hi0, hi1, hk, hx0, hx1, hsc⟩ :=
    e64_bits _ (toNatBits_lt64 (x + d64 wSH64)) k hk1 hk2 hmod
  obtain ⟨hl0, -, -⟩ := e64Tab_spec (by norm_num) hI.tab0
  obtain ⟨hl0', -, -⟩ := e64Tab_spec (by norm_num) hI.tab1
  obtain ⟨-, hl1, -⟩ := e64Tab_spec (by norm_num) hI.tab0
  obtain ⟨-, hl1', -⟩ := e64Tab_spec (by norm_num) hI.tab1
  set z := x - (x + d64 wSH64 - d64 wSH64) with hzd
  set sb := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (x + d64 wSH64)) with hsbd
  have t0 : tabF W.T0h (sb >>> 6) = tabW W.T0h i0 := by unfold tabF; rw [hl0, hx0]
  have t0' : tabF W.T0l (sb >>> 6) = tabW W.T0l i0 := by unfold tabF; rw [hl1, hx0]
  have t1 : tabF W.T1h sb = tabW W.T1h i1 := by unfold tabF; rw [hl0', hx1]
  have t1' : tabF W.T1l sb = tabW W.T1l i1 := by unfold tabF; rw [hl1', hx1]
  set th := tabW W.T0h i0 * tabW W.T1h i1 with hthd
  set tl := e64TlF (tabW W.T0h i0) (tabW W.T0l i0) (tabW W.T1h i1) (tabW W.T1l i1) with htld
  set P := d64 W.wC1 + (z * d64 W.wC2 + z * z * (d64 W.wC3 + z * d64 W.wC4)) with hPd
  have hK : e64Ker W x = (th, th * z * P + tl, sb) := by
    simp only [e64Ker]; rw [t0, t0', t1, t1']
  rw [hK]
  dsimp only
  obtain ⟨fth, ftl, h1, h2, htl, hH⟩ := e64Tab_prod hI hi0 hi1
  have hz : |val z| ≤ 1 / 8192 := by rw [hzv]; exact hkX
  obtain ⟨fP, hPP, hPa, hE⟩ := e64Poly_round hI hzf hz
  obtain ⟨ffl, hfl, hfla⟩ := e64Fl fth ftl hzf fP h1 h2 htl (hH.trans (by norm_num)) hz hPP hPa hE
  -- `x - ie = i0/64 + i1/4096 + z`
  have hkr : (k : ℝ) = 4096 * ie + 64 * i0 + i1 := by rw [hk]; push_cast; ring
  have hX : val x - ie = (i0 : ℝ) / 64 + (i1 : ℝ) / 4096 + val z := by
    rw [hzv, hkr]; ring
  have h2X : (2 : ℝ) ^ (val x - ie) =
      (2 : ℝ) ^ ((i0 : ℝ) / 64) * (2 : ℝ) ^ ((i1 : ℝ) / 4096) * (1 + ((2 : ℝ) ^ val z - 1)) := by
    rw [hX, Mathri.Real.two_rpow_add, Mathri.Real.two_rpow_add]; ring
  have hi0r : (i0 : ℝ) ≤ 63 := by exact_mod_cast (show i0 ≤ 63 by omega)
  have hi1r : (i1 : ℝ) ≤ 63 := by exact_mod_cast (show i1 ≤ 63 by omega)
  have hi0p : (0 : ℝ) ≤ i0 := Nat.cast_nonneg _
  have hi1p : (0 : ℝ) ≤ i1 := Nat.cast_nonneg _
  obtain ⟨hk3, hk4⟩ := abs_le.1 hkX
  refine ⟨ie, ?_, ?_, hsc, fth, ffl, ?_, ?_⟩
  · linarith only [hk4, hkr, hi0r, hi1r]
  · linarith only [hk3, hkr, hi0p, hi1p]
  · rw [h2X]; exact hfl
  · rw [h2X]; exact hfla

end Mathri.Exp2
