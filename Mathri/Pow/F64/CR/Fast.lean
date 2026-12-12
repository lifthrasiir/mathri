/-
The fast path of the correctly rounded binary64 `pow`: `p0`'s core up to `th' + fl'`, then Ziv's
test with a width that grows with `|th|` (the exponent's error is relative to it).

* `pcFast_gen`: for `-1021 ≤ th ≤ 1023`, with `E = RN(|th|·2^-63 + 2^-62)`, for `th + tl` within
  `37·2^-69·|X| + 2^-80` of the exponent `X`, when the test passes, the word of `lb` plus `ie·2^52`
  is `RN(2^X)` (`Mathri.Exp2.cr_scale`);
* `pcFast_spec`: so for `pow`'s `th`, `tl` (within `37·2^-69·|th| + 2^-90`, `Mathri.Pow.pd_t`).
-/
import Mathri.Pow.F64.CR.Ziv
import Mathri.F64.Abs

namespace Mathri.Pow

open Mathri.F64 Mathri.Sin Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-! ## The fast path -/

/-- `2^-63` and `2^-62`. -/
def wZ63 : Nat := 0x3c00000000000000
def wZ62 : Nat := 0x3c10000000000000

set_option maxRecDepth 10000 in
theorem wZ_spec : (Fin64 (d64 wZ63) ∧ val (d64 wZ63) = 1 / 2 ^ 63) ∧
    (Fin64 (d64 wZ62) ∧ val (d64 wZ62) = 1 / 2 ^ 62) := by
  have h1 := of_decodes (w := wZ63) (q := 1 / 2 ^ 63) (by decide +kernel)
  have h2 := of_decodes (w := wZ62) (q := 1 / 2 ^ 62) (by decide +kernel)
  exact ⟨⟨h1.1, by rw [h1.2]; norm_num⟩, ⟨h2.1, by rw [h2.2]; norm_num⟩⟩

/-- Ziv's width: `E = RN(|th|·2^-63 + 2^-62)`. -/
def pcWid (th : Binary64) : Binary64 :=
  ExecFloat.Binary.fma (ExecFloat.Binary.abs th) (d64 wZ63) (d64 wZ62)

/-- The lower rounding of Ziv's test: `RN(th' + RN(fl' - RN(th'·E)))`. -/
def pcLo (E : E64Words) (th tl : Binary64) : Binary64 :=
  (e64Ker E th).1 + (pdFl E th tl - (e64Ker E th).1 * pcWid th)

/-- The upper rounding of Ziv's test: `RN(th' + RN(fl' + RN(th'·E)))`. -/
def pcHi (E : E64Words) (th tl : Binary64) : Binary64 :=
  (e64Ker E th).1 + (pdFl E th tl + (e64Ker E th).1 * pcWid th)

/-- The fast path's word: the word of `pcLo` plus `ie·2^52`. -/
def pcW (E : E64Words) (th tl : Binary64) : BitVec 64 :=
  word64 (pcLo E th tl) + (((e64Ker E th).2.2 >>> 12) <<< 52)

/-- The width: `(|th|·2^-63 + 2^-62)·(1 - 2^-53) - η ≤ E ≤ 2^-40`. -/
theorem pcWid_spec {th : Binary64} (fth : Fin64 th) (hth : |val th| ≤ 1024) :
    Fin64 (pcWid th) ∧ (|val th| / 2 ^ 63 + 1 / 2 ^ 62) * (1 - 1 / 2 ^ 53) - 1 / 2 ^ 200 ≤ val (pcWid th) ∧
      val (pcWid th) ≤ 1 / 2 ^ 40 := by
  obtain ⟨⟨f63, v63⟩, ⟨f62, v62⟩⟩ := wZ_spec
  have fa := abs_fin fth
  have va := val_abs fth
  have hs : |val (ExecFloat.Binary.abs th) * val (d64 wZ63) + val (d64 wZ62)| ≤ 1 / 2 ^ 51 := by
    rw [va, v63, v62, abs_of_nonneg (show (0 : ℝ) ≤ |val th| * (1 / 2 ^ 63) + 1 / 2 ^ 62 by positivity)]
    have : |val th| * (1 / 2 ^ 63) ≤ 1024 * (1 / 2 ^ 63) := mul_le_mul_of_nonneg_right hth (by norm_num)
    linarith only [this]
  have ff : Fin64 (pcWid th) := fma_fin fa f63 f62 (hs.trans (by
    rw [show (1 : ℝ) / 2 ^ 51 = 2 ^ (-51 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  have he : |val (pcWid th) - (val (ExecFloat.Binary.abs th) * val (d64 wZ63) + val (d64 wZ62))| ≤
      u * |val (ExecFloat.Binary.abs th) * val (d64 wZ63) + val (d64 wZ62)| + η := by
    unfold pcWid; rw [fma_val ff]; exact roundAt_err _
  rw [va, v63, v62, abs_of_nonneg (show (0 : ℝ) ≤ |val th| * (1 / 2 ^ 63) + 1 / 2 ^ 62 by positivity),
    u_val] at he
  have hη := η_small
  obtain ⟨e1, e2⟩ := abs_le.1 he
  have hb : |val th| * (1 / 2 ^ 63) ≤ 1024 * (1 / 2 ^ 63) := mul_le_mul_of_nonneg_right hth (by norm_num)
  refine ⟨ff, ?_, ?_⟩
  · have e : (|val th| / 2 ^ 63 + 1 / 2 ^ 62) = |val th| * (1 / 2 ^ 63) + 1 / 2 ^ 62 := by ring
    rw [e]
    linarith only [e1, hη]
  · linarith only [e2, hb, hη, abs_nonneg (val th)]

set_option maxRecDepth 100000 in
/-- **The fast path is correctly rounded when its test passes**, for `-1021 ≤ th ≤ 1023`, on any
`th`, `tl` within `2^-39` and `37·2^-69·|X| + 2^-80` of the exponent `X`. -/
theorem pcFast_gen {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {th tl : Binary64}
    {X : ℝ} (fth : Fin64 th) (ftl : Fin64 tl) (hlo : -1021 ≤ val th) (hhi : val th ≤ 1023)
    (hthX : |X - val th| ≤ 1 / 2 ^ 39) (htl : |val tl| ≤ 4208 / 2 ^ 53)
    (het : |val th + val tl - X| ≤ 37 / 2 ^ 69 * |X| + 1 / 2 ^ 80)
    (heq : val (pcLo E th tl) = val (pcHi E th tl)) :
    RN64 (ofW64 (pcW E th tl)) ((2 : ℝ) ^ X) := by
  have hth : |val th| ≤ 1023 := abs_le.2 ⟨by linarith only [hlo], hhi⟩
  obtain ⟨ie, hi1, hi2, hsc, fk, ffl, hK, hfl⟩ := pdKer_spec hE fth (by linarith only [hlo])
    (by linarith only [hhi]) ftl (htl.trans (by norm_num))
  obtain ⟨hX1, hX2⟩ := abs_le.1 hthX
  have hXa : |X| ≤ 1024 := abs_le.2 ⟨by linarith only [hX1, hlo], by linarith only [hX2, hhi]⟩
  -- the exponent's error `d`
  set d := 37 / 2 ^ 69 * |X| + 1 / 2 ^ 80 with hdd
  have hd1 : d ≤ 1 / 2 ^ 40 := by
    have : 37 / 2 ^ 69 * |X| ≤ 37 / 2 ^ 69 * 1024 := mul_le_mul_of_nonneg_left hXa (by norm_num)
    linarith only [this, hdd]
  have hdX : |val th + val tl - X| ≤ d := by rw [hdd]; exact het
  obtain ⟨ht1, ht2⟩ := abs_le.1 htl
  have hie1 : X - 1 + 1 / 16384 ≤ ie := by linarith only [hi1, hX2]
  have hie2 : ie ≤ X + 1 / 4096 := by linarith only [hi2, hX1]
  obtain ⟨hT1, hT2, -⟩ := e64T hie1 hie2
  set T := (2 : ℝ) ^ (X - ie) with hTd
  set S := (2 : ℝ) ^ (val th + val tl - ie) with hSd
  have hA := pc_comp (A := val (e64Ker E th).1 + val (pdFl E th tl)) hSd hTd hK hdX hd1
  have hd2 : d ≤ 1 / 2 ^ 53 := by
    have : 37 / 2 ^ 69 * |X| ≤ 37 / 2 ^ 69 * 1024 := mul_le_mul_of_nonneg_left hXa (by norm_num)
    linarith only [this, hdd]
  have hT0 : 0 ≤ T := by linarith only [hT1]
  -- `|fl'| ≤ T/2^11`, as `S ≤ T·(1 + 2^-51)`
  have hAT : |val (e64Ker E th).1 + val (pdFl E th tl) - T| ≤ T / 2 ^ 52 := by
    have := mul_le_mul_of_nonneg_right (show 56 / 2 ^ 69 + 7 / 10 * d ≤ 1 / 2 ^ 52 by
      linarith only [hd2]) hT0
    linarith only [this, hA]
  have hS0 : 0 ≤ S := by rw [hSd]; exact (Mathri.Real.two_rpow_pos _).le
  have hST : S ≤ T * (1 + 1 / 2 ^ 51) := by
    obtain ⟨k1, -⟩ := abs_le.1 hK
    obtain ⟨-, k2⟩ := abs_le.1 hAT
    linarith only [k1, k2, hT0, hS0]
  have hl : |val (pdFl E th tl)| ≤ T / 2 ^ 11 := by linarith only [hfl, hST, hT0]
  -- the width
  obtain ⟨fW, hW1, hW2⟩ := pcWid_spec fth (hth.trans (by norm_num))
  have hE1 : 1 / 2 ^ 62 - 1 / 2 ^ 110 ≤ val (pcWid th) := by
    have : 0 ≤ |val th| / 2 ^ 63 * (1 - 1 / 2 ^ 53) := by positivity
    linarith only [hW1, this]
  have hXth : |X| ≤ |val th| + 1 / 2 ^ 39 := by
    have := abs_sub_abs_le_abs_sub X (val th)
    linarith only [this, hthX]
  have hδ : (56 / 2 ^ 69 + 7 / 10 * d) * T ≤ val (pcWid th) * T / 2 := by
    have h1 : 56 / 2 ^ 69 + 7 / 10 * d ≤ val (pcWid th) / 2 := by
      rw [hdd]; linarith only [hW1, hXth, abs_nonneg (val th)]
    have := mul_le_mul_of_nonneg_right h1 hT0
    linarith only [this]
  obtain ⟨flb, vlb⟩ := pc_ziv fk ffl fW hE1 hW2 hA hδ hl (by linarith only [hT1])
    (by linarith only [hT2]) heq
  obtain ⟨fr, vr⟩ := cr_scale (by linarith only [hX2, hhi]) (by linarith only [hX1, hlo]) hie1 hie2
    flb vlb
  have hw : ofW64 (pcW E th tl) = ExecFloat.Binary.ofNatBits
      (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (pcLo E th tl)) + BitVec.ofInt 64 (ie * 2 ^ 52)).toNat := by
    unfold pcW; rw [hsc]
  rw [hw]
  have h2X := two_rpow_hi (X := X) (by linarith only [hX2, hhi])
  have hov : (2 : ℝ) ^ (1024 : ℤ) * (1 - 1 / 2 ^ 48) < ovf64 := by rw [ovf64_def]; norm_num
  have hpos2 : 0 < (2 : ℝ) ^ X := Mathri.Real.two_rpow_pos X
  refine ⟨fun _ => ⟨fr, vr⟩, fun h => absurd h (not_le.2 ?_)⟩
  rw [abs_of_pos hpos2]; linarith only [h2X, hov]


set_option maxRecDepth 100000 in
/-- **The fast path is correctly rounded when its test passes**, for `-1021 ≤ th ≤ 1023`. -/
theorem pcFast_spec {L : Mathri.Log2.L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : Mathri.Log2.L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {ax : BitVec 64} {y : Binary64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) (fy : Fin64 y) (hy : |val y| ≤ 2 ^ 64)
    (hlo : -1021 ≤ val (pdTh L ax y)) (hhi : val (pdTh L ax y) ≤ 1023)
    (heq : val (pcLo E (pdTh L ax y) (pdTl L ax y)) = val (pcHi E (pdTh L ax y) (pdTl L ax y))) :
    RN64 (ofW64 (pcW E (pdTh L ax y) (pdTl L ax y))) (val (ofW64 ax) ^ val y) := by
  rw [pd_rpow hpos]
  have hth : |val (pdTh L ax y)| ≤ 1023 := abs_le.2 ⟨by linarith only [hlo], hhi⟩
  obtain ⟨fth, hcr⟩ := pd_crude hL hx hpos fy hy
  obtain ⟨-, ftl, htl, het⟩ := pd_t hL hx hpos fy hy (hth.trans (by norm_num))
  refine pcFast_gen hE fth ftl hlo hhi ?_ (htl.trans (by norm_num)) (het.trans (by norm_num)) heq
  have : 1 / 2 ^ 50 * |val (pdTh L ax y)| ≤ 1 / 2 ^ 50 * 1023 := mul_le_mul_of_nonneg_left hth (by norm_num)
  linarith only [hcr, this]

end Mathri.Pow
