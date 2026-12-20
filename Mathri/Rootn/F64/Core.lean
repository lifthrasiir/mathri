/-
The error of the binary64 `rootn`'s core (`Mathri.Rootn.rtMag`): with `hn + ln` within
`37·2^-69·|L|` of `L = log2 a` (`Mathri.Pow.pd_hn`) and `n = nh + nl` (`Mathri.Pow.pn_split`),

    th + Z/nh = (H - th·nl)/nh,   Z = (hn - th·nh) + (ln - th·nl),   H = hn + ln
    th + Z/nh - H/n = (nl/nh)·(H/n - th)

where `nl = 0` or `|nh| ≥ 2^53` (`pnNl_cases`), so that the last term is below `2^-83`. The roundings
of `Z` and of `tl = Z/nh` are absolute errors below `2^-88` (`rt_real`), so `th + tl` is within
`37·2^-69·|X| + 2^-78` of `X = L/n` and `|tl| < 2^-40` (`rt_t`). Since `|L| ≤ 1074`, `|X| ≤ 1074`,
and the power of two of `pown` (`Mathri.Pow.pd_main`) gives `2^X` within an ulp, or `+∞` from
`X ≥ 1024` (`rtMag_spec`).
-/
module

public import Mathri.Rootn.F64.Fn
public import Mathri.Log2.F64.Spec
import Mathri.Pow.F64.Core
import Mathri.Pow.F64.Err
import Mathri.Pow.F64.Split
import Mathri.Exp2.F64.Spec
import Mathri.F64.Word
import Mathri.Rootn.F64.Err

@[expose] public section

namespace Mathri.Rootn

open Mathri.Pow
open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2 (L64Words L64Inst)
open Mathri.Exp2 (E64Words E64Inst)

variable {nf : Bool}

set_option exponentiation.threshold 2000

set_option maxRecDepth 100000 in
private theorem w1024q_spec' : Fin64 (d64 w1024q) ∧ val (d64 w1024q) = 1024 + 1 / 2 ^ 40 := by
  have := of_decodes (w := w1024q) (q := 1024 + 1 / 2 ^ 40) (by decide +kernel)
  exact ⟨this.1, by rw [this.2]; norm_num⟩

/-! ## The low part of `n` -/

private theorem pnBe_toNat' (B : ℕ) (hB : B < 2 ^ 64) :
    (pnBe (BitVec.ofNat 64 B)).toNat = B / 2 ^ 52 % 2048 := by
  unfold pnBe
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB,
    show (0x7ff#64).toNat = 2 ^ 11 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow]

/-- `nl = 0`, or `|nh| ≥ 2^53`. -/
theorem pnNl_cases (n : BitVec 64) : val (pnNl n) = 0 ∨ 2 ^ 53 ≤ |val (cvt64F n)| := by
  obtain ⟨fh, -⟩ := cvt64_spec n
  unfold pnNl
  split_ifs with h
  · right
    have hB := toNatBits_lt64 (cvt64F n)
    have hw : (word64 (cvt64F n)).toNat = ExecFloat.Binary.toNatBits (cvt64F n) := by
      show (BitVec.ofNat 64 _).toNat = _
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hB]
    have h' : 1075 < (pnBe (word64 (cvt64F n))).toNat := by simpa using h
    rw [show word64 (cvt64F n) = BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cvt64F n)) from rfl,
      pnBe_toNat' _ hB] at h'
    have hc : 1076 * 2 ^ 52 ≤ ExecFloat.Binary.toNatBits (cvt64F n) % 2 ^ 63 := by omega
    have hw2 : wordAbs (1076 * 2 ^ 52) = 2 ^ 53 := by unfold wordAbs; norm_num
    rcases Nat.lt_or_eq_of_le hc with h1 | h1
    · have := (word_cmp fh (c := 1076 * 2 ^ 52) (by norm_num)).2.2 h1
      rw [hw2] at this; exact this.le
    · have := (word_cmp fh (c := 1076 * 2 ^ 52) (by norm_num)).2.1 h1.symm
      rw [hw2] at this; exact this.ge
  · left; exact zero64_spec.2

section
variable {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
  (hI : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {ax : BitVec 64}
  (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) {nh nl : Binary64} (fh : Fin64 nh)
  (fl : Fin64 nl) (hnh : |val nh| ≤ 2 ^ 63) (hnh1 : 1 / 2 ≤ |val nh|)
  (hrel : |val nl| ≤ 1 / 2 ^ 43 * |val nh|) (hz : val nl = 0 ∨ 2 ^ 53 ≤ |val nh|)
  (hN : val nh + val nl ≠ 0)
include hI hx hpos fh fl hnh hnh1 hrel hz hN

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 10000 in
/-- **The exponent**: `th + tl` within `37·2^-69·|X| + 2^-78` of `X = log2 a/n`, `|tl| < 2^-40`. -/
theorem rt_t :
    Fin64 (rtTh nf L ax nh) ∧ Fin64 (rtTl nf L ax nh nl) ∧ |val (rtTl nf L ax nh nl)| ≤ 4500 / 2 ^ 53 ∧
      |val (rtTh nf L ax nh) + val (rtTl nf L ax nh nl) -
          Real.logb 2 (val (ofW64 ax)) / (val nh + val nl)| ≤
        37 / 2 ^ 69 * |Real.logb 2 (val (ofW64 ax)) / (val nh + val nl)| + 1 / 2 ^ 78 := by
  obtain ⟨fhn, fln, hK, hln, hHb, -, hhnb⟩ := pd_hn (nf := nf) hI hx hpos
  have hu := u_eq
  have hη := η_le
  have hnh0 : val nh ≠ 0 := fun h => by rw [h, abs_zero] at hnh1; norm_num at hnh1
  have big : (2 : ℝ) ^ 40 ≤ 2 ^ (1023 : ℤ) := by norm_num
  set hn := pdHn nf L ax with hhn
  set ln := pdLn nf L ax with hlnd
  set th := rtTh nf L ax nh with hthd
  have eth : th = hn / nh := rfl
  -- `th`
  have hq : |val hn / val nh| ≤ 2202 := (div_half hnh1).trans (by linarith only [hhnb])
  have fth : Fin64 th := div_fin fhn fh hnh0 (hq.trans (by norm_num))
  have eTh : |val th - val hn / val nh| ≤ 1 / 9007199254740992 * |val hn / val nh| + 1 / 2 ^ 200 := by
    have := roundAt_err (val hn / val nh)
    rw [← div_val fh (show Fin64 (hn / nh) from fth), hu] at this; exact this.trans (by linarith only [hη])
  have hq2 := rt_q hnh0 eTh
  have hTn : |val th * val nh| ≤ 1102 := by
    have h1 := abs_sub_abs_le_abs_sub (val th * val nh) (val hn)
    have h2 := mul_le_mul_of_nonneg_left hnh (show (0 : ℝ) ≤ 1 / 2 ^ 200 by norm_num)
    linarith only [h1, hq2, hhnb, h2]
  have bth : |val th| ≤ 4405 := crude eTh hq |>.trans (by norm_num)
  -- `p` and `e`
  obtain ⟨fp, fe, eE⟩ := pdTP_spec nf fth fh (bth.trans (by norm_num)) (hnh.trans (by norm_num))
    (hTn.trans (by norm_num))
  set p := th * nh with hpd
  set e := pdTP nf th nh p with hed
  have eP : |val p - val th * val nh| ≤ 1 / 9007199254740992 * |val th * val nh| + 1 / 2 ^ 200 := by
    have := roundAt_err (val th * val nh)
    rw [← mul_val fp, hu] at this; exact this.trans (by linarith only [hη])
  have bp : |val p| ≤ 2205 := crude eP hTn |>.trans (by norm_num)
  have be : |val e| ≤ 1 := by
    have h1 := abs_sub_abs_le_abs_sub (val e) (val th * val nh - val p)
    have h2 : |val th * val nh - val p| ≤ 1 / 9007199254740992 * |val th * val nh| + 1 / 2 ^ 200 := by
      rw [abs_sub_comm]; exact eP
    linarith only [h1, h2, eE, hTn]
  -- `d1 = hn - p`, `d2 = d1 - e`
  have fd1 : Fin64 (hn - p) := sub_fin fhn fp (by
    have := abs_sub (val hn) (val p); exact this.trans (by linarith only [hhnb, bp, big]))
  have eD1 : |val (hn - p) - (val hn - val p)| ≤ 1 / 9007199254740992 * |val hn - val p| + 1 / 2 ^ 200 := by
    have := roundAt_err (val hn - val p)
    rw [← sub_val fd1, hu] at this; exact this.trans (by linarith only [hη])
  have bd1 : |val (hn - p)| ≤ 8000 := crude (B := 3306) eD1 ((abs_sub _ _).trans (by linarith only [hhnb, bp]))
    |>.trans (by norm_num)
  have fd2 : Fin64 ((hn - p) - e) := sub_fin fd1 fe (by
    have := abs_sub (val (hn - p)) (val e); exact this.trans (by linarith only [bd1, be, big]))
  have eD2 : |val ((hn - p) - e) - (val (hn - p) - val e)| ≤
      1 / 9007199254740992 * |val (hn - p) - val e| + 1 / 2 ^ 200 := by
    have := roundAt_err (val (hn - p) - val e)
    rw [← sub_val fd2, hu] at this; exact this.trans (by linarith only [hη])
  have bd2 : |val ((hn - p) - e)| ≤ 20000 := crude (B := 8001) eD2 ((abs_sub _ _).trans (by linarith only [bd1, be]))
    |>.trans (by norm_num)
  -- `m = th·nl`, `s = ln - m`
  have bthl : |val th * val nl| ≤ 4405 * 2 ^ 20 := by
    have hnl : |val nl| ≤ 2 ^ 20 := by
      rcases hz with h | h
      · rw [h, abs_zero]; positivity
      · have : |val nl| ≤ 1 / 2 ^ 43 * 2 ^ 63 := le_trans hrel
          (mul_le_mul_of_nonneg_left hnh (by norm_num))
        linarith only [this]
    rw [abs_mul]
    exact (mul_le_mul bth hnl (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have fm : Fin64 (th * nl) := mul_fin fth fl (bthl.trans (by norm_num))
  have eM : |val (th * nl) - val th * val nl| ≤ 1 / 9007199254740992 * |val th * val nl| + 1 / 2 ^ 200 := by
    have := roundAt_err (val th * val nl)
    rw [← mul_val fm, hu] at this; exact this.trans (by linarith only [hη])
  have bm : |val (th * nl)| ≤ 2 ^ 34 := crude eM bthl |>.trans (by norm_num)
  have bln : |val ln| ≤ 1 := by
    have := mul_le_mul_of_nonneg_left hHb (show (0 : ℝ) ≤ 1 / 9007199254740992 by norm_num)
    linarith only [hln, this, hη]
  have fs : Fin64 (ln - th * nl) := sub_fin fln fm (by
    have := abs_sub (val ln) (val (th * nl)); exact this.trans (by linarith only [bln, bm, big]))
  have eSv : |val (ln - th * nl) - (val ln - val (th * nl))| ≤
      1 / 9007199254740992 * |val ln - val (th * nl)| + 1 / 2 ^ 200 := by
    have := roundAt_err (val ln - val (th * nl))
    rw [← sub_val fs, hu] at this; exact this.trans (by linarith only [hη])
  have bs : |val (ln - th * nl)| ≤ 2 ^ 36 := crude (B := 1 + 2 ^ 34) eSv ((abs_sub _ _).trans (by linarith only [bln, bm]))
    |>.trans (by norm_num)
  -- `S = d2 + s`, `tl = S/nh`
  have fS : Fin64 (((hn - p) - e) + (ln - th * nl)) := add_fin fd2 fs (by
    have := abs_add_le (val ((hn - p) - e)) (val (ln - th * nl))
    exact this.trans (by linarith only [bd2, bs, big]))
  have eS : |val (((hn - p) - e) + (ln - th * nl)) - (val ((hn - p) - e) + val (ln - th * nl))| ≤
      1 / 9007199254740992 * |val ((hn - p) - e) + val (ln - th * nl)| + 1 / 2 ^ 200 := by
    have := roundAt_err (val ((hn - p) - e) + val (ln - th * nl))
    rw [← add_val fS, hu] at this; exact this.trans (by linarith only [hη])
  have bS : |val (((hn - p) - e) + (ln - th * nl))| ≤ 2 ^ 38 :=
    crude (B := 20000 + 2 ^ 36) eS ((abs_add_le _ _).trans (by linarith only [bd2, bs])) |>.trans (by norm_num)
  have bSn : |val (((hn - p) - e) + (ln - th * nl)) / val nh| ≤ 2 ^ 39 :=
    (div_half hnh1).trans (by linarith only [bS])
  have ftl : Fin64 ((((hn - p) - e) + (ln - th * nl)) / nh) :=
    div_fin fS fh hnh0 (bSn.trans (by norm_num))
  have eTL : |val ((((hn - p) - e) + (ln - th * nl)) / nh) - val (((hn - p) - e) + (ln - th * nl)) / val nh| ≤
      1 / 9007199254740992 * |val (((hn - p) - e) + (ln - th * nl)) / val nh| + 1 / 2 ^ 200 := by
    have := roundAt_err (val (((hn - p) - e) + (ln - th * nl)) / val nh)
    rw [← div_val fh ftl, hu] at this; exact this.trans (by linarith only [hη])
  have etl : rtTl nf L ax nh nl = (((hn - p) - e) + (ln - th * nl)) / nh := rfl
  rw [etl]
  have hln' : |val ln| ≤ 1 / 9007199254740992 * |val hn + val ln| + 1 / 2 ^ 200 := by
    linarith only [hln, hη]
  obtain ⟨r1, r2⟩ := rt_real hK hHb hhnb hln' hnh1 hnh hrel hz hN eTh eP eE eD1 eD2 eM eSv eS eTL
  exact ⟨fth, ftl, r1, r2⟩

end

/-! ## The core -/

/-- `1/2 ≤ |nh|`, `nh + nl = n ≠ 0`. -/
private theorem nh_half {nh nl : ℝ} {N : ℤ} (hs : nh + nl = N) (hN : N ≠ 0)
    (hrel : |nl| ≤ 1 / 2 ^ 43 * |nh|) : 1 / 2 ≤ |nh| := by
  have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN
  have h2 := abs_add_le nh nl
  rw [hs] at h2
  linarith only [h1, h2, hrel, abs_nonneg nh]

set_option maxRecDepth 100000 in
/-- **The core of `rootn`**: within one ulp of `a^(1/n)`, or `+∞` beyond the largest finite value. -/
theorem rtMag_spec {L : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hL : L64Inst L c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9)
    {E : E64Words} {c1 c2 c3 c4 : ℚ} (hE : E64Inst E c1 c2 c3 c4) {ax : BitVec 64}
    (hx : Fin64 (ofW64 ax)) (hpos : 0 < val (ofW64 ax)) {n : BitVec 64} (hn : n ≠ 0) :
    Close64 (rtMag nf L E ax (cvt64F n) (pnNl n)) (val (ofW64 ax) ^ ((1 : ℝ) / n.toInt)) 0 := by
  obtain ⟨fh, fl, hs, -, hrel, hnh⟩ := pn_split n
  have hn0 : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hN0 : (n.toInt : ℝ) ≠ 0 := by exact_mod_cast hn0
  have hnh1 := nh_half hs hn0 hrel
  have hN : val (cvt64F n) + val (pnNl n) ≠ 0 := by rw [hs]; exact hN0
  obtain ⟨fth, ftl, htl, het⟩ := rt_t (nf := nf) hL hx hpos fh fl hnh hnh1 hrel (pnNl_cases n) hN
  rw [hs] at het
  rw [pd_rpow hpos]
  set X := (1 : ℝ) / n.toInt * Real.logb 2 (val (ofW64 ax)) with hXd
  have eX : Real.logb 2 (val (ofW64 ax)) / n.toInt = X := by rw [hXd]; ring
  rw [eX] at het
  have hXb : |X| ≤ 1074 := by
    have hL1 := Mathri.Log2.abs_logb2_le64 hx hpos
    have h1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
    rw [← eX, abs_div, div_le_iff₀ (by linarith only [h1])]
    nlinarith only [hL1, h1, abs_nonneg (Real.logb 2 (val (ofW64 ax)))]
  have hdev : |val (rtTh nf L ax (cvt64F n)) + val (rtTl nf L ax (cvt64F n) (pnNl n)) - X| ≤
      39800 / 2 ^ 69 := by
    have := mul_le_mul_of_nonneg_left hXb (show (0 : ℝ) ≤ 37 / 2 ^ 69 by norm_num)
    linarith only [het, this]
  have hthX : |val (rtTh nf L ax (cvt64F n)) - X| ≤ 1 / 2 ^ 40 - 1 / 2 ^ 50 := by
    have e : val (rtTh nf L ax (cvt64F n)) - X =
        (val (rtTh nf L ax (cvt64F n)) + val (rtTl nf L ax (cvt64F n) (pnNl n)) - X) -
          val (rtTl nf L ax (cvt64F n) (pnNl n)) := by ring
    rw [e]
    have := abs_sub (val (rtTh nf L ax (cvt64F n)) + val (rtTl nf L ax (cvt64F n) (pnNl n)) - X)
      (val (rtTl nf L ax (cvt64F n) (pnNl n)))
    linarith only [this, hdev, htl]
  obtain ⟨hX1, hX2⟩ := abs_le.1 hXb
  obtain ⟨d1, d2⟩ := abs_le.1 hthX
  obtain ⟨fc, vc⟩ := w1024q_spec'
  obtain ⟨fd, vd⟩ := wM1075_spec
  have hr0 := Mathri.Real.two_rpow_pos X
  unfold rtMag
  by_cases c1 : val (rtTh nf L ax (cvt64F n)) < 1024 + 1 / 2 ^ 40
  · rw [ite_eq_left ((lt_dec fth fc).2 (by rw [vc]; exact c1))]
    have c2 : -1075 < val (rtTh nf L ax (cvt64F n)) := by linarith only [d1, hX1]
    rw [ite_eq_left ((lt_dec fd fth).2 (by rw [vd]; exact c2))]
    exact pd_main hE fth ftl c2 c1 (htl.trans (by norm_num)) (hdev.trans (by norm_num))
  · rw [ite_eq_right (fun h => c1 (by have := (lt_dec fth fc).1 h; rwa [vc] at this))]
    push Not at c1
    have hX : 1024 ≤ X := by linarith only [c1, d2]
    refine Or.inr ⟨?_, ?_⟩
    · unfold infOf64; rw [ite_eq_right (not_lt.2 hr0.le)]; rfl
    · rw [abs_of_pos hr0, zpow_zero, one_mul, max64_def]
      have := Mathri.Exp2.zpow_two_rpow (k := 1024) (by exact_mod_cast hX)
      have hu : 0 ≤ ulp ((2 : ℝ) ^ X) := le_trans (two_zpow_pos _).le (ulp64_ge_min _)
      have h2 : (2 : ℝ) ^ (1024 : ℤ) = 2 ^ 1024 := by norm_cast
      have h3 : (0 : ℝ) < 2 ^ 971 := by positivity
      linarith only [this, hu, h2, h3]

end Mathri.Rootn
