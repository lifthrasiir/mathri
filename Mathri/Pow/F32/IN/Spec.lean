/-
**`powf_in`, `pownf_in` and `powrf_in` enclose `x^y` strictly** (axioms
`Mathri.TMD.powf_in_tmd`, `Mathri.TMD.pownf_in_tmd`).

The core encloses `X^yd` (`pwMag_inG`) once `X^yd` is a binary32 or farther than `2^-100·X^yd`
from every binary32 (`PowNear`) for `|yd| > 0x1.715476p-32`:

* binary32 `y` (`powf_near`): in the searched ranges the axiom `powf_in_tmd`; outside them
  `|y| > 0x1.715476p-32` leaves only the huge `|y|`, where `x = 1` or `x^y < 2^-150`, far from
  every binary32 (`tiny_far`);
* `pownf`: `|n| < 2^24` is a binary32 `y`; `2^24 ≤ |n| < 2^53` is the axiom `pownf_in_tmd`; for
  `|n| ≥ 2^53`, `x = 1` or the core says `+0` or `+∞` on `X^n` below `2^-150` or from `2^128` up
  (`pwMag_big`).

The shells give the strict enclosure on the domain and Annex F's special values at both ends
(`Mathri.Pow.powfGI_dom`, `Mathri.Pow.powfGI_ends`).
-/
module

public import Mathri.Pow.F32.IN.Shell
public import Mathri.Pow.F32.IN.Mag
import Mathri.Pow.F32.IN.TMD
import Mathri.Pow.F32.CR.Far
import Mathri.Pow.F32.CR.Spec
import Mathri.Pow.F32.Shell
import Mathri.F64.Cvt
public import Mathri.Pow.F32.PownBig

@[expose] public section

namespace Mathri.Pow

open Mathri.F64 Mathri.Exp2 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

set_option exponentiation.threshold 2000

/-- Below `2^-150`, every binary32 is farther than `v` itself. -/
private theorem tiny_far {v : ℝ} (h0 : 0 < v) (h : v ≤ (1 - 1 / 2 ^ 20) / 2 ^ 150) :
    ∀ z : Binary32, F32.Fin32 z → v / 2 ^ 100 < |F32.val z - v| := by
  intro z hz
  have hv : v / 2 ^ 100 < v := by linarith only [h0]
  rcases le_or_gt (F32.val z) 0 with hn | hp
  · rw [abs_of_nonpos (by linarith only [hn, h0])]; linarith only [hn, hv]
  · have hb := (val_pos_bounds hz hp).1
    rw [abs_of_pos (by linarith only [hb, h])]
    have c : (1 - 1 / 2 ^ 20 : ℝ) / 2 ^ 150 + (1 - 1 / 2 ^ 20) / 2 ^ 150 ≤ 1 / 2 ^ 149 := by norm_num
    linarith only [hb, h, c, hv]

private theorem one_near : PowNear 1 := by
  have e := of_toRat32' (v := (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32)) (q := 1)
    (by decide +kernel)
  exact .inl ⟨_, e.1, by rw [e.2, Rat.cast_one]⟩

/-- **`x^y` is a binary32 or far from every binary32** for `|y| > 0x1.715476p-32`. -/
theorem powf_near {x y : Binary32} (hx : F32.Fin32 x) (h0 : 0 < F32.val x) (hy : F32.Fin32 y)
    (hY : 0x1715476 / 2 ^ 56 < |F32.val y|) (hv1 : 1 / 2 ^ 151 ≤ powR (F32.val x) (F32.val y))
    (hv2 : powR (F32.val x) (F32.val y) ≤ 2 ^ 128) : PowNear (powR (F32.val x) (F32.val y)) := by
  by_cases hs : Mathri.TMD.powfSearched (ExecFloat.Binary.toNatBits y)
  · have h := Mathri.TMD.powf_in_tmd x y hx h0 hy hs hv1 hv2
    by_cases he : ∃ z : Binary32, F32.Fin32 z ∧ F32.val z = powR (F32.val x) (F32.val y)
    · exact .inl he
    · exact .inr fun z hz => (h z hz).resolve_left fun e => he ⟨z, hz, e⟩
  rcases powf_unsearched hy hs with h | h
  · exfalso
    rcases h with ⟨a, b⟩ | ⟨a, b⟩
    · rw [abs_of_nonneg a] at hY
      have c : (0x13d46d6 / 2 ^ 56 : ℝ) < 0x1715476 / 2 ^ 56 := by norm_num
      linarith only [b, hY, c]
    · rw [abs_of_nonpos b] at hY; linarith only [a, hY]
  rcases powf_huge hx h0 h hv1 hv2 with h1 | h1
  · rw [h1, powR, Real.one_rpow]; exact one_near
  · exact .inr (tiny_far (by unfold powR; exact Real.rpow_pos_of_pos h0 _) h1)

/-- The magnitude on the binary64 of a finite binary32 `y ≠ 0`. -/
private theorem pwMag_in {W : L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ} (hL : L2Inst W a1 a2 a3 a4 a5 a6 a7)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {y : Binary32} (hyf : F32.Fin32 y) (hy0 : F32.val y ≠ 0) :
    InN (pwMag (l2KerF W) E (pwTailIn DL DE) ax (extF y)).toNat (F32.val (ofW32 ax) ^ F32.val y) := by
  obtain ⟨hyd, hydv⟩ := ext_spec hyf
  have := pwMag_inG hL hE hI hDL hLL hDE hEL hxf hx0 hyd (by rw [hydv]; exact abs_ge_149 hyf hy0)
    (by rw [hydv]; exact abs_le_128 hyf)
    (fun a b c => by rw [hydv] at a b c ⊢; exact powf_near hxf hx0 hyf a b c)
  rwa [hydv] at this

/-- **`powf_in` encloses `x^y` strictly** (axiom `Mathri.TMD.powf_in_tmd`). -/
theorem powf_in {W : L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ} (hL : L2Inst W a1 a2 a3 a4 a5 a6 a7)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true) :
    PowSpec32In (fun x y => ((powfGI (pwMag (l2KerF W) E (pwTailIn DL DE)) x y).1,
      (powfGI (pwMag (l2KerF W) E (pwTailIn DL DE)) x y).2.1)) :=
  ⟨fun _ _ hd => powfGI_dom _ (fun _ _ h1 h2 h3 h4 => pwMag_in hL hE hI hDL hLL hDE hEL h1 h2 h3 h4) hd,
    (powfGI_ends _).1, (powfGI_ends _).2⟩

/-- **`powrf_in` encloses `x^y` strictly** (axiom `Mathri.TMD.powf_in_tmd`). -/
theorem powrf_in {W : L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ} (hL : L2Inst W a1 a2 a3 a4 a5 a6 a7)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true) :
    PowrSpec32In (fun x y => ((powrfGI (pwMag (l2KerF W) E (pwTailIn DL DE)) x y).1,
      (powrfGI (pwMag (l2KerF W) E (pwTailIn DL DE)) x y).2.1)) :=
  ⟨fun _ _ hd => powrfGI_dom _ (fun _ _ h1 h2 h3 h4 => pwMag_in hL hE hI hDL hLL hDE hEL h1 h2 h3 h4) hd,
    (powrfGI_ends _).1, (powrfGI_ends _).2⟩

/-- An integer `|n| < 2^24` is a finite binary32. -/
private theorem int_f32 {n : ℤ} (hn : |n| < 2 ^ 24) : ∃ y : Binary32, F32.Fin32 y ∧ F32.val y = n := by
  have hn53 : |n| < 2 ^ 53 := lt_trans hn (by norm_num)
  obtain ⟨hf, hv⟩ := cvt64_spec (BitVec.ofInt 64 n)
  have ht : (BitVec.ofInt 64 n).toInt = n := by
    rw [BitVec.toInt_ofInt]
    apply Int.bmod_eq_of_le <;> [skip; skip] <;>
      · have := abs_lt.1 hn; push_cast at this ⊢; omega
  rw [ht, roundAt_of_onGrid (onGrid_int _ hn53)] at hv
  have hr : |val (cvt64F (BitVec.ofInt 64 n))| ≤ 2 ^ (127 : ℤ) := by
    rw [hv]
    have : ((|n| : ℤ) : ℝ) ≤ 2 ^ 24 := by exact_mod_cast hn.le
    rw [← Int.cast_abs]; exact this.trans (by norm_num)
  obtain ⟨hyf, hyv⟩ := rnd_spec hf hr
  refine ⟨_, hyf, ?_⟩
  rw [hyv, hv]
  exact F32.roundAt_of_onGrid ⟨n, 0, by simp, hn, by norm_num⟩

/-- `X^n` is a binary32 or far from every binary32, for `1 ≤ |n|`. -/
private theorem pown_near {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {n : ℤ} (hn : n ≠ 0) (hv1 : 1 / 2 ^ 151 ≤ F32.val (ofW32 ax) ^ (n : ℝ))
    (hv2 : F32.val (ofW32 ax) ^ (n : ℝ) ≤ 2 ^ 128) : PowNear (F32.val (ofW32 ax) ^ (n : ℝ)) := by
  by_cases hs : |n| < 2 ^ 24
  · obtain ⟨y, hyf, hyv⟩ := int_f32 hs
    have hY : 0x1715476 / 2 ^ 56 < |F32.val y| := by
      rw [hyv, ← Int.cast_abs]
      have : (1 : ℝ) ≤ ((|n| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hn
      linarith only [this, show (0x1715476 / 2 ^ 56 : ℝ) < 1 by norm_num]
    have := powf_near hxf hx0 hyf hY (by rw [hyv]; exact hv1) (by rw [hyv]; exact hv2)
    rwa [hyv] at this
  · rw [Real.rpow_intCast] at hv1 hv2 ⊢
    exact .inr (Mathri.TMD.pownf_in_tmd _ n hxf hx0 (not_lt.1 hs) hv1 hv2)

/-- **The enclosing magnitude on `(double)n`**, for finite `X > 0` and `n ≠ 0`. -/
private theorem pwnMag_in {W : L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ} (hL : L2Inst W a1 a2 a3 a4 a5 a6 a7)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {n : BitVec 64} (hn : n ≠ 0) :
    InN (pwMag (l2KerF W) E (pwTailIn DL DE) ax (cvt64F n)).toNat (F32.val (ofW32 ax) ^ n.toInt) := by
  obtain ⟨hcf, hcv⟩ := cvt64_spec n
  obtain ⟨hb1, hb2, hY63⟩ := cvt_big n
  have hy128 : |val (cvt64F n)| ≤ 2 ^ (128 : ℤ) := hY63.trans (by norm_num)
  have hn0 : n.toInt ≠ 0 := fun h => hn (BitVec.eq_of_toInt_eq (by rw [h]; rfl))
  have hn1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn0
  by_cases hs : |n.toInt| < 2 ^ 53
  · have hY : val (cvt64F n) = (n.toInt : ℝ) := by rw [hcv]; exact roundAt_of_onGrid (onGrid_int _ hs)
    have := pwMag_inG hL hE hI hDL hLL hDE hEL hxf hx0 hcf
      (by rw [hY]; exact le_trans (by norm_num) hn1) hy128
      (fun _ a b => by rw [hY] at a b ⊢; exact pown_near hxf hx0 hn0 a b)
    rwa [hY, Real.rpow_intCast] at this
  have hn53 : 2 ^ 53 ≤ |(n.toInt : ℝ)| := by
    have : (2 : ℤ) ^ 53 ≤ |n.toInt| := not_lt.1 hs
    rw [← Int.cast_abs]; exact_mod_cast this
  by_cases hx1 : F32.val (ofW32 ax) = 1
  · have hYa : 2 ^ 53 ≤ |val (cvt64F n)| := by
      rcases le_abs'.1 hn53 with h | h
      · rw [abs_of_neg (by linarith only [hb2 h])]; linarith only [hb2 h]
      · rw [abs_of_pos (by linarith only [hb1 h])]; exact hb1 h
    have := pwMag_inG hL hE hI hDL hLL hDE hEL hxf hx0 hcf (le_trans (by norm_num) hYa) hy128
      (fun _ _ _ => by rw [hx1, Real.one_rpow]; exact one_near)
    rwa [hx1, Real.one_rpow, ← one_zpow (α := ℝ) n.toInt, ← hx1] at this
  rcases pwMag_big hL E (pwTailIn DL DE) hxf hx0 hx1 hn53 with ⟨hm, hr⟩ | ⟨hm, hr⟩
  · rw [hm]; exact in_zero (zpow_pos hx0 _) (lt_of_lt_of_le hr (by norm_num))
  · rw [hm]; exact in_inf (lt_of_lt_of_le (by norm_num) hr)

/-- **`pownf_in` encloses `x^n` strictly** (axioms `Mathri.TMD.powf_in_tmd` and
`Mathri.TMD.pownf_in_tmd`). -/
theorem pownf_in {W : L2Words} {a1 a2 a3 a4 a5 a6 a7 : ℚ} (hL : L2Inst W a1 a2 a3 a4 a5 a6 a7)
    {E : E2Words} {c1 c2 c3 c4 c5 : ℚ} (hE : E2Inst E c1 c2 c3 c4 c5)
    {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true) {DE : A64Data}
    (hDE : A64DataOK DE = true) (hEL : A64LinOK DE = true) :
    PownSpec32In (fun x n => ((pownfGI (pwMag (l2KerF W) E (pwTailIn DL DE)) x n).1,
      (pownfGI (pwMag (l2KerF W) E (pwTailIn DL DE)) x n).2.1)) :=
  ⟨fun _ _ hxf hx0 => pownfGI_dom _ (fun hn _ h1 h2 => pwnMag_in hL hE hI hDL hLL hDE hEL h1 h2 hn)
    hxf hx0, (pownfGI_ends _).1, (pownfGI_ends _).2⟩

end Mathri.Pow
