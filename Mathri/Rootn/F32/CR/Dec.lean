/-
The decoding step of `rootnf_cr` (`rtDec_spec`), from a word `c` with `RN(p) = c` for a `p` just
below `R = X^(1/n)`:

* `|n| ≥ 2^32`: `R` is within `2^-25.2` of `1` (`R_big`), which it rounds to;
* otherwise `R` is at least `R/2^100` from the midpoint `M` above `c` (`rt_side`: the axiom
  `Mathri.TMD.rootnf_tmd`; beyond its range `R < 2^-151 < M` or `R > 2^128 > M` by far), so
  `d = log2 X - n·log2 M = n·(log2 R - log2 M)` is at least `2^-100` in magnitude
  (`Mathri.Rootn.log_sep`), with `|n·log2 M| ≤ 2000` (`rt_hB`): the comparison
  (`Mathri.Rootn.rtCmp_spec`) tells the side of `M`, and `Mathri.Rootn.bracket` gives `RN(R)` on
  each side.
-/
module

public import Mathri.Rootn.F32.CR.Mid
public import Mathri.Rootn.F32.CR.CmpSpec
public import Mathri.Rootn.F32.CR.Core
public import Mathri.Pow.F32.CR.Spec
public import Mathri.Rootn.Spec
import Mathri.Rootn.F32.CR.TMD
import Mathri.Rootn.F32.P0.Mag
import Mathri.Pow.F32.Kernel
import Mathri.Pow.F32.CR.Far
import Mathri.Log2.F32.Spec
import Mathri.F64.Cvt
import Mathri.Real.Exp2
import Mathri.Real.Log2
import Mathri.Log2.F64.CR.AccKernel

@[expose] public section

namespace Mathri.Rootn

open Mathri.F64 Mathri.Pow Mathri.Exp2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2

set_option exponentiation.threshold 2000
set_option maxRecDepth 10000

/-! ## The decoding step -/

/-- **Big `n`**: for `|N| ≥ 2^32`, `R` lies in `(1 - 2^-25, 1 + 2^-24)`. -/
theorem R_big {X : ℝ} (hx0 : 0 < X) (hℓ : |Real.logb 2 X| ≤ 150) {N : ℤ} (hN : 2 ^ 32 ≤ |N|) :
    1 - 1 / 2 ^ 25 < X ^ ((1 : ℝ) / N) ∧ X ^ ((1 : ℝ) / N) < 1 + 1 / 2 ^ 24 := by
  have hN' : (2 : ℝ) ^ 32 ≤ |(N : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast hN
  have hl : |1 / (N : ℝ) * Real.logb 2 X| ≤ 150 / 2 ^ 32 := by
    rw [abs_mul, abs_div, abs_one]
    calc 1 / |(N : ℝ)| * |Real.logb 2 X| ≤ 1 / 2 ^ 32 * 150 :=
          mul_le_mul (one_div_le_one_div_of_le (by norm_num) hN') hℓ (abs_nonneg _) (by norm_num)
      _ = 150 / 2 ^ 32 := by ring
  have hL0 := Mathri.Real.log2_pos
  have hL : Real.log 2 < 7 / 10 := by
    have := Mathri.Real.ln2_mem.2
    have : (Mathri.Real.ln2Hi : ℝ) < 7 / 10 := by unfold Mathri.Real.ln2Hi; norm_num
    linarith
  set u := 1 / (N : ℝ) * Real.logb 2 X * Real.log 2 with hu
  have hu1 : |u| ≤ 105 / 2 ^ 32 := by
    rw [hu, abs_mul, abs_of_pos hL0]
    calc |1 / (N : ℝ) * Real.logb 2 X| * Real.log 2 ≤ 150 / 2 ^ 32 * (7 / 10) :=
          mul_le_mul hl hL.le hL0.le (by norm_num)
      _ = 105 / 2 ^ 32 := by ring
  rw [rpow_eq_two_rpow hx0, Mathri.Real.two_rpow_eq, ← hu]
  have e1 := Real.add_one_le_exp u
  have e2 := Real.abs_exp_sub_one_le (hu1.trans (by norm_num))
  have hu' := abs_le.1 hu1
  have e2' := (abs_le.1 e2).2
  constructor
  · linarith only [e1, hu'.1]
  · have : 2 * |u| ≤ 210 / 2 ^ 32 := by linarith only [hu1]
    linarith only [e2', this]

/-- `1.0` is `RN` of a real in `(1 - 2^-25, 1 + 2^-24)`. -/
theorem rn32_near_one {r : ℝ} (h1 : 1 - 1 / 2 ^ 25 < r) (h2 : r < 1 + 1 / 2 ^ 24) :
    RN32 (ofW32 0x3f800000#32) r := by
  have hr : |r| < ovf32 := by
    rw [abs_of_pos (by linarith only [h1]), ovf32_eq]; linarith only [h2]
  have h1' : |(1 : ℝ)| < ovf32 := by rw [ovf32_eq]; norm_num
  obtain ⟨f, v⟩ := rn32_one.1 h1'
  have e : ofW32 0x3f800000#32 = ExecFloat.Binary.ofNatBits 0x3f800000 := rfl
  rw [e]
  refine ⟨fun _ => ⟨f, ?_⟩, fun h => absurd h (not_le.2 hr)⟩
  rw [v, roundAt_one (by norm_num) (by norm_num), roundAt_one h1 h2]

/-- `log2 X = n·log2 R` for `R = X^(1/n)`. -/
theorem logb_R {X : ℝ} (hx0 : 0 < X) {N : ℤ} (hN : N ≠ 0) :
    Real.logb 2 (X ^ ((1 : ℝ) / N)) * N = Real.logb 2 X := by
  rw [Real.logb_rpow_eq_mul_logb_of_pos hx0]
  have : (N : ℝ) ≠ 0 := by exact_mod_cast hN
  field_simp

/-- The smallest midpoint, `2^-150`. -/
theorem midW_zero : midW 0 = 1 / 2 ^ 150 := by
  rw [midW_eq]; unfold kW sW; norm_num

/-- **The side of the midpoint**: for `|n| < 2^32`, `R` is at least `R/2^100` away from `M`. -/
theorem rt_side {x : Binary32} (hxf : F32.Fin32 x) (hx0 : 0 < F32.val x) {N : ℤ} (hN0 : N ≠ 0)
    (hN : |N| < 2 ^ 32) (c : ℕ) (hc : c < 0x7f800000) :
    F32.val x ^ ((1 : ℝ) / N) / 2 ^ 100 ≤ F32.val x ^ ((1 : ℝ) / N) - midW c ∨
      F32.val x ^ ((1 : ℝ) / N) / 2 ^ 100 ≤ midW c - F32.val x ^ ((1 : ℝ) / N) := by
  set R := F32.val x ^ ((1 : ℝ) / N) with hRd
  have hR0 : 0 < R := Real.rpow_pos_of_pos hx0 _
  have hM0 : 1 / 2 ^ 150 ≤ midW c := midW_zero ▸ midW_mono (Nat.zero_le c)
  have hM1 : midW c ≤ ovf32 := midW_max ▸ midW_mono (by omega)
  by_cases hlo : R < 1 / 2 ^ 151
  · right; linarith only [hlo, hM0, hR0]
  by_cases hhi : 2 ^ 128 < R
  · left
    have ho : ovf32 = 2 ^ 128 * (1 - 1 / 2 ^ 25) := by rw [ovf32_def]; norm_num
    have k : 2 ^ 128 * (1 - 1 / 2 ^ 25) ≤ R * (1 - 1 / 2 ^ 25) :=
      mul_le_mul_of_nonneg_right hhi.le (by norm_num)
    linarith only [k, hM1, ho, hR0]
  have hT := Mathri.TMD.rootnf_tmd x N hxf hx0 hN0 hN (not_lt.1 hlo) (not_lt.1 hhi)
  have := not_near_mid c hT
  rw [not_and_or, not_lt, not_lt] at this
  rcases this with h | h
  · left; linarith only [h]
  · right; linarith only [h]

/-- **`|n·log2 M| ≤ 2000`** for the midpoint `M` above `c`. -/
theorem rt_hB {X : ℝ} (hx0 : 0 < X) (hℓ : |Real.logb 2 X| ≤ 150) {N : ℤ} (hN0 : N ≠ 0)
    (hN : |N| < 2 ^ 32) {c : ℕ} (hc : c < 0x7f800000) {p : ℝ}
    (hp1 : p ≤ X ^ ((1 : ℝ) / N)) (hp2 : X ^ ((1 : ℝ) / N) * (1 - 1 / 2 ^ 38) ≤ p)
    (hcp : F32.wordVal c = Model.roundAt F32.fmt p) :
    |Real.logb 2 (midW c) * N| ≤ 2000 := by
  have hM0 : 1 / 2 ^ 150 ≤ midW c := midW_zero ▸ midW_mono (Nat.zero_le c)
  have hM1 : midW c ≤ ovf32 := midW_max ▸ midW_mono (by omega)
  have hMp : 0 < midW c := lt_of_lt_of_le (by norm_num) hM0
  have hone : |N| = 1 ∨ 2 ≤ |N| := by have := Int.one_le_abs hN0; omega
  rcases hone with h1 | h2
  · rw [abs_mul, ← Int.cast_abs, h1, Int.cast_one, mul_one, abs_le]
    have a : Real.logb 2 (1 / 2 ^ 150) ≤ Real.logb 2 (midW c) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) hM0
    have b : Real.logb 2 (midW c) ≤ Real.logb 2 (2 ^ (128 : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) hMp (hM1.trans (by rw [ovf32_eq]; norm_num))
    have a' : Real.logb 2 (1 / 2 ^ 150) = -150 := by
      rw [show (1 : ℝ) / 2 ^ 150 = 2 ^ (-150 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at b
    rw [a'] at a
    constructor <;> linarith only [a, b]
  · obtain ⟨r1, -⟩ := R_n2 hx0 hℓ h2
    set R := X ^ ((1 : ℝ) / N) with hRd
    have hR0 : 0 < R := Real.rpow_pos_of_pos hx0 _
    obtain ⟨-, -, hb⟩ := bracket hc hR0 hp1 hp2 hcp
    obtain ⟨-, hm1, hm2⟩ := hb (le_trans (by norm_num) r1)
    have hn := log_near hR0 hm1 hm2
    have hX := logb_R hx0 hN0
    rw [← hRd] at hX
    have hN' : |(N : ℝ)| ≤ 2 ^ 32 := by
      rw [← Int.cast_abs]; exact_mod_cast hN.le
    have e : Real.logb 2 (midW c) * N =
        Real.logb 2 X + (Real.logb 2 (midW c) - Real.logb 2 R) * N := by rw [← hX]; ring
    rw [e]
    have k : |(Real.logb 2 (midW c) - Real.logb 2 R) * N| ≤ 145 / 100 / 2 ^ 22 * 2 ^ 32 := by
      rw [abs_mul]; exact mul_le_mul hn hN' (abs_nonneg _) (by norm_num)
    have k' : (145 : ℝ) / 100 / 2 ^ 22 * 2 ^ 32 ≤ 1850 := by norm_num
    calc _ ≤ |Real.logb 2 X| + |(Real.logb 2 (midW c) - Real.logb 2 R) * N| := abs_add_le _ _
      _ ≤ 2000 := by linarith only [hℓ, k, k']

private theorem bv64 (k : ℕ) (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem ge_150 {X : ℝ} (hx0 : 0 < X) (hℓ : |Real.logb 2 X| ≤ 150) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ X := by
  have h := (abs_le.1 hℓ).1
  calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ ((-150 : ℤ) : ℝ) := by rw [Mathri.Real.two_rpow_int]; norm_num
    _ ≤ 2 ^ Real.logb 2 X := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact h)
    _ = X := Real.rpow_logb (by norm_num) (by norm_num) hx0

private theorem succ_word {cw : BitVec 32} (hc : cw.toNat < 0x7f800000) :
    (cw + 1#32).toNat = cw.toNat + 1 := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

set_option maxHeartbeats 800000 in
/-- **The decoding step**: from `c` with `RN(p) = c` for a `p` just below `R`, `RN(R)`. -/
theorem rtDec_spec {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {n : BitVec 64} (hn : n ≠ 0) {cw : BitVec 32} {p : ℝ} (hc : cw.toNat < 0x7f800000)
    (hcp : F32.wordVal cw.toNat = Model.roundAt F32.fmt p)
    (hp1 : p ≤ F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt))
    (hp2 : F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) * (1 - 1 / 2 ^ 38) ≤ p) :
    (rtDec DL ax n cw).toNat < 2 ^ 31 ∧
      RN32 (ofW32 (rtDec DL ax n cw)) (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)) := by
  have hℓ := Mathri.Log2.abs_logb2_le hxf hx0
  have hN0 : n.toInt ≠ 0 := toInt_ne' hn
  have hR0 : 0 < F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) := Real.rpow_pos_of_pos hx0 _
  unfold rtDec
  by_cases hs : |n.toInt| < 2 ^ 32
  swap
  · have hs' : ¬ (n + 0xffffffff#64).toNat < (0x1ffffffff#64).toNat := fun h => hs ((smallN_iff n).1 h)
    simp only [decide_eq_false hs', Bool.false_eq_true, ite_false]
    obtain ⟨a, b⟩ := R_big hx0 hℓ (not_lt.1 hs)
    exact ⟨by decide, rn32_near_one a b⟩
  have hs' : (n + 0xffffffff#64).toNat < (0x1ffffffff#64).toNat := (smallN_iff n).2 hs
  simp only [decide_eq_true hs', ite_true]
  -- the three binary64 inputs
  obtain ⟨xf, xv⟩ := ext_spec hxf
  obtain ⟨md, mf, mv, mw⟩ := wMid_spec hc
  obtain ⟨nf, nv⟩ := cvt_small (n := n) (lt_trans hs (by norm_num))
  have hM0 : 1 / 2 ^ 150 ≤ midW cw.toNat := midW_zero ▸ midW_mono (Nat.zero_le _)
  have hMp : 0 < midW cw.toNat := lt_of_lt_of_le (by norm_num) hM0
  have hN1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
  have hN2 : |(n.toInt : ℝ)| ≤ 2 ^ (128 : ℤ) := by
    rw [← Int.cast_abs]
    have : ((|n.toInt| : ℤ) : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hs.le
    exact this.trans (by norm_num)
  have hB := rt_hB hx0 hℓ hN0 hs hc hp1 hp2 hcp
  obtain ⟨P1, P2, dneg, dpos, -⟩ := rtCmp_spec hI hDL xf (by rw [xv]; exact ge_150 hx0 hℓ)
    (by rw [xv]; exact hℓ.trans (by norm_num)) mf
    (by rw [mv]; exact le_trans (by norm_num) hM0) nf (by rw [nv]; exact hN1)
    (by rw [nv]; exact hN2) (by rw [mv, nv]; exact hB)
  rw [xv, mv, nv] at dneg dpos
  have hH := (L64AccOK_spec hDL).2.2.2.2.2.2
  have hr := rtCmpIR_eval (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) hLL hH
    (ρ := .cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF (ofW32 ax))))
      (.cons (wMid cw) (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cvt64F n))) .nil)))
    (Γ := [.u64, .u64, .u64]) (wx := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF (ofW32 ax))))
    (wm := wMid cw) (wn := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cvt64F n))) rfl rfl rfl
    (by rw [bv64 _ (toNatBits_lt64 _)]; exact P1)
    (by rw [bv64 _ (toNatBits_lt64 _), mw]; exact P2)
  rw [hr, bv64 _ (toNatBits_lt64 _), bv64 _ (toNatBits_lt64 _), mw]
  generalize rtCmp DL (ExecFloat.Binary.toNatBits (extF (ofW32 ax))) (ExecFloat.Binary.toNatBits md)
    (ExecFloat.Binary.toNatBits (cvt64F n)) = k at *
  -- `d = (log2 R - log2 M)·n`
  have key : Real.logb 2 (F32.val (ofW32 ax)) - Real.logb 2 (midW cw.toNat) * n.toInt =
      (Real.logb 2 (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)) - Real.logb 2 (midW cw.toNat)) *
        n.toInt := by
    rw [← logb_R hx0 hN0]; ring
  rw [key] at dneg dpos
  obtain ⟨br1, br2, -⟩ := bracket hc hR0 hp1 hp2 hcp
  have hsg := negN_iff n
  have hNs : n.toInt ≤ -1 ∨ 1 ≤ n.toInt := by omega
  have hNr : ((n.toInt : ℝ) ≤ -1) ∨ (1 ≤ (n.toInt : ℝ)) := by
    rcases hNs with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  rcases rt_side hxf hx0 hN0 hs cw.toNat hc with hL | hG
  · -- `R` above the midpoint: `c + 1`
    have ha := (log_sep hR0 hMp).1 hL
    have hRM : midW cw.toNat < F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) := by
      have : 0 < F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) / 2 ^ 100 := by positivity
      linarith only [hL, this]
    have hup : (if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then
        decide (BitVec.ofNat 32 k = 1#32) else decide (BitVec.ofNat 32 k = 2#32)) = true := by
      rcases hNs with h | h
      · have hk := dneg (by
          rcases hNr with h' | h'
          · have := mul_le_mul_of_nonneg_left h' (le_trans (by norm_num) ha)
            linarith only [this, ha]
          · exfalso; have : (1 : ℝ) ≤ -1 := h'.trans (by exact_mod_cast h); norm_num at this)
        rw [ite_eq_left (decide_eq_true (hsg.2 (by omega))), hk]; decide
      · have hk := dpos (by
          rcases hNr with h' | h'
          · exfalso; have : (1 : ℝ) ≤ -1 := (by exact_mod_cast h : (1 : ℝ) ≤ n.toInt).trans h'
            norm_num at this
          · have := mul_le_mul_of_nonneg_left h' (le_trans (by norm_num) ha)
            linarith only [this, ha])
        rw [ite_eq_right (by rw [decide_eq_true_eq, hsg]; omega), hk]; decide
    rw [ite_eq_left hup]
    have h1 := succ_word hc
    refine ⟨by omega, ?_⟩
    show RN32 (ExecFloat.Binary.ofNatBits (cw + 1#32).toNat) _
    rw [h1]
    exact br2 hRM
  · -- `R` below the midpoint: `c`
    have ha := (log_sep hR0 hMp).2 hG
    have hRM : F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) < midW cw.toNat := by
      have : 0 < F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) / 2 ^ 100 := by positivity
      linarith only [hG, this]
    have hup : ¬ (if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then
        decide (BitVec.ofNat 32 k = 1#32) else decide (BitVec.ofNat 32 k = 2#32)) = true := by
      rcases hNs with h | h
      · have hk := dpos (by
          rcases hNr with h' | h'
          · have := mul_le_mul_of_nonneg_left h' (le_trans (by norm_num) ha)
            linarith only [this, ha]
          · exfalso; have : (1 : ℝ) ≤ -1 := h'.trans (by exact_mod_cast h); norm_num at this)
        rw [ite_eq_left (decide_eq_true (hsg.2 (by omega))), hk]; decide
      · have hk := dneg (by
          rcases hNr with h' | h'
          · exfalso; have : (1 : ℝ) ≤ -1 := (by exact_mod_cast h : (1 : ℝ) ≤ n.toInt).trans h'
            norm_num at this
          · have := mul_le_mul_of_nonneg_left h' (le_trans (by norm_num) ha)
            linarith only [this, ha])
        rw [ite_eq_right (by rw [decide_eq_true_eq, hsg]; omega), hk]; decide
    rw [ite_eq_right hup]
    exact ⟨by omega, br1 hRM⟩

end Mathri.Rootn
