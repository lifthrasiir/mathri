/-
The decoding step of `rootnf_in` (`Mathri.Rootn.rfDecIn`): from the positive word `c` of a value
`g` within `2^-38·R` of `R = X^(1/n)`, a word of `Mathri.Pow.InN` that encloses `R`
(`rfDecIn_spec`).

For `|n| < 2^32`, the axiom `Mathri.TMD.rootnf_in_tmd` puts `R` on `g` or more than `2^-100·R` away
from it, so the sign of `log2 X - n·log2 g` (`rtCmp`, exact to well below `2^-100`) decides between
`[c, c]`, `[c, c + 1]` and `[c - 1, c]`; the binary32 spacing (`Mathri.F32.gap`) keeps `R` below the
next binary32 above `g` and above the one below. For `|n| ≥ 2^32`, `R` is within `2^-24` of `1` and
on the side of `1` that `x` and the sign of `n` give.
-/
module

public import Mathri.Rootn.F32.IN.Fn
public import Mathri.Pow.F32.IN.Ends
public import Mathri.Rootn.F32.CR.CmpSpec
public import Mathri.Log2.F64.CR.AccSpec
import Mathri.Rootn.F32.IN.TMD
import Mathri.Rootn.F32.IN.TailSpec
import Mathri.Rootn.F32.CR.Dec
import Mathri.Rootn.F32.CR.Core
import Mathri.Rootn.F32.CR.Mid
import Mathri.Rootn.F32.CR.Grid
import Mathri.Pow.F32.Shell
import Mathri.Log2.F32.Spec
import Mathri.F64.Cvt
import Mathri.F32.Interval
import Mathri.F32.EndsX

@[expose] public section

namespace Mathri.Rootn

open Mathri.IR Mathri.F64 Mathri.Pow FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Log2

set_option exponentiation.threshold 2000

private theorem val_w (w : ℕ) (q : ℚ) (h : ExecFloat.Binary.toRat? (ExecFloat.Binary.ofNatBits w : Binary32) = some q) :
    F32.val (ExecFloat.Binary.ofNatBits w : Binary32) = q := (of_toRat32' h).2

private theorem in_up {v : ℝ} (h1 : 1 < v) (h2 : v < 1 + 1 / 2 ^ 23) : InN 0x3f800000 v := by
  have e0 := val_w 0x3f800000 1 (by decide +kernel)
  have e1 := val_w 0x3f800001 (1 + 1 / 2 ^ 23) (by decide +kernel)
  refine ⟨0x3f800000, 0x3f800001, by norm_num, .inl ⟨rfl, .inl rfl⟩,
    enclX_step (by norm_num) ?_ (.inr ?_)⟩
  · rw [e0]; push_cast; exact h1
  · rw [show (0x3f800000 + 1 : ℕ) = 0x3f800001 from rfl, e1]; push_cast; exact h2

private theorem in_dn {v : ℝ} (h1 : 1 - 1 / 2 ^ 24 < v) (h2 : v < 1) : InN 0x3f7fffff v := by
  have e0 := val_w 0x3f7fffff (1 - 1 / 2 ^ 24) (by decide +kernel)
  have e1 := val_w 0x3f800000 1 (by decide +kernel)
  refine ⟨0x3f7fffff, 0x3f800000, by norm_num, .inl ⟨rfl, .inl rfl⟩,
    enclX_step (by norm_num) ?_ (.inr ?_)⟩
  · rw [e0]; push_cast; exact h1
  · rw [show (0x3f7fffff + 1 : ℕ) = 0x3f800000 from rfl, e1]; push_cast; exact h2

private theorem bv64 (k : ℕ) (hk : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem ge_150 {X : ℝ} (hx0 : 0 < X) (hℓ : |Real.logb 2 X| ≤ 150) :
    (2 : ℝ) ^ (-1022 : ℤ) ≤ X := by
  have h := (abs_le.1 hℓ).1
  calc (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ ((-150 : ℤ) : ℝ) := by rw [Mathri.Real.two_rpow_int]; norm_num
    _ ≤ 2 ^ Real.logb 2 X := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by push_cast; exact h)
    _ = X := Real.rpow_logb (by norm_num) (by norm_num) hx0

private theorem or_sign (w : BitVec 32) (hw : w.toNat < 2 ^ 31) :
    (w ||| 0x80000000#32).toNat = w.toNat + 2 ^ 31 := by
  have hm : w &&& 0x7fffffff#32 = w := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hw]
  have h := Mathri.F32.magAnd_or_sign w
  rw [hm, Mathri.F32.xor_sign_eq_add w hw] at h
  rw [h, BitVec.toNat_add, show (0x80000000#32).toNat = 2 ^ 31 from rfl]
  omega

/-- **`|n·log2 g| ≤ 2000`** for a binary32 `g` within `2^-38·R` of `R`. -/
theorem rt_hB_in {X : ℝ} (hx0 : 0 < X) (hℓ : |Real.logb 2 X| ≤ 150) {N : ℤ} (hN0 : N ≠ 0)
    (hN : |N| < 2 ^ 32) {g : ℝ} (hg1 : 1 / 2 ^ 149 ≤ g) (hg2 : g ≤ 2 ^ 128)
    (hlo : X ^ ((1 : ℝ) / N) * (1 - 1 / 2 ^ 38) ≤ g) (hhi : g ≤ X ^ ((1 : ℝ) / N) * (1 + 1 / 2 ^ 38)) :
    |Real.logb 2 g * N| ≤ 2000 := by
  have hg0 : 0 < g := lt_of_lt_of_le (by norm_num) hg1
  have hone : |N| = 1 ∨ 2 ≤ |N| := by have := Int.one_le_abs hN0; omega
  rcases hone with h1 | h2
  · rw [abs_mul, ← Int.cast_abs, h1, Int.cast_one, mul_one, abs_le]
    have a : Real.logb 2 (1 / 2 ^ 149) ≤ Real.logb 2 g :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) hg1
    have b : Real.logb 2 g ≤ Real.logb 2 (2 ^ (128 : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) hg0 (hg2.trans (by norm_num))
    have a' : Real.logb 2 (1 / 2 ^ 149) = -149 := by
      rw [show (1 : ℝ) / 2 ^ 149 = 2 ^ (-149 : ℝ) by norm_num, Real.logb_rpow (by norm_num) (by norm_num)]
    rw [Real.logb_rpow (by norm_num) (by norm_num)] at b
    rw [a'] at a
    constructor <;> linarith only [a, b]
  · set R := X ^ ((1 : ℝ) / N) with hRd
    have hR0 : 0 < R := Real.rpow_pos_of_pos hx0 _
    have k2 : R * (1 + 1 / 2 ^ 38) ≤ R * (1 + 1 / 2 ^ 23) ^ 2 :=
      mul_le_mul_of_nonneg_left (by norm_num) hR0.le
    have hn := log_near hR0 hlo (hhi.trans k2)
    have hX := logb_R hx0 hN0
    rw [← hRd] at hX
    have hN' : |(N : ℝ)| ≤ 2 ^ 32 := by
      rw [← Int.cast_abs]; exact_mod_cast hN.le
    have e : Real.logb 2 g * N = Real.logb 2 X + (Real.logb 2 g - Real.logb 2 R) * N := by
      rw [← hX]; ring
    rw [e]
    have k : |(Real.logb 2 g - Real.logb 2 R) * N| ≤ 145 / 100 / 2 ^ 22 * 2 ^ 32 := by
      rw [abs_mul]; exact mul_le_mul hn hN' (abs_nonneg _) (by norm_num)
    have k' : (145 : ℝ) / 100 / 2 ^ 22 * 2 ^ 32 ≤ 1850 := by norm_num
    calc _ ≤ |Real.logb 2 X| + |(Real.logb 2 g - Real.logb 2 R) * N| := abs_add_le _ _
      _ ≤ 2000 := by linarith only [hℓ, k, k']

/-- The side of `1` for `|n| ≥ 2^32`. -/
private theorem big_side {X : ℝ} (hx0 : 0 < X) (hX1 : X ≠ 1) {N : ℤ} (hN0 : N ≠ 0) :
    ((1 < X ↔ 0 < N) → 1 < X ^ ((1 : ℝ) / N)) ∧ (¬ (1 < X ↔ 0 < N) → X ^ ((1 : ℝ) / N) < 1) := by
  have hp : 0 < N → 0 < (1 : ℝ) / N := fun h => by
    have : (0 : ℝ) < N := by exact_mod_cast h
    positivity
  have hm : ¬ 0 < N → (1 : ℝ) / N < 0 := fun h => by
    have : (N : ℝ) < 0 := by exact_mod_cast (show N < 0 by omega)
    exact one_div_neg.2 this
  rcases lt_or_gt_of_ne hX1 with hl | hg
  · have nx : ¬ 1 < X := not_lt.2 hl.le
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have hN : ¬ 0 < N := fun hN => nx (h.2 hN)
      exact Real.one_lt_rpow_of_pos_of_lt_one_of_neg hx0 hl (hm hN)
    · have hN : 0 < N := by by_contra hN; exact h ⟨fun a => absurd a nx, fun a => absurd a hN⟩
      exact Real.rpow_lt_one hx0.le hl (hp hN)
  · refine ⟨fun h => Real.one_lt_rpow hg (hp (h.1 hg)), fun h => ?_⟩
    have hN : ¬ 0 < N := fun hN => h ⟨fun _ => hN, fun _ => hg⟩
    exact Real.rpow_lt_one_of_one_lt_of_neg hg (hm hN)

set_option maxHeartbeats 1600000 in
/-- **The decoding step of `rootnf_in`.** -/
theorem rfDecIn_spec {WL : L64Words} {d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9 : ℚ}
    (hI : L64Inst WL d1h d1l d2h d2l d3 d4 d5 d6 d7 d8 d9) {DL : L64AccData}
    (hDL : L64AccOK WL DL = true) (hLL : L64LinOK DL = true)
    {ax : BitVec 32} (hxf : F32.Fin32 (ofW32 ax)) (hx0 : 0 < F32.val (ofW32 ax))
    {n : BitVec 64} (hn : n ≠ 0) {cw : BitVec 32} (hc1 : 1 ≤ cw.toNat) (hc : cw.toNat < 0x7f800000)
    (hlo : F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) * (1 - 1 / 2 ^ 38) ≤ F32.wordVal cw.toNat)
    (hhi : F32.wordVal cw.toNat ≤ F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt) * (1 + 1 / 2 ^ 38)) :
    InN (rfDecIn DL ax n cw).toNat (F32.val (ofW32 ax) ^ ((1 : ℝ) / n.toInt)) := by
  have hℓ := Mathri.Log2.abs_logb2_le hxf hx0
  have hN0 : n.toInt ≠ 0 := toInt_ne' hn
  set X := F32.val (ofW32 ax) with hXd
  set R := X ^ ((1 : ℝ) / n.toInt) with hRd
  have hR0 : 0 < R := Real.rpow_pos_of_pos hx0 _
  have hsg := negN_iff n
  unfold rfDecIn
  by_cases hs : |n.toInt| < 2 ^ 32
  swap
  · have hs' : ¬ (n + 0xffffffff#64).toNat < (0x1ffffffff#64).toNat := fun h => hs ((smallN_iff n).1 h)
    simp only [decide_eq_false hs', Bool.false_eq_true, ite_false]
    obtain ⟨a, b⟩ := R_big hx0 hℓ (not_lt.1 hs)
    have hw1 := of_toRat32' (v := (ExecFloat.Binary.ofNatBits 0x3f800000 : Binary32)) (q := 1)
      (by decide +kernel)
    by_cases h1 : ax = 0x3f800000#32
    · simp only [decide_eq_true h1, ite_true]
      have hX1 : X = 1 := by rw [hXd, h1]; exact_mod_cast hw1.2
      have hR1 : R = 1 := by rw [hRd, hX1, Real.one_rpow]
      refine ⟨0x3f800000, 0x3f800000, by norm_num, .inr ⟨rfl, rfl⟩, ?_⟩
      have := F32.enclX_self hw1.1
      rwa [hw1.2, Rat.cast_one, ← hR1] at this
    simp only [decide_eq_false h1, Bool.false_eq_true, ite_false]
    -- `X` against `1` on the words
    obtain ⟨w0, w1⟩ := F32.word_pos hxf hx0
    rw [toNatBits_ofW32] at w0 w1
    have hXw : X = F32.wordVal ax.toNat := by rw [hXd]; exact valW w1
    have h1w : (1 : ℝ) = F32.wordVal 0x3f800000 := by
      rw [← valW (by norm_num)]; exact_mod_cast hw1.2.symm
    have hne : ax.toNat ≠ 0x3f800000 := fun e => h1 (BitVec.eq_of_toNat_eq e)
    have hX1 : X ≠ 1 := by
      rw [hXw, h1w]; intro e
      rcases lt_or_gt_of_ne hne with h | h
      · exact absurd e (ne_of_lt (F32.wordVal_lt h))
      · exact absurd e (ne_of_gt (F32.wordVal_lt h))
    have hgt : 1 < X ↔ (0x3f800000#32).toNat < ax.toNat := by
      rw [hXw, h1w]
      constructor
      · intro h; by_contra h'; exact absurd h (not_lt.2 (F32.wordVal_le (by simpa using h')))
      · intro h; exact F32.wordVal_lt h
    obtain ⟨sU, sD⟩ := big_side hx0 hX1 hN0
    by_cases hup : 1 < X ↔ 0 < n.toInt
    · have hc : (if decide ((0x3f800000#32).toNat < ax.toNat) then 1#32 else 0#32) =
          (if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then 0#32 else 1#32) := by
        by_cases hx : (0x3f800000#32).toNat < ax.toNat
        · have : ¬ (0x7fffffffffffffff#64).toNat < n.toNat := fun h =>
            absurd (hup.1 (hgt.2 hx)) (by have := hsg.1 h; omega)
          simp only [decide_eq_true hx, decide_eq_false this, ite_true, Bool.false_eq_true, ite_false]
        · have : (0x7fffffffffffffff#64).toNat < n.toNat := hsg.2 (by
            have := mt hup.2 (mt hgt.1 hx); omega)
          simp only [decide_eq_false hx, decide_eq_true this, ite_true, Bool.false_eq_true, ite_false]
      simp only [decide_eq_true hc, ite_true]
      exact in_up (sU hup) (by linarith only [b])
    · have hc : ¬ (if decide ((0x3f800000#32).toNat < ax.toNat) then 1#32 else 0#32) =
          (if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then 0#32 else 1#32) := by
        by_cases hx : (0x3f800000#32).toNat < ax.toNat
        · have : (0x7fffffffffffffff#64).toNat < n.toNat := hsg.2 (by
            by_contra h'; exact hup ⟨fun _ => by omega, fun _ => hgt.2 hx⟩)
          simp only [decide_eq_true hx, decide_eq_true this, ite_true]; decide
        · have : ¬ (0x7fffffffffffffff#64).toNat < n.toNat := fun h => hup
            ⟨fun a => absurd (hgt.1 a) hx, fun a => absurd (hsg.1 h) (by omega)⟩
          simp only [decide_eq_false hx, decide_eq_false this, Bool.false_eq_true, ite_false]
          decide
      simp only [decide_eq_false hc, Bool.false_eq_true, ite_false]
      exact in_dn (by linarith only [a]) (sD hup)
  have hs' : (n + 0xffffffff#64).toNat < (0x1ffffffff#64).toNat := (smallN_iff n).2 hs
  simp only [decide_eq_true hs', ite_true]
  -- `g` and the three binary64 inputs
  set g := F32.wordVal cw.toNat with hgd
  have gf : F32.Fin32 (ofW32 cw) := F32.fin_of_word hc
  have gv : F32.val (ofW32 cw) = g := valW hc
  have hg1 : 1 / 2 ^ 149 ≤ g := by
    have := F32.wordVal_le hc1
    have e1 : F32.wordVal 1 = 1 / 2 ^ 149 := by
      unfold F32.wordVal; rw [ite_eq_left (by norm_num)]; norm_num
    rw [e1] at this; exact this
  have hg2 : g ≤ 2 ^ 128 - 2 ^ 104 := by
    have := F32.wordVal_le (show cw.toNat ≤ 0x7f7fffff by omega)
    have e1 := val_w 0x7f7fffff (2 ^ 128 - 2 ^ 104) (by decide +kernel)
    rw [valW (by norm_num)] at e1
    rw [e1] at this; push_cast at this; exact this
  have hg0 : 0 < g := lt_of_lt_of_le (by norm_num) hg1
  have hRlo : 1 / 2 ^ 151 ≤ R := by linarith only [hhi, hg1, hR0]
  have hRhi : R ≤ 2 ^ 128 := by linarith only [hlo, hg2, hR0]
  obtain ⟨xf, xv⟩ := ext_spec hxf
  obtain ⟨mf, mv⟩ := ext_spec gf
  obtain ⟨nf, nv⟩ := cvt_small (n := n) (lt_trans hs (by norm_num))
  have hN1 : (1 : ℝ) ≤ |(n.toInt : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hN0
  have hN2 : |(n.toInt : ℝ)| ≤ 2 ^ (128 : ℤ) := by
    rw [← Int.cast_abs]
    have : ((|n.toInt| : ℤ) : ℝ) ≤ 2 ^ 32 := by exact_mod_cast hs.le
    exact this.trans (by norm_num)
  have hB := rt_hB_in hx0 hℓ hN0 hs hg1 (hg2.trans (by norm_num)) hlo hhi
  obtain ⟨P1, P2, dneg, dpos, dzero⟩ := rtCmp_spec hI hDL xf (by rw [xv]; exact ge_150 hx0 hℓ)
    (by rw [xv]; exact hℓ.trans (by norm_num)) mf
    (by rw [mv, gv]; exact le_trans (by norm_num) hg1) nf (by rw [nv]; exact hN1)
    (by rw [nv]; exact hN2) (by rw [mv, gv, nv]; exact hB)
  rw [xv, mv, gv, nv] at dneg dpos dzero
  have hH := (L64AccOK_spec hDL).2.2.2.2.2.2
  have hr := rtCmpIR_eval (fun w => (ExecFloat.Binary.ofNatBits w : Binary32)) hLL hH
    (ρ := .cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF (ofW32 ax))))
      (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF (ofW32 cw))))
        (.cons (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cvt64F n))) .nil)))
    (Γ := [.u64, .u64, .u64]) (wx := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF (ofW32 ax))))
    (wm := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (extF (ofW32 cw))))
    (wn := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits (cvt64F n))) rfl rfl rfl
    (by rw [bv64 _ (toNatBits_lt64 _)]; exact P1)
    (by rw [bv64 _ (toNatBits_lt64 _), bv64 _ (toNatBits_lt64 _)]; exact P2)
  rw [hr, bv64 _ (toNatBits_lt64 _), bv64 _ (toNatBits_lt64 _), bv64 _ (toNatBits_lt64 _)]
  generalize rtCmp DL (ExecFloat.Binary.toNatBits (extF (ofW32 ax)))
    (ExecFloat.Binary.toNatBits (extF (ofW32 cw))) (ExecFloat.Binary.toNatBits (cvt64F n)) = k at *
  have key : Real.logb 2 X - Real.logb 2 g * n.toInt = (Real.logb 2 R - Real.logb 2 g) * n.toInt := by
    rw [hRd, ← logb_R hx0 hN0]; ring
  rw [key] at dneg dpos dzero
  have hNs : n.toInt ≤ -1 ∨ 1 ≤ n.toInt := by omega
  have hNr : ((n.toInt : ℝ) ≤ -1) ∨ (1 ≤ (n.toInt : ℝ)) := by
    rcases hNs with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h
  have hc31 : cw.toNat < 2 ^ 31 := by omega
  rcases Mathri.TMD.rootnf_in_tmd (ofW32 ax) n.toInt hxf hx0 hN0 hs hRlo hRhi (ofW32 cw) gf with hq | hq
  · -- `R = g`: `[c, c]`
    rw [gv] at hq
    have hk := dzero (by rw [hq, sub_self, zero_mul])
    rw [hk]
    rw [ite_eq_left (by decide)]
    rw [or_sign cw hc31]
    refine ⟨cw.toNat, cw.toNat, by omega, .inr ⟨rfl, rfl⟩, ?_⟩
    have := F32.enclX_self gf
    rw [gv, hq] at this
    exact this
  rw [gv] at hq
  rcases lt_or_gt_of_ne (show g ≠ R by intro e; rw [e, sub_self, abs_zero] at hq; linarith only [hq, hR0]) with hgR | hgR
  · -- `R` above `g`: `[c, c + 1]`
    have hL : R / 2 ^ 100 ≤ R - g := by rw [abs_of_neg (by linarith only [hgR])] at hq; linarith only [hq]
    have ha := (log_sep hR0 hg0).1 hL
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
    have hz : ¬ decide (BitVec.ofNat 32 k = 0#32) = true := by
      rcases hNs with h | h
      · rw [dneg (by
          rcases hNr with h' | h'
          · have := mul_le_mul_of_nonneg_left h' (le_trans (by norm_num) ha)
            linarith only [this, ha]
          · exfalso; have : (1 : ℝ) ≤ -1 := h'.trans (by exact_mod_cast h); norm_num at this)]
        decide
      · rw [dpos (by
          rcases hNr with h' | h'
          · exfalso; have : (1 : ℝ) ≤ -1 := (by exact_mod_cast h : (1 : ℝ) ≤ n.toInt).trans h'
            norm_num at this
          · have := mul_le_mul_of_nonneg_left h' (le_trans (by norm_num) ha)
            linarith only [this, ha])]
        decide
    rw [ite_eq_right hz, ite_eq_left hup]
    refine ⟨cw.toNat, cw.toNat + 1, by omega, .inl ⟨rfl, .inl rfl⟩, enclX_step hc ?_ ?_⟩
    · show F32.val (ofW32 cw) < R; rw [gv]; exact hgR
    · by_cases hc2 : cw.toNat + 1 = 0x7f800000
      · exact .inl hc2
      right
      rw [valW (by omega)]
      have hgap := F32.gap (onGrid_wordVal cw.toNat) (onGrid_wordVal (cw.toNat + 1)) hg0
        (wordVal_lt_succ _)
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hgap
      linarith only [hgap, hlo, hg0]
  · -- `R` below `g`: `[c - 1, c]`
    have hG : R / 2 ^ 100 ≤ g - R := by rw [abs_of_pos (by linarith only [hgR])] at hq; linarith only [hq]
    have ha := (log_sep hR0 hg0).2 hG
    have hdn : ¬ (if decide ((0x7fffffffffffffff#64).toNat < n.toNat) then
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
    have hz : ¬ decide (BitVec.ofNat 32 k = 0#32) = true := by
      rcases hNs with h | h
      · rw [dpos (by
          rcases hNr with h' | h'
          · have := mul_le_mul_of_nonneg_left h' (le_trans (by norm_num) ha)
            linarith only [this, ha]
          · exfalso; have : (1 : ℝ) ≤ -1 := h'.trans (by exact_mod_cast h); norm_num at this)]
        decide
      · rw [dneg (by
          rcases hNr with h' | h'
          · exfalso; have : (1 : ℝ) ≤ -1 := (by exact_mod_cast h : (1 : ℝ) ≤ n.toInt).trans h'
            norm_num at this
          · have := mul_le_mul_of_nonneg_left h' (le_trans (by norm_num) ha)
            linarith only [this, ha])]
        decide
    rw [ite_eq_right hz, ite_eq_right hdn]
    have hsub : (cw - 1#32).toNat = cw.toNat - 1 := by
      rw [BitVec.toNat_sub]; simp only [BitVec.toNat_ofNat]; omega
    rw [hsub]
    have e1 : cw.toNat - 1 + 1 = cw.toNat := by omega
    have h1 : F32.val (ExecFloat.Binary.ofNatBits (cw.toNat - 1) : Binary32) < R := by
      rw [valW (by omega)]
      by_cases hc2 : cw.toNat = 1
      · rw [hc2]
        have : F32.wordVal 0 = 0 := by unfold F32.wordVal; simp
        rw [show 1 - 1 = 0 from rfl, this]; exact hR0
      have ha0 : 0 < F32.wordVal (cw.toNat - 1) := by
        have := F32.wordVal_lt (show 0 < cw.toNat - 1 by omega)
        have e0 : F32.wordVal 0 = 0 := by unfold F32.wordVal; simp
        rwa [e0] at this
      have hgap := F32.gap (onGrid_wordVal (cw.toNat - 1)) (onGrid_wordVal cw.toNat) ha0
        (F32.wordVal_lt (by omega))
      rw [show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hgap
      linarith only [hgap, hhi, hR0]
    have h2 : R < F32.val (ExecFloat.Binary.ofNatBits (cw.toNat - 1 + 1) : Binary32) := by
      rw [e1]; show R < F32.val (ofW32 cw); rw [gv]; exact hgR
    have := enclX_step (L := cw.toNat - 1) (by omega) h1 (.inr h2)
    rw [e1] at this
    exact ⟨cw.toNat - 1, cw.toNat, by omega, .inl ⟨by omega, .inl rfl⟩, this⟩

end Mathri.Rootn
