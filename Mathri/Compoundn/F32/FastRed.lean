/-
The reduction of the binary32 `compoundn` for the binary64 kernel of `powf_cr` (`Mathri.Pow.F32.FastCore`), on
every finite `x > -1` but `0`: `X = RN(1 + x)`, exact for `2^-29 ≤ |x| < 2^29`, and `cnfIn` is
`Mathri.Pow.F32.Fast.fkIn` on the word of `X`. Around `1`, where `R = 1`, `w` is `X - 1`, and for `|x| < 2^-20` it
is `x` itself, whatever the rounding of `X` loses; elsewhere `w` rounds `z·R - 1`, relatively. For a large `x` the
rounding of `X` is harmless.
-/
module

public import Mathri.Pow.F32.FastRed
import Mathri.Pow.F64.CR.SpecN
import Mathri.Pow.F32.Shell
import Mathri.F32.Bits
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Directed
import Mathri.F32.EFT
import Mathri.F32.Cmp
import Mathri.F64.Scale
import Mathri.F64.Bits
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Word
import Mathri.F64.Cvt
import Mathri.Real.Log2
import Mathri.Log2.Table

@[expose] public section

namespace Mathri.Compoundn.F32

open Mathri.IR Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.F32 (wordOf wordAbs32)
open Mathri.Log2 (wAdd wOff l2_red_word f64_word l2_decomp l64TabOK l2TabP_spec l2EntryG_spec zLo zHi iOne
  wordAbs_eq)
open Mathri.Pow Mathri.Pow.F32.Fast

set_option exponentiation.threshold 2000

/-- `3·2^51 + 1024`. -/
def wK2 : Nat := 0x4338000000000400

/-- `(w, kt)` for a binary64 `X`. -/
def cnfIn (T : List (BitVec 64)) (X : Binary64) : Binary64 × Binary64 :=
  let ix := BitVec.ofNat 64 (ExecFloat.Binary.toNatBits X)
  let u := ix + wAdd
  let j := ((u >>> 45).setWidth 32 &&& 127#32) <<< 1
  let z : Binary64 := ExecFloat.Binary.ofNatBits (ix - (u >>> 52) <<< 52 + 0x4000000000000000#64).toNat
  let k : Binary64 := ExecFloat.Binary.ofNatBits (0x4338000000000000#64 + u >>> 52).toNat
  (ExecFloat.Binary.fma z (tab32 T j) (d64 wM1), (k - d64 wK2) + tab32 T (j + 1#32))

/-- The guard: `x` finite, `x ≠ 0`, `-1 < x`, `n ≠ 0`. -/
def cnfG : Exp [.u64, .f32] .bool :=
  .eq (.or (.or (.ite (.ult (.isub (.and (.bits (v# 1)) (.word 0x7fffffff#32)) (.word 1#32))
      (.word 0x7f7fffff#32)) (.word 0#32) (.word 1#32))
    (.ite (.ult (.bits (v# 1)) (.word 0xbf800000#32)) (.word 0#32) (.word 1#32)))
    (.ite (.eq (v# 0) (.word 0#64)) (.word 1#32) (.word 0#32))) (.word 0#32)

def cnfRed (T : List (BitVec 64)) : FRed .u64 where
  g := cnfG
  red := .let_ "y" (.cvt64 (v# 0))
    (.note (.rem "X = 1 + x; log2 X = kt + log2(1 + w): z = 2^-k*X, w = z*R[j] - 1, kt = k - log2 R[j]") <|
      .let_ "X" (.add64 (.f64 0x3ff0000000000000) (.ext (v# 2)))
    -- ix: [X, y, n, x]; u: [ix, X, y, n, x]; j: [u, ix, X, …]
    (.let_ "ix" (.bits64 (v# 0))
    (.let_ "u" (.iadd (v# 0) (.word wAdd))
    (.let_ "j" (.shl (.and (.trunc (.shr (v# 0) 45)) (.word 127#32)) 1)
    -- w: [j, u, ix, X, y, n, x]; kt: [w, j, u, ix, X, y, n, x]
    (.let_ "w" (.let_ "z" (.fma64 (.ofBits64 (.iadd (.isub (v# 2) (.shl (.shr (v# 1) 52) 52)) (.word 0x4000000000000000#64)))
        (.ofBits64 (.table "" T (v# 0))) (.f64 wM1))
      (.note (.rem "For |x| < 2^-20, w = x itself") <|
      .let_ "xd" (.ext (v# 7)) (.ite (.lt (.abs (v# 8)) (.f32 0x35800000)) (v# 0) (v# 1))))
    (.let_ "kt" (.add64 (.sub64 (.ofBits64 (.iadd (.word 0x4338000000000000#64) (.shr (v# 2) 52))) (.f64 wK2))
        (.ofBits64 (.table "" T (.iadd (v# 1) (.word 1#32)))))
    (.tcons (v# 6) (.tcons (v# 1) (.tcons (v# 0) .tnil)))))))))

theorem cnfRed_eval (T : List (BitVec 64)) (x : Binary32) (n : BitVec 64) :
    (cnfRed T).red.evalP P0 (.cons n (.cons x .nil)) =
      (cvt64F n, if decide (ExecFloat.Binary.abs x < P0 0x35800000) then extF x
        else (cnfIn T (d64 0x3ff0000000000000 + extF x)).1, (cnfIn T (d64 0x3ff0000000000000 + extF x)).2, ()) := by
  simp only [cnfRed, Exp.evalP, Env.get]
  rfl

/-! ## The reduction -/

/-- `log2(1 + w)` for a `w` next to `w0`. -/
private theorem log_near {w w0 δ : ℝ} (hw : |w0| ≤ 1 / 256) (hδ : |w - w0| ≤ δ) (h1 : δ ≤ 1 / 2 ^ 20) :
    |Real.logb 2 (1 + w) - Real.logb 2 (1 + w0)| ≤ 146 / 100 * δ := by
  obtain ⟨w1, w2⟩ := abs_le.1 hw
  have p1 : 255 / 256 ≤ 1 + w0 := by linarith only [w1]
  have p2 : 0 < 1 + w0 := by linarith only [p1]
  have d0 := (abs_nonneg _).trans hδ
  have b : |(w - w0) / (1 + w0)| ≤ 1004 / 1000 * δ := by
    rw [abs_div, abs_of_pos p2, div_le_iff₀ p2]
    have := mul_le_mul_of_nonneg_left p1 (by linarith only [d0] : 0 ≤ 1004 / 1000 * δ)
    linarith only [this, hδ, d0]
  have hs : |(w - w0) / (1 + w0)| ≤ 1 / 256 := b.trans (by linarith only [h1])
  have l := Mathri.Real.abs_logb2_one_add_le hs
  have p5 : 0 < 1 + (w - w0) / (1 + w0) := by linarith only [(abs_le.1 hs).1]
  rw [show 1 + w = (1 + w0) * (1 + (w - w0) / (1 + w0)) by field_simp; ring, Real.logb_mul p2.ne' p5.ne',
    add_sub_cancel_left]
  linarith only [l, b, d0]

/-- `k` from its word: `3·2^51 + n`. -/
private theorem k_word {n : ℕ} (h : n < 2048) :
    Fin64 (ExecFloat.Binary.ofNatBits (4843621399236968448 + n) : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits (4843621399236968448 + n) : Binary64) = 6755399441055744 + n := by
  have := val_ofNatBits_normal false 1075 (2251799813685248 + n) (by norm_num) (by norm_num) (by omega)
  simp only [Bool.false_eq_true, ite_false, zero_add] at this
  rw [show 1075 * 2 ^ 52 + (2251799813685248 + n) = 4843621399236968448 + n by ring] at this
  refine ⟨this.1, this.2.trans ?_⟩
  norm_num; ring

private theorem exp_range {b : ℕ} (h1 : (2 : ℝ) ^ (-30 : ℤ) ≤ wordAbs b) (h2 : wordAbs b ≤ 2 ^ (128 : ℤ)) :
    993 ≤ b / 2 ^ 52 ∧ b / 2 ^ 52 ≤ 1151 := by
  obtain ⟨l1, l2⟩ := wordAbs_bounds b
  generalize b / 2 ^ 52 = e at *
  have a := (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (h1.trans_lt l2)
  have c := (zpow_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (l1.trans h2)
  omega

/-- `w` rounded, against the exact `w0`. -/
private theorem round_w {L w w0 kt : ℝ} (hw : |w0| ≤ 1 / 256) (ew : |w - w0| ≤ 1 / 9007199254740992 * |w0| + 1 / 2 ^ 200)
    (H : |w0| ≤ 108 / 100 * |L| ∧ |kt| ≤ 3 * |L| ∧ 1 / 2 ^ 30 ≤ |L| ∧
      |kt + Real.logb 2 (1 + w0) - L| ≤ 31 / 10 / 2 ^ 53 * |L|) :
    |w| ≤ 11 / 10 * |L| ∧ |kt + Real.logb 2 (1 + w) - L| ≤ 5 / 2 ^ 53 * |L| := by
  obtain ⟨h1, -, h3, h4⟩ := H
  have a := abs_le_of_sub ew
  have b := log_near hw ew (by linarith only [hw])
  have c := abs_add_le (kt + Real.logb 2 (1 + w0) - L) (Real.logb 2 (1 + w) - Real.logb 2 (1 + w0))
  rw [show kt + Real.logb 2 (1 + w0) - L + (Real.logb 2 (1 + w) - Real.logb 2 (1 + w0)) =
    kt + Real.logb 2 (1 + w) - L by ring] at c
  exact ⟨by linarith only [a, h1, h3], by linarith only [b, c, h1, h3, h4]⟩

set_option maxRecDepth 8000 in
/-- **The reduction.** -/
theorem cnfIn_spec {R Lh Ll : List (BitVec 64)} (hT : l64TabOK R Lh Ll = true) {X : Binary64} (fX : Fin64 X)
    (h1 : (2 : ℝ) ^ (-30 : ℤ) ≤ val X) (h2 : val X ≤ 2 ^ (128 : ℤ)) :
    (1 / 2 ^ 30 ≤ |val X - 1| →
      InK (Real.logb 2 (val X)) (cnfIn (fkTab R Lh Ll) X).1 (cnfIn (fkTab R Lh Ll) X).2) ∧
    (|val X - 1| ≤ 1 / 2 ^ 19 → Fin64 (cnfIn (fkTab R Lh Ll) X).2 ∧ val (cnfIn (fkTab R Lh Ll) X).2 = 0) := by
  obtain ⟨-, -, -, hrow⟩ := l2TabP_spec hT
  have h0 : (2 : ℝ) ^ (-1022 : ℤ) ≤ 2 ^ (-30 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  obtain ⟨-, -, hval⟩ := Mathri.F64.pos_word fX (h0.trans h1)
  obtain ⟨b, hb⟩ : ∃ b, b = ExecFloat.Binary.toNatBits X := ⟨_, rfl⟩
  rw [← hb] at hval
  obtain ⟨b1, b2⟩ := exp_range (b := b) (by rw [← hval]; exact h1) (by rw [← hval]; exact h2)
  obtain ⟨q, j, zw, q1, q2, hj, z1, z2, hq, hi, hzw, hv⟩ := l2_red_word b (by omega)
  obtain ⟨r, lh, ll, fR, vR, fh, vh, fl, vl, H⟩ := hrow j hj
  obtain ⟨c1, c2, r0, -, -, -, l1, l2, w1, l3, one, other⟩ := l2EntryG_spec H
  have hoff : wOff = 4604484950273206955 := rfl
  obtain ⟨fz, vz⟩ := f64_word (a := zw) (by omega) (by omega)
  obtain ⟨hlen, tR, -⟩ := fkTab_get (R := R) (Lh := Lh) (Ll := Ll) hj
  have hq1 : 991 ≤ q ∧ q ≤ 1155 := by constructor <;> omega
  obtain ⟨fk, vk⟩ := k_word (n := q) (by omega)
  have i0 : (((BitVec.ofNat 64 b + wAdd) >>> 45).setWidth 32 &&& 127#32).toNat = j := by
    rw [BitVec.toNat_and, show (127#32).toNat = 2 ^ 7 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact hi
  have i1 : ((((BitVec.ofNat 64 b + wAdd) >>> 45).setWidth 32 &&& 127#32) <<< 1).toNat = 2 * j := by
    rw [BitVec.toNat_shiftLeft, i0, Nat.shiftLeft_eq]; omega
  have i2 : ((((BitVec.ofNat 64 b + wAdd) >>> 45).setWidth 32 &&& 127#32) <<< 1 + 1#32).toNat = 2 * j + 1 := by
    rw [BitVec.toNat_add, i1, show (1#32).toNat = 1 from rfl]; omega
  have hk : (0x4338000000000000#64 + (BitVec.ofNat 64 b + wAdd) >>> 52).toNat = 4843621399236968448 + q := by
    rw [BitVec.toNat_add, hq, show (0x4338000000000000#64).toNat = 4843621399236968448 from rfl]; omega
  unfold cnfIn
  simp only [← hb, hzw, hk]
  rw [tab32_get hlen i1 (by omega), tab32_get hlen i2 (by omega), wd_sum hj,
    show wd (fkTab R Lh Ll) (2 * j) = wd R j by unfold wd; rw [tR]]
  set z : Binary64 := ExecFloat.Binary.ofNatBits zw
  set K : Binary64 := ExecFloat.Binary.ofNatBits (4843621399236968448 + q)
  have fR' : Fin64 (wd R j) := fR
  have vR' : val (wd R j) = r := vR
  have fh' : Fin64 (wd Lh j) := fh
  have vh' : val (wd Lh j) = lh := vh
  have fl' : Fin64 (wd Ll j) := fl
  have vl' : val (wd Ll j) = ll := vl
  clear fR vR fh vh fl vl hrow i0 i1 i2 hi hzw hq
  push_cast at l2 l3
  -- `z` in its cell
  have d1 : (zLo j : ℝ) ≤ val z := by
    rw [vz, zLo, ← wordAbs_eq]
    rcases Nat.lt_or_eq_of_le z1 with g | g
    · exact (wordAbs_lt (by omega) g).le
    · rw [g]
  have d2 : val z ≤ (zHi j : ℝ) := by
    rw [vz, zHi, ← wordAbs_eq]; exact (wordAbs_lt (by omega) z2).le
  have hz0 : 0 < val z := by linarith only [c1, d1]
  have hw := w1 _ d1 d2
  -- `w`
  have fM : Fin64 (d64 wM1) ∧ val (d64 wM1) = -1 := by
    have := of_decodes (w := wM1) (q := -1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have er : val z * val (wd R j) + val (d64 wM1) = val z * r - 1 := by rw [fM.2, vR']; ring
  have fw := fma_fin fz fR' fM.1 (by rw [er]; exact hw.trans (by norm_num))
  have vw := fma_val fw
  rw [er] at vw
  have hw' : |val (ExecFloat.Binary.fma z (wd R j) (d64 wM1))| ≤ 1 / 256 := by
    have g1 := onGrid_of_int 1 (-8) (by norm_num) (by norm_num)
    have g2 := onGrid_of_int (-1) (-8) (by norm_num) (by norm_num)
    rw [show ((1 : ℤ) : ℝ) * (2 : ℝ) ^ (-8 : ℤ) = 1 / 256 by norm_num] at g1
    rw [show ((-1 : ℤ) : ℝ) * (2 : ℝ) ^ (-8 : ℤ) = -(1 / 256) by norm_num] at g2
    obtain ⟨p1, p2⟩ := abs_le.1 hw
    have m1 := Model.roundAt_mono fmt p1
    have m2 := Model.roundAt_mono fmt p2
    rw [roundAt_of_onGrid g2, ← vw] at m1
    rw [roundAt_of_onGrid g1, ← vw] at m2
    exact abs_le.2 ⟨m1, m2⟩
  have ew0 := weaken_η (roundAt_err (val z * r - 1))
  rw [← vw] at ew0
  -- `k`
  obtain ⟨k, hkd⟩ : ∃ k : ℤ, k = (q : ℤ) - 1024 := ⟨_, rfl⟩
  have hk128 : |k| ≤ 131 := by rw [abs_le]; constructor <;> omega
  have fC : Fin64 (d64 wK2) ∧ val (d64 wK2) = 6755399441056768 := by
    have := of_decodes (w := wK2) (q := 6755399441056768) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  have ek : val K - val (d64 wK2) = k := by
    rw [vk, fC.2, hkd]; push_cast; ring
  have hkr : |(k : ℝ)| ≤ 131 := by rw [← Int.cast_abs]; exact_mod_cast hk128
  have fA := sub_fin fk fC.1 (by rw [ek]; exact hkr.trans (by norm_num))
  have vA : val (K - d64 wK2) = k := by
    rw [sub_exact fA ?_, ek]
    rw [ek]
    have := onGrid_of_int k 0 (hk128.trans_lt (by norm_num)) (by norm_num)
    rwa [zpow_zero, mul_one] at this
  -- `T`
  obtain ⟨fT, hTe, -⟩ := rn_add (A := 52 / 100) (B := 1 / 2 ^ 43) fh' fl' (by rw [vh']; exact l1)
    (by rw [vl']; exact l2) (by norm_num)
  have hTe := weaken_η hTe
  rw [vh', vl'] at hTe
  have hs1 : |(lh : ℝ) + ll| ≤ 53 / 100 := (abs_add_le _ _).trans (by linarith only [l1, l2])
  have hTb : |val (wd Lh j + wd Ll j)| ≤ 54 / 100 := by
    have := abs_le_of_sub hTe; linarith only [this, hs1]
  obtain ⟨fkt, hke, -⟩ := rn_add (A := 131) (B := 54 / 100) fA fT (by rw [vA]; exact hkr) hTb
    (by norm_num)
  have hke := weaken_η hke
  rw [vA] at hke
  have hX : val z * 2 ^ k = val X := by rw [vz, hkd, hv, hval]
  have hXp : 0 < val X := (two_zpow_pos _).trans_le h1
  have D := l2_decomp hz0 r0 hX rfl
  have el := Mathri.Real.abs_logb2_one_add_le hw
  have k0 : k = 0 → val (K - d64 wK2 + (wd Lh j + wd Ll j)) = val (wd Lh j + wd Ll j) := fun h => by
    have e : val (K - d64 wK2) + val (wd Lh j + wd Ll j) = val (wd Lh j + wd Ll j) := by
      rw [vA, h]; simp
    rw [add_exact fkt (by rw [e]; exact onGrid_val fT), e]
  have hLb : |Real.logb 2 (val X)| ≤ 130 := by
    have g1 := (Real.le_logb_iff_rpow_le (b := 2) (x := -30) (by norm_num) hXp).2 (by
      rw [show (-30 : ℝ) = ((-30 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; exact h1)
    have g2 := (Real.logb_le_iff_le_rpow (b := 2) (y := 128) (by norm_num) hXp).2 (by
      rw [show (128 : ℝ) = ((128 : ℤ) : ℝ) by norm_num, Real.rpow_intCast]; exact h2)
    rw [abs_le]; constructor <;> linarith only [g1, g2]
  suffices h : (val (K - d64 wK2 + (wd Lh j + wd Ll j)) = 0 ∨ 1 / 512 ≤ |Real.logb 2 (val X)|) ∧
      (1 / 2 ^ 30 ≤ |val X - 1| → |val z * r - 1| ≤ 108 / 100 * |Real.logb 2 (val X)| ∧
      |val (K - d64 wK2 + (wd Lh j + wd Ll j))| ≤ 3 * |Real.logb 2 (val X)| ∧
      1 / 2 ^ 30 ≤ |Real.logb 2 (val X)| ∧
      |val (K - d64 wK2 + (wd Lh j + wd Ll j)) + Real.logb 2 (1 + (val z * r - 1)) - Real.logb 2 (val X)| ≤
        31 / 10 / 2 ^ 53 * |Real.logb 2 (val X)|) by
    refine ⟨fun hX1 => ?_, fun hX1 => ⟨fkt, h.1.resolve_right fun g => ?_⟩⟩
    · have h := h.2 hX1
      obtain ⟨g1, g2⟩ := round_w hw ew0 h
      exact ⟨fw, fkt, hw', g1, le_trans (by norm_num) h.2.2.1, hLb, g2⟩
    · have l := Mathri.Real.abs_logb2_one_add_le (w := val X - 1) (hX1.trans (by norm_num))
      rw [add_sub_cancel] at l
      linarith only [l, g, hX1]
  have weak : ∀ {a b c d L : ℝ} {e f g : Prop}, (a ≤ b ∧ c ≤ d ∧ 1 / 512 ≤ |L| ∧ e) →
      (f ∨ 1 / 512 ≤ |L|) ∧ (g → a ≤ b ∧ c ≤ d ∧ 1 / 2 ^ 30 ≤ |L| ∧ e) :=
    fun h => ⟨.inr h.2.2.1, fun _ => ⟨h.1, h.2.1, le_trans (by norm_num) h.2.2.1, h.2.2.2⟩⟩
  by_cases h0 : k = 0
  · have hXz : val X = val z := by rw [← hX, h0, zpow_zero, mul_one]
    by_cases hj1 : j = iOne
    · obtain ⟨o1, o2, o3⟩ := one hj1
      have hwz : val z * r - 1 = val z - 1 := by rw [o1]; push_cast; ring
      suffices g : val (K - d64 wK2 + (wd Lh j + wd Ll j)) = 0 from
        ⟨.inl g, fun hX1 => fk_near g (by rw [hwz, hXz]; ring) hw (by rw [hwz, ← hXz]; exact hX1)⟩
      rw [k0 h0]
      have e : val (wd Lh j) + val (wd Ll j) = 0 := by rw [vh', vl', o2, o3]; norm_num
      rw [add_exact fT (by rw [e]; exact onGrid_zero), e]
    · obtain ⟨o1, o2⟩ := other hj1 _ d1 d2
      refine weak (fk_far D hw el l3 hTe hs1 (.inl ⟨by exact_mod_cast h0, k0 h0, ?_⟩))
      rw [hXz]
      rcases le_or_gt (val z) (33 / 32) with h | h
      · have := Mathri.Real.logb2_near hz0 h
        exact ⟨by linarith only [this, o1, o2], by linarith only [this, o2]⟩
      · have := Mathri.Real.logb2_far hz0 (le_trans (by linarith only [h]) (le_abs_self _))
        exact ⟨by linarith only [this, hw], by linarith only [this]⟩
  · exact weak (fk_far D hw el l3 hTe hs1 (.inr ⟨by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs h0, hke⟩))

/-! ## The guard -/

private theorem or3 {a c d : Prop} [Decidable a] [Decidable c] [Decidable d]
    (h : decide ((((if a then 0#32 else 1#32) |||
      (if c then 0#32 else 1#32)) ||| (if d then 1#32 else 0#32)) = 0#32) = true) : a ∧ c ∧ ¬ d := by
  obtain ⟨h12, h3⟩ := BitVec.or_eq_zero_iff.1 (of_decide_eq_true h)
  obtain ⟨h1, h2⟩ := BitVec.or_eq_zero_iff.1 h12
  refine ⟨?_, ?_, ?_⟩
  · by_contra g; rw [ite_eq_right g] at h1; exact absurd h1 (by decide)
  · by_contra g; rw [ite_eq_right g] at h2; exact absurd h2 (by decide)
  · intro g; rw [ite_eq_left g] at h3; exact absurd h3 (by decide)

/-- What the guard gives. -/
theorem cnfG_dom {x : Binary32} {n : BitVec 64} (h : cnfG.evalP P0 (.cons n (.cons x .nil)) = true) :
    Mathri.F32.Fin32 x ∧ Mathri.F32.val x ≠ 0 ∧ -1 < Mathri.F32.val x ∧ n ≠ 0#64 := by
  obtain ⟨h1, h3, h4⟩ := or3 h
  have h1 : ((wordOf x &&& 0x7fffffff#32) - 1#32).toNat < (0x7f7fffff#32).toNat := of_decide_eq_true h1
  have h3 : (wordOf x).toNat < (0xbf800000#32).toNat := of_decide_eq_true h3
  have hb := Mathri.F32.bits32_lt x
  have ha : wordOf x &&& 0x7fffffff#32 = BitVec.ofNat 32 (ExecFloat.Binary.toNatBits x % 2 ^ 31) := by
    apply BitVec.eq_of_toNat_eq
    rw [Mathri.F32.ax_toNat, BitVec.toNat_ofNat]; omega
  rw [ha] at h1
  obtain ⟨a1, a2⟩ := sub_lt (c := 1) (d := 0x7f7fffff) (by omega) (by norm_num) h1
  have a3 : ExecFloat.Binary.toNatBits x < 0xbf800000 := by
    unfold wordOf at h3
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hb] at h3
  clear h h1 h3 ha
  have fx : Mathri.F32.Fin32 x := Mathri.F32.fin_of_magword (by omega)
  refine ⟨fx, fun e => ?_, ?_, fun e => h4 (decide_eq_true e)⟩
  · have := Mathri.F32.word_zero fx e; omega
  · by_cases hs : ExecFloat.Binary.toNatBits x < 2 ^ 31
    · linarith only [(Mathri.F32.val_word_sign x fx).1 hs]
    · have := (abs_one_word fx).1 (by omega)
      exact (abs_lt.1 this).1

/-- `RN(1 + x)`. -/
theorem add_one {x : Binary32} (fx : Mathri.F32.Fin32 x) (h : -1 < Mathri.F32.val x) :
    Fin64 (d64 0x3ff0000000000000 + extF x) ∧ |Mathri.F32.val x| ≤ 2 ^ (128 : ℤ) ∧
      |val (d64 0x3ff0000000000000 + extF x) - (1 + Mathri.F32.val x)| ≤ 1 / 2 ^ 53 * (1 + Mathri.F32.val x) + 1 / 2 ^ 200 ∧
      val (d64 0x3ff0000000000000 + extF x) = Model.roundAt fmt (1 + Mathri.F32.val x) ∧
      ((2 : ℝ) ^ (-20 : ℤ) ≤ |Mathri.F32.val x| → |Mathri.F32.val x| ≤ 2 ^ 29 →
        val (d64 0x3ff0000000000000 + extF x) = 1 + Mathri.F32.val x) := by
  have one : Fin64 (d64 0x3ff0000000000000) ∧ val (d64 0x3ff0000000000000) = 1 := by
    have := of_decodes (w := 0x3ff0000000000000) (q := 1) (by decide +kernel)
    exact ⟨this.1, by rw [this.2]; norm_num⟩
  obtain ⟨fe, ve⟩ := ext_spec fx
  have e : val (d64 0x3ff0000000000000) + val (extF x) = 1 + Mathri.F32.val x := by rw [one.2, ve]
  have b : |1 + Mathri.F32.val x| ≤ 1 + |Mathri.F32.val x| := (abs_add_le _ _).trans (by rw [abs_one])
  have mx := abs_le_128 fx
  have f := add_fin one.1 fe (by rw [e]; exact b.trans ((add_le_add le_rfl mx).trans (by norm_num)))
  have er := weaken_η (roundAt_err (val (d64 0x3ff0000000000000) + val (extF x)))
  rw [← add_val f, e, abs_of_pos (by linarith only [h] : 0 < 1 + Mathri.F32.val x)] at er
  refine ⟨f, mx, er.trans (by linarith only []), by rw [add_val f, e], fun h1 h2 => ?_⟩
  rw [add_exact f ?_, e]
  rw [e]
  rcases le_or_gt 1 |Mathri.F32.val x| with h | h
  · obtain ⟨m, hm⟩ := Mathri.F32.exists_int_of_le (Mathri.F32.onGrid_val fx) 0 (by rw [zpow_zero]; exact h)
    obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 2 ^ 23 + m := ⟨_, rfl⟩
    have e2 : 1 + Mathri.F32.val x = (N : ℝ) * 2 ^ (-23 : ℤ) := by
      rw [hN, hm, zero_sub, show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num]; push_cast; ring
    rw [e2]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have : |(N : ℝ)| * 2 ^ (-23 : ℤ) ≤ 1 + 2 ^ 29 := by
      rw [← abs_of_pos (two_zpow_pos (-23)), ← abs_mul, ← e2]; exact b.trans (add_le_add le_rfl h2)
    rw [show (2 : ℝ) ^ (-23 : ℤ) = 1 / 2 ^ 23 by norm_num] at this
    have : |(N : ℝ)| < 2 ^ 53 := by linarith only [this]
    rw [← Int.cast_abs] at this; exact_mod_cast this
  · obtain ⟨m, hm⟩ := Mathri.F32.exists_int_of_le (Mathri.F32.onGrid_val fx) (-20) h1
    obtain ⟨N, hN⟩ : ∃ N : ℤ, N = 2 ^ 43 + m := ⟨_, rfl⟩
    have e2 : 1 + Mathri.F32.val x = (N : ℝ) * 2 ^ (-43 : ℤ) := by
      rw [hN, hm, show (-20 : ℤ) - 23 = -43 by norm_num, show (2 : ℝ) ^ (-43 : ℤ) = 1 / 2 ^ 43 by norm_num]
      push_cast; ring
    rw [e2]
    refine onGrid_of_int _ _ ?_ (by norm_num)
    have : |(N : ℝ)| * 2 ^ (-43 : ℤ) < 2 := by
      rw [← abs_of_pos (two_zpow_pos (-43)), ← abs_mul, ← e2]; linarith only [b, h]
    rw [show (2 : ℝ) ^ (-43 : ℤ) = 1 / 2 ^ 43 by norm_num] at this
    have : |(N : ℝ)| < 2 ^ 53 := by linarith only [this]
    rw [← Int.cast_abs] at this; exact_mod_cast this

/-- `1 + x ≥ 2^-24` for a binary32 `x > -1`. -/
theorem above {x : Binary32} (fx : Mathri.F32.Fin32 x) (h : -1 < Mathri.F32.val x) :
    (2 : ℝ) ^ (-30 : ℤ) ≤ 1 + Mathri.F32.val x := by
  rcases le_or_gt (-1 / 2) (Mathri.F32.val x) with g | g
  · exact le_trans (by norm_num) (by linarith only [g] : 1 / 2 ≤ 1 + Mathri.F32.val x)
  · obtain ⟨m, hm⟩ := Mathri.F32.exists_int_of_le (Mathri.F32.onGrid_val fx) (-1) (by
      rw [abs_of_neg (by linarith only [g]), show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num]; linarith only [g])
    rw [show (-1 : ℤ) - 23 = -24 by norm_num, show (2 : ℝ) ^ (-24 : ℤ) = 1 / 2 ^ 24 by norm_num] at hm
    have k : -(2 : ℤ) ^ 24 < m := by
      have : -(2 : ℝ) ^ 24 < m := by rw [hm] at h; linarith only [h]
      exact_mod_cast this
    have k' : -(2 : ℝ) ^ 24 + 1 ≤ m := by exact_mod_cast (by omega : -(2 : ℤ) ^ 24 + 1 ≤ m)
    rw [hm, show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]; linarith only [k']

theorem tiny_le {x : Binary32} (fx : Mathri.F32.Fin32 x) (x0 : Mathri.F32.val x ≠ 0) :
    (2 : ℝ) ^ (-149 : ℤ) ≤ |Mathri.F32.val x| := by
  obtain ⟨m, e, h, -, he⟩ := Mathri.F32.onGrid_val fx
  have m0 : m ≠ 0 := fun g => x0 (by rw [h, g, Int.cast_zero, zero_mul])
  have m1 : (1 : ℝ) ≤ |(m : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs m0
  rw [h, abs_mul, abs_of_pos (two_zpow_pos e)]
  exact (zpow_le_zpow_right₀ (by norm_num) he).trans (le_mul_of_one_le_left (two_zpow_pos e).le m1)

/-- The test of a small `x`. -/
theorem small_iff {x : Binary32} (fx : Mathri.F32.Fin32 x) :
    decide (ExecFloat.Binary.abs x < P0 0x35800000) = true ↔ |Mathri.F32.val x| < 2 ^ (-20 : ℤ) := by
  have c := of_toRat32' (v := P0 0x35800000) (q := 1 / 2 ^ 20) (by decide +kernel)
  rw [decide_eq_true_iff, Mathri.F32.lt_iff (Mathri.F32.abs_fin fx) c.1, c.2, Mathri.F32.val_abs fx,
    show ((1 / 2 ^ 20 : ℚ) : ℝ) = 2 ^ (-20 : ℤ) by norm_num]

theorem cnfRed_ok {R Lh Ll : List (BitVec 64)} (hL : l64TabOK R Lh Ll = true) :
    (cnfRed (fkTab R Lh Ll)).OK fun x n => n.toInt * Real.logb 2 (1 + Mathri.F32.val x) := by
  intro x n h
  obtain ⟨fx, x0, x3, h0⟩ := cnfG_dom h
  obtain ⟨fy, ey, y0, by'⟩ := cvt64_near h0
  have by' := by'.trans (by norm_num : _ ≤ (2 : ℝ) ^ (128 : ℤ))
  obtain ⟨fX, mx, eX, vR, vX⟩ := add_one fx x3
  have ab := above fx x3
  have t30 : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 100 * 2 ^ (-30 : ℤ) := by norm_num
  rw [cnfRed_eval]
  have y0' : 1 / 2 ^ 150 ≤ |val (cvt64F n)| := le_trans (by norm_num) y0
  have small := small_iff fx
  have tiny := tiny_le fx x0
  obtain ⟨fe, ve⟩ := ext_spec fx
  have xm := (le_abs_self _).trans (Mathri.F32.abs_val_le_max fx)
  simp only
  generalize Mathri.F32.val x = s at *
  by_cases hsm : decide (ExecFloat.Binary.abs x < P0 0x35800000) = true
  · -- `w = x`, `kt = 0`
    have g := small.1 hsm
    rw [show (2 : ℝ) ^ (-20 : ℤ) = 1 / 2 ^ 20 by norm_num] at g
    have g' := abs_lt.1 g
    have eX' := abs_le.1 eX
    obtain ⟨-, I⟩ := cnfIn_spec hL fX (by norm_num at ⊢; linarith only [eX'.1, g'.1])
      (le_trans (by linarith only [eX'.2, g'.2] : _ ≤ (2 : ℝ)) (by norm_num))
    obtain ⟨fk, vk⟩ := I (abs_le.2 ⟨by linarith only [eX'.1, g'.1], by linarith only [eX'.2, g'.2]⟩)
    obtain ⟨n1, -, n3, -⟩ := fk_near (X := 1 + s) (w := s) (kt := 0) (δ := 1 / 2 ^ 149) rfl rfl
      (g.le.trans (by norm_num)) (le_trans (le_of_eq (by norm_num)) tiny)
    refine ⟨Real.logb 2 (1 + s), ?_, fy, y0', by', ?_⟩
    · rw [ite_eq_left hsm]
      refine ⟨fe, fk, by rw [ve]; exact g.le.trans (by norm_num), ?_, le_trans (by norm_num) n3, ?_, ?_⟩
      · rw [ve]; linarith only [n1, abs_nonneg (Real.logb 2 (1 + s))]
      · have := Mathri.Real.abs_logb2_one_add_le (g.le.trans (by norm_num : (1 : ℝ) / 2 ^ 20 ≤ 1 / 256))
        linarith only [this, g]
      · rw [vk, ve, zero_add, sub_self, abs_zero]; positivity
    · exact cvt_mul' ey _
  · have g : (2 : ℝ) ^ (-20 : ℤ) ≤ |s| := by
      by_contra hc
      exact hsm (small.2 (not_le.1 hc))
    have vX := vX g
    have eX' := abs_le.1 eX
    have k29 : |s| ≤ 2 ^ 29 ∨ (2 ^ 29 < s) := by
      rcases le_or_gt |s| (2 ^ 29) with h | h
      · exact .inl h
      · right
        rcases abs_cases s with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e] at h
        · exact h
        · linarith only [h, x3]
    rcases k29 with h29 | h29
    · have vX := vX h29
      obtain ⟨I, -⟩ := cnfIn_spec hL fX (by rw [vX]; exact ab)
        (by rw [vX]; have := (abs_le.1 h29).2; norm_num at this ⊢; linarith only [this])
      have I := I (by rw [vX, add_sub_cancel_left]; exact le_trans (by norm_num) g)
      rw [vX] at I
      refine ⟨_, by rw [ite_eq_right hsm]; exact I, fy, y0', by', ?_⟩
      exact cvt_mul' ey _
    · -- a large `x`: the rounding of `1 + x` moves the logarithm by `2^-52`
      have Xp : 2 ^ 28 ≤ val (d64 0x3ff0000000000000 + extF x) := by linarith only [eX'.1, h29]
      have Xt : val (d64 0x3ff0000000000000 + extF x) ≤ 2 ^ (128 : ℤ) := by
        have o := onGrid_of_int 1 128 (by norm_num) (by norm_num)
        rw [Int.cast_one, one_mul] at o
        rw [Mathri.F32.maxR, Mathri.F32.posMax_eq] at xm
        have := Model.roundAt_mono fmt (show 1 + s ≤ 2 ^ (128 : ℤ) by
          refine (add_le_add le_rfl xm).trans ?_
          norm_num)
        rwa [roundAt_of_onGrid o, ← vR] at this
      obtain ⟨I, -⟩ := cnfIn_spec hL fX (le_trans (by norm_num) Xp) Xt
      have I := I (by rw [abs_of_pos (by linarith only [Xp])]; linarith only [Xp])
      refine ⟨_, by rw [ite_eq_right hsm]; exact I, fy, y0', by', ?_⟩
      generalize val (d64 0x3ff0000000000000 + extF x) = V at *
      have p1 : 0 < 1 + s := by linarith only [h29]
      have p2 : 0 < V := by linarith only [Xp]
      have d : |(1 + s - V) / V| ≤ 101 / 100 / 2 ^ 53 := by
        rw [abs_div, abs_of_pos p2, div_le_iff₀ p2, abs_sub_comm]
        exact eX.trans (by linarith only [eX'.1, Xp, h29])
      have l := Mathri.Real.abs_logb2_one_add_le (d.trans (by norm_num))
      have e : Real.logb 2 (1 + s) = Real.logb 2 V + Real.logb 2 (1 + (1 + s - V) / V) := by
        have : 0 < 1 + (1 + s - V) / V := by
          rw [show 1 + (1 + s - V) / V = (1 + s) / V by field_simp; ring]; positivity
        rw [← Real.logb_mul p2.ne' this.ne']; congr 1; field_simp; ring
      have L1 : 28 ≤ Real.logb 2 V := (Real.le_logb_iff_rpow_le (by norm_num) p2).2 (by
        refine le_trans (le_of_eq ?_) Xp; norm_num)
      have L0 : 0 ≤ Real.logb 2 V := by linarith only [L1]
      rw [e]
      generalize Real.logb 2 (1 + (1 + s - V) / V) = l' at *
      generalize Real.logb 2 V = K at *
      generalize val (cvt64F n) = v at *
      have v0 := abs_nonneg v
      have nb : |(n.toInt : ℝ)| ≤ 2 * |v| := by
        have := abs_le_of_sub ey; linarith only [this, v0]
      have t := abs_add_le (((n.toInt : ℝ) - v) * K) ((n.toInt : ℝ) * l')
      rw [show ((n.toInt : ℝ) - v) * K + (n.toInt : ℝ) * l' = (n.toInt : ℝ) * (K + l') - v * K by ring,
        abs_mul _ K, abs_mul _ l', abs_of_nonneg L0] at t
      have q1 := mul_le_mul_of_nonneg_right ey L0
      have q2 := mul_le_mul nb (by linarith only [l, d, L1] : |l'| ≤ 1 / 14 / 2 ^ 53 * K) (abs_nonneg _) (by positivity)
      rw [abs_mul, abs_of_nonneg L0]
      linarith only [t, q1, q2, mul_nonneg v0 L0]

end Mathri.Compoundn.F32
