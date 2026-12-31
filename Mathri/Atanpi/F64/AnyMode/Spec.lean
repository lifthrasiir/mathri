/-
The programs of `Mathri.Atanpi.F64.AnyMode.Fn` in the directed modes: on every finite input `atpF`
is faithful (`atpF_spec`), and from `2^-1019` on `atpCR` is NaN or `atanpi` rounded in the mode
(`atpCR_spec`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.Fn
public import Mathri.Atanpi.Spec
public import Mathri.Atanpi.F64.AnyMode.Cell
import Mathri.Atan.F64.AnyMode.Spec
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.F64.Special
import Mathri.F64.Word
import Mathri.F64.Interval
import Mathri.F64.EndsS
import Mathri.F64.Directed
import Mathri.F64.Mode
import Mathri.F64.ModeDD
import Mathri.F64.Err
import Mathri.F64.EFT
import Mathri.F64.Bits
import Mathri.Real.Atan

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq FloatLib.Numerics
open Mathri.IR (Mode)
open _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

/-! ## The words -/

private theorem atp_word {n : ℕ} (hn : n < 0x7ff0000000000000) :
    Fin64 (d64 n) ∧ val (d64 n) = wordVal n := by
  have f : Fin64 (d64 n) := fin_of_word hn
  have e : ExecFloat.Binary.toNatBits (d64 n) = n := bits_lt64 n (by omega)
  refine ⟨f, ?_⟩
  rw [val_eq_wordVal f (by rw [e]; omega), e]

private theorem atp_mask (x : Binary64) :
    (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
  sp64_absW x

/-- The sign of `x`, as a real. -/
noncomputable def atpSignValue (x : Binary64) : ℝ :=
  if ExecFloat.Binary.toNatBits x < 2 ^ 63 then 1 else -1

private theorem atpS_cases (x : Binary64) : atpSignValue x = 1 ∨ atpSignValue x = -1 := by
  unfold atpSignValue; split_ifs <;> simp

/-- A finite `x` is its sign times the value of the word of `|x|`. -/
private theorem atp_split {x : Binary64} (hx : Fin64 x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 ∧
      0 ≤ val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) ∧
      val x = atpSignValue x * val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
  have hw := toNatBits_lt64 x
  have hf := (fin_iff_word64 x).1 hx
  have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by omega
  obtain ⟨f, v⟩ := atp_word h1
  have v0 : 0 ≤ val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
    have e0 : wordVal 0 = 0 := by unfold wordVal; norm_num
    rw [v]
    exact e0 ▸ wordVal_le (Nat.zero_le _)
  refine ⟨h1, v0, ?_⟩
  unfold atpSignValue
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · rw [ite_eq_left h, one_mul, Nat.mod_eq_of_lt h]
    exact congrArg val (ExecFloat.Binary.ofNatBits_toNatBits x).symm
  · rw [ite_eq_right h]
    have n := (neg_word (w := ExecFloat.Binary.toNatBits x) (by omega) hw).2
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at n
    rw [n hx, neg_one_mul, show ExecFloat.Binary.toNatBits x % 2 ^ 63 =
      ExecFloat.Binary.toNatBits x - 2 ^ 63 by omega]

private theorem atp_R {s X : ℝ} (hs : s = 1 ∨ s = -1) :
    atanpiR (s * X) = s * (arctan X / π) := by
  unfold atanpiR
  rcases hs with h | h <;> rw [h]
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, arctan_neg, neg_div]

private theorem atp_err (m : Mode) (z : ℝ) : |Model.roundAt fmt z m - z| ≤ F64.ulp z := by
  rw [Model.roundAt_eq_round]
  exact round_abs_error_le_ulp (β := binaryRadix) (fexp := Model.fexpOf fmt) _ z

/-- A value rounded in the mode, away from zero and from overflow, is within one ulp. -/
theorem atp_faith {m : Mode} {v : ℝ} {y : Binary64} (h : IsRound m v y)
    (v1 : |v| ≤ 2) : Fin64 y ∧ |val y - v| ≤ F64.ulp v := by
  have r : |Model.roundAt fmt v m| ≤ maxR := by
    have e := roundAtM_err m v
    have t := abs_sub_abs_le_abs_sub (Model.roundAt fmt v m) v
    have u1 : 2 * u ≤ 1 := by unfold u; norm_num
    have e2 : 2 * η ≤ 1 := by unfold η; norm_num
    have m1 := mul_le_mul u1 v1 (abs_nonneg _) (by norm_num)
    have big : (8 : ℝ) ≤ maxR := by
      rw [maxR, posMax_eq]; norm_num
    linarith only [e, t, m1, e2, v1, big]
  unfold IsRound at h
  rw [ite_eq_left r] at h
  obtain ⟨hf, hy, -⟩ := h
  exact ⟨hf, by rw [hy]; exact atp_err m v⟩

/-! ## The far arm -/

private theorem atp_far {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x)
    (big : 0x43c0000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    IsRound m (atanpiR (val x)) (atpFar m x) ∧ |atanpiR (val x)| ≤ 1 := by
  obtain ⟨h1, v0, vx⟩ := atp_split hx
  set X := val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) with hX
  have X61 : (2 : ℝ) ^ 61 ≤ X := by
    rw [hX, (atp_word h1).2]
    refine le_trans (le_of_eq ?_) (wordVal_le big)
    unfold wordVal wordAbs; norm_num
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) X61
  have hw := toNatBits_lt64 x
  have sm := sp64_sign_mask _ hw
  have words : ∃ a b : Binary64, atpFar m x = ExecFloat.Binary.add a b m ∧ Fin64 a ∧ Fin64 b ∧
      val a = atpSignValue x * (1 / 2) ∧ val b = -atpSignValue x * (1 / 2 ^ 1074) := by
    refine ⟨_, _, rfl, ?_⟩
    unfold bits64 atpSignValue wIvHalf
    rw [sm]
    split_ifs
    · rw [BitVec.xor_zero, BitVec.xor_zero]
      have a := of_decodes (w := 0x3fe0000000000000) (q := 1 / 2) (by decide +kernel)
      have b := of_decodes (w := 0x8000000000000001) (q := -1 / 2 ^ 1074) (by decide +kernel)
      refine ⟨a.1, b.1, ?_, ?_⟩
      · refine a.2.trans ?_; push_cast; ring
      · refine b.2.trans ?_; push_cast; ring
    · rw [show (0x3fe0000000000000#64 ^^^ 0x8000000000000000#64) = 0xbfe0000000000000#64 by decide,
        show (0x8000000000000001#64 ^^^ 0x8000000000000000#64) = 1#64 by decide]
      have a := of_decodes (w := 0xbfe0000000000000) (q := -1 / 2) (by decide +kernel)
      have b := of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
      refine ⟨a.1, b.1, ?_, ?_⟩
      · refine a.2.trans ?_; push_cast; ring
      · refine b.2.trans ?_; push_cast; ring
  obtain ⟨a, b, e, fa, fb, va, vb⟩ := words
  set s := atpSignValue x with hs
  have ss := atpS_cases x
  rw [← hs] at ss
  have as1 : |s| = 1 := by rcases ss with h | h <;> rw [h] <;> norm_num
  set δ := arctan X⁻¹ / π with hδ
  have inv : arctan X = π / 2 - arctan X⁻¹ := by
    rw [arctan_inv_of_pos X0]; ring
  have R : atanpiR (val x) = val a + -s * δ := by
    rw [vx, atp_R ss, va, inv, hδ]
    field_simp
    ring
  have i0 : 0 < X⁻¹ := inv_pos.2 X0
  have d0 : 0 < δ := div_pos (by
    have := arctan_strictMono i0
    rwa [arctan_zero] at this) pi_pos
  have d1 : δ ≤ 1 / 2 ^ 61 := by
    have a1 := Mathri.Real.abs_arctan_le X⁻¹
    rw [abs_of_pos i0] at a1
    have a2 : X⁻¹ ≤ 1 / 2 ^ 61 := by
      rw [one_div]; exact inv_anti₀ (by positivity) X61
    have a3 : arctan X⁻¹ ≤ 1 / 2 ^ 61 := (le_abs_self _).trans (a1.trans a2)
    rw [hδ, div_le_iff₀ pi_pos]
    have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ π by linarith only [pi_gt_three])
      (show (0 : ℝ) ≤ 1 / 2 ^ 61 by positivity)
    linarith only [a3, this]
  have d2 : δ ≤ 1 / 2 ^ 60 := d1.trans (by norm_num)
  have ha : val a = ((if ExecFloat.Binary.toNatBits x < 2 ^ 63 then (2 ^ 53 : ℤ)
      else -2 ^ 53 : ℤ) : ℝ) * 2 ^ (-54 : ℤ) := by
    rw [va, hs]; unfold atpSignValue; split_ifs <;> norm_num
  have h0 : 1 / 2 ≤ |val a| := by rw [va, abs_mul, as1]; norm_num
  have h2 : |val a| ≤ 1 := by rw [va, abs_mul, as1]; norm_num
  have τ : -s = 1 ∨ -s = -1 := by rcases ss with h | h <;> rw [h] <;> norm_num
  refine ⟨?_, ?_⟩
  · rw [e, R]
    exact iv_far hm fa fb ha h0 h2 τ vb d0 d2
  · rw [R]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_neg, as1, one_mul, abs_of_pos d0, va, abs_mul, as1]
    have : (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 := by norm_num
    rw [one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith only [d2, this]

/-! ## The arm of the kernel -/

/-- `(h, l)` of `arctan x` from `2^-500` to `2^61`. -/
private theorem atp_arc (m : Mode) {x : Binary64} (hx : Fin64 x)
    (lo : wIvTiny ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hi : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wIvBig) :
    Fin64 (amHL m x).1 ∧ Fin64 (amHL m x).2 ∧
      |val (amHL m x).1 + val (amHL m x).2 - arctan (val x)| ≤ |arctan (val x)| / 2 ^ 63 ∧
      |val (amHL m x).2| ≤ |arctan (val x)| / 2 ^ 16 ∧ 1 / 2 ^ 892 ≤ |arctan (val x)| := by
  obtain ⟨h1, v0, vx⟩ := atp_split hx
  set X := val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) with hX
  have vX := (atp_word h1).2
  have fX := (atp_word h1).1
  rw [← hX] at vX
  have Xlo : 1 / 2 ^ 500 ≤ X := by
    rw [vX]
    refine le_trans (le_of_eq ?_) (wordVal_le lo)
    unfold wIvTiny wordVal wordAbs; norm_num
  have Xhi : X < 2 ^ 400 := by
    rw [vX]
    refine lt_of_le_of_lt (wordVal_le hi.le) (lt_of_le_of_lt (b := (2 : ℝ) ^ 61)
      (le_of_eq ?_) (by norm_num))
    unfold wIvBig wordVal wordAbs; norm_num
  have X0 : 0 < X := lt_of_lt_of_le (by positivity) Xlo
  have ss := atpS_cases x
  have as1 : |atpSignValue x| = 1 := by rcases ss with h | h <;> rw [h] <;> norm_num
  have av : |val x| = X := by rw [vx, abs_mul, as1, one_mul, abs_of_pos X0]
  have aR : |arctan (val x)| = |arctan X| := by
    rw [vx]
    rcases ss with h | h <;> rw [h]
    · rw [one_mul]
    · rw [neg_one_mul, arctan_neg, abs_neg]
  have A0 : 0 < arctan X := by
    have := arctan_strictMono X0
    rwa [arctan_zero] at this
  have low : 1 / 2 ^ 892 ≤ |arctan (val x)| := by
    rw [aR, abs_of_pos A0]
    have m1 : arctan (1 / 2 ^ 500) ≤ arctan X := arctan_strictMono.monotone Xlo
    have m2 := Mathri.Real.div_one_add_sq_le_arctan (x := 1 / 2 ^ 500) (by positivity)
    have m3 : (1 : ℝ) / 2 ^ 892 ≤ 1 / 2 ^ 500 / (1 + (1 / 2 ^ 500) ^ 2) := by norm_num
    exact m3.trans (m2.trans m1)
  by_cases big : 1 / 2 ^ 27 ≤ |val x|
  · obtain ⟨a, b, c, d⟩ := amHL_spec m hx big (by rw [av]; exact Xhi)
    exact ⟨a, b, c, d, low⟩
  have small : X < 1 / 2 ^ 27 := by rw [← av]; exact not_le.1 big
  have X255 : X < 255 := small.trans (by norm_num)
  have z : Fin64 (d64 wZero64) ∧ val (d64 wZero64) = 0 := by
    have h := atp_word (n := wZero64) (by decide)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [show wZero64 = 0 from rfl]; unfold wordVal; norm_num
  have n52 : 2 ^ 52 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
    le_trans (by unfold wIvTiny; norm_num) lo
  have ab := sp64_abs hx n52
  have word : d64 (absW x).toNat = d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by
    rw [sp64_absW]
  have lt255 : (bits64 (d64 (absW x).toNat)).toNat < wX255 := by
    rw [sp64_bits, ab.2.1]
    by_contra c
    have h := wordVal_le (not_lt.1 c)
    rw [← vX] at h
    have e : (255 : ℝ) ≤ wordVal wX255 := by
      unfold wX255 wordVal wordAbs; norm_num
    exact absurd (e.trans h) (not_le.2 X255)
  obtain ⟨f1, f2, e, el⟩ := amK_spec m fX z.1 (by rw [← hX]; exact Xlo) (by rw [← hX]; exact X255)
    (by rw [z.2, abs_zero, ← hX]; positivity)
  rw [z.2, add_zero, ← hX] at e el
  have pos : amPos m x = amK m (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) (d64 wZero64) := by
    unfold amPos
    dsimp only
    rw [ite_eq_left lt255, word]
  have sgn : ∀ r : Binary64, Fin64 r → Fin64 (a64Sgn r x) ∧ val (a64Sgn r x) = atpSignValue x * val r := by
    intro r hr
    rw [sp64_sgn]
    unfold atpSignValue
    split_ifs
    · exact ⟨hr, (one_mul _).symm⟩
    · exact ⟨neg_fin hr, by rw [val_neg hr, neg_one_mul]⟩
  have s1 := sgn _ f1
  have s2 := sgn _ f2
  have R : arctan (val x) = atpSignValue x * arctan X := by
    rw [vx]
    rcases ss with h | h <;> rw [h]
    · rw [one_mul, one_mul]
    · rw [neg_one_mul, neg_one_mul, arctan_neg]
  have E1 : (amHL m x).1 = a64Sgn (amK m (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))
      (d64 wZero64)).1 x := by unfold amHL; rw [pos]
  have E2 : (amHL m x).2 = a64Sgn (amK m (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63))
      (d64 wZero64)).2 x := by unfold amHL; rw [pos]
  rw [E1, E2]
  refine ⟨s1.1, s2.1, ?_, ?_, low⟩
  · rw [s1.2, s2.2, R, ← mul_add, ← mul_sub, abs_mul, as1, one_mul, abs_mul, as1, one_mul,
      abs_of_pos A0]
    exact e
  · rw [s2.2, R, abs_mul, as1, one_mul, abs_mul, as1, one_mul, abs_of_pos A0]
    exact el

/-- The double-double of `atanpi x`, ready for the endings. -/
private theorem atp_mid (m : Mode) {x : Binary64} (hx : Fin64 x)
    (lo : wIvTiny ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63)
    (hi : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wIvBig) :
    Fin64 (atpHL m x).1 ∧ Fin64 (atpHL m x).2 ∧
      |val (atpHL m x).1 + val (atpHL m x).2 - atanpiR (val x)| ≤
        122 / 2 ^ 69 * |atanpiR (val x)| ∧
      |val (atpHL m x).2| ≤ |atanpiR (val x)| / 2 ^ 12 ∧
      1 / 2 ^ 900 ≤ |atanpiR (val x)| ∧ |atanpiR (val x)| ≤ 2 := by
  obtain ⟨f1, f2, e, el, low⟩ := atp_arc m hx lo hi
  have hiR : |arctan (val x)| ≤ 4 := by
    have a := arctan_lt_pi_div_two (val x)
    have b := neg_pi_div_two_lt_arctan (val x)
    rw [abs_le]
    constructor <;> linarith only [a, b, pi_lt_four]
  obtain ⟨p1, p2, e', el', l', h'⟩ := ivMul_spec m f1 f2
    (e.trans (by
      have := abs_nonneg (arctan (val x))
      linarith only [this]))
    (el.trans (by
      have := abs_nonneg (arctan (val x))
      linarith only [this])) low hiR
  exact ⟨p1, p2, e', el', le_trans (by norm_num) l', h'⟩

/-! ## The tiny arm -/

/-- The word of the tiny arm: the sign of `x` times `C`, toward zero from `atanpi x`. -/
private theorem atp_tiny {G : ℝ → ℝ} (odd : ∀ X, G (-X) = -G X)
    (near : ∀ X, 0 < X → X ≤ 1 / 2 ^ 500 → |G X - X| ≤ X / 2 ^ 120) (le : ∀ X, G X ≤ π)
    {x : Binary64} (hx : Fin64 x)
    (small : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wIvTiny) :
    Fin64 (atpTiny x) ∧
      ((ExecFloat.Binary.toNatBits x % 2 ^ 63 = 0 ∧ atpTiny x = x) ∨
        (ExecFloat.Binary.toNatBits x % 2 ^ 63 ≠ 0 ∧ ∃ C v : ℝ,
          val (atpTiny x) = atpSignValue x * C ∧ G (val x) / π = atpSignValue x * v ∧
          OnGrid C ∧ 0 ≤ C ∧ C < v ∧ v ≤ 1 ∧ (∀ g, OnGrid g → C < g → v < g) ∧
          (0x0040000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 →
            1 / 2 ^ 1021 ≤ C ∧ ∀ g, OnGrid g → C < g → C + 1 / 2 ^ 1073 ≤ g))) := by
  set tb := ExecFloat.Binary.toNatBits x with htb
  have hw := toNatBits_lt64 x
  rw [← htb] at hw
  set w := tb % 2 ^ 63 with hwdef
  have E : Mathri.Atan.arcE tb = Mathri.Atan.arcE w := by
    unfold Mathri.Atan.arcE; rw [hwdef, Nat.mod_mod]
  have N : tpN tb = tpN w := by
    have M : Mathri.Atan.arcM tb = Mathri.Atan.arcM w := by
      unfold Mathri.Atan.arcM; rw [hwdef]; omega
    have K : tpK tb = tpK w := by
      unfold tpK
      rw [E, M, show tb % 2 ^ 52 = w % 2 ^ 52 by rw [hwdef]; omega]
    unfold tpN tpT0
    rw [E, K]
  have EA : Mathri.Atan.arcE w ≤ 1000 := by
    unfold wIvTiny at small; unfold Mathri.Atan.arcE; omega
  have out : atpTiny x = ExecFloat.Binary.ofNatBits (tpN w / 2 + if tb < 2 ^ 63 then 0 else 2 ^ 63)
      := by
    unfold atpTiny tpOut
    rw [sp64_bits, ← htb, N, ite_eq_left rfl, add_zero]
    refine congrArg (fun n => (ExecFloat.Binary.ofNatBits (tpN w / 2 + n) : Binary64)) ?_
    by_cases h : tb < 2 ^ 63
    · rw [ite_eq_left h, ite_eq_right]
      unfold Mathri.Atan.arcS
      simpa using h
    · rw [ite_eq_right h, ite_eq_left]
      unfold Mathri.Atan.arcS
      simpa using not_lt.1 h
  have j : tpN w / 2 < 2 ^ 62 := by
    have := tpN_lt w EA
    omega
  have neg : ¬ tb < 2 ^ 63 → tpN w / 2 < 0x7ff0000000000000 →
      Fin64 (atpTiny x) ∧ val (atpTiny x) =
        -val (ExecFloat.Binary.ofNatBits (tpN w / 2) : Binary64) := by
    intro h hj
    have nw := neg_word (w := tpN w / 2 + 2 ^ 63) (by omega) (by omega)
    rw [show tpN w / 2 + 2 ^ 63 - 2 ^ 63 = tpN w / 2 by omega] at nw
    have f : Fin64 (ExecFloat.Binary.ofNatBits (tpN w / 2) : Binary64) := fin_of_word hj
    rw [out, ite_eq_right h]
    exact ⟨nw.1.2 f, nw.2 (nw.1.2 f)⟩
  by_cases w0 : w = 0
  · have z : tpN w = 0 := by
      rw [w0]; rfl
    have ex : atpTiny x = x := by
      rw [out, z]
      have : 0 / 2 + (if tb < 2 ^ 63 then 0 else 2 ^ 63) = tb := by
        split_ifs <;> omega
      rw [this, htb]
      exact ExecFloat.Binary.ofNatBits_toNatBits x
    exact ⟨by rw [ex]; exact hx, .inl ⟨w0, ex⟩⟩
  obtain ⟨h1, v0, vx⟩ := atp_split hx
  rw [← htb, ← hwdef] at h1 v0 vx
  set X := val (d64 w) with hX
  have X0 : 0 < X := by
    rw [hX]
    exact lt_of_le_of_ne v0 (fun c => by
      have p := wordVal_le (Nat.one_le_iff_ne_zero.2 w0)
      rw [← (atp_word h1).2, ← hX] at p
      have q : 0 < wordVal 1 := by unfold wordVal wordAbs; norm_num
      rw [hX, ← c] at p
      exact absurd (lt_of_lt_of_le q p) (lt_irrefl _))
  have Xs : X ≤ 1 / 2 ^ 500 := by
    rw [hX, (atp_word h1).2]
    refine (wordVal_le small.le).trans (le_of_eq ?_)
    unfold wIvTiny wordVal wordAbs; norm_num
  set v := G X / π with hv
  have Y0 : 0 < X / π := div_pos X0 pi_pos
  have close : |v - X / π| ≤ X / π / 2 ^ 120 := by
    have d := near X X0 Xs
    rw [hv, ← sub_div, abs_div, abs_of_pos pi_pos, div_right_comm]
    exact div_le_div_of_nonneg_right d pi_pos.le
  have small' : w < 0x20b0000000000000 := small
  have T := iv_tiny (w := w) (X := X) (v := v) small' w0 hX close
  obtain ⟨fc, C0, Cv, up, big⟩ := T
  set C := val (ExecFloat.Binary.ofNatBits (tpN w / 2) : Binary64) with hC
  have jj : tpN w / 2 < 0x7ff0000000000000 := by
    by_contra c
    have h := (fin_iff_word64 _).1 fc
    rw [bits_lt64 _ (by omega)] at h
    omega
  have v1 : v ≤ 1 := by
    rw [hv, div_le_one pi_pos]
    exact le X
  have res : Fin64 (atpTiny x) ∧ val (atpTiny x) = atpSignValue x * C := by
    unfold atpSignValue
    rw [← htb]
    by_cases h : tb < 2 ^ 63
    · rw [ite_eq_left h, one_mul, out, ite_eq_left h, add_zero]
      exact ⟨fc, rfl⟩
    · rw [ite_eq_right h, neg_one_mul]
      exact neg h jj
  refine ⟨res.1, .inr ⟨w0, C, v, res.2, ?_, onGrid_val fc, C0, Cv, v1, up, big⟩⟩
  rw [vx, hv]
  rcases atpS_cases x with h | h <;> rw [h]
  · rw [one_mul, one_mul]
  · rw [neg_one_mul, neg_one_mul, odd, neg_div]

/-- **The tiny arm of the faithful programs**, for an odd `G` next to the identity. -/
theorem atp_tinyF {G : ℝ → ℝ} (odd : ∀ X, G (-X) = -G X)
    (near : ∀ X, 0 < X → X ≤ 1 / 2 ^ 500 → |G X - X| ≤ X / 2 ^ 120) (le : ∀ X, G X ≤ π)
    {x : Binary64} (hx : Fin64 x) (a : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wIvTiny) :
    Fin64 (atpTiny x) ∧ |val (atpTiny x) - G (val x) / π| ≤ F64.ulp (G (val x) / π) ∧
      (val x = 0 → atpTiny x = x) := by
  have G0 : G 0 = 0 := by
    have h := odd 0
    rw [neg_zero] at h
    linarith only [h]
  obtain ⟨-, -, vx⟩ := atp_split hx
  obtain ⟨f, t⟩ := atp_tiny odd near le hx a
  rcases t with ⟨w0, ex⟩ | ⟨w0, C, v, vy, vR, gC, C0, Cv, -, up, -⟩
  · have z : val x = 0 := by
      rw [vx, w0, (atp_word (by norm_num)).2]
      unfold wordVal; norm_num
    refine ⟨f, ?_, fun _ => ex⟩
    rw [ex, z, G0, zero_div, sub_zero, abs_zero]
    exact (mul_nonneg (by positivity) (abs_nonneg _)).trans (F64.ulp_ge 0)
  have down : Model.roundAt fmt v .down = C := by
    have P := round_floor_point (β := binaryRadix) (fexp := Model.fexpOf fmt) v
    have g1 : OnGrid (Model.roundAt fmt v .down) := (onGrid_iff _).1 P.1
    have l : C ≤ Model.roundAt fmt v .down := P.2.2 C ((onGrid_iff _).2 gC) Cv.le
    have r : Model.roundAt fmt v .down ≤ v := P.2.1
    rcases l.lt_or_eq with c | c
    · exact absurd r (not_le.2 (up _ g1 c))
    · exact c.symm
  have er : |C - v| ≤ F64.ulp v := down ▸ atp_err .down v
  have as1 : |atpSignValue x| = 1 := by rcases atpS_cases x with h | h <;> rw [h] <;> norm_num
  have ue : F64.ulp (atpSignValue x * v) = F64.ulp v := by
    rcases atpS_cases x with h | h <;> rw [h]
    · rw [one_mul]
    · rw [neg_one_mul, ulp_neg]
  refine ⟨f, ?_, fun z => ?_⟩
  · rw [vy, vR, ← mul_sub, abs_mul, as1, one_mul, ue]
    exact er
  · exfalso
    have v00 : 0 < v := lt_of_le_of_lt C0 Cv
    have e := vR
    rw [z, G0, zero_div] at e
    rcases mul_eq_zero.1 e.symm with c | c
    · rw [c, abs_zero] at as1; norm_num at as1
    · exact v00.ne' c

/-- Adding one signed minimum subnormal to a strict truncation gives the directed
rounding in the same cell when the spacing is at least two minimum subnormals. -/
theorem atp_round_cell {m : Mode} (hm : IvDir m) {x c : Binary64} {C v z : ℝ}
    (f : Fin64 c) (vy : val c = atpSignValue x * C) (vR : z = atpSignValue x * v)
    (C0 : 0 ≤ C) (Cv : C < v) (v1 : v ≤ 1) (up : ∀ g, OnGrid g → C < g → v < g)
    (C1 : 1 / 2 ^ 1021 ≤ C) (gap : ∀ g, OnGrid g → C < g → C + 1 / 2 ^ 1073 ≤ g) :
    IsRound m z (ExecFloat.Binary.add c (atpEta x) m) := by
  have eta : Fin64 (atpEta x) ∧ val (atpEta x) = atpSignValue x * (1 / 2 ^ 1074) := by
    unfold atpEta atpSignValue bits64
    rw [sp64_sign_mask _ (toNatBits_lt64 x)]
    split_ifs
    · rw [BitVec.xor_zero]
      have c := of_decodes (w := 1) (q := 1 / 2 ^ 1074) (by decide +kernel)
      refine ⟨c.1, c.2.trans ?_⟩; push_cast; ring
    · rw [show (1#64 ^^^ 0x8000000000000000#64) = 0x8000000000000001#64 by decide]
      have c := of_decodes (w := 0x8000000000000001) (q := -1 / 2 ^ 1074) (by decide +kernel)
      refine ⟨c.1, c.2.trans ?_⟩; push_cast; ring
  have ss := atpS_cases x
  have as1 : |atpSignValue x| = 1 := by rcases ss with h | h <;> rw [h] <;> norm_num
  have e0 : (0 : ℝ) < 1 / 2 ^ 1074 := by positivity
  have sum : val c + val (atpEta x) = atpSignValue x * (C + 1 / 2 ^ 1074) := by
    rw [vy, eta.2, mul_add]
  have Cle : C ≤ 1 := Cv.le.trans v1
  have big1 : (2 : ℝ) ≤ 2 ^ (1023 : ℤ) :=
    le_trans (le_of_eq (zpow_one (2 : ℝ)).symm) (zpow_le_zpow_right₀ (by norm_num) (by norm_num))
  have r : |val c + val (atpEta x)| ≤ 2 ^ (1023 : ℤ) := by
    rw [sum, abs_mul, as1, one_mul, abs_of_nonneg (by linarith only [C0, e0])]
    have : (1 : ℝ) / 2 ^ 1074 ≤ 1 := by norm_num
    linarith only [Cle, this, big1]
  obtain ⟨fy, vyy⟩ := addM_spec m f eta.1 r
  have near : ∀ g, OnGrid g → min (C + 1 / 2 ^ 1074) v ≤ g →
      g ≤ max (C + 1 / 2 ^ 1074) v → False := by
    intro g gg l h
    have Cg : C < g := lt_of_lt_of_le (lt_min (lt_add_of_pos_right C e0) Cv) l
    have a1 := up g gg Cg
    have a2 := gap g gg Cg
    have q : (1 : ℝ) / 2 ^ 1074 < 1 / 2 ^ 1073 := by norm_num
    exact absurd h (not_le.2 (max_lt (by linarith only [a2, q]) a1))
  have same : Model.roundAt fmt (val c + val (atpEta x)) m =
      Model.roundAt fmt z m := by
    rw [sum, vR]
    refine iv_round_eq hm fun g gg l h => ?_
    rcases ss with c | c
    · rw [c, one_mul, one_mul] at l h
      exact near g gg l h
    · rw [c, neg_one_mul, neg_one_mul, min_neg_neg] at l
      rw [c, neg_one_mul, neg_one_mul, max_neg_neg] at h
      exact near (-g) (onGrid_neg gg) (le_neg_of_le_neg h) (neg_le.1 l)
  rw [same] at vyy
  refine iv_isRound fy vyy fun hz => ?_
  have e := roundAtM_err m z
  rw [hz, zero_sub, abs_neg, vR, abs_mul, as1, one_mul,
    abs_of_pos (lt_of_le_of_lt C0 Cv)] at e
  have u1 : 2 * u ≤ 1 / 2 := by unfold u; norm_num
  have e2 : 2 * η < 1 / 2 ^ 1022 := by unfold η; norm_num
  have m1 := mul_le_mul_of_nonneg_right u1 (lt_of_le_of_lt C0 Cv).le
  have q : (1 : ℝ) / 2 ^ 1022 = 1 / 2 ^ 1021 / 2 := by norm_num
  generalize 2 * u * v = a at e m1
  generalize 2 * η = b at e e2
  have small : v ≤ 2 * (1 / 2 ^ 1022) := by linarith only [e, m1, e2]
  rw [q, mul_div_cancel₀ _ (two_ne_zero' ℝ)] at small
  exact absurd small (not_le.2 (lt_of_le_of_lt C1 Cv))

/-- **The tiny arm of the rounded programs**, from `2^-1019` on. -/
theorem atp_tinyCR {m : Mode} (hm : IvDir m) {G : ℝ → ℝ} (odd : ∀ X, G (-X) = -G X)
    (near : ∀ X, 0 < X → X ≤ 1 / 2 ^ 500 → |G X - X| ≤ X / 2 ^ 120) (le : ∀ X, G X ≤ π)
    {x : Binary64} (hx : Fin64 x) (a : ExecFloat.Binary.toNatBits x % 2 ^ 63 < wIvTiny)
    (lo : 0x0040000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    IsRound m (G (val x) / π) (ExecFloat.Binary.add (atpTiny x) (atpEta x) m) := by
  obtain ⟨f, t⟩ := atp_tiny odd near le hx a
  rcases t with ⟨w0, -⟩ | ⟨-, C, v, vy, vR, gC, C0, Cv, v1, up, big⟩
  · omega
  obtain ⟨C1, gap⟩ := big lo
  exact atp_round_cell hm f vy vR C0 Cv v1 up C1 gap

/-- `arctan` next to the identity. -/
private theorem atp_near (X : ℝ) (X0 : 0 < X) (Xs : X ≤ 1 / 2 ^ 500) :
    |arctan X - X| ≤ X / 2 ^ 120 := by
  have a1 := Mathri.Real.abs_arctan_le X
  rw [abs_of_pos X0] at a1
  have a2 := (le_abs_self _).trans a1
  have low := Mathri.Real.div_one_add_sq_le_arctan X0.le
  have p : (0 : ℝ) < 1 + X ^ 2 := by positivity
  have cube : X - X / (1 + X ^ 2) ≤ X ^ 3 := by
    have e : X - X / (1 + X ^ 2) = X ^ 3 / (1 + X ^ 2) := by
      rw [eq_div_iff p.ne', sub_mul, div_mul_cancel₀ _ p.ne']; ring
    rw [e]
    exact div_le_self (pow_nonneg X0.le 3) (le_add_of_nonneg_right (sq_nonneg X))
  have sq : X ^ 2 ≤ 1 / 2 ^ 120 := (pow_le_pow_left₀ X0.le Xs 2).trans (by norm_num)
  have c2 : X ^ 3 ≤ X / 2 ^ 120 := by
    have := mul_le_mul_of_nonneg_left sq X0.le
    linarith only [this]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 a2)]
  linarith only [low, cube, c2]

private theorem atp_le (X : ℝ) : arctan X ≤ π := by
  have a := arctan_lt_pi_div_two X
  linarith only [a, pi_pos]

/-! ## The two programs -/

/-- **`atpF` is faithful** on the finite inputs, and keeps a zero. -/
theorem atpF_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) :
    Fin64 (atpF m x) ∧ |val (atpF m x) - atanpiR (val x)| ≤ F64.ulp (atanpiR (val x)) ∧
      (val x = 0 → atpF m x = x) := by
  obtain ⟨h1, v0, vx⟩ := atp_split hx
  have nz : wIvTiny ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63 → val x ≠ 0 := by
    intro h c
    have p := wordVal_le (le_trans (show 1 ≤ wIvTiny by decide) h)
    rw [← (atp_word h1).2] at p
    have q : 0 < wordVal 1 := by unfold wordVal wordAbs; norm_num
    have as1 : |atpSignValue x| = 1 := by rcases atpS_cases x with h | h <;> rw [h] <;> norm_num
    have e := congrArg abs vx
    rw [c, abs_zero, abs_mul, as1, one_mul, abs_of_nonneg v0] at e
    exact absurd (lt_of_lt_of_le q p) (e ▸ lt_irrefl _)
  unfold atpF
  rw [atp_mask]
  split_ifs with a b
  · exact atp_tinyF (G := arctan) arctan_neg atp_near atp_le hx a
  · obtain ⟨p1, p2, e, el, lo, hi⟩ := atp_mid m hx (not_lt.1 a) b
    obtain ⟨f, er⟩ := iv_fix hm p1 p2 e el lo hi
    exact ⟨f, er, fun z => absurd z (nz (not_lt.1 a))⟩
  · obtain ⟨r, r1⟩ := atp_far hm hx (not_lt.1 b)
    obtain ⟨f, er⟩ := atp_faith r (r1.trans (by norm_num))
    exact ⟨f, er, fun z => absurd z (nz (not_lt.1 a))⟩

/-- **`atpCR` is NaN or `atanpi x` rounded in the mode**, from `2^-1019` on. -/
theorem atpCR_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x)
    (lo : 0x0040000000000000 ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) :
    atpCR m x = ExecFloat.Binary.ofNatBits (0x7ff8000000000000#64).toNat ∨
      IsRound m (atanpiR (val x)) (atpCR m x) := by
  unfold atpCR
  rw [atp_mask]
  split_ifs with a b
  · exact .inr (atp_tinyCR hm (G := arctan) arctan_neg atp_near atp_le hx a lo)
  · obtain ⟨p1, p2, e, el, l, h⟩ := atp_mid m hx (not_lt.1 a) b
    exact iv_ziv m p1 p2 e el l h
  · exact .inr (atp_far hm hx (not_lt.1 b)).1

end Mathri.Atanpi.F64.AnyMode
