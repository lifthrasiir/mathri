/-
The programs of `Mathri.Atanpi.F64.AnyMode.ArcFn` in the directed modes, for `|x| < 1`: `atsF` and
`atcF` are faithful (`atsF_spec`, `atcF_spec`).
-/
module

public import Mathri.Atanpi.F64.AnyMode.ArcFn
public import Mathri.Atanpi.F64.AnyMode.Cell
public import Mathri.Atanpi.Spec
import Mathri.Atanpi.F64.AnyMode.Spec
import Mathri.Atan.F64.AnyMode.ArcSpec
import Mathri.Atan.F64.AnyMode.Spec
import Mathri.Atan.F64.AnyMode.KernelSpec
import Mathri.F64.Special
import Mathri.F64.Word
import Mathri.F64.Interval
import Mathri.F64.Mode
import Mathri.F64.Err
import Mathri.F64.EndsS
import Mathri.F64.Sign
import Mathri.Real.ArcsinTaylor

@[expose] public section

namespace Mathri.Atanpi.F64.AnyMode

open Mathri.IR Mathri.F64 Mathri.Atan Mathri.Atanpi FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)
open _root_.Real

set_option exponentiation.threshold 2000
set_option maxRecDepth 20000

private theorem ats_mask (x : Binary64) :
    (bits64 x &&& 0x7fffffffffffffff#64).toNat = ExecFloat.Binary.toNatBits x % 2 ^ 63 :=
  sp64_absW x

/-- `|x|` is at least the value of a lower bound of the word of `|x|`. -/
private theorem ats_low {x : Binary64} (hx : Fin64 x) {n : ℕ}
    (lo : n ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) : wordVal n ≤ |val x| := by
  have hw := toNatBits_lt64 x
  have hf := (fin_iff_word64 x).1 hx
  have h1 : ExecFloat.Binary.toNatBits x % 2 ^ 63 < 0x7ff0000000000000 := by omega
  have f : Fin64 (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := fin_of_word h1
  have b := bits_lt64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) (by omega)
  have v := val_eq_wordVal f (by rw [b]; omega)
  rw [b] at v
  refine (wordVal_le lo).trans (le_of_eq ?_)
  rw [← v]
  by_cases h : ExecFloat.Binary.toNatBits x < 2 ^ 63
  · have e : d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) = x := by
      rw [Nat.mod_eq_of_lt h]; exact ExecFloat.Binary.ofNatBits_toNatBits x
    have p : 0 ≤ val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
      rw [v]
      have z : wordVal 0 = 0 := by unfold wordVal; norm_num
      exact z ▸ wordVal_le (Nat.zero_le _)
    rw [e] at p ⊢
    exact (abs_of_nonneg p).symm
  · have n' := (neg_word (w := ExecFloat.Binary.toNatBits x) (by omega) hw).2
    rw [ExecFloat.Binary.ofNatBits_toNatBits] at n'
    have e : ExecFloat.Binary.toNatBits x % 2 ^ 63 =
        ExecFloat.Binary.toNatBits x - 2 ^ 63 := by omega
    have p : 0 ≤ val (d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63)) := by
      rw [v]
      have z : wordVal 0 = 0 := by unfold wordVal; norm_num
      exact z ▸ wordVal_le (Nat.zero_le _)
    rw [n' hx, abs_neg]
    have k : (ExecFloat.Binary.ofNatBits (ExecFloat.Binary.toNatBits x - 2 ^ 63) : Binary64) =
        d64 (ExecFloat.Binary.toNatBits x % 2 ^ 63) := by rw [e]
    rw [k, abs_of_nonneg p]

/-- `arcsin` next to the identity. -/
private theorem ats_near (X : ℝ) (X0 : 0 < X) (Xs : X ≤ 1 / 2 ^ 500) :
    |arcsin X - X| ≤ X / 2 ^ 120 := by
  have X1 : X ≤ 1 / 4096 := Xs.trans (by norm_num)
  obtain ⟨a, b⟩ := Mathri.Real.arcsin_taylor3 X0 X1
  have sq : X ^ 2 ≤ 1 / 2 ^ 121 := (pow_le_pow_left₀ X0.le Xs 2).trans (by norm_num)
  have c3 : X ^ 3 ≤ X / 2 ^ 121 := by
    have := mul_le_mul_of_nonneg_left sq X0.le
    linarith only [this]
  have c5 : X ^ 5 ≤ X ^ 3 :=
    pow_le_pow_of_le_one X0.le (X1.trans (by norm_num)) (by norm_num)
  have p3 : 0 ≤ X ^ 3 := pow_nonneg X0.le 3
  rw [abs_of_nonneg (by linarith only [a, p3])]
  linarith only [b, c3, c5, p3]

private theorem ats_le (X : ℝ) : arcsin X ≤ π := by
  have a := arcsin_le_pi_div_two X
  linarith only [a, pi_pos]

/-- The small arc: `x + x³/6` for `2^-500 ≤ |x| < 2^-27`. -/
private theorem ats_small (m : Mode) {x : Binary64} (hx : Fin64 x) (lo : 1 / 2 ^ 500 ≤ |val x|)
    (hi : |val x| < 1 / 2 ^ 27) :
    Fin64 (atsSmall m x).1 ∧ Fin64 (atsSmall m x).2 ∧
      |val (atsSmall m x).1 + val (atsSmall m x).2 - arcsin (val x)| ≤
        11 / 2 ^ 66 * |arcsin (val x)| ∧
      |val (atsSmall m x).2| ≤ |arcsin (val x)| / 2 ^ 14 ∧ 1 / 2 ^ 500 ≤ |arcsin (val x)| := by
  obtain ⟨fc, vc⟩ : Fin64 (d64 wIvSixth) ∧ val (d64 wIvSixth) = 6004799503160661 / 2 ^ 55 := by
    have a := of_decodes (w := wIvSixth) (q := 6004799503160661 / 2 ^ 55) (by decide +kernel)
    exact ⟨a.1, a.2.trans (by push_cast; ring)⟩
  have big : (1 : ℝ) ≤ 2 ^ (1023 : ℤ) := one_le_zpow₀ (by norm_num) (by norm_num)
  unfold atsSmall
  dsimp only
  set X := val x with hX
  set A := |X| with hA
  have A0 : 0 ≤ A := abs_nonneg _
  have A1 : A ≤ 1 := hi.le.trans (by norm_num)
  have AA : |X * X| ≤ 1 / 2 ^ 54 := by
    rw [abs_mul, ← hA]
    exact (mul_le_mul hi.le hi.le A0 (by positivity)).trans (by norm_num)
  obtain ⟨f1, e1⟩ := mulM_err m hx hx (by
    rw [← hX]; exact AA.trans (le_trans (by norm_num) big))
  have e1' := am_weaken e1
  rw [← hX] at e1'
  generalize ExecFloat.Binary.mul x x m = p1 at f1 e1' ⊢
  have b1 : |val p1| ≤ 1 / 2 ^ 53 := by
    have := abs_sub_abs_le_abs_sub (val p1) (X * X)
    have q : (1 : ℝ) / 2 ^ 54 / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 54 := by norm_num
    linarith only [this, e1', AA, q]
  have r2 : |val p1 * X| ≤ A / 2 ^ 53 := by
    rw [abs_mul, ← hA]
    exact (mul_le_mul_of_nonneg_right b1 A0).trans (le_of_eq (by ring))
  obtain ⟨f2, e2⟩ := mulM_err m f1 hx (by
    rw [← hX]
    refine r2.trans (le_trans ?_ big)
    rw [div_le_iff₀ (by positivity)]
    exact A1.trans (by norm_num))
  have e2' := am_weaken e2
  rw [← hX] at e2'
  generalize ExecFloat.Binary.mul p1 x m = p2 at f2 e2' ⊢
  have tiny : (1 : ℝ) / 2 ^ 1000 ≤ A / 2 ^ 500 := by
    have h := div_le_div_of_nonneg_right lo (show (0 : ℝ) ≤ 2 ^ 500 by positivity)
    exact le_trans (le_of_eq (by norm_num)) h
  have b2 : |val p2| ≤ A / 2 ^ 52 := by
    have := abs_sub_abs_le_abs_sub (val p2) (val p1 * X)
    linarith only [this, e2', r2, tiny, A0]
  have C : |val (d64 wIvSixth)| ≤ 1 / 5 := by
    rw [vc, abs_of_pos (by positivity)]; norm_num
  have r3 : |val p2 * val (d64 wIvSixth)| ≤ A / 2 ^ 54 := by
    rw [abs_mul]
    exact (mul_le_mul b2 C (abs_nonneg _) (by positivity)).trans (by linarith only [A0])
  obtain ⟨f3, e3⟩ := mulM_err m f2 fc (by
    refine r3.trans (le_trans ?_ big)
    rw [div_le_iff₀ (by positivity)]
    exact A1.trans (by norm_num))
  have e3' := am_weaken e3
  generalize ExecFloat.Binary.mul p2 (d64 wIvSixth) m = p3 at f3 e3' ⊢
  -- the error of the cube
  have E1 : |val p1 - X * X| ≤ 1 / 2 ^ 105 := by
    have q : (1 : ℝ) / 2 ^ 54 / 2 ^ 52 + 1 / 2 ^ 1000 ≤ 1 / 2 ^ 105 := by norm_num
    linarith only [e1', AA, q]
  have E2 : |val p2 - X * X * X| ≤ A / 2 ^ 103 := by
    have a1 : |(val p1 - X * X) * X| ≤ A / 2 ^ 105 := by
      rw [abs_mul, ← hA]
      exact (mul_le_mul_of_nonneg_right E1 A0).trans (le_of_eq (by ring))
    have t := abs_sub_le (val p2) (val p1 * X) (X * X * X)
    rw [show val p1 * X - X * X * X = (val p1 - X * X) * X by ring] at t
    linarith only [t, a1, e2', r2, tiny, A0]
  have E3 : |val p3 - X * X * X / 6| ≤ A / 2 ^ 104 := by
    have a1 : |(val p2 - X * X * X) * val (d64 wIvSixth)| ≤ A / 2 ^ 105 := by
      rw [abs_mul]
      exact (mul_le_mul E2 C (abs_nonneg _) (by positivity)).trans (by linarith only [A0])
    have cube : |X * X * X| ≤ A / 2 ^ 54 := by
      rw [abs_mul, ← hA]
      exact (mul_le_mul_of_nonneg_right AA A0).trans (le_of_eq (by ring))
    have c6 : |val (d64 wIvSixth) - 1 / 6| ≤ 1 / 2 ^ 55 := by rw [vc, abs_le]; norm_num
    have a2 : |X * X * X * (val (d64 wIvSixth) - 1 / 6)| ≤ A / 2 ^ 109 := by
      rw [abs_mul]
      exact (mul_le_mul cube c6 (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
    have t := abs_add_le (val p3 - val p2 * val (d64 wIvSixth))
      ((val p2 - X * X * X) * val (d64 wIvSixth) + X * X * X * (val (d64 wIvSixth) - 1 / 6))
    have t2 := abs_add_le ((val p2 - X * X * X) * val (d64 wIvSixth))
      (X * X * X * (val (d64 wIvSixth) - 1 / 6))
    rw [show val p3 - val p2 * val (d64 wIvSixth) +
        ((val p2 - X * X * X) * val (d64 wIvSixth) + X * X * X * (val (d64 wIvSixth) - 1 / 6)) =
        val p3 - X * X * X / 6 by ring] at t
    linarith only [t, t2, a1, a2, e3', r3, tiny, A0]
  -- against `arcsin`, on `|x|`
  have T : |arcsin X - (X + X * X * X / 6)| ≤ A / 2 ^ 107 ∧ |arcsin X| = arcsin A := by
    have key : ∀ t : ℝ, 0 < t → t ≤ 1 / 2 ^ 27 →
        |arcsin t - (t + t * t * t / 6)| ≤ t / 2 ^ 107 ∧ 0 ≤ arcsin t := by
      intro t t0 t1
      obtain ⟨a, b⟩ := Mathri.Real.arcsin_taylor3 t0 (t1.trans (by norm_num))
      have p4 : t ^ 4 ≤ 1 / 2 ^ 108 := (pow_le_pow_left₀ t0.le t1 4).trans (by norm_num)
      have p5 : t ^ 5 ≤ t / 2 ^ 108 := by
        have := mul_le_mul_of_nonneg_left p4 t0.le
        linarith only [this]
      have e : t * t * t = t ^ 3 := by ring
      have p3 : 0 ≤ t ^ 3 := pow_nonneg t0.le 3
      refine ⟨?_, arcsin_nonneg.2 t0.le⟩
      rw [e, abs_of_nonneg (by linarith only [a])]
      linarith only [b, p5, t0]
    have Ap : 0 < A := lt_of_lt_of_le (by positivity) lo
    obtain ⟨k1, k2⟩ := key A Ap hi.le
    rcases le_total 0 X with s | s
    · have e : A = X := abs_of_nonneg s
      rw [e] at k1 k2 ⊢
      exact ⟨k1, abs_of_nonneg k2⟩
    · have e : A = -X := abs_of_nonpos s
      rw [e] at k1 k2 ⊢
      refine ⟨?_, by rw [arcsin_neg] at k2 ⊢; exact abs_of_nonpos (by linarith only [k2])⟩
      rw [arcsin_neg, show -arcsin X - (-X + -X * -X * -X / 6) =
        -(arcsin X - (X + X * X * X / 6)) by ring, abs_neg] at k1
      exact k1
  obtain ⟨T1, T2⟩ := T
  have low : A ≤ |arcsin X| := by
    rw [T2]
    have a1 := Mathri.Real.arcsin_taylor3 (t := A) (lt_of_lt_of_le (by positivity) lo)
      (hi.le.trans (by norm_num))
    have p3 : 0 ≤ A ^ 3 := pow_nonneg A0 3
    linarith only [a1.1, p3]
  refine ⟨hx, f3, ?_, ?_, lo.trans low⟩
  · have t := abs_add_le (val p3 - X * X * X / 6) (X + X * X * X / 6 - arcsin X)
    rw [abs_sub_comm (X + X * X * X / 6),
      show val p3 - X * X * X / 6 + (X + X * X * X / 6 - arcsin X) =
        X + val p3 - arcsin X by ring] at t
    linarith only [t, E3, T1, low, A0]
  · have cube : |X * X * X / 6| ≤ A / 2 ^ 56 := by
      rw [abs_div, abs_mul, ← hA, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      have := mul_le_mul_of_nonneg_right AA A0
      linarith only [this, A0]
    have t := abs_sub_abs_le_abs_sub (val p3) (X * X * X / 6)
    linarith only [t, E3, cube, low, A0]

/-- The double-double of `asinpi x` from `2^-500` to `1`. -/
private theorem ats_mid (m : Mode) {x : Binary64} (hx : Fin64 x)
    (lo : wIvTiny ≤ ExecFloat.Binary.toNatBits x % 2 ^ 63) (h1 : |val x| < 1) :
    Fin64 (atsHL m x).1 ∧ Fin64 (atsHL m x).2 ∧
      |val (atsHL m x).1 + val (atsHL m x).2 - asinpiR (val x)| ≤
        122 / 2 ^ 69 * |asinpiR (val x)| ∧
      |val (atsHL m x).2| ≤ |asinpiR (val x)| / 2 ^ 12 ∧
      1 / 2 ^ 900 ≤ |asinpiR (val x)| ∧ |asinpiR (val x)| ≤ 2 := by
  have X500 : 1 / 2 ^ 500 ≤ |val x| := by
    refine le_trans (le_of_eq ?_) (ats_low hx lo)
    unfold wIvTiny wordVal wordAbs; norm_num
  have hiR : |arcsin (val x)| ≤ 4 := by
    have a := arcsin_le_pi_div_two (val x)
    have b := neg_pi_div_two_le_arcsin (val x)
    rw [abs_le]
    constructor <;> linarith only [a, b, pi_lt_four]
  have arc : Fin64 (atsArc m x).1 ∧ Fin64 (atsArc m x).2 ∧
      |val (atsArc m x).1 + val (atsArc m x).2 - arcsin (val x)| ≤
        11 / 2 ^ 66 * |arcsin (val x)| ∧
      |val (atsArc m x).2| ≤ |arcsin (val x)| / 2 ^ 14 ∧ 1 / 2 ^ 892 ≤ |arcsin (val x)| := by
    have c := am_lo_cond hx
    unfold atsArc
    by_cases h : alt64Cond wAmLo x
    · have h' : (bits64 x &&& 0x7fffffffffffffff#64).toNat < (0x3e40000000000000#64).toNat := h
      rw [ite_eq_left h']
      obtain ⟨a, b, e, el, l⟩ := ats_small m hx X500 (c.1 h)
      exact ⟨a, b, e, el, le_trans (by norm_num) l⟩
    · have h' : ¬ (bits64 x &&& 0x7fffffffffffffff#64).toNat <
          (0x3e40000000000000#64).toNat := h
      rw [ite_eq_right h']
      obtain ⟨a, b, e, el, l⟩ := asinHL_spec m hx (c.2 h) h1
      exact ⟨a, b, e, el, le_trans (by norm_num) l⟩
  obtain ⟨f1, f2, e, el, l⟩ := arc
  obtain ⟨p1, p2, e', el', l', h'⟩ := ivMul_spec m f1 f2 e el l hiR
  exact ⟨p1, p2, e', el', le_trans (by norm_num) l', h'⟩

/-- **`atsF` is faithful** for `|x| < 1`, and keeps a zero. -/
theorem atsF_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) (h1 : |val x| < 1) :
    Fin64 (atsF m x) ∧ |val (atsF m x) - asinpiR (val x)| ≤ F64.ulp (asinpiR (val x)) ∧
      (val x = 0 → atsF m x = x) := by
  unfold atsF
  rw [ats_mask]
  split_ifs with a
  · exact atp_tinyF (G := arcsin) arcsin_neg ats_near ats_le hx a
  · obtain ⟨p1, p2, e, el, lo, hi⟩ := ats_mid m hx (not_lt.1 a) h1
    obtain ⟨f, er⟩ := iv_fix hm p1 p2 e el lo hi
    refine ⟨f, er, fun z => ?_⟩
    exfalso
    unfold asinpiR at lo
    rw [z, arcsin_zero, zero_div, abs_zero] at lo
    exact absurd lo (not_le.2 (by positivity))

/-- The double-double of `acospi x`. -/
private theorem atc_mid (m : Mode) {x : Binary64} (hx : Fin64 x) (h1 : |val x| < 1) :
    Fin64 (atcHL m x).1 ∧ Fin64 (atcHL m x).2 ∧
      |val (atcHL m x).1 + val (atcHL m x).2 - acospiR (val x)| ≤
        122 / 2 ^ 69 * |acospiR (val x)| ∧
      |val (atcHL m x).2| ≤ |acospiR (val x)| / 2 ^ 12 ∧
      1 / 2 ^ 900 ≤ |acospiR (val x)| ∧ |acospiR (val x)| ≤ 2 := by
  obtain ⟨f1, f2, e, el, l⟩ := acosHL_spec m hx h1
  have hiR : |arccos (val x)| ≤ 4 := by
    rw [abs_of_nonneg (arccos_nonneg _)]
    exact (arccos_le_pi _).trans pi_lt_four.le
  obtain ⟨p1, p2, e', el', l', h'⟩ := ivMul_spec m f1 f2 e el (le_trans (by norm_num) l) hiR
  exact ⟨p1, p2, e', el', le_trans (by norm_num) l', h'⟩

/-- **`atcF` is faithful** for `|x| < 1`. -/
theorem atcF_spec {m : Mode} (hm : IvDir m) {x : Binary64} (hx : Fin64 x) (h1 : |val x| < 1) :
    Fin64 (atcF m x) ∧ |val (atcF m x) - acospiR (val x)| ≤ F64.ulp (acospiR (val x)) := by
  obtain ⟨p1, p2, e, el, lo, hi⟩ := atc_mid m hx h1
  exact iv_fix hm p1 p2 e el lo hi

end Mathri.Atanpi.F64.AnyMode
