/-
`mathri_cotpif_p0_any` (`anyFn`): `cotpif` within an ulp in every rounding mode, without FMA and with
no axiom, which `mathri_cotpif_p0` runs outside round-to-nearest. It is the reduction and the
FMA-free kernel of `mathri_sinpif_p0` in the caller's mode: `cot(pi*a)` is the sine a quarter turn on
over the sine, both in binary64, rounded to binary32 on the words. The integers and the half
integers, where the reduced argument is 0, are answered by the index; a quotient beyond the largest
finite binary32 is the infinity of its sign.
-/
module

public import Mathri.Special.Cotpi.F32.AnyVal
public import Mathri.Special.Cotpi.F32.P0.Gen
public import Mathri.Special.Cotpi.Promise
public import Mathri.Registry.Base
import Mathri.Pi.F32.AnyMode.Red
import Mathri.F32.Class
import Mathri.F32.Word
import Mathri.F32.Sign
import Mathri.F32.Cmp
import Mathri.F64.Class
import Mathri.F64.Bits

@[expose] public section

set_option exponentiation.threshold 3000

namespace Mathri.Special.Cotpi.F32.Any

open Mathri.IR Mathri.Sin Mathri.Pi Mathri.F64 FloatLib.Floats
open FloatLib.Floats.Formats.BinaryInterchange
open Mathri.Special.Cotpi

/-! ## The promise -/

private theorem w24 : Mathri.F32.wordAbs32 0x4b800000 = 2 ^ 24 := by
  unfold Mathri.F32.wordAbs32; norm_num

private theorem cot_neg (v : ℝ) : cotpiR (-v) = -cotpiR v := by
  unfold cotpiR
  rw [mul_neg, Real.cot_eq_cos_div_sin, Real.cot_eq_cos_div_sin, Real.cos_neg, Real.sin_neg, div_neg]

/-- The sign bit of a word. -/
private theorem shr31 {x : Binary32} : F32.wordOf x >>> 31 = 0#32 ↔
    ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
  have := F32.bits32_lt x
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, F32.wordOf_toNat, Nat.shiftRight_eq_div_pow]
  show _ = 0 ↔ _
  omega

private theorem xor_mod_two (x y : ℕ) : (x ^^^ y) % 2 = (x + y) % 2 := by
  have h := Nat.xor_mod_two_pow (a := x) (b := y) (n := 1)
  rw [pow_one] at h
  rw [h, Nat.add_mod]
  rcases Nat.mod_two_eq_zero_or_one x with a | a <;>
    rcases Nat.mod_two_eq_zero_or_one y with b | b <;> rw [a, b] <;> rfl

/-- The word at `t = 0`. -/
private theorem poleW_toNat (ux i : BitVec 32) :
    (poleW ux i).toNat = (ux.toNat / 2 ^ 31 + i.toNat / 128) % 2 * 2 ^ 31 +
      (if i.toNat / 64 % 2 = 0 then 0x7f800000 else 0) := by
  have h64 : i &&& 64#32 = 0#32 ↔ i.toNat / 64 % 2 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and, show (64#32).toNat = 2 ^ 6 from rfl, Nat.and_two_pow,
      Nat.testBit_eq_decide_div_mod_eq, show (0#32).toNat = 0 from rfl,
      show (2 : ℕ) ^ 6 = 64 from rfl]
    rcases Nat.mod_two_eq_zero_or_one (i.toNat / 64) with h | h <;> simp [h]
  have hc : (if i &&& 64#32 = 0#32 then 0x7f800000#32 else 0#32).toNat =
      if i.toNat / 64 % 2 = 0 then 0x7f800000 else 0 := by
    by_cases h : i.toNat / 64 % 2 = 0
    · rw [ite_eq_left (h64.2 h), ite_eq_left h]; rfl
    · rw [ite_eq_right (mt h64.1 h), ite_eq_right h]; rfl
  have hlt : (if i.toNat / 64 % 2 = 0 then 0x7f800000 else 0) < 2 ^ 31 := by split_ifs <;> norm_num
  have hs : ((ux >>> 31 ^^^ i >>> 7) <<< 31).toNat =
      2 ^ 31 * ((ux.toNat / 2 ^ 31 + i.toNat / 128) % 2) := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_xor, BitVec.toNat_ushiftRight,
      BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
      show (2 : ℕ) ^ 7 = 128 from rfl, ← xor_mod_two,
      show (2 : ℕ) ^ 32 = 2 * 2 ^ 31 by norm_num, Nat.mul_mod_mul_right, mul_comm]
  unfold poleW
  rw [BitVec.toNat_or, hs, hc, ← Nat.two_pow_add_eq_or_of_lt hlt, mul_comm]

/-- The infinity with the sign of the word `u`. -/
private theorem infS_toNat (u : BitVec 32) :
    (u &&& 0x80000000#32 ||| 0x7f800000#32).toNat = 0x7f800000 + u.toNat / 2 ^ 31 * 2 ^ 31 := by
  have h := u.isLt
  have e1 : (u &&& 0x80000000#32).toNat = 2 ^ 31 * (u.toNat / 2 ^ 31) := by
    rw [BitVec.toNat_and, show (0x80000000#32).toNat = 2 ^ 31 from rfl, Nat.and_two_pow,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases (by omega : u.toNat / 2 ^ 31 = 0 ∨ u.toNat / 2 ^ 31 = 1) with e | e <;> rw [e] <;> rfl
  rw [BitVec.toNat_or, e1, show (0x7f800000#32).toNat = 0x7f800000 from rfl,
    ← Nat.two_pow_add_eq_or_of_lt (by norm_num : 0x7f800000 < 2 ^ 31)]
  ring

/-- The reduction below `2^24`, and the program there. -/
private theorem anyF_small (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h : (aw x).toNat < (0x4b800000#32).toNat) :
    ∃ (K : ℤ) (i : BitVec 32) (t : Binary64), 0 ≤ K ∧ i.toNat % 256 = (K % 256).toNat ∧ Fin64 t ∧
      val t = 128 * |F32.val x| - K ∧ |128 * |F32.val x| - K| ≤ 1 / 2 ∧
      anyF m x = mainF m (F32.wordOf x) i t := by
  have c := (F32.word_cmp32 hx (c := 0x4b800000) (by norm_num)).1
    (by rw [aw, F32.ax_toNat] at h; exact h)
  rw [w24] at c
  have hav := F32.val_abs hx
  obtain ⟨K, hK, hi, ft, vt, hT⟩ := pfRedM_spec m (F32.abs_fin hx)
    (by rw [hav]; exact abs_nonneg _) (by rw [hav]; exact c)
  rw [hav] at vt hT
  refine ⟨K, _, _, hK, hi, ft, vt, hT, ?_⟩
  unfold anyF
  exact ite_eq_left h

/-- The test of `t = 0` and `K` a multiple of `64`. -/
private theorem test_iff {t : Binary64} (ft : Fin64 t) (i : BitVec 32) :
    (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t)) <<< 1 ||| (i &&& 63#32).setWidth 64 = 0#64 ↔
      val t = 0 ∧ i.toNat % 64 = 0 := by
  have e : ∀ (a : BitVec 64) (j : BitVec 32),
      a <<< 1 ||| (j &&& 63#32).setWidth 64 = 0#64 ↔ a <<< 1 = 0#64 ∧ j &&& 63#32 = 0#32 := by
    intro a j
    have w : (j &&& 63#32).setWidth 64 = 0#64 ↔ j &&& 63#32 = 0#32 := by
      rw [← BitVec.toNat_inj, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
        Nat.mod_eq_of_lt (lt_trans (j &&& 63#32).isLt (by norm_num))]
      rfl
    rw [BitVec.or_eq_zero_iff, w]
  have h1 : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t)) <<< 1 = 0#64 ↔ val t = 0 := by
    have e : (BitVec.ofNat 64 (ExecFloat.Binary.toNatBits t)) <<< 1 = 0#64 ↔
        ExecFloat.Binary.toNatBits t % 2 ^ 63 = 0 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (toNatBits_lt64 t), BitVec.toNat_ofNat]
      omega
    rw [e]
    exact ⟨fun h => (zero_of_magword h).2, fun h => word_zero ft h⟩
  have h2 : i &&& 63#32 = 0#32 ↔ i.toNat % 64 = 0 := by
    rw [← BitVec.toNat_inj, BitVec.toNat_and, show (63#32).toNat = 2 ^ 6 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    rfl
  rw [e, h1, h2]

/-- At a multiple of `1/2`, `2|x| = j`, the program answers by the word. -/
private theorem pole (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h : (aw x).toNat < (0x4b800000#32).toNat) {j : ℕ} (hj : 2 * |F32.val x| = j) :
    ExecFloat.Binary.toNatBits (anyF m x) =
      (ExecFloat.Binary.toNatBits x / 2 ^ 31 + j / 2) % 2 * 2 ^ 31 +
        (if j % 2 = 0 then 0x7f800000 else 0) := by
  obtain ⟨K, i, t, -, hi, ft, vt, hT, e⟩ := anyF_small m hx h
  have hK : K = 64 * j := by
    have h1 : |((64 * j - K : ℤ) : ℝ)| ≤ 1 / 2 := by
      push_cast
      rw [show (64 : ℝ) * j - K = 128 * |F32.val x| - K by rw [← hj]; ring]; exact hT
    have h2 : |(64 * j - K : ℤ)| < 1 := by
      have : |((64 * j - K : ℤ) : ℝ)| < 1 := h1.trans_lt (by norm_num)
      exact_mod_cast this
    have := Int.abs_lt_one_iff.1 h2
    omega
  have ht : val t = 0 := by rw [vt, hK]; push_cast; rw [← hj]; ring
  have hi64 : i.toNat % 64 = 0 := by omega
  rw [e, mainF, ite_eq_left ((test_iff ft i).2 ⟨ht, hi64⟩),
    F32.toNatBits_ofNatBits32 _ (BitVec.isLt _), poleW_toNat, F32.wordOf_toNat]
  have h7 : i.toNat / 128 % 2 = j / 2 % 2 := by omega
  have h6 : i.toNat / 64 % 2 = j % 2 := by omega
  rw [h6, show (ExecFloat.Binary.toNatBits x / 2 ^ 31 + i.toNat / 128) % 2 =
    (ExecFloat.Binary.toNatBits x / 2 ^ 31 + j / 2) % 2 by omega]

/-- From `2^24` up the finite numbers are even integers. -/
private theorem big_int {x : Binary32} (hx : F32.Fin32 x)
    (h : ¬ (aw x).toNat < (0x4b800000#32).toNat) : ∃ m : ℤ, F32.val x = 2 * m := by
  have c := F32.word_cmp32 hx (c := 0x4b800000) (by norm_num)
  rw [w24] at c
  have a : (2 : ℝ) ^ (24 : ℤ) ≤ |F32.val x| := by
    rw [aw, F32.ax_toNat] at h
    rcases (not_lt.1 h).lt_or_eq with h | h
    · exact_mod_cast (c.2.2 h).le
    · exact_mod_cast (c.2.1 h.symm).ge
  obtain ⟨n, hn⟩ := F32.exists_int_of_le (F32.onGrid_val hx) 24 a
  exact ⟨n, by rw [hn]; norm_num; ring⟩

private theorem anyF_big (m : Mode) {x : Binary32} (hx : F32.Fin32 x)
    (h : ¬ (aw x).toNat < (0x4b800000#32).toNat) :
    ExecFloat.Binary.toNatBits (anyF m x) =
      0x7f800000 + ExecFloat.Binary.toNatBits x / 2 ^ 31 * 2 ^ 31 := by
  have hf := F32.word_fin hx
  have h' : ¬ (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat := h
  have hf' : (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := by
    rw [F32.ax_toNat]; exact hf
  unfold anyF
  rw [ite_eq_right h', ite_eq_left hf', F32.toNatBits_ofNatBits32 _ (BitVec.isLt _),
    ← F32.wordOf_toNat, infS_toNat]

/-- **`cotpif` within an ulp** in every mode. -/
theorem anyFn_spec (m : Mode) : Spec32 (anyFn.runM m) 0 := by
  rw [show anyFn.runM m = anyF m from funext (anyFn_runM m)]
  refine ⟨fun x hx hn => ?_, fun x hx n hn => ?_, fun x hx n hn => ?_, fun x hx => ?_⟩
  · by_cases h : (aw x).toNat < (0x4b800000#32).toNat
    swap
    · obtain ⟨k, hk⟩ := big_int hx h
      exact absurd (by rw [hk]; push_cast; ring) (hn (4 * k))
    obtain ⟨K, i, t, -, hi, ft, vt, hT, e⟩ := anyF_small m hx h
    have hna : ∀ n : ℤ, 2 * |F32.val x| ≠ n := by
      intro n hc
      rcases abs_choice (F32.val x) with a | a <;> rw [a] at hc
      · exact hn n hc
      · exact hn (-n) (by push_cast; linarith only [hc])
    have hnt : ¬ (val t = 0 ∧ i.toNat % 64 = 0) := by
      rintro ⟨h0, h64⟩
      have h2 : (64 : ℤ) ∣ K := by omega
      obtain ⟨j, hj⟩ := h2
      rw [vt, hj] at h0
      push_cast at h0
      exact hna j (by linarith only [h0])
    have hav := F32.val_abs hx
    obtain ⟨fq, eq, -, qlo⟩ := quot_spec m (F32.abs_fin hx) (by rw [hav]; exact abs_nonneg _)
      (by rw [hav]; exact hna) hi ft (by rw [hav]; exact vt) (by rw [hav]; exact hT)
    rw [hav] at eq qlo
    rw [e, mainF, ite_eq_right (mt (test_iff ft i).1 hnt)]
    dsimp only
    set q := ExecFloat.Binary.div (sinV m t (i + 64#32)) (sinV m t i) m
    obtain ⟨sp, sn⟩ := F32.val_word_sign x hx
    by_cases hs : F32.wordOf x >>> 31 = 0#32
    · rw [ite_eq_left hs]
      rw [abs_of_nonneg (sp (shr31.1 hs))] at eq qlo
      exact lastM_spec fq eq qlo
    · rw [ite_eq_right hs]
      have hv : |F32.val x| = -F32.val x :=
        abs_of_nonpos (sn.1 (not_lt.1 (mt shr31.2 hs)))
      rw [hv, cot_neg, abs_neg] at eq qlo
      refine lastM_spec (neg_fin fq) ?_ qlo
      rw [val_neg fq, show -val q - cotpiR (F32.val x) = -(val q - -cotpiR (F32.val x)) by ring,
        abs_neg]
      exact eq
  · have hsx : ExecFloat.Binary.toNatBits x / 2 ^ 31 < 2 := by
      have := F32.bits32_lt x; omega
    by_cases h : (aw x).toNat < (0x4b800000#32).toNat
    · have hj : 2 * |F32.val x| = ((2 * n.natAbs : ℕ) : ℝ) := by
        push_cast [Nat.cast_natAbs]; rw [hn]
      rw [pole m hx h hj, ite_eq_left (by omega),
        show 2 * n.natAbs / 2 = n.natAbs by omega, add_comm]
    · obtain ⟨k, hk⟩ := big_int hx h
      have e : n = 2 * k := by rw [hn] at hk; exact_mod_cast hk
      rw [anyF_big m hx h]
      omega
  · by_cases h : (aw x).toNat < (0x4b800000#32).toNat
    swap
    · obtain ⟨k, hk⟩ := big_int hx h
      have : ((2 * n + 1 : ℤ) : ℝ) = ((4 * k : ℤ) : ℝ) := by push_cast; linarith only [hk, hn]
      have : 2 * n + 1 = 4 * k := by exact_mod_cast this
      omega
    have hsx := F32.bits32_lt x
    obtain ⟨sp, sn⟩ := F32.val_word_sign x hx
    rcases le_or_gt 0 n with h0 | h0
    · have hv : (0 : ℝ) < F32.val x := by
        have : (0 : ℝ) ≤ n := by exact_mod_cast h0
        linarith only [this, hn]
      have s0 : ExecFloat.Binary.toNatBits x < 2 ^ 31 := by
        by_contra hc
        exact absurd (sn.1 (not_lt.1 hc)) (not_le.2 hv)
      have hj : 2 * |F32.val x| = ((2 * n.natAbs + 1 : ℕ) : ℝ) := by
        push_cast [Nat.cast_natAbs]
        rw [abs_of_nonneg (show (0 : ℝ) ≤ n by exact_mod_cast h0), abs_of_pos hv, hn]; ring
      rw [pole m hx h hj, ite_eq_right (by omega),
        show (2 * n.natAbs + 1) / 2 = n.natAbs by omega]
      omega
    · have hv : F32.val x < 0 := by
        have : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
        linarith only [this, hn]
      have s1 : 2 ^ 31 ≤ ExecFloat.Binary.toNatBits x := by
        by_contra hc
        exact absurd (sp (not_le.1 hc)) (not_le.2 hv)
      have hj : 2 * |F32.val x| = ((2 * (n.natAbs - 1) + 1 : ℕ) : ℝ) := by
        have e : (2 * (n.natAbs - 1) + 1 : ℕ) = (-(2 * n) - 1 : ℤ) := by omega
        rw [show (((2 * (n.natAbs - 1) + 1 : ℕ)) : ℝ) = ((-(2 * n) - 1 : ℤ) : ℝ) by
          exact_mod_cast e]
        rw [abs_of_neg hv, hn]; push_cast; ring
      rw [pole m hx h hj, ite_eq_right (by omega),
        show (2 * (n.natAbs - 1) + 1) / 2 = n.natAbs - 1 by omega]
      omega
  · have h : ¬ ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x7f800000 :=
      fun h => hx (F32.fin_of_magword h)
    have h1 : ¬ (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x4b800000#32).toNat := by
      rw [F32.ax_toNat, show (0x4b800000#32).toNat = 0x4b800000 from rfl]; omega
    have h2 : ¬ (F32.wordOf x &&& 0x7fffffff#32).toNat < (0x7f800000#32).toNat := by
      rw [F32.ax_toNat]; exact h
    unfold anyF
    rw [ite_eq_right h1, ite_eq_right h2]
    decide +kernel

/-! ## The registrations -/

def certified : Certified32 where
  fn := anyFn
  p := 0
  theorem_ := "Mathri.Special.Cotpi.F32.Any.certified"
  sound := (funext anyFn.runM_nearest : anyFn.runM .nearest = anyFn.run) ▸ anyFn_spec .nearest

def alt : AnyMode32 where
  F := cotpif
  onRun f a := match a with
    | .cr => False
    | .p n => Spec32 f n
  promise_iff _ a := by cases a <;> exact Iff.rfl
  impl := ofCotpif certified
  anyMode := anyFn_spec
  theorem_ := "Mathri.Special.Cotpi.F32.Any.anyFn_spec"

def altP0NoFma : AltMode32 :=
  alt.alt (ofCotpif P0.Gen.p0NoFma) rfl "Mathri.Special.Cotpi.F32.Any.altP0NoFma"

end Mathri.Special.Cotpi.F32.Any
