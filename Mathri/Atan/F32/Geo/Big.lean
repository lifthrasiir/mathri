/-
`atanf` for `|x| ≥ 255` in binary32 (`bigFn`): `C + (Cl - 1/|x|)` with the sign of `x`, `C + Cl` near
`π/2`; `arctan(1/|x|)` is within a third of a unit of the result of `1/|x|`. Faithful (`big_ok`), with
`±∞` and NaN right too: the slow path of the programs on cells of `x²` (`Mathri.Atan.Geo32.atan_spec`).
-/
module

public import Mathri.Atan.F32.Geo.Tier
import Mathri.F32.Bits
import Mathri.F32.Cmp
import Mathri.F32.Class
import Mathri.F32.Sign
import Mathri.F32.Decode
import Mathri.Atan.F32.P1.AtanSpec
import Mathri.Real.ArcTiny
import Mathri.Atan.F32.Spec
import Mathri.Promise
import Mathri.Sin.F32.P0.CW

@[expose] public section

namespace Mathri.Atan.Geo32

open Mathri.IR Mathri.F32 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- The result without the sign. -/
def bigA (x : Binary32) : Binary32 :=
  word 0x3fc90fdb + (word 0xb33bbd2e - word 0x3f800000 / ExecFloat.Binary.abs x)

def bigFn : Fn1 := ⟨"mathri_atanf_big",
  .ite (.expect (.ult (.and (.bits (v# 0)) (.word 0x7fffffff#32)) (.word 0x7f800001#32)) true)
    (.let_ "r" (.add (.f32 0x3fc90fdb) (.sub (.f32 0xb33bbd2e) (.div (.f32 0x3f800000) (.abs (v# 0)))))
      (.ofBits (.xor (.bits (v# 0)) (.and (.bits (v# 1)) (.word 0x80000000#32)))))
    (.ofBits (.word 0x7fc00000#32))⟩

theorem bigFn_run (x : Binary32) : bigFn.run x =
    if (wordOf x &&& 0x7fffffff#32).toNat < (0x7f800001#32).toNat then sgnOr (bigA x) (wordOf x)
    else nan32 := by
  simp only [bigFn, Fn1.run, Exp.eval, Exp.evalP, Env.get, decide_eq_true_eq]
  rfl

private theorem cs : (Fin32 (word 0x3fc90fdb) ∧ val (word 0x3fc90fdb) = 13176795 / 2 ^ 23) ∧
    (Fin32 (word 0xb33bbd2e) ∧ val (word 0xb33bbd2e) = -12303662 / 2 ^ 48) ∧
    Fin32 (word 0x3f800000) ∧ val (word 0x3f800000) = 1 := by
  have h1 := of_decodes (w := 0x3fc90fdb) (q := 13176795 / 2 ^ 23) (by decide +kernel)
  have h2 := of_decodes (w := 0xb33bbd2e) (q := -12303662 / 2 ^ 48) (by decide +kernel)
  have h3 := of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  exact ⟨⟨h1.1, h1.2.trans (by norm_num)⟩, ⟨h2.1, h2.2.trans (by norm_num)⟩, h3.1, h3.2.trans (by norm_num)⟩

private theorem bigA_ok {x : Binary32} (fx : Fin32 x) (h : 255 ≤ |val x|) :
    Fin32 (bigA x) ∧ |val (bigA x) - Real.arctan (|val x|)| ≤ ulp (Real.arctan (|val x|)) := by
  obtain ⟨⟨f1, v1⟩, ⟨f2, v2⟩, f3, v3⟩ := cs
  have hu : u = 1 / 2 ^ 24 := by norm_num [u]
  have hη : η = 1 / 2 ^ 150 := by norm_num [η]
  have big : (16 : ℝ) ≤ 2 ^ (127 : ℤ) := by norm_num
  have fa : Fin32 (ExecFloat.Binary.abs x) := abs_fin fx
  have va : val (ExecFloat.Binary.abs x) = |val x| := val_abs fx
  unfold bigA
  set a := ExecFloat.Binary.abs x
  generalize |val x| = A at *
  have hA : 0 < A := by linarith only [h]
  have hz0 : 0 < 1 / A := by positivity
  have hz : 1 / A ≤ 1 / 255 := one_div_le_one_div_of_le (by norm_num) h
  have fq : Fin32 (word 0x3f800000 / a) := P1.div_fin32 f3 fa (by rw [va]; exact hA.ne') (by
    rw [v3, va, abs_of_pos hz0]; linarith only [hz, big])
  have eq := round_err (1 / A)
  have vq := P1.div_val32 fa fq
  rw [v3, va] at vq
  rw [← vq, abs_of_pos hz0, hu, hη] at eq
  set q := word 0x3f800000 / a
  have hd : |val (word 0xb33bbd2e) - val q| ≤ 1 / 254 := by
    obtain ⟨b1, b2⟩ := abs_le.1 eq
    rw [v2, abs_le]; constructor <;> linarith only [b1, b2, hz, hz0]
  have fd : Fin32 (word 0xb33bbd2e - q) := sub_fin f2 fq (by linarith only [hd, big])
  have ed := round_err (val (word 0xb33bbd2e) - val q)
  rw [← sub_val fd, hu, hη] at ed
  set d := word 0xb33bbd2e - q
  obtain ⟨d1, d2⟩ := abs_le.1 ed
  obtain ⟨e1, e2⟩ := abs_le.1 hd
  have fs : Fin32 (word 0x3fc90fdb + d) := add_fin f1 fd (by
    rw [v1, abs_le]; constructor <;> linarith only [d1, d2, e1, e2, hd, big])
  refine ⟨fs, ?_⟩
  rw [add_val fs]
  refine Mathri.F32.faithful ?_
  -- `arctan A = π/2 - arctan (1/A)`
  have ht := Mathri.Real.arctan_sub_le (t := 1 / A) (by rw [abs_of_pos hz0]; linarith only [hz])
  have hf : Real.arctan A = Real.pi / 2 - Real.arctan (1 / A) := by
    have := Real.arctan_inv_of_pos hA
    rw [one_div, this]; ring
  have h3 : (1 / A) ^ 3 ≤ (1 / 255) ^ 3 := pow_le_pow_left₀ hz0.le hz 3
  rw [abs_of_pos hz0] at ht
  obtain ⟨t1, t2⟩ := abs_le.1 ht
  clear vq
  generalize 1 / A = B at *
  have p1 := Real.pi_gt_d20
  have p2 := Real.pi_lt_d20
  have g := ulp_ge_pow (E := 0) (v := Real.arctan A) (by
    rw [zpow_zero, hf]
    refine le_trans ?_ (le_abs_self _)
    norm_num at h3 p1
    linarith only [t2, h3, p1, hz])
  have g' : (1 : ℝ) / 2 ^ 23 ≤ ulp (Real.arctan A) := by norm_num at g ⊢; exact g
  refine le_trans ?_ (div_le_div_of_nonneg_right g' (by norm_num))
  obtain ⟨b1, b2⟩ := abs_le.1 eq
  rw [hf, v1]
  rw [v2] at d1 d2 hd
  norm_num at h3 p1 p2 b1 b2 d1 d2 hd ⊢
  rw [abs_le]; constructor <;> linarith only [b1, b2, d1, d2, hd, t1, t2, h3, p1, p2, hz, hz0]

/-- **Faithful from 255 on.** -/
theorem big_ok : BigOK bigFn.run 0 := by
  refine ⟨fun x fx h => ?_, fun x hx => ?_, by decide +kernel, by decide +kernel⟩
  · have hw := word_fin fx
    rw [bigFn_run, ite_eq_left (by rw [ax_toNat]; change _ < 0x7f800001; omega)]
    have h255 : 255 ≤ |val x| := by
      have e : wordAbs32 0x437f0000 = 255 := by unfold wordAbs32; norm_num
      rcases Nat.lt_or_ge 0x437f0000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h' | h'
      · exact e ▸ ((word_cmp32 fx (by norm_num)).2.2 h').le
      · exact e ▸ ((word_cmp32 fx (by norm_num)).2.1 (by omega)).ge
    obtain ⟨f, e⟩ := bigA_ok fx h255
    obtain ⟨f', e'⟩ := odd_sign (g := Real.arctan) Real.arctan_neg fx f
    refine ⟨f', ?_⟩
    rw [e', zpow_zero, one_mul]
    have s : |(if ExecFloat.Binary.toNatBits x < 2 ^ 31 then (1 : ℝ) else -1)| = 1 := by
      split_ifs <;> simp
    have t : ulp (Real.arctan (val x)) = ulp (Real.arctan |val x|) := by
      rcases abs_cases (val x) with ⟨k, -⟩ | ⟨k, -⟩
      · rw [k]
      · rw [k, Real.arctan_neg, Mathri.Sin.ulp_neg]
    rw [abs_mul, s, one_mul, t]; exact e
  · rw [bigFn_run, ite_eq_right (nan_ax hx)]; exact nan32_isNaN

/-- A weaker bound. -/
theorem BigOK.mono {f : Binary32 → Binary32} {p q : ℤ} (h : BigOK f p) (hp : p ≤ q) : BigOK f q :=
  ⟨fun x fx hx => close_mono (h.1 x fx hx) hp, h.2⟩

end Mathri.Atan.Geo32
