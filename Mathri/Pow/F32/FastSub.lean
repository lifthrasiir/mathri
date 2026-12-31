/-
Subnormal results of the binary64 kernel of the binary32 powers. For `V` below `2^-126` with some room,
`V + 2^-126` lies in the first binade of the normal numbers, whose spacing `2^-149` is that of the subnormal
ones: it rounds to `RN(V) + 2^-126`. So the test of `Mathri.Pow.F32.CR.Fma.FastGate` on a binary64 next to
`V + 2^-126` serves `V` (`subRN`).
-/
module

public import Mathri.Pow.F32.CR.Fma.FastGate
public import Mathri.Pow.Spec
public import Mathri.F32.Cut
import Mathri.Pow.F32.IN.Ends
import Mathri.F32.Interval
import Mathri.F32.EFT
import Mathri.F32.Bits
import Mathri.F32.EndsX

@[expose] public section

namespace Mathri.Pow.F32.Fast

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange FloatLib.Floats.Formats.Flocq
open FloatLib.Numerics

private theorem mag_le {v : ℝ} (h0 : v ≠ 0) (h : |v| < 2 ^ (-125 : ℤ)) : magnitude binaryRadix v ≤ -125 := by
  refine magnitude_le_of_abs_lt_bpow binaryRadix v _ h0 ?_
  rw [F32.bpow_two]; exact h

private theorem cexp_low {v : ℝ} (h0 : v ≠ 0) (h : |v| < 2 ^ (-125 : ℤ)) :
    cexp binaryRadix (Model.fexpOf F32.fmt) v = -149 := by
  have := mag_le h0 h
  unfold cexp Model.fexpOf fltExp
  rw [F32.fmt_minSub, F32.fmt_frac]
  push_cast
  exact max_eq_right (by omega)

private theorem even_add (x : ℝ) {n : ℤ} (hn : Even n) : nearestEven (x + n) = nearestEven x + n := by
  unfold nearestEven
  simp only [Int.floor_add_intCast, Int.cast_add, add_sub_add_right_eq_sub]
  have : Even (⌊x⌋ + n) ↔ Even ⌊x⌋ := by rw [Int.even_add]; simp [hn]
  simp only [this]
  split_ifs <;> ring

/-- **The rounding of `V + 2^-126`.** -/
theorem roundAt_add_min {V : ℝ} (h0 : 0 < V) (h1 : V < 2 ^ (-126 : ℤ)) :
    Model.roundAt F32.fmt (V + 2 ^ (-126 : ℤ)) = Model.roundAt F32.fmt V + 2 ^ (-126 : ℤ) := by
  have p := two_zpow_pos (-126)
  have e : (2 : ℝ) ^ (-125 : ℤ) = 2 * 2 ^ (-126 : ℤ) := by norm_num
  have c1 := cexp_low (v := V + 2 ^ (-126 : ℤ)) (by linarith only [h0, p] : (0 : ℝ) < _).ne'
    (by rw [abs_of_pos (by linarith only [h0, p]), e]; linarith only [h1])
  have c2 := cexp_low (v := V) h0.ne' (by rw [abs_of_pos h0, e]; linarith only [h1, p])
  show Formats.Flocq.round (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) nearestEven (V + 2 ^ (-126 : ℤ)) =
    Formats.Flocq.round (β := binaryRadix) (fexp := Model.fexpOf F32.fmt) nearestEven V + 2 ^ (-126 : ℤ)
  unfold Formats.Flocq.round FloatLib.Floats.Formats.Flocq.toReal scaledMantissa
  simp only
  rw [c1, c2]
  simp only [F32.bpow_two]
  have q : (2 : ℝ) ^ (-(-149) : ℤ) * 2 ^ (-126 : ℤ) = ((2 ^ 23 : ℤ) : ℝ) := by
    rw [← zpow_add₀ (by norm_num)]; norm_num
  have q' : ((2 ^ 23 : ℤ) : ℝ) * 2 ^ (-149 : ℤ) = 2 ^ (-126 : ℤ) := by norm_num
  rw [add_mul, mul_comm ((2 : ℝ) ^ (-126 : ℤ)) ((2 : ℝ) ^ (-(-149) : ℤ)), q, even_add _ (by decide), Int.cast_add, add_mul,
    q']

/-- **The rounding of a subnormal `V`** from a binary64 `g` next to it, by the test on an `e` next to `V + 2^-126`: its conversion to binary32 raises the exceptions of the result. -/
theorem subRN {V : ℝ} (V0 : 0 < V) (V1 : V < 2 ^ (-126 : ℤ)) {g e : Binary64} (fg : Fin64 g) (g0 : 0 < val g)
    (g1 : val g < 2 ^ (-126 : ℤ)) (h1 : (2 : ℝ) ^ (-126 : ℤ) ≤ val e) (fe : Fin64 e)
    (he : |val e - (val g + 2 ^ (-126 : ℤ))| ≤ 1 / 2 ^ 38 * val e)
    (hR : |val e - (V + 2 ^ (-126 : ℤ))| ≤ 1 / 2 ^ 38 * val e)
    (hg : (65536#64).toNat < ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits e) + 0x10008000#64) &&&
      0x1fffffff#64).toNat) :
    F32.Fin32 (rndF g) ∧ F32.val (rndF g) = Model.roundAt F32.fmt V := by
  obtain ⟨fz, vz⟩ := rnd_spec fg (by
    rw [abs_of_pos g0]; exact g1.le.trans (zpow_le_zpow_right₀ (by norm_num) (by norm_num)))
  refine ⟨fz, vz.trans ?_⟩
  have a := (gate_spec fe h1 he hg).trans (gate_spec fe h1 hR hg).symm
  rw [roundAt_add_min g0 g1, roundAt_add_min V0 V1] at a
  exact add_right_cancel a

end Mathri.Pow.F32.Fast
