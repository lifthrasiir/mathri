/-
The paths of the binary32 `tgamma` (`coreM`, `onKer`, `otherM`) by the input's word `s` and its
magnitude word `a`: the kernel (`KerW`), the overflow from `0x1.18522p5` on, below `-42.5`,
`0 < |x| ≤ 2^-128` and the powers of two `2^-e`, `41 ≤ e ≤ 127` (`±2^-128` takes `pow2M`, which
rounds as `±2^200` does: `other_subR`).
-/
module

public import Mathri.Tgamma.F32.Fn
import Mathri.F32.Word

@[expose] public section

namespace Mathri.Tgamma

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- The kernel's words. -/
def KerW (s a : ℕ) : Prop :=
  ¬(s < 2 ^ 31 ∧ wXHI ≤ a) ∧ ¬(2 ^ 31 ≤ s ∧ wNeg < a) ∧
    ¬(a < wPow2 ∧ (a < 0x00200001 ∨ a % 2 ^ 23 = 0 ∨ a = 0x00400000))

private theorem mask_iff (ax : BitVec 32) : (ax &&& 0x7fffff#32) = 0#32 ↔ ax.toNat % 2 ^ 23 = 0 := by
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    rwa [BitVec.toNat_and, show (0x7fffff#32).toNat = 2 ^ 23 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod] at this
  · intro h
    apply BitVec.eq_of_toNat_eq
    rwa [BitVec.toNat_and, show (0x7fffff#32).toNat = 2 ^ 23 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]

private theorem eq_iff (ax : BitVec 32) : ax = 0x00400000#32 ↔ ax.toNat = 0x00400000 := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact BitVec.eq_of_toNat_eq h

private theorem c1 : (0x80000000#32).toNat = 2 ^ 31 := rfl
private theorem c2 : (BitVec.ofNat 32 wXHI).toNat = wXHI := rfl
private theorem c3 : (BitVec.ofNat 32 wNeg).toNat = wNeg := rfl
private theorem c4 : (BitVec.ofNat 32 wPow2).toNat = wPow2 := rfl
private theorem c5 : (0x00200000#32).toNat = 0x00200000 := rfl
private theorem c6 : (0x00200001#32).toNat = 0x00200001 := rfl

theorem onKer_iff (ux : BitVec 32) :
    onKer ux = true ↔ KerW ux.toNat (ux &&& 0x7fffffff#32).toNat := by
  unfold onKer KerW
  simp only [c1, c2, c4, c6, mask_iff, eq_iff,
    show (BitVec.ofNat 32 (wNeg + 1)).toNat = wNeg + 1 from rfl]
  unfold wXHI wNeg wPow2
  split_ifs <;> simp_all <;> omega

/-- The kernel's path. -/
theorem core_ker (m : Mode) (W : TgWords) (ux : BitVec 32)
    (h : KerW ux.toNat (ux &&& 0x7fffffff#32).toNat) :
    coreM m W ux = kerM m W (ux &&& 0x7fffffff#32) (extM m (ofW ux)) := by
  unfold coreM; rw [ite_eq_left ((onKer_iff ux).2 h)]

/-- The other paths. -/
theorem core_other (m : Mode) (W : TgWords) (ux : BitVec 32)
    (h : ¬ KerW ux.toNat (ux &&& 0x7fffffff#32).toNat) : coreM m W ux = otherM m ux := by
  unfold coreM; rw [ite_eq_right (fun h' => h ((onKer_iff ux).1 h'))]

/-- From `0x1.18522p5` on: `2^200`. -/
theorem other_huge (m : Mode) (ux : BitVec 32) (h1 : ux.toNat < 2 ^ 31)
    (h2 : wXHI ≤ (ux &&& 0x7fffffff#32).toNat) : otherM m ux = f64w wHuge := by
  unfold otherM
  simp only [c1, c2, c3, c5]
  unfold wXHI wNeg at *
  split_ifs <;> first | rfl | omega

/-- Below `-42.5`: `±2^-160`. -/
theorem other_negTiny (m : Mode) (ux : BitVec 32) (h1 : 2 ^ 31 ≤ ux.toNat)
    (h2 : wNeg < (ux &&& 0x7fffffff#32).toNat) :
    otherM m ux = negTinyM (ux &&& 0x7fffffff#32) := by
  unfold otherM
  simp only [c1, c2, c3, c5]
  unfold wXHI wNeg at *
  split_ifs <;> first | rfl | omega

/-- `0 < |x| < 2^-128`: `±2^200`. -/
theorem other_sub (m : Mode) (ux : BitVec 32)
    (h : (ux &&& 0x7fffffff#32).toNat < 0x00200000) :
    otherM m ux = if ux.toNat < 2 ^ 31 then f64w wHuge else f64w wNHuge := by
  unfold otherM
  simp only [c1, c2, c3, c5]
  unfold wXHI wNeg at *
  split_ifs <;> first | rfl | omega

/-- `±2^-e`, `41 ≤ e ≤ 128`. -/
theorem other_pow2 (m : Mode) (ux : BitVec 32)
    (h1 : (ux &&& 0x7fffffff#32).toNat < wPow2) (h2 : 0x00200000 ≤ (ux &&& 0x7fffffff#32).toNat) :
    otherM m ux = pow2M m ux (extM m (ofW ux)) := by
  unfold otherM
  simp only [c1, c2, c3, c5]
  unfold wXHI wNeg wPow2 at *
  split_ifs <;> first | rfl | omega

private theorem min_word (ux : BitVec 32) (h : (ux &&& 0x7fffffff#32).toNat = 0x00200000) :
    ux = 0x00200000#32 ∨ ux = 0x80200000#32 := by
  rw [BitVec.toNat_and, show (0x7fffffff#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at h
  have hl := ux.isLt
  rcases (show ux.toNat = 0x00200000 ∨ ux.toNat = 0x80200000 by omega) with e | e
  · exact Or.inl (BitVec.eq_of_toNat_eq (by rw [e]; rfl))
  · exact Or.inr (BitVec.eq_of_toNat_eq (by rw [e]; rfl))

private theorem pow2_min_pos (m : Mode) :
    rndM m (pow2M m 0x00200000#32 (extM m (ofW 0x00200000#32))) = rndM m (f64w wHuge) := by
  cases m <;> decide +kernel

private theorem pow2_min_neg (m : Mode) :
    rndM m (pow2M m 0x80200000#32 (extM m (ofW 0x80200000#32))) = rndM m (f64w wNHuge) := by
  cases m <;> decide +kernel

/-- `0 < |x| ≤ 2^-128`: rounds as `±2^200` does (at `±2^-128` through `pow2M`). -/
theorem other_subR (m : Mode) (ux : BitVec 32)
    (h : (ux &&& 0x7fffffff#32).toNat < 0x00200001) :
    rndM m (otherM m ux) =
      rndM m (if ux.toNat < 2 ^ 31 then f64w wHuge else f64w wNHuge) := by
  by_cases h' : (ux &&& 0x7fffffff#32).toNat < 0x00200000
  · rw [other_sub m ux h']
  rcases min_word ux (by omega) with rfl | rfl
  · rw [other_pow2 m _ (by decide) (by decide), ite_eq_left (by decide)]; exact pow2_min_pos m
  · rw [other_pow2 m _ (by decide) (by decide), ite_eq_right (by decide)]; exact pow2_min_neg m

end Mathri.Tgamma
