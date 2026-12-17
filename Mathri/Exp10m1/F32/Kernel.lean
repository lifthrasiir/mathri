/-
The binary32 `exp10m1` kernel in any rounding mode (`x1KerM`): for a finite binary32 `x ≠ 0` with
`-8 ≤ x ≤ 39`, within `x1B x·|10^x - 1|` of `10^x - 1`: `2^-51` on the small path (`|x| < 2^-6`),
`2^-49` on the table path.
-/
module

public import Mathri.Exp10m1.F32.Small
public import Mathri.Exp10m1.F32.Red
public import Mathri.Exp10m1.F32.Core
import Mathri.F32.Cmp
import Mathri.F32.Word
import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Exp10m1

open Mathri.F64 FloatLib.Floats
open Mathri.IR (Mode)

/-- The relative bound of the kernel. -/
noncomputable def x1B (x : ℝ) : ℝ := if |x| < 1 / 64 then 1 / 2 ^ 51 else 1 / 2 ^ 49

/-- The magnitude of a finite binary32 against `2^-6`, through its word. -/
theorem small_iff {x : Binary32} (hx : F32.Fin32 x) :
    ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000 ↔ |F32.val x| < 1 / 64 := by
  have hc := F32.word_cmp32 hx (c := 0x3c800000) (by norm_num)
  have hcv : F32.wordAbs32 0x3c800000 = 1 / 64 := by unfold F32.wordAbs32; norm_num
  rw [hcv] at hc
  constructor
  · exact hc.1
  · intro h
    by_contra h'
    rcases Nat.lt_or_ge 0x3c800000 (ExecFloat.Binary.toNatBits x % 2 ^ 31) with h2 | h2
    · linarith [hc.2.2 h2]
    · linarith [hc.2.1 (by omega)]

/-- **The kernel in any mode.** -/
theorem x1Ker_spec (m : Mode) {W : X1Words} {nLH : ℕ} {cS : List ℚ} {n : ℕ} {il : ℚ}
    {L : List (BitVec 64)} {cQ : List ℚ} (hS : X1SmallInst W nLH cS) (hR : X1RedInst W n il)
    (hT : X1TabInst W L cQ) {x : Binary32} (hx : F32.Fin32 x) (h0 : F32.val x ≠ 0)
    (hlo : -8 ≤ F32.val x) (hhi : F32.val x ≤ 39) :
    F64.Fin64 (x1KerM m W x) ∧
      |val (x1KerM m W x) - ((10 : ℝ) ^ F32.val x - 1)| ≤
        x1B (F32.val x) * |(10 : ℝ) ^ F32.val x - 1| := by
  have hw := F32.bits32_lt x
  unfold x1KerM
  rw [F32.word_abs_toNat _ hw, show (BitVec.ofNat 32 wSmall).toNat = 0x3c800000 from rfl]
  by_cases hs : ExecFloat.Binary.toNatBits x % 2 ^ 31 < 0x3c800000
  · have hs' := (small_iff hx).1 hs
    rw [ite_eq_left hs, x1B, ite_eq_left hs']
    exact x1Small_spec m hS hx hs'.le h0
  · have hs' : ¬ |F32.val x| < 1 / 64 := fun h => hs ((small_iff hx).2 h)
    rw [ite_eq_right hs, x1B, ite_eq_right hs']
    have hs2 : 1 / 64 ≤ |F32.val x| := not_lt.1 hs'
    obtain ⟨k, hk1, hk2, hrf, hra, hρ, hrρ, hbits⟩ := x1RedM_spec m hR hx hs2 hlo hhi
    have hF : (10 : ℝ) ^ F32.val x - 1 =
        (2 : ℝ) ^ ((k : ℝ) / 64 + (F32.val x * lam - k / 64)) - 1 := by
      rw [rpow10_eq_two]; ring_nf
    rw [hF]
    have hFb := e10_abs_ge_big hs2
    rw [hF] at hFb
    exact x1Core_spec m hT (F64.toNatBits_lt64 _) hk1 hk2 hbits hrf hra hρ hrρ hFb

end Mathri.Exp10m1
