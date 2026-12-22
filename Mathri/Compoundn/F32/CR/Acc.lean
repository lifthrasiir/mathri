/-
The accurate path of `compoundnf_cr`, as a model on natural numbers, arm by arm: the binary64
`pow`'s accurate path (`Mathri.Pow.paLog`, `paToff`, `paExp`) on `(1 + x)^n` with `Y = |n|` and
`E = 1075` with the sign of `n` (as `pown`), and the binary32 output `cmOut`. Each arm's word is
`RN((1 + x)^n)` (with `CmFar` from `cmf_far`):

* `cmAccA`, `2^-29 ≤ |x|`, `x < 2^53`: `1 + x` is a binary64 `X`, and the logarithm is `paLog`'s
  on its word (`cmAccA_spec`, from `paAccYE_near`).
* `cmAccB`, `2^-89 ≤ |x| < 2^-29`: `a = |x|·2^128` is an integer, and the logarithm is `±M`,
  `M = ⌊a·q/2^96⌋` of `paLog`'s interval of `1` with `w = x` (`Mathri.Pow.paM_spec`): within
  `2^50·|x| + 1 ≤ |log2(1 + x)|·2^50 + 1` of `log2(1 + x)·2^320` (`cmAccB_spec`).
* `|x| < 2^-89`: `|n·log(1 + x)| < 2^-25`, and `(1 + x)^n` rounds to `1` (`cm_tiny`).
-/
module

public import Mathri.Compoundn.F32.CR.AccOut
public import Mathri.Pow.F64.CR.AccSpec
import Mathri.Pow.F64.CR.AccLog
import Mathri.Pow.F64.CR.AccT
import Mathri.Pow.F32.Kernel
import Mathri.Real.Log2
import Mathri.Pow.F32.CR.Far
import Mathri.F32.Decode

@[expose] public section

namespace Mathri.Compoundn

open Mathri.F64 Mathri.Log2 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange Mathri.Pow

set_option exponentiation.threshold 400
set_option maxRecDepth 10000

/-! ## The model -/

/-- `E` of `n`: `1075`, with the sign of `n` at `2048`. -/
def cmEN (neg : Bool) : ℕ := 1075 + if neg then 2048 else 0

/-- The word from `Toff`. -/
def cmFromT (D : PAccData) (Toff : ℕ) : ℕ := cmOut (paExp D Toff) (Toff / 2 ^ 256)

/-- **Arm (a)**: on the word `W` of `X = 1 + x` as `log2` passes it. -/
def cmAccA (D : PAccData) (W Y : ℕ) (neg : Bool) : ℕ := cmFromT D (paT D W Y (cmEN neg))

/-- `M = ⌊a·q/2^96⌋`, `a = |w|·2^128`. -/
def cmM (D : PAccData) (a : ℕ) (wneg : Bool) : ℕ := a * l64Hor wneg a D.C / 2 ^ 96

/-- **Arm (b)**: on `a = |x|·2^128` and the sign `wneg` of `x`. -/
def cmAccB (D : PAccData) (a : ℕ) (wneg : Bool) (Y : ℕ) (neg : Bool) : ℕ :=
  cmFromT D
    (paToff (if wneg then 0 else cmM D a wneg) (if wneg then cmM D a wneg else 0) Y (cmEN neg))

/-! ## The exponent -/

theorem cmEN_spec {n : ℤ} (hn0 : -2 ^ 63 ≤ n) (hn2 : n < 2 ^ 63) :
    cmEN (decide (n < 0)) % 2048 ≤ 1086 ∧
      (n : ℝ) = (if cmEN (decide (n < 0)) / 2048 % 2 = 1 then -1 else 1) * (n.natAbs : ℝ) *
        (2 : ℝ) ^ (((cmEN (decide (n < 0)) % 2048 : ℕ) : ℤ) - 1075) ∧ |(n : ℝ)| < 2 ^ 64 := by
  have h64 : |(n : ℝ)| < 2 ^ 64 := by
    have : |n| < 2 ^ 64 := abs_lt.2 ⟨by omega, by omega⟩
    rw [← Int.cast_abs]; exact_mod_cast this
  refine ⟨by unfold cmEN; split_ifs <;> norm_num, ?_, h64⟩
  unfold cmEN
  by_cases h : n < 0
  · simp only [h, decide_true, ite_true]
    norm_num
    rw [abs_of_neg (by exact_mod_cast h)]; ring
  · simp only [h, decide_false, Bool.false_eq_true, ite_false]
    norm_num
    rw [abs_of_nonneg (by exact_mod_cast not_lt.1 h)]

/-- `ie' ≤ 2176` and the output, from `Toff` within `3` units of `(2048 + t)·2^256`, `t ≤ 128.9`,
`2^t = (1 + x)^n`. -/
private theorem cmFromT_spec {D : PAccData} (hD : PAccOK D) {x : Binary32} (hx : F32.Fin32 x)
    (hx1 : -1 < F32.val x) {n : ℤ} (hn1 : n ≠ 1) (hn0 : -2 ^ 63 ≤ n) (hn2 : n < 2 ^ 63)
    {t : ℝ} (ht : (2 : ℝ) ^ t = (1 + F32.val x) ^ n) (ht2 : t ≤ 1289 / 10) {Toff : ℕ}
    (hT : |(Toff : ℝ) - (2048 + t) * 2 ^ 256| ≤ 3) :
    cmFromT D Toff < 2 ^ 31 ∧
      RN32 (ExecFloat.Binary.ofNatBits (cmFromT D Toff)) ((1 + F32.val x) ^ n) := by
  obtain ⟨hR, hN⟩ := paAcc_near_t hD hT
  rw [ht] at hN
  have hie : Toff / 2 ^ 256 ≤ 2176 := by
    have h1 : (Toff : ℝ) < 2177 * 2 ^ 256 := by
      have := (abs_le.1 hT).2
      nlinarith only [this, ht2]
    have h2 : Toff < 2177 * 2 ^ 256 := by exact_mod_cast h1
    omega
  have hc : (0 : ℝ) < (2 : ℝ) ^ (((Toff / 2 ^ 256 : ℕ) : ℤ) - 2304) := zpow_pos (by norm_num) _
  have hv0 : 0 < (1 + F32.val x) ^ n := zpow_pos (by linarith only [hx1]) n
  exact cmOut_spec hR hie (lt_of_lt_of_le hN (mul_le_mul_of_nonneg_right (by norm_num) hc.le)) hv0
    (fun h1 h2 => cmf_far hx hx1 hn1 hn0 hn2 h1 h2)

/-! ## Arm (a) -/

/-- **Arm (a)**: for `X = 1 + x` a finite binary64, the word of `RN((1 + x)^n)`, given
`-1100 ≤ n·log2(1 + x) ≤ 128.9`. -/
theorem cmAccA_spec {W : L64Words} {c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9 : ℚ}
    (hI : L64Inst W c1h c1l c2h c2l c3 c4 c5 c6 c7 c8 c9) {DL : L64AccData}
    (hDL : L64AccOK W DL = true) {D : PAccData} (hD : PAccOK D) (hRn : D.Rn = DL.Rn)
    {x : Binary32} (hx : F32.Fin32 x) (hx1 : -1 < F32.val x) {X : Binary64} (hX : Fin64 X)
    (hXv : val X = 1 + F32.val x) {n : ℤ} (hn1 : n ≠ 1) (hn0 : -2 ^ 63 ≤ n) (hn2 : n < 2 ^ 63)
    (ht1 : -1100 ≤ n * Real.logb 2 (1 + F32.val x))
    (ht2 : n * Real.logb 2 (1 + F32.val x) ≤ 1289 / 10) :
    cmAccA D (l64AccW X) n.natAbs (decide (n < 0)) < 2 ^ 31 ∧
      RN32 (ExecFloat.Binary.ofNatBits (cmAccA D (l64AccW X) n.natAbs (decide (n < 0))))
        ((1 + F32.val x) ^ n) := by
  have hpos : 0 < val X := by rw [hXv]; linarith only [hx1]
  obtain ⟨hbe, hyv, hy64⟩ := cmEN_spec hn0 hn2
  have hyL : |(n : ℝ) * Real.logb 2 (val X)| ≤ 1100 := by
    rw [hXv, abs_le]; constructor <;> linarith only [ht1, ht2]
  have hT := (paToff_err hbe hyv hy64 hyL (paLog_err hI hDL hD hRn hX hpos)).1
  rw [hXv] at hT
  refine cmFromT_spec hD hx hx1 hn1 hn0 hn2 ?_ ht2 hT
  rw [← rpow_eq_two_rpow (by linarith only [hx1]), Real.rpow_intCast]

/-! ## Arm (b) -/

/-- **Arm (b)'s `Toff`**: for `|x| ≤ 2^-8` with `a = |x|·2^128` an integer, within `3` units of
`(2048 + n·log2(1 + x))·2^256`, and `paTAbs` below `2^267` (what its word program needs), given
`|n·log2(1 + x)| ≤ 1100`. -/
theorem cmB_toff {D : PAccData} (hD : PAccOK D) {x : Binary32}
    (hx8 : |F32.val x| ≤ 1 / 256) {a : ℕ} (ha : (a : ℝ) = |F32.val x| * 2 ^ 128) {wneg : Bool}
    (hwneg : wneg = true ↔ F32.val x < 0) {n : ℤ} (hn0 : -2 ^ 63 ≤ n) (hn2 : n < 2 ^ 63)
    (hyL : |(n : ℝ) * Real.logb 2 (1 + F32.val x)| ≤ 1100) :
    |((paToff (if wneg then 0 else cmM D a wneg) (if wneg then cmM D a wneg else 0) n.natAbs
        (cmEN (decide (n < 0))) : ℕ) : ℝ) - (2048 + n * Real.logb 2 (1 + F32.val x)) * 2 ^ 256|
        ≤ 3 ∧
      paTAbs (if wneg then 0 else cmM D a wneg) (if wneg then cmM D a wneg else 0) n.natAbs
        (cmEN (decide (n < 0))) < 2 ^ 267 := by
  have hx1 : -1 < F32.val x := by linarith only [(abs_le.1 hx8).1]
  obtain ⟨hbe, hyv, hy64⟩ := cmEN_spec hn0 hn2
  set L := Real.logb 2 (1 + F32.val x) with hLd
  have hM := paM_spec hD.coef hx8 ha wneg hwneg
  rw [← hLd] at hM
  have hS : |((if wneg then 0 else cmM D a wneg : ℕ) : ℝ) - (if wneg then cmM D a wneg else 0 : ℕ) -
      L * 2 ^ 320| ≤ |L| * 2 ^ 320 / 2 ^ 270 + 1 := by
    have hzn := Mathri.Real.logb2_near (z := 1 + F32.val x) (by linarith only [hx1])
      (by linarith only [(abs_le.1 hx8).2])
    rw [show 1 + F32.val x - 1 = F32.val x by ring, ← hLd] at hzn
    have h1 : |F32.val x| * 2 ^ 50 ≤ |L| * 2 ^ 320 / 2 ^ 270 := by
      rw [mul_div_assoc, show (2 : ℝ) ^ 320 / 2 ^ 270 = 2 ^ 50 by norm_num]
      exact mul_le_mul_of_nonneg_right (by linarith only [hzn, abs_nonneg (F32.val x)])
        (by positivity)
    have e : ((if wneg then 0 else cmM D a wneg : ℕ) : ℝ) - (if wneg then cmM D a wneg else 0 : ℕ) =
        (if wneg then -((a * l64Hor wneg a D.C / 2 ^ 96 : ℕ) : ℝ)
          else ((a * l64Hor wneg a D.C / 2 ^ 96 : ℕ) : ℝ)) := by
      unfold cmM; cases wneg <;> simp
    rw [e, show L * 2 ^ 320 = 2 ^ 320 * L by ring]
    linarith only [hM, h1]
  exact paToff_err hbe hyv hy64 hyL (Or.inl hS)

/-- **Arm (b)**: for `|x| ≤ 2^-8` with `a = |x|·2^128` an integer, the word of
`RN((1 + x)^n)`, given `-1100 ≤ n·log2(1 + x) ≤ 128.9`. -/
theorem cmAccB_spec {D : PAccData} (hD : PAccOK D) {x : Binary32} (hx : F32.Fin32 x)
    (hx8 : |F32.val x| ≤ 1 / 256) {a : ℕ} (ha : (a : ℝ) = |F32.val x| * 2 ^ 128) {wneg : Bool}
    (hwneg : wneg = true ↔ F32.val x < 0) {n : ℤ} (hn1 : n ≠ 1) (hn0 : -2 ^ 63 ≤ n)
    (hn2 : n < 2 ^ 63) (ht1 : -1100 ≤ n * Real.logb 2 (1 + F32.val x))
    (ht2 : n * Real.logb 2 (1 + F32.val x) ≤ 1289 / 10) :
    cmAccB D a wneg n.natAbs (decide (n < 0)) < 2 ^ 31 ∧
      RN32 (ExecFloat.Binary.ofNatBits (cmAccB D a wneg n.natAbs (decide (n < 0))))
        ((1 + F32.val x) ^ n) := by
  have hx1 : -1 < F32.val x := by linarith only [(abs_le.1 hx8).1]
  have hyL : |(n : ℝ) * Real.logb 2 (1 + F32.val x)| ≤ 1100 := by
    rw [abs_le]; constructor <;> linarith only [ht1, ht2]
  obtain ⟨hT, -⟩ := cmB_toff hD hx8 ha hwneg hn0 hn2 hyL
  refine cmFromT_spec hD hx hx1 hn1 hn0 hn2 ?_ ht2 hT
  rw [← rpow_eq_two_rpow (by linarith only [hx1]), Real.rpow_intCast]

/-! ## Near `1` -/

/-- `|x| < 2^-89`: `|n·log (1 + x)| < 2^-25` for `|n| ≤ 2^63`. -/
theorem cm_tiny_a {x : Binary32} (hx89 : |F32.val x| < 1 / 2 ^ 89) {n : ℤ} (hn0 : -2 ^ 63 ≤ n)
    (hn2 : n < 2 ^ 63) : |(n : ℝ) * Real.log (1 + F32.val x)| < 1 / 2 ^ 25 := by
  obtain ⟨hx1, hx2⟩ := abs_lt.1 hx89
  have hp : 0 < 1 + F32.val x := by linarith only [hx1]
  set l := Real.log (1 + F32.val x) with hld
  have hl1 : l ≤ F32.val x := by
    have := Real.log_le_sub_one_of_pos hp; linarith only [this]
  have hl2 : 1 - (1 + F32.val x)⁻¹ ≤ l := Real.one_sub_inv_le_log_of_pos hp
  have hinv : 1 - (1 + F32.val x)⁻¹ = F32.val x / (1 + F32.val x) := by field_simp; ring
  rw [hinv] at hl2
  have hl : |l| ≤ 3 / 2 / 2 ^ 89 := by
    rw [abs_le]; constructor
    · have : -(3 / 2 / 2 ^ 89) * (1 + F32.val x) ≤ F32.val x := by nlinarith only [hx1, hx2]
      have h3 : -(3 / 2 / 2 ^ 89 : ℝ) ≤ F32.val x / (1 + F32.val x) := by
        rw [le_div_iff₀ hp]; exact this
      linarith only [h3, hl2]
    · linarith only [hl1, hx2]
  have hn : |(n : ℝ)| ≤ 2 ^ 63 := by
    have : |n| ≤ 2 ^ 63 := abs_le.2 ⟨by omega, by omega⟩
    rw [← Int.cast_abs]; exact_mod_cast this
  rw [abs_mul]
  calc |(n : ℝ)| * |l| ≤ 2 ^ 63 * (3 / 2 / 2 ^ 89) :=
        mul_le_mul hn hl (abs_nonneg _) (by norm_num)
    _ < 1 / 2 ^ 25 := by norm_num

/-- **`|x| < 2^-89`**: `(1 + x)^n` rounds to `1` for `|n| ≤ 2^63`. -/
theorem cm_tiny {x : Binary32} (hx89 : |F32.val x| < 1 / 2 ^ 89) {n : ℤ} (hn0 : -2 ^ 63 ≤ n)
    (hn2 : n < 2 ^ 63) : RN32 (ExecFloat.Binary.ofNatBits 0x3f800000) ((1 + F32.val x) ^ n) := by
  have hp : 0 < 1 + F32.val x := by linarith only [(abs_lt.1 hx89).1]
  have ha := cm_tiny_a hx89 hn0 hn2
  set l := Real.log (1 + F32.val x) with hld
  rw [onePlus_zpow_eq_exp hp]
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  have e1 : 1 - 1 / 2 ^ 25 < Real.exp ((n : ℝ) * l) := by
    have := Real.add_one_le_exp ((n : ℝ) * l); linarith only [this, ha1]
  have e2 : Real.exp ((n : ℝ) * l) < 1 + 1 / 2 ^ 24 := by
    have hB : Real.exp ((n : ℝ) * l) ≤ Real.exp (1 / 2 ^ 25) := Real.exp_le_exp.2 ha2.le
    have hB' := Real.exp_bound_div_one_sub_of_interval' (x := 1 / 2 ^ 25) (by norm_num)
      (by norm_num)
    have c : (1 : ℝ) / (1 - 1 / 2 ^ 25) < 1 + 1 / 2 ^ 24 := by norm_num
    linarith only [hB, hB', c]
  have hov : |Real.exp ((n : ℝ) * l)| < ovf32 := by
    rw [abs_of_pos (Real.exp_pos _), ovf32_def]; linarith only [e2]
  obtain ⟨f, v⟩ := F32.of_decodes (w := 0x3f800000) (q := 1) (by decide +kernel)
  refine ⟨fun _ => ⟨f, ?_⟩, fun h => absurd h (not_le.2 hov)⟩
  rw [v, roundAt_one (by linarith only [e1]) e2]; norm_num

end Mathri.Compoundn
