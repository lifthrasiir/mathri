/-
The fast reduction of `mathri_tanf_p0` in any rounding mode, for `2^-12 ≤ |x| < 2^20`, in binary64:

    xd = (double)x
    kf = xd·MK + C        (C = 1.5·2^30: kf holds xd·MK to 2^-22)
    n  = ((bits(kf) & (2^52 - 1)) + 2^21) >> 22        (K = n - 2^29, rounded to nearest)
    k  = (double)(n - 2^29)
    t  = (xd·MHI - k) + xd·MLO

The reduction of the correctly rounded `sinf` (`Mathri.Sin.crRedF`) rounds `xd·MK` to an integer
with the addition of `1.5·2^52`: in a directed mode that is the floor or the ceiling, and near a
multiple of π the index then names the neighbouring entry, where the kernel cancels. Here the
addition keeps 22 fraction bits, whatever the mode, and the integer arithmetic rounds them to
nearest, so `|T| ≤ 1/2 + 2^-20` as in round-to-nearest. `t` is within `2u·|T| + 3·2^-78·|x|` of
`T = x·128/π - K` (`tfRedM_spec`).
-/
module

public import Mathri.Sin.F32.CR.Fast
public import Mathri.F64.ModeDiv
public import Mathri.F64.Bits

@[expose] public section

namespace Mathri.Tan

open Mathri.Sin Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `0x1.8p30`. -/
def wC30 : Nat := 0x41d8000000000000

/-- The integer `n = K + 2^29` from the word of `kf`. -/
def redN (kf : Binary64) : BitVec 64 :=
  ((BitVec.ofNat 64 (ExecFloat.Binary.toNatBits kf) &&& 0xfffffffffffff#64) + 0x200000#64) >>> 22

/-- The fast reduction in the mode `m`: the reduced argument `t` and the index. -/
def tfRedM (m : Mode) (x : Binary32) : Binary64 × BitVec 32 :=
  let xd := extM m x
  let kf := ExecFloat.Binary.add (ExecFloat.Binary.mul xd (ExecFloat.Binary.ofNatBits wMK) m)
    (ExecFloat.Binary.ofNatBits wC30) m
  let n := redN kf
  (ExecFloat.Binary.add
    (ExecFloat.Binary.sub (ExecFloat.Binary.mul xd (ExecFloat.Binary.ofNatBits wMHI) m)
      (cvt64M m (n - 0x20000000#64)) m)
    (ExecFloat.Binary.mul xd (ExecFloat.Binary.ofNatBits wMLO) m) m,
   n.setWidth 32)

set_option maxRecDepth 10000 in
private theorem wC30_spec : Fin64 (ExecFloat.Binary.ofNatBits wC30 : Binary64) ∧
    val (ExecFloat.Binary.ofNatBits wC30 : Binary64) = (1610612736 : ℚ) :=
  of_decodes (by decide +kernel)

set_option maxRecDepth 10000 in
/-- **The integer part**: from `kf ∈ [2^30, 2^31)`, `K` within `1/2` of `kf - 1.5·2^30`. -/
private theorem redN_spec {kf : Binary64} (hf : Fin64 kf) (hlo : 1073741824 ≤ val kf)
    (hhi : val kf < 2147483648) :
    ∃ K : ℤ, |(K : ℝ) - (val kf - 1610612736)| ≤ 1 / 2 ∧ (redN kf - 0x20000000#64).toInt = K ∧
      |K| < 2 ^ 53 ∧ ((redN kf).setWidth 32).toNat % 256 = (K % 256).toNat := by
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val hf) 30 (by
    rw [abs_of_pos (by linarith)]; norm_num; linarith)
  rw [show (30 : ℤ) - 52 = -22 by norm_num] at hN
  have h22 : (2 : ℝ) ^ (-22 : ℤ) = 1 / 4194304 := by norm_num
  have hN1 : 4503599627370496 ≤ N := by
    have : (4503599627370496 : ℝ) ≤ N := by rw [hN, h22] at hlo; linarith
    exact_mod_cast this
  have hN2 : N < 9007199254740992 := by
    have : (N : ℝ) < 9007199254740992 := by rw [hN, h22] at hhi; linarith
    exact_mod_cast this
  have hb := toNatBits_mod_normal kf hf N (-22) hN hN1 hN2 (by norm_num)
  have hw := toNatBits_lt64 kf
  set w := ExecFloat.Binary.toNatBits kf with hwd
  have hn : (redN kf).toNat = (w % 2 ^ 52 + 2 ^ 21) / 2 ^ 22 := by
    unfold redN
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw]
    have hm : (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, show (0x200000#64).toNat = 2 ^ 21 from rfl,
      Nat.shiftRight_eq_div_pow]
    have := Nat.mod_lt w (show 2 ^ 52 > 0 by norm_num)
    rw [Nat.mod_eq_of_lt (show w % 2 ^ 52 + 2 ^ 21 < 2 ^ 64 by omega)]
  set n := (redN kf).toNat with hnd
  have hnb : n < 2 ^ 31 := by rw [hn]; have := Nat.mod_lt w (show 2 ^ 52 > 0 by norm_num); omega
  -- `f = N - 2^52`
  have hf' : ((w % 2 ^ 52 : ℕ) : ℤ) = N - 4503599627370496 := by
    rw [Int.natCast_mod]; exact_mod_cast hb
  refine ⟨(n : ℤ) - 2 ^ 29, ?_, ?_, ?_, ?_⟩
  · rw [hN, h22]
    have h1 := Nat.div_add_mod (w % 2 ^ 52 + 2 ^ 21) (2 ^ 22)
    have h2 := Nat.mod_lt (w % 2 ^ 52 + 2 ^ 21) (show 2 ^ 22 > 0 by norm_num)
    rw [← hn] at h1
    generalize w % 2 ^ 52 = f at *
    generalize (f + 2 ^ 21) % 2 ^ 22 = r at *
    have e1 : ((n : ℤ) - 2 ^ 29) * 4194304 = N - 4503599627370496 - 2 ^ 51 + 2097152 - r := by
      omega
    have e2 : (((n : ℤ) - 2 ^ 29 : ℤ) : ℝ) - ((N : ℝ) * (1 / 4194304) - 1610612736) =
        (2097152 - (r : ℝ)) / 4194304 := by
      have : ((((n : ℤ) - 2 ^ 29) * 4194304 : ℤ) : ℝ) =
          ((N - 4503599627370496 - 2 ^ 51 + 2097152 - r : ℤ) : ℝ) := by rw [e1]
      push_cast at this ⊢
      linarith
    rw [e2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4194304), div_le_iff₀ (by norm_num)]
    have h3 : (r : ℝ) < 4194304 := by exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  · rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, ← hnd]
    have : (0x20000000#64).toNat = 2 ^ 29 := rfl
    rw [this]
    split_ifs with h <;> omega
  · rw [abs_lt]; constructor <;> omega
  · rw [BitVec.toNat_setWidth, ← hnd]
    omega

/-- `|K| ≥ 1` needs `|x| ≥ 2^-7`, so that `x·MHI - K` is on the grid. -/
private theorem red_grid {X : ℝ} (hgX : F32.OnGrid X) {K : ℤ}
    (hdb : |X * (170891319 / 4194304) - K| ≤ 3 / 4) (hX7 : K ≠ 0 → (2 : ℝ) ^ (-7 : ℤ) ≤ |X|) :
    OnGrid (X * (170891319 / 4194304) - K) := by
  by_cases hK0 : K = 0
  · rw [hK0]; simp only [Int.cast_zero, sub_zero]; exact onGrid_mul_MHI hgX
  obtain ⟨n, hn⟩ := F32.exists_int_of_le hgX (-7) (hX7 hK0)
  refine ⟨n * 170891319 - K * 2 ^ 52, -52, ?_, ?_, by norm_num⟩
  · rw [hn]; push_cast
    rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num,
      show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]
    field_simp; ring
  · have e : (X * (170891319 / 4194304) - K) * 2 ^ 52 = ((n * 170891319 - K * 2 ^ 52 : ℤ) : ℝ) := by
      rw [hn]; push_cast
      rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]
      field_simp; ring
    have : |((n * 170891319 - K * 2 ^ 52 : ℤ) : ℝ)| < 2 ^ 53 := by
      rw [← e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 52)]
      have := mul_le_mul_of_nonneg_right hdb (by norm_num : (0 : ℝ) ≤ 2 ^ 52)
      linarith only [this]
    exact_mod_cast this

/-- The last two operations: `t` within `2u·|T| + 3·2^-78·|x|` of `T`. -/
private theorem red_err {X T d zl t : ℝ} (hX : 1 / 2 ^ 12 ≤ |X|)
    (hμ : |d + X * (-7630330137689483 / 302231454903657293676544) - T| ≤ |X| * (1 / 2 ^ 79))
    (hzl : |zl - X * (-7630330137689483 / 302231454903657293676544)| ≤
      2 * u * |X * (-7630330137689483 / 302231454903657293676544)| + 2 * η)
    (ht : |t - (d + zl)| ≤ 2 * u * |d + zl| + 2 * η) :
    |t - T| ≤ 2 * u * |T| + 3 / 2 ^ 78 * |X| := by
  have hu : 2 * u = 1 / 4503599627370496 := by unfold u; norm_num
  have hη : 2 * η ≤ |X| * (1 / 2 ^ 186) := by
    have : 2 * η ≤ 1 / 2 ^ 198 := by
      unfold η; rw [show (1 : ℝ) / 2 ^ 198 = 2 * 2 ^ (-199 : ℤ) by norm_num]
      have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-199 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
      linarith
    have h2 : (1 : ℝ) / 2 ^ 198 = 1 / 2 ^ 12 * (1 / 2 ^ 186) := by norm_num
    rw [h2] at this
    exact this.trans (mul_le_mul_of_nonneg_right hX (by norm_num))
  rw [hu] at hzl ht ⊢
  have hMLOx : |X * (-7630330137689483 / 302231454903657293676544)| =
      |X| * (7630330137689483 / 302231454903657293676544) := by
    rw [abs_mul]; norm_num
  rw [hMLOx] at hzl
  have hX0 := abs_nonneg X
  have hT0 := abs_nonneg T
  have hs : |d + zl| ≤ |T| + |X| * (1 / 2 ^ 79) +
      (1 / 4503599627370496 * (|X| * (7630330137689483 / 302231454903657293676544)) + 2 * η) := by
    have e : d + zl = T + (d + X * (-7630330137689483 / 302231454903657293676544) - T) +
        (zl - X * (-7630330137689483 / 302231454903657293676544)) := by ring
    rw [e]; refine (abs_add_three _ _ _).trans ?_; linarith only [hμ, hzl]
  have e : t - T = (t - (d + zl)) +
      (d + X * (-7630330137689483 / 302231454903657293676544) - T) +
      (zl - X * (-7630330137689483 / 302231454903657293676544)) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have h1 := mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 1 / 4503599627370496)
  generalize |X| = AX at *
  generalize |T| = AT at *
  generalize 2 * η = E at *
  have k3 : 1 / 4503599627370496 * (AX * (1 / 2 ^ 79) + (1 / 4503599627370496 *
      (AX * (7630330137689483 / 302231454903657293676544)) + E)) +
      AX * (1 / 2 ^ 79) + 1 / 4503599627370496 * (AX * (7630330137689483 / 302231454903657293676544)) +
      E + E ≤ 3 / 2 ^ 78 * AX := by
    have : E ≤ AX * (1 / 2 ^ 186) := hη
    nlinarith
  nlinarith [h1, ht, hμ, hzl, k3]

set_option maxHeartbeats 1000000 in
/-- **The fast reduction in any mode.** -/
theorem tfRedM_spec (m : Mode) {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (hhi : |F32.val x| < 2 ^ 20) :
    ∃ K : ℤ, (tfRedM m x).2.toNat % 256 = (K % 256).toNat ∧
      Fin64 (tfRedM m x).1 ∧ |F32.val x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20 ∧
      |val (tfRedM m x).1 - (F32.val x * (128 / Real.pi) - K)| ≤
        2 * u * |F32.val x * (128 / Real.pi) - K| + 3 / 2 ^ 78 * |F32.val x| := by
  obtain ⟨⟨hMHf, hMHv⟩, ⟨hMLf, hMLv⟩, ⟨hMKf, hMKv⟩, -⟩ := crRed_consts
  obtain ⟨hCf, hCv⟩ := wC30_spec
  push_cast at hMHv hMLv hMKv hCv
  obtain ⟨hxdf, hxdv⟩ := extM_spec m hx
  set X := F32.val x with hXdef
  set xd := extM m x
  set MHI : Binary64 := ExecFloat.Binary.ofNatBits wMHI
  set MLO : Binary64 := ExecFloat.Binary.ofNatBits wMLO
  set MK : Binary64 := ExecFloat.Binary.ofNatBits wMK
  set C : Binary64 := ExecFloat.Binary.ofNatBits wC30
  have hu : 2 * u = 1 / 4503599627370496 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 198 := by
    unfold η; rw [show (1 : ℝ) / 2 ^ 198 = 2 * 2 ^ (-199 : ℤ) by norm_num]
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-199 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith
  have hη0 : 0 ≤ η := by positivity
  have hX20 : |X| ≤ 1048576 := by linarith only [hhi]
  -- p = xd·MK
  have hXMK : |X * (5734161139222659 / 140737488355328)| ≤ 42729467 := by
    refine (abs_mul_le_const (by norm_num) hX20).trans ?_; norm_num
  obtain ⟨hpf, hpe⟩ := mulM_err m hxdf hMKf (by rw [hxdv, hMKv]; exact fin_le (by linarith only [hXMK]))
  rw [hxdv, hMKv, hu] at hpe
  set p := val (ExecFloat.Binary.mul xd MK m) with hp
  have hpe' : |p - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ^ 26 := by
    have h2 : 1 / 4503599627370496 * |X * (5734161139222659 / 140737488355328)| ≤
        1 / 4503599627370496 * 42729467 := mul_le_mul_of_nonneg_left hXMK (by norm_num)
    have : (1 : ℝ) / 2 ^ 198 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [this, h2, hη, hpe]
  have hpb : |p| ≤ 42729468 := by
    have := abs_sub_abs_le_abs_sub p (X * (5734161139222659 / 140737488355328))
    linarith only [this, hpe', hXMK]
  -- kf = p + C, within 2^-22
  obtain ⟨hkff, hkfv⟩ := addM_spec m hpf hCf (by
    rw [hCv]; refine fin_le ?_
    have := abs_add_le p 1610612736
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 1610612736)] at this
    linarith only [this, hpb])
  rw [hCv] at hkfv
  set kf := ExecFloat.Binary.add (ExecFloat.Binary.mul xd MK m) C m with hkf
  have hkfn : |val kf - (p + 1610612736)| ≤ 1 / 4194304 := by
    set z := p + 1610612736 with hz
    have hz0 : (0 : ℝ) ≤ z := by linarith only [hz, (abs_le.mp hpb).1]
    have hzb : z ≤ 1610612736 + 42729468 := by linarith only [hz, (abs_le.mp hpb).2]
    set n0 := ⌊z * 4194304⌋ with hn0
    have f0 := Int.floor_le (z * 4194304)
    have f1 := Int.lt_floor_add_one (z * 4194304)
    have hn0b : |n0| < 2 ^ 53 := by
      have : |(n0 : ℝ)| < 2 ^ 53 := by
        rw [abs_lt]; constructor <;> nlinarith
      exact_mod_cast this
    have hn1b : |n0 + 1| < 2 ^ 53 := by
      have : |((n0 + 1 : ℤ) : ℝ)| < 2 ^ 53 := by
        push_cast; rw [abs_lt]; constructor <;> nlinarith
      exact_mod_cast this
    have g0 := onGrid_of_int n0 (-22) hn0b (by norm_num)
    have g1 := onGrid_of_int (n0 + 1) (-22) hn1b (by norm_num)
    have h22 : (2 : ℝ) ^ (-22 : ℤ) = 1 / 4194304 := by norm_num
    rw [h22] at g0 g1
    obtain ⟨b0, b1⟩ := roundAtM_between m (z := z) g0 g1 (by linarith only [f0])
      (by push_cast; linarith only [f1])
    rw [hkfv]
    push_cast at b1
    rw [abs_le]; constructor <;> linarith only [b0, b1, f0, f1]
  obtain ⟨K, hK, hKw, hKb, hKi⟩ := redN_spec hkff (by linarith only [hkfn, (abs_le.mp hpb).1, abs_le.mp hkfn])
    (by linarith only [(abs_le.mp hkfn).2, (abs_le.mp hpb).2])
  have hKp : |(K : ℝ) - p| ≤ 1 / 2 + 1 / 4194304 := by
    have e : (K : ℝ) - p = ((K : ℝ) - (val kf - 1610612736)) + (val kf - (p + 1610612736)) := by ring
    rw [e]; exact (abs_add_le _ _).trans (by linarith only [hK, hkfn])
  refine ⟨K, hKi, ?_⟩
  -- k = K exactly
  obtain ⟨hkdf, hkdv⟩ := cvt64M_exact m (redN kf - 0x20000000#64) (by rw [hKw]; exact hKb)
  rw [hKw] at hkdv
  -- zhi = xd·MHI exactly
  have hgX := F32.onGrid_val hx
  obtain ⟨hzhf, hzhv⟩ := mulM_exact m hxdf hMHf (by
      rw [hxdv, hMHv]; refine fin_le ((abs_mul_le_const (by norm_num) hX20).trans ?_); norm_num)
    (by rw [hxdv, hMHv]; exact onGrid_mul_MHI hgX)
  rw [hxdv, hMHv] at hzhv
  have hXd : |X * (170891319 / 4194304) - X * (5734161139222659 / 140737488355328)| ≤
      1048576 * (3553149 / 140737488355328) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hX20 (by norm_num) (abs_nonneg _) (by norm_num)
  have hdb : |X * (170891319 / 4194304) - K| ≤ 3 / 4 := by
    have e : X * (170891319 / 4194304) - K = (X * (170891319 / 4194304) -
        X * (5734161139222659 / 140737488355328)) + (X * (5734161139222659 / 140737488355328) - p) +
        (p - K) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have q1 : |X * (5734161139222659 / 140737488355328) - p| =
        |p - X * (5734161139222659 / 140737488355328)| := abs_sub_comm _ _
    have q2 : |p - K| = |(K : ℝ) - p| := abs_sub_comm _ _
    have : (1048576 : ℝ) * (3553149 / 140737488355328) ≤ 1 / 32 := by norm_num
    linarith only [this, q1, q2, hXd, hpe', hKp]
  have hdg : OnGrid (X * (170891319 / 4194304) - K) := red_grid hgX hdb (fun hK0 => by
    have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by
      have : (1 : ℤ) ≤ |K| := Int.one_le_abs hK0
      exact_mod_cast this
    have h1 : (1 : ℝ) / 2 - 1 / 4194304 - 1 / 2 ^ 26 ≤ |X * (5734161139222659 / 140737488355328)| := by
      have h3 := abs_sub_abs_le_abs_sub (K : ℝ) p
      have h4 := abs_sub_abs_le_abs_sub p (X * (5734161139222659 / 140737488355328))
      linarith only [h3, h4, hKp, hpe', hK1]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h1
    rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]
    by_contra hc
    have := mul_le_mul_of_nonneg_right (not_le.mp hc).le
      (by norm_num : (0 : ℝ) ≤ 5734161139222659 / 140737488355328)
    linarith only [this, h1])
  obtain ⟨hdf, hdv⟩ := subM_exact m hzhf hkdf (by
    rw [hzhv, hkdv]; exact fin_le (by linarith only [hdb])) (by rw [hzhv, hkdv]; exact hdg)
  rw [hzhv, hkdv] at hdv
  -- zlo = xd·MLO, rounded
  have hMLOb : |X * (-7630330137689483 / 302231454903657293676544)| ≤ 1 / 2 ^ 5 :=
    (abs_mul_le_const' hX20).trans (by norm_num)
  obtain ⟨hzlf, hzle⟩ := mulM_err m hxdf hMLf (by
    rw [hxdv, hMLv]; exact fin_le (by linarith only [hMLOb]))
  rw [hxdv, hMLv] at hzle
  have hzlb : |val (ExecFloat.Binary.mul xd MLO m)| ≤ 1 := by
    have := abs_sub_abs_le_abs_sub (val (ExecFloat.Binary.mul xd MLO m))
      (X * (-7630330137689483 / 302231454903657293676544))
    rw [hu] at hzle
    have h2 : 1 / 4503599627370496 * |X * (-7630330137689483 / 302231454903657293676544)| ≤
      1 / 4503599627370496 * (1 / 2 ^ 5) := mul_le_mul_of_nonneg_left hMLOb (by norm_num)
    linarith only [this, hzle, h2, hMLOb, hη]
  -- t = d + zlo, rounded
  obtain ⟨htf, hte⟩ := addM_err m hdf hzlf (by
    rw [hdv]; refine fin_le ?_
    have := abs_add_le (X * (170891319 / 4194304) - K) (val (ExecFloat.Binary.mul xd MLO m))
    linarith only [this, hdb, hzlb])
  rw [hdv] at hte
  refine ⟨htf, ?_⟩
  -- the exact reduced argument
  obtain ⟨hip1, hip2⟩ := ip_bounds
  unfold ipLo at hip1
  unfold ipHi at hip2
  push_cast at hip1 hip2
  set ip := 128 / Real.pi
  have hXip : |X * ip - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ^ 28 := by
    rw [← mul_sub, abs_mul]
    have : |ip - 5734161139222659 / 140737488355328| ≤ 1 / 2 ^ 48 := by
      rw [abs_le]; constructor <;> linarith only [hip1, hip2]
    calc |X| * |ip - 5734161139222659 / 140737488355328| ≤ 1048576 * (1 / 2 ^ 48) :=
          mul_le_mul hX20 this (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 28 := by norm_num
  constructor
  · have e : X * ip - K = (X * ip - X * (5734161139222659 / 140737488355328)) +
        (X * (5734161139222659 / 140737488355328) - p) + (p - K) := by ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have q1 : |X * (5734161139222659 / 140737488355328) - p| =
        |p - X * (5734161139222659 / 140737488355328)| := abs_sub_comm _ _
    have q2 : |p - K| = |(K : ℝ) - p| := abs_sub_comm _ _
    linarith only [q1, q2, hXip, hpe', hKp]
  have hμ : |X * (170891319 / 4194304) - K + X * (-7630330137689483 / 302231454903657293676544) -
      (X * ip - K)| ≤ |X| * (1 / 2 ^ 79) := by
    rw [show X * (170891319 / 4194304) - K + X * (-7630330137689483 / 302231454903657293676544) -
      (X * ip - K) = X * (170891319 / 4194304 + -7630330137689483 / 302231454903657293676544 - ip)
      by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith only [hip1, hip2]
  exact red_err (by norm_num; linarith only [hlo]) hμ hzle hte

end Mathri.Tan
