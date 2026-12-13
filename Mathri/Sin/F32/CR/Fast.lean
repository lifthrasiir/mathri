/-
The fast reduction of the correctly rounded `sinf`, for `2^-12 ≤ |x| < 2^20`, in binary64:

    xd = (double)x
    kf = xd·MK + C          (C = 1.5·2^52: kf holds the integer K nearest to xd·MK)
    k  = kf - C             (exact: K)
    t  = (xd·MHI - k) + xd·MLO

`MHI` has 28 significant bits, so `xd·MHI` is exact, and so is `xd·MHI - k`; `MHI + MLO` is
`128/π` to about `2^-79`. The low eight bits of the word of `kf` are `K mod 256`. The result: `t`
is within `u·|T| + 2^-77·|x|` of the exact reduced argument `T = x·128/π - K`, `|T| ≤ 1/2 + 2^-20`.
-/
module

public import Mathri.F64.Cvt
public import Mathri.F64.Bits
public import Mathri.F32.EFT
public import Mathri.Real.PiBounds

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange

/-- `0x1.45f306ep+5`, `128/π` to 28 bits. -/
def wMHI : Nat := 0x40445f306e000000
/-- `-0x1.b1bbead603d8bp-26`, the next 53 bits. -/
def wMLO : Nat := 0xbe5b1bbead603d8b
/-- `0x1.45f306dc9c883p+5`, `128/π` rounded. -/
def wMK : Nat := 0x40445f306dc9c883
/-- `0x1.8p52`. -/
def wC : Nat := 0x4338000000000000

/-- The fast reduction: the reduced argument `t` and `kf`, whose word holds the index. -/
def crRedF (x : Binary32) : Binary64 × Binary64 :=
  let xd := extF x
  let kf := xd * (ExecFloat.Binary.ofNatBits wMK : Binary64) + ExecFloat.Binary.ofNatBits wC
  ((xd * ExecFloat.Binary.ofNatBits wMHI - (kf - ExecFloat.Binary.ofNatBits wC)) +
    xd * ExecFloat.Binary.ofNatBits wMLO, kf)

/-- Rational bounds of `128/π`. -/
def ipLo : ℚ := 3228045746235693038907713516669 / 2 ^ 96 - 1 / 2 ^ 96
def ipHi : ℚ := 3228045746235693038907713516669 / 2 ^ 96 + 1 / 2 ^ 96

theorem ip_bounds : (ipLo : ℝ) ≤ 128 / Real.pi ∧ 128 / Real.pi ≤ ipHi := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  constructor
  · rw [le_div_iff₀ hp]
    have : (ipLo : ℝ) * Mathri.Real.piHi ≤ 128 := by
      unfold ipLo Mathri.Real.piHi; push_cast; norm_num
    have hq : (0 : ℝ) ≤ ipLo := by unfold ipLo; push_cast; norm_num
    nlinarith
  · rw [div_le_iff₀ hp]
    have : (128 : ℝ) ≤ ipHi * Mathri.Real.piLo := by
      unfold ipHi Mathri.Real.piLo; push_cast; norm_num
    have hq : (0 : ℝ) ≤ ipHi := by unfold ipHi; push_cast; norm_num
    nlinarith

set_option maxRecDepth 10000 in
theorem crRed_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wMHI : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wMHI : Binary64) = (170891319 / 4194304 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wMLO : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wMLO : Binary64) =
        (-7630330137689483 / 302231454903657293676544 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wMK : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wMK : Binary64) = (5734161139222659 / 140737488355328 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wC : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wC : Binary64) = (6755399441055744 : ℚ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel)⟩

/-- A binary32 value times `MHI` is a binary64 grid point. -/
theorem onGrid_mul_MHI {X : ℝ} (h : F32.OnGrid X) : OnGrid (X * (170891319 / 4194304)) := by
  obtain ⟨n, e, rfl, hn, he⟩ := h
  refine ⟨n * 170891319, e - 22, ?_, ?_, by omega⟩
  · rw [zpow_sub₀ (by norm_num)]; push_cast; ring
  · rw [abs_mul]
    have : |(170891319 : ℤ)| = 170891319 := by norm_num
    rw [this]
    have : |n| ≤ 2 ^ 24 - 1 := by omega
    nlinarith

/-- From a bound on a rounding, the bound on its input. -/
theorem fin_le {v : ℝ} (h : |v| ≤ 18446744073709551616) : |v| ≤ 2 ^ (1023 : ℤ) := by
  have : (2 : ℝ) ^ (64 : ℤ) ≤ 2 ^ (1023 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have h64 : (2 : ℝ) ^ (64 : ℤ) = 18446744073709551616 := by norm_num
  exact h.trans (h64 ▸ this)

theorem abs_mul_le_const' {X c B : ℝ} (h : |X| ≤ B) : |X * c| ≤ B * |c| := by
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right h (abs_nonneg c)

theorem abs_mul_le_const {X c B : ℝ} (hc : 0 ≤ c) (h : |X| ≤ B) : |X * c| ≤ B * c := by
  rw [abs_mul, abs_of_nonneg hc]; exact mul_le_mul_of_nonneg_right h hc

private theorem err_split {r z : ℝ} (h : |r - z| ≤ u * |z| + η) : |r| ≤ (1 + u) * |z| + η := by
  have := abs_sub_abs_le_abs_sub r z
  nlinarith [abs_nonneg z]

set_option maxHeartbeats 1000000 in
theorem crRed_spec {x : Binary32} (hx : F32.Fin32 x) (hlo : 1 / 4096 ≤ |F32.val x|)
    (hhi : |F32.val x| < 2 ^ 20) :
    ∃ K : ℤ, (ExecFloat.Binary.toNatBits (crRedF x).2 : ℤ) % 256 = K % 256 ∧
      Fin64 (crRedF x).1 ∧ |F32.val x * (128 / Real.pi) - K| ≤ 1 / 2 + 1 / 2 ^ 20 ∧
      |val (crRedF x).1 - (F32.val x * (128 / Real.pi) - K)| ≤
        u * |F32.val x * (128 / Real.pi) - K| + 1 / 2 ^ 77 * |F32.val x| := by
  obtain ⟨⟨hMHf, hMHv⟩, ⟨hMLf, hMLv⟩, ⟨hMKf, hMKv⟩, ⟨hCf, hCv⟩⟩ := crRed_consts
  push_cast at hMHv hMLv hMKv hCv
  obtain ⟨hxdf, hxdv⟩ := ext_spec hx
  set X := F32.val x with hXdef
  set xd := extF x
  set MHI : Binary64 := ExecFloat.Binary.ofNatBits wMHI
  set MLO : Binary64 := ExecFloat.Binary.ofNatBits wMLO
  set MK : Binary64 := ExecFloat.Binary.ofNatBits wMK
  set C : Binary64 := ExecFloat.Binary.ofNatBits wC
  have hu : u = 1 / 9007199254740992 := by norm_num
  have hη : η ≤ 1 / 2 ^ 200 := by
    unfold η
    rw [show (1 : ℝ) / 2 ^ 200 = 2 ^ (-200 : ℤ) by norm_num]
    exact zpow_le_zpow_right₀ (by norm_num) (by norm_num)
  have hη0 : 0 ≤ η := by positivity
  have hX20 : |X| ≤ 1048576 := by linarith only [hhi]
  -- p = xd·MK
  have hXMK : |X * (5734161139222659 / 140737488355328)| ≤ 42729467 := by
    refine (abs_mul_le_const (by norm_num) hX20).trans ?_; norm_num
  have hpf : Fin64 (xd * MK) := mul_fin hxdf hMKf (by
    rw [hxdv, hMKv]; exact fin_le (by linarith only [hXMK]))
  have hpe : |val (xd * MK) - X * (5734161139222659 / 140737488355328)| ≤
      u * |X * (5734161139222659 / 140737488355328)| + η := by
    rw [mul_val hpf, hxdv, hMKv]; exact roundAt_err _
  have hpb : |val (xd * MK)| ≤ 42729468 := by
    have := err_split hpe; rw [hu] at this
    have h2 : (1 + 1 / 9007199254740992) * |X * (5734161139222659 / 140737488355328)| ≤
        (1 + 1 / 9007199254740992) * 42729467 := mul_le_mul_of_nonneg_left hXMK (by norm_num)
    linarith only [this, h2, hη]
  set p := val (xd * MK) with hp
  -- kf = p + C, an integer N of [2^52, 2^53)
  have hkff : Fin64 (xd * MK + C) := add_fin hpf hCf (by
    rw [hCv]; refine fin_le ?_
    have := abs_add_le p 6755399441055744
    rw [abs_of_pos (by norm_num : (0 : ℝ) < 6755399441055744)] at this
    linarith only [this, hpb])
  have hkfv : val (xd * MK + C) = Model.roundAt fmt (p + 6755399441055744) := by
    rw [add_val hkff, hCv]
  set kf := xd * MK + C with hkf
  have hkfn : |val kf - (p + 6755399441055744)| ≤ 1 / 2 := by
    rw [hkfv]
    set z := p + 6755399441055744 with hz
    have hz0 : (0 : ℝ) ≤ z := by linarith only [hz, (abs_le.mp hpb).1]
    have hzb : z ≤ 6755399441055744 + 42729468 := by linarith only [hz, (abs_le.mp hpb).2]
    obtain ⟨n0, hn0⟩ : ∃ n0 : ℤ, |(n0 : ℝ) - z| ≤ 1 / 2 ∧ |n0| < 2 ^ 53 := by
      refine ⟨round z, by rw [abs_sub_comm]; exact abs_sub_round z, ?_⟩
      have h1 := abs_sub_round z
      have : |(round z : ℝ)| < 2 ^ 53 := by
        rw [abs_le] at h1; rw [abs_lt]
        constructor <;> linarith only [h1.1, h1.2, hz0, hzb]
      exact_mod_cast this
    exact (round_nearest (onGrid_int n0 hn0.2) z).trans hn0.1
  have hkfr : 4503599627370496 ≤ val kf ∧ val kf < 9007199254740992 := by
    rw [abs_le] at hpb hkfn
    constructor <;> linarith only [hpb.1, hpb.2, hkfn.1, hkfn.2]
  obtain ⟨N, hN⟩ : ∃ N : ℤ, val kf = N := by
    obtain ⟨n, hn⟩ := exists_int_of_le (onGrid_val hkff) 52 (by
      rw [abs_of_pos (by linarith only [hkfr.1])]; norm_num; linarith only [hkfr.1])
    exact ⟨n, by rw [hn]; norm_num⟩
  have hNr : 4503599627370496 ≤ N := by rw [hN] at hkfr; exact_mod_cast hkfr.1
  have hNr' : N < 9007199254740992 := by rw [hN] at hkfr; exact_mod_cast hkfr.2
  set K : ℤ := N - 6755399441055744 with hK
  have hKp : |(K : ℝ) - p| ≤ 1 / 2 := by
    rw [hK]; push_cast; rw [← hN]
    have : val kf - 6755399441055744 - p = val kf - (p + 6755399441055744) := by ring
    rw [this]; exact hkfn
  refine ⟨K, ?_, ?_⟩
  · -- the index
    have hw := toNatBits_int kf hkff N hN hNr hNr'
    have : (ExecFloat.Binary.toNatBits (crRedF x).2 : ℤ) = ExecFloat.Binary.toNatBits kf := rfl
    rw [this]
    omega
  -- k = kf - C = K exactly
  have hKb : |(K : ℝ)| ≤ 42729469 := by
    rw [abs_le] at hKp hpb ⊢
    constructor <;> linarith only [hKp.1, hKp.2, hpb.1, hpb.2]
  have hKz : |K| < 2 ^ 53 := by
    have : |(K : ℝ)| < 2 ^ 53 := by linarith only [hKb]
    exact_mod_cast this
  have hkf' : Fin64 (kf - C) := sub_fin hkff hCf (by
    rw [hCv, hN]; refine fin_le ?_
    have : (N : ℝ) - 6755399441055744 = K := by rw [hK]; push_cast; ring
    rw [this]; linarith only [hKb])
  have hkv : val (kf - C) = K := by
    rw [sub_val hkf', hCv, hN]
    have : (N : ℝ) - 6755399441055744 = K := by rw [hK]; push_cast; ring
    rw [this]; exact roundAt_of_onGrid (onGrid_int K hKz)
  -- zhi = xd·MHI exactly
  have hgX := F32.onGrid_val hx
  have hzhf : Fin64 (xd * MHI) := mul_fin hxdf hMHf (by
    rw [hxdv, hMHv]; refine fin_le ((abs_mul_le_const (by norm_num) hX20).trans ?_); norm_num)
  have hzhv : val (xd * MHI) = X * (170891319 / 4194304) := by
    rw [mul_val hzhf, hxdv, hMHv]; exact roundAt_of_onGrid (onGrid_mul_MHI hgX)
  -- |X·MHI - K| ≤ 1/2 + 2^-20 + 2^20·|MHI - MK|
  have hXd : |X * (170891319 / 4194304) - X * (5734161139222659 / 140737488355328)| ≤
      1048576 * (3553149 / 140737488355328) := by
    rw [← mul_sub, abs_mul]
    exact mul_le_mul hX20 (by norm_num) (abs_nonneg _) (by norm_num)
  have hpe' : |p - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ^ 26 := by
    rw [hu] at hpe
    have h2 : 1 / 9007199254740992 * |X * (5734161139222659 / 140737488355328)| ≤
        1 / 9007199254740992 * 42729467 := mul_le_mul_of_nonneg_left hXMK (by norm_num)
    have : (1 : ℝ) / 2 ^ 200 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [this, h2, hη, hpe]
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
  -- d = zhi - k exactly
  have hdg : OnGrid (X * (170891319 / 4194304) - K) := by
    by_cases hK0 : K = 0
    · rw [hK0]; simp only [Int.cast_zero, sub_zero]; exact onGrid_mul_MHI hgX
    have hK1 : (1 : ℝ) ≤ |(K : ℝ)| := by
      have : (1 : ℤ) ≤ |K| := Int.one_le_abs hK0
      exact_mod_cast this
    have hX7 : (2 : ℝ) ^ (-7 : ℤ) ≤ |X| := by
      have h1 : (1 : ℝ) / 2 - 1 / 2 ^ 26 ≤ |X * (5734161139222659 / 140737488355328)| := by
        have h3 := abs_sub_abs_le_abs_sub (K : ℝ) p
        have h4 := abs_sub_abs_le_abs_sub p (X * (5734161139222659 / 140737488355328))
        linarith only [h3, h4, hKp, hpe', hK1]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5734161139222659 / 140737488355328)] at h1
      rw [show (2 : ℝ) ^ (-7 : ℤ) = 1 / 128 by norm_num]
      -- otherwise `|X| * MK < MK / 128 < 1 / 2 - 2⁻²⁶`
      by_contra hc
      have := mul_le_mul_of_nonneg_right (not_le.mp hc).le
        (by norm_num : (0 : ℝ) ≤ 5734161139222659 / 140737488355328)
      linarith only [this, h1]
    obtain ⟨n, hn⟩ := F32.exists_int_of_le hgX (-7) hX7
    refine ⟨n * 170891319 - K * 2 ^ 52, -52, ?_, ?_, by norm_num⟩
    · rw [hXdef, hn]; push_cast
      rw [show (2 : ℝ) ^ (-52 : ℤ) = 1 / 2 ^ 52 by norm_num,
        show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]
      field_simp; ring
    · have e : (X * (170891319 / 4194304) - K) * 2 ^ 52 = ((n * 170891319 - K * 2 ^ 52 : ℤ) : ℝ) := by
        rw [hXdef, hn]; push_cast
        rw [show (2 : ℝ) ^ (-30 : ℤ) = 1 / 2 ^ 30 by norm_num]
        field_simp; ring
      have : |((n * 170891319 - K * 2 ^ 52 : ℤ) : ℝ)| < 2 ^ 53 := by
        rw [← e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 52)]
        have := mul_le_mul_of_nonneg_right hdb (by norm_num : (0 : ℝ) ≤ 2 ^ 52)
        linarith only [this]
      exact_mod_cast this
  have hdf : Fin64 (xd * MHI - (kf - C)) := sub_fin hzhf hkf' (by
    rw [hzhv, hkv]; exact fin_le (by linarith only [hdb]))
  have hdv : val (xd * MHI - (kf - C)) = X * (170891319 / 4194304) - K := by
    rw [sub_val hdf, hzhv, hkv]; exact roundAt_of_onGrid hdg
  -- zlo = xd·MLO, rounded
  have hMLOb : |X * (-7630330137689483 / 302231454903657293676544)| ≤ 1 / 2 ^ 5 :=
    (abs_mul_le_const' hX20).trans (by norm_num)
  have hzlf : Fin64 (xd * MLO) := mul_fin hxdf hMLf (by
    rw [hxdv, hMLv]; exact fin_le (by linarith only [hMLOb]))
  have hzle : |val (xd * MLO) - X * (-7630330137689483 / 302231454903657293676544)| ≤
      u * |X * (-7630330137689483 / 302231454903657293676544)| + η := by
    rw [mul_val hzlf, hxdv, hMLv]; exact roundAt_err _
  set zl := val (xd * MLO)
  have hzlb : |zl| ≤ 1 := by
    have := err_split hzle; rw [hu] at this; linarith only [this, hMLOb, hη, hη0]
  -- t = d + zlo, rounded
  have htf : Fin64 (xd * MHI - (kf - C) + xd * MLO) := add_fin hdf hzlf (by
    rw [hdv]; refine fin_le ?_
    have := abs_add_le (X * (170891319 / 4194304) - K) zl
    linarith only [this, hdb, hzlb])
  have hte : |val (xd * MHI - (kf - C) + xd * MLO) - (X * (170891319 / 4194304) - K + zl)| ≤
      u * |X * (170891319 / 4194304) - K + zl| + η := by
    rw [add_val htf, hdv]; exact roundAt_err _
  have htdef : (crRedF x).1 = xd * MHI - (kf - C) + xd * MLO := rfl
  rw [htdef]
  refine ⟨htf, ?_⟩
  set t := val (xd * MHI - (kf - C) + xd * MLO)
  -- the exact reduced argument
  obtain ⟨hip1, hip2⟩ := ip_bounds
  unfold ipLo at hip1
  unfold ipHi at hip2
  push_cast at hip1 hip2
  set ip := 128 / Real.pi
  set T := X * ip - K with hT
  have hXip : |X * ip - X * (5734161139222659 / 140737488355328)| ≤ 1 / 2 ^ 28 := by
    rw [← mul_sub, abs_mul]
    have : |ip - 5734161139222659 / 140737488355328| ≤ 1 / 2 ^ 48 := by
      rw [abs_le]; constructor <;> linarith only [hip1, hip2]
    calc |X| * |ip - 5734161139222659 / 140737488355328| ≤ 1048576 * (1 / 2 ^ 48) :=
          mul_le_mul hX20 this (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 28 := by norm_num
  have hTb : |T| ≤ 1 / 2 + 1 / 2 ^ 20 := by
    have e : T = (X * ip - X * (5734161139222659 / 140737488355328)) +
        (X * (5734161139222659 / 140737488355328) - p) + (p - K) := by rw [hT]; ring
    rw [e]
    refine (abs_add_three _ _ _).trans ?_
    have q1 : |X * (5734161139222659 / 140737488355328) - p| =
        |p - X * (5734161139222659 / 140737488355328)| := abs_sub_comm _ _
    have q2 : |p - K| = |(K : ℝ) - p| := abs_sub_comm _ _
    linarith only [q1, q2, hXip, hpe', hKp]
  refine ⟨hTb, ?_⟩
  -- the error
  have hμ : |X * (170891319 / 4194304) - K + X * (-7630330137689483 / 302231454903657293676544) - T|
      ≤ |X| * (1 / 2 ^ 79) := by
    rw [hT, show X * (170891319 / 4194304) - K + X * (-7630330137689483 / 302231454903657293676544) -
      (X * ip - K) = X * (170891319 / 4194304 + -7630330137689483 / 302231454903657293676544 - ip)
      by ring, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [abs_le]; constructor <;> linarith only [hip1, hip2]
  have hMLOx : |X * (-7630330137689483 / 302231454903657293676544)| ≤
      |X| * (7630330137689483 / 302231454903657293676544) := by
    rw [abs_mul]; norm_num
  have hXlo : (1 : ℝ) / 2 ^ 12 ≤ |X| := by norm_num; linarith only [hlo]
  have hT0 := abs_nonneg T
  have hX0 := abs_nonneg X
  -- |zl - X·MLO| ≤ u·|X|·|MLO| + η
  have hz1 : |zl - X * (-7630330137689483 / 302231454903657293676544)| ≤
      u * (|X| * (7630330137689483 / 302231454903657293676544)) + η :=
    hzle.trans (by gcongr)
  have hs : |X * (170891319 / 4194304) - K + zl| ≤ |T| + |X| * (1 / 2 ^ 79) +
      (u * (|X| * (7630330137689483 / 302231454903657293676544)) + η) := by
    have e : X * (170891319 / 4194304) - K + zl = T +
        (X * (170891319 / 4194304) - K + X * (-7630330137689483 / 302231454903657293676544) - T) +
        (zl - X * (-7630330137689483 / 302231454903657293676544)) := by ring
    rw [e]; refine (abs_add_three _ _ _).trans ?_; linarith only [hμ, hz1]
  have e : t - T = (t - (X * (170891319 / 4194304) - K + zl)) +
      (X * (170891319 / 4194304) - K + X * (-7630330137689483 / 302231454903657293676544) - T) +
      (zl - X * (-7630330137689483 / 302231454903657293676544)) := by ring
  rw [e]
  refine (abs_add_three _ _ _).trans ?_
  have h1 : u * |X * (170891319 / 4194304) - K + zl| ≤ u * (|T| + |X| * (1 / 2 ^ 79) +
      (u * (|X| * (7630330137689483 / 302231454903657293676544)) + η)) :=
    mul_le_mul_of_nonneg_left hs (by positivity)
  have hηX : η ≤ |X| * (1 / 2 ^ 188) := by
    have : (1 : ℝ) / 2 ^ 200 = 1 / 2 ^ 12 * (1 / 2 ^ 188) := by norm_num
    rw [this] at hη
    exact hη.trans (mul_le_mul_of_nonneg_right hXlo (by norm_num))
  rw [hu] at h1 hz1 hte ⊢
  generalize |X| = AX at *
  generalize |T| = AT at *
  generalize η = E at *
  have k1 : 1 / 9007199254740992 * (AX * (1 / 2 ^ 79)) ≤ AX * (1 / 2 ^ 130) := by
    rw [← mul_assoc, mul_comm (1 / 9007199254740992 : ℝ) AX, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by norm_num) hX0
  have k2 : 1 / 9007199254740992 * (1 / 9007199254740992 *
      (AX * (7630330137689483 / 302231454903657293676544))) ≤ AX * (1 / 2 ^ 130) := by
    have : 1 / 9007199254740992 * (1 / 9007199254740992 *
      (AX * (7630330137689483 / 302231454903657293676544))) = AX * (1 / 9007199254740992 *
        (1 / 9007199254740992 * (7630330137689483 / 302231454903657293676544))) := by ring
    rw [this]; exact mul_le_mul_of_nonneg_left (by norm_num) hX0
  have k3 : 1 / 9007199254740992 * (AX * (7630330137689483 / 302231454903657293676544)) +
      AX * (1 / 2 ^ 79) + 3 * (AX * (1 / 2 ^ 130)) + 3 * (AX * (1 / 2 ^ 188)) ≤
      1 / 2 ^ 77 * AX := by
    have : 1 / 9007199254740992 * (AX * (7630330137689483 / 302231454903657293676544)) +
      AX * (1 / 2 ^ 79) + 3 * (AX * (1 / 2 ^ 130)) + 3 * (AX * (1 / 2 ^ 188)) =
      AX * (1 / 9007199254740992 * (7630330137689483 / 302231454903657293676544) + 1 / 2 ^ 79 +
        3 / 2 ^ 130 + 3 / 2 ^ 188) := by ring
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_right (by norm_num) hX0
  have k4 : 1 / 9007199254740992 * E ≤ E := by linarith only [hη0]
  linarith only [h1, hz1, hte, hμ, hηX, k1, k2, k3, k4, hT0, hX0, hη0]

end Mathri.Sin
