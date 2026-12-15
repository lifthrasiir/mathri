/-
The fast reduction of the CellPoly `sinf` and `cosf` (docs/cellpoly.md) in any rounding mode `m`,
for `2^-12 ≤ |x| < 2^20`, in binary64, with `a = |x|` and `s0 = 0` (sinf) or `1/2` (cosf):

    kf = a·MK + C          C = 1.5·2^30 (+ 1/2 for cosf): kf holds a/π + s0 to 2^-22
    n  = ((bits(kf) & (2^52 - 1)) + 2^21) >> 22        N = n - 2^29, rounded to nearest
    h  = (double)(n - 2^29) (- 1/2 for cosf)            exact
    u  = ((a·M1 - h) + a·M2) + a·M3                     M1, M2: 29 bits; a·M1, a·M2 exact

`M1 + M2 + M3` is `1/π` within `2^-110`. As in `mathri_tanf_p0` (`Mathri.Tan.tfRedM_spec`), the
integer is rounded to nearest on the bits of a word, whatever the mode, so `|U| ≤ 1/2 + 2^-20` for
`U = a/π + s0 - N`. `a·M1 - h` is exact from `a ≥ 1` on (a multiple of `2^-52` below 1); below,
it is `a·M1` for sinf (`N = 0`), and rounded for cosf, where `|U| ≥ 0.18`. Then `u` is within
`(6u + 2^-68)·|U| + 2^-88` of `U` (`scpRedM_spec`).
-/
module

public import Mathri.Sin.F32.CR.Fast
public import Mathri.Tan.F32.AnyMode.Red
public import Mathri.Real.PiBounds
import Mathri.F64.Bits
import Mathri.F64.Err

@[expose] public section

namespace Mathri.Sin

open Mathri.F64 FloatLib.Floats FloatLib.Floats.Formats.BinaryInterchange
open Mathri.IR (Mode)

set_option exponentiation.threshold 2000

/-- `RN(1/π)`. -/
def wcpMK : Nat := 0x3fd45f306dc9c883
/-- `1/π` to 29 bits. -/
def wcpM1 : Nat := 0x3fd45f306e000000
/-- The next 29 bits. -/
def wcpM2 : Nat := 0xbdeb1bbead000000
/-- `RN(1/π - M1 - M2)`. -/
def wcpM3 : Nat := 0xbc080f62a0b82b2d
/-- `1.5·2^30 + 1/2`. -/
def wcpC30h : Nat := 0x41d8000000200000
/-- `1/2`. -/
def wcpHalf : Nat := 0x3fe0000000000000

/-- The shifter of the reduction: `1.5·2^30`, plus `1/2` for cosf. -/
def scpC (cos : Bool) : Nat := if cos then wcpC30h else Mathri.Tan.wC30

/-- The fast reduction in the mode `m` of a binary64 `a > 0`: the reduced argument and
`n = N + 2^29`. -/
def scpRedA (m : Mode) (cos : Bool) (a : Binary64) : Binary64 × BitVec 64 :=
  let kf := ExecFloat.Binary.add (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpMK) m)
    (ExecFloat.Binary.ofNatBits (scpC cos)) m
  let n := Mathri.Tan.redN kf
  let hd := cvt64M m (n - 0x20000000#64)
  let h := if cos then ExecFloat.Binary.sub hd (ExecFloat.Binary.ofNatBits wcpHalf) m else hd
  (ExecFloat.Binary.add
    (ExecFloat.Binary.add
      (ExecFloat.Binary.sub (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM1) m) h m)
      (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM2) m) m)
    (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM3) m) m, n)

/-- The fast reduction in the mode `m`, for `a = |x|`. -/
noncomputable def scpRedM (m : Mode) (cos : Bool) (x : Binary32) : Binary64 × BitVec 64 :=
  scpRedA m cos (extM m (ExecFloat.Binary.abs x))

set_option maxRecDepth 10000 in
theorem scp_consts :
    (Fin64 (ExecFloat.Binary.ofNatBits wcpMK : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wcpMK : Binary64) = (5734161139222659 / 18014398509481984 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wcpM1 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wcpM1 : Binary64) = (170891319 / 536870912 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wcpM2 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wcpM2 : Binary64) = (-454803117 / 2305843009213693952 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wcpM3 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wcpM3 : Binary64) =
        (-6772315718691629 / 41538374868278621028243970633760768 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wcpC30h : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wcpC30h : Binary64) = (3221225473 / 2 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits Mathri.Tan.wC30 : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits Mathri.Tan.wC30 : Binary64) = (1610612736 : ℚ)) ∧
    (Fin64 (ExecFloat.Binary.ofNatBits wcpHalf : Binary64) ∧
      val (ExecFloat.Binary.ofNatBits wcpHalf : Binary64) = (1 / 2 : ℚ)) :=
  ⟨of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel), of_decodes (by decide +kernel), of_decodes (by decide +kernel),
    of_decodes (by decide +kernel)⟩

/-- `1/π` against `MK` and against `M1 + M2 + M3`. -/
theorem scp_invpi :
    |1 / Real.pi - 5734161139222659 / 18014398509481984| ≤ 1 / 2 ^ 54 ∧
    |1 / Real.pi - (170891319 / 536870912 + -454803117 / 2305843009213693952 +
      -6772315718691629 / 41538374868278621028243970633760768)| ≤ 1 / 2 ^ 110 := by
  have h1 := Mathri.Real.piLo_lt
  have h2 := Mathri.Real.lt_piHi
  unfold Mathri.Real.piLo at h1
  unfold Mathri.Real.piHi at h2
  push_cast at h1 h2
  have hp : (0 : ℝ) < Real.pi := Real.pi_pos
  have k1 : 1 / Real.pi < 1 / (5420618905004357163313551884557751754721900482898837774377646313875002 / 2 ^ 230) :=
    one_div_lt_one_div_of_lt (by positivity) h1
  have k2 : 1 / (5420618905004357163313551884557751754721900482898837774377646313875005 / 2 ^ 230) <
      1 / Real.pi := one_div_lt_one_div_of_lt hp h2
  constructor <;> rw [abs_le] <;> constructor <;> norm_num at k1 k2 ⊢ <;> linarith

set_option maxRecDepth 8000 in
/-- **The integer part** (`Mathri.Tan.redN`): from `kf ∈ [2^30, 2^31)`, `N` within `1/2` of
`kf - 1.5·2^30`, and the parity of `n`. -/
private theorem scpRedN_spec {kf : Binary64} (hf : Fin64 kf) (hlo : 1073741824 ≤ val kf)
    (hhi : val kf < 2147483648) :
    ∃ K : ℤ, |(K : ℝ) - (val kf - 1610612736)| ≤ 1 / 2 ∧
      (Mathri.Tan.redN kf - 0x20000000#64).toInt = K ∧ |K| < 2 ^ 53 ∧
      (Mathri.Tan.redN kf).toNat % 2 = (K % 2).toNat := by
  obtain ⟨N, hN⟩ := exists_int_of_le (onGrid_val hf) 30 (by
    rw [abs_of_pos (by linarith only [hlo])]; norm_num; linarith only [hlo])
  rw [show (30 : ℤ) - 52 = -22 by norm_num] at hN
  have h22 : (2 : ℝ) ^ (-22 : ℤ) = 1 / 4194304 := by norm_num
  have hN1 : 4503599627370496 ≤ N := by
    have : (4503599627370496 : ℝ) ≤ N := by rw [hN, h22] at hlo; linarith only [hlo]
    exact_mod_cast this
  have hN2 : N < 9007199254740992 := by
    have : (N : ℝ) < 9007199254740992 := by rw [hN, h22] at hhi; linarith only [hhi]
    exact_mod_cast this
  have hb := toNatBits_mod_normal kf hf N (-22) hN hN1 hN2 (by norm_num)
  have hw := toNatBits_lt64 kf
  set w := ExecFloat.Binary.toNatBits kf with hwd
  have hn : (Mathri.Tan.redN kf).toNat = (w % 2 ^ 52 + 2 ^ 21) / 2 ^ 22 := by
    unfold Mathri.Tan.redN
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_and, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hw]
    have hm : (0xfffffffffffff#64).toNat = 2 ^ 52 - 1 := rfl
    rw [hm, Nat.and_two_pow_sub_one_eq_mod, show (0x200000#64).toNat = 2 ^ 21 from rfl,
      Nat.shiftRight_eq_div_pow]
    have := Nat.mod_lt w (show 2 ^ 52 > 0 by norm_num)
    rw [Nat.mod_eq_of_lt (show w % 2 ^ 52 + 2 ^ 21 < 2 ^ 64 by omega)]
  set n := (Mathri.Tan.redN kf).toNat with hnd
  have hnb : n < 2 ^ 31 := by rw [hn]; have := Nat.mod_lt w (show 2 ^ 52 > 0 by norm_num); omega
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
      linarith only [this]
    rw [e2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4194304), div_le_iff₀ (by norm_num)]
    have h3 : (r : ℝ) < 4194304 := by exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith only [h3]
  · rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_sub, ← hnd]
    have : (0x20000000#64).toNat = 2 ^ 29 := rfl
    rw [this]
    split_ifs with h <;> omega
  · rw [abs_lt]; constructor <;> omega
  · omega

/-- A product of a binary32 value and a 29-bit constant `c·2^-k` is a binary64 grid point. -/
private theorem onGrid_mul29 {X : ℝ} (hgX : F32.OnGrid X) (c : ℤ) (hc : |c| < 2 ^ 29) (k : ℕ)
    (hk : k ≤ 900) : OnGrid (X * (c / 2 ^ k)) := by
  obtain ⟨n, e, rfl, hn, he⟩ := hgX
  refine ⟨n * c, e - k, ?_, ?_, by omega⟩
  · push_cast
    rw [zpow_sub₀ (by norm_num), zpow_natCast]
    field_simp
  · rw [abs_mul]
    have h1 : |n| ≤ 2 ^ 24 - 1 := by omega
    have h2 : |c| ≤ 2 ^ 29 - 1 := by omega
    calc |n| * |c| ≤ (2 ^ 24 - 1) * (2 ^ 29 - 1) :=
          mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
      _ < 2 ^ 53 := by norm_num

/-- `a·M1 - h` is a grid point for `a ≥ 1`: a multiple of `2^-52` below 1 in magnitude. -/
private theorem onGrid_z {A : ℝ} (hgA : F32.OnGrid A) (hA : 1 ≤ A) {K : ℤ} (s0 : ℝ)
    (hs0 : s0 = 0 ∨ s0 = 1 / 2) (hZ : |A * (170891319 / 536870912) - (K - s0)| < 1) :
    OnGrid (A * (170891319 / 536870912) - (K - s0)) := by
  obtain ⟨n, hn⟩ := F32.exists_int_of_le hgA 0 (by rw [abs_of_nonneg (by linarith only [hA])]; simpa using hA)
  have e2 : (2 : ℝ) ^ ((0 : ℤ) - 23) = 1 / 2 ^ 23 := by norm_num
  rw [e2] at hn
  have key : ∀ t : ℤ, t = (n * 170891319 - K * 2 ^ 52 + (if s0 = 0 then 0 else 2 ^ 51)) →
      A * (170891319 / 536870912) - (K - s0) = t * 2 ^ (-52 : ℤ) := by
    intro t ht
    rw [ht, hn]
    rcases hs0 with h | h <;> rw [h] <;> simp <;> norm_num <;> ring
  set t : ℤ := n * 170891319 - K * 2 ^ 52 + (if s0 = 0 then 0 else 2 ^ 51)
  refine ⟨t, -52, key t rfl, ?_, by norm_num⟩
  have h := key t rfl
  have : |(t : ℝ)| < 2 ^ 53 := by
    have e : (t : ℝ) = (A * (170891319 / 536870912) - (K - s0)) * 2 ^ 52 := by
      rw [h]; rw [mul_assoc, ← zpow_natCast, ← zpow_add₀ (by norm_num)]; norm_num
    rw [e, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2 ^ 52)]
    have := mul_lt_mul_of_pos_right hZ (by norm_num : (0 : ℝ) < 2 ^ 52)
    linarith only [this]
  exact_mod_cast this

/-- The shift `s0` of the reduction: `0` for sinf, `1/2` for cosf. -/
noncomputable def scpS0 (cos : Bool) : ℝ := if cos then 1 / 2 else 0

/-- Below `1`, the reduced argument is at least `2^-14` in magnitude: `N = 0` for sinf, and `U` is
at least `1/2 - 1/π` away from `0` for cosf. -/
private theorem scp_U_small {A s0 U : ℝ} {K : ℤ} (hA : 1 / 4096 ≤ A) (hA1 : A < 1)
    (hs0 : s0 = 0 ∨ s0 = 1 / 2) (hU : U = A / Real.pi + s0 - K)
    (hUb : |U| ≤ 1 / 2 + 1 / 2 ^ 20) : 1 / 2 ^ 14 ≤ |U| := by
  have p3 := Real.pi_gt_three
  have p4 := Real.pi_lt_four
  have hp := Real.pi_pos
  have a1 : A / Real.pi < 1 / 3 := by rw [div_lt_iff₀ hp]; nlinarith
  have a2 : 1 / 2 ^ 14 ≤ A / Real.pi := by rw [le_div_iff₀ hp]; nlinarith
  rw [abs_le] at hUb
  have hs : 0 ≤ s0 ∧ s0 ≤ 1 / 2 := by rcases hs0 with h | h <;> rw [h] <;> norm_num
  have k1 : (K : ℝ) < 2 := by linarith only [hU, hUb, a1, hs]
  have k2 : (-1 : ℝ) < K := by linarith only [hU, hUb, a2, hs]
  have k1' : K ≤ 1 := by exact_mod_cast (Int.lt_add_one_iff.1 (by exact_mod_cast k1 : K < 1 + 1))
  have k2' : 0 ≤ K := by
    have : (-1 : ℤ) < K := by exact_mod_cast k2
    omega
  interval_cases K <;> rcases hs0 with h | h <;> rw [h] at hU <;> push_cast at hU <;>
    rw [le_abs] <;> first | (left; linarith only [a2, hU, hUb, a1]) | (right; linarith only [a1, hU])

/-- The last three roundings: `u` within `(6u + 2^-68)·|U| + 2^-88` of `U = Z + A·(M2 + M3) + A·τ`. -/
private theorem scpRed_err {A U Z z q3 s t ez τ M2 M3 : ℝ} (hA : 0 ≤ A) (hA20 : A ≤ 2097152)
    (hM3 : |M3| ≤ 1 / 2 ^ 62)
    (hU : U = Z + A * M2 + A * M3 + A * τ)
    (hτ : |τ| ≤ 1 / 2 ^ 110) (hz : |z - Z| ≤ ez) (hez : ez ≤ 2 * u * |U| + |U| / 2 ^ 70)
    (hs : |s - (z + A * M2)| ≤ 2 * u * |z + A * M2| + 2 * η)
    (hq3 : |q3 - A * M3| ≤ 2 * u * |A * M3| + 2 * η)
    (ht : |t - (s + q3)| ≤ 2 * u * |s + q3| + 2 * η) :
    |t - U| ≤ (6 * u + 1 / 2 ^ 68) * |U| + 1 / 2 ^ 88 := by
  have hu : 2 * u = 1 / 4503599627370496 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 198 := by
    unfold η; rw [show (1 : ℝ) / 2 ^ 198 = 2 * 2 ^ (-199 : ℤ) by norm_num]
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-199 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this]
  rw [hu] at hs hq3 ht hez
  rw [show 6 * u = 3 * (2 * u) by ring, hu]
  have hE0 : 0 ≤ 2 * η := by positivity
  generalize 2 * η = E at *
  have hAM3 : |A * M3| ≤ 1 / 2 ^ 41 := by
    rw [abs_mul, abs_of_nonneg hA]
    calc A * |M3| ≤ 2097152 * (1 / 2 ^ 62) := mul_le_mul hA20 hM3 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 41 := by norm_num
  have hAτ : |A * τ| ≤ 1 / 2 ^ 89 := by
    rw [abs_mul, abs_of_nonneg hA]
    calc A * |τ| ≤ 2097152 * (1 / 2 ^ 110) := mul_le_mul hA20 hτ (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 89 := by norm_num
  have e1 : z + A * M2 = U - A * M3 - A * τ + (z - Z) := by rw [hU]; ring
  generalize A * M3 = P3 at *
  generalize A * τ = Pτ at *
  generalize A * M2 = P2 at *
  have hzM : |z + P2| ≤ |U| + 1 / 2 ^ 41 + 1 / 2 ^ 89 + ez := by
    rw [e1]
    have := abs_add_le (U - P3 - Pτ) (z - Z)
    have := abs_sub (U - P3) Pτ
    have := abs_sub U P3
    linarith
  have hsq : |s + q3| ≤ |z + P2| + (1 / 4503599627370496 * |z + P2| + E) +
      (|P3| + (1 / 4503599627370496 * |P3| + E)) := by
    have e : s + q3 = (z + P2) + (s - (z + P2)) + (P3 + (q3 - P3)) := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl hs)) ?_)
    exact (abs_add_le _ _).trans (add_le_add le_rfl hq3)
  have e : t - U = (t - (s + q3)) + (s - (z + P2)) + (q3 - P3) + (z - Z) - Pτ := by
    rw [hU]; ring
  rw [e]
  have k := abs_add_le ((t - (s + q3)) + (s - (z + P2)) + (q3 - P3)) (z - Z)
  have k2 := abs_sub ((t - (s + q3)) + (s - (z + P2)) + (q3 - P3) + (z - Z)) Pτ
  have k3 := abs_add_three (t - (s + q3)) (s - (z + P2)) (q3 - P3)
  have hU0 := abs_nonneg U
  have hez0 : 0 ≤ ez := (abs_nonneg _).trans hz
  have hM30 := abs_nonneg P3
  have hzM0 := abs_nonneg (z + P2)
  have hsq0 := abs_nonneg (s + q3)
  linarith only [hz, hez, ht, hη, hq3, hAM3, hAτ, hs, hzM, hsq, k, k2, k3, hez0, hM30, hzM0,
    hsq0, hU0, hE0]

/-- The first roundings of the fast reduction: `p = a·MK` and `kf = p + C`. -/
private theorem scpRed_kf (m : Mode) {a C : Binary64} {A s0 : ℝ} (hxdf : Fin64 a)
    (hxdv : val a = A) (hA0 : 0 ≤ A) (hA20 : A ≤ 2097152) (hs0b : 0 ≤ s0 ∧ s0 ≤ 1 / 2)
    (hCf' : Fin64 C) (hCv' : val C = 1610612736 + s0) :
    Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpMK) m) C m) ∧
    |val (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpMK) m) -
      A * (5734161139222659 / 18014398509481984)| ≤ 1 / 2 ^ 30 ∧
    |val (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpMK) m)| ≤ 667582 ∧
    |val (ExecFloat.Binary.add (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpMK) m) C m) -
      (val (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpMK) m) + (1610612736 + s0))| ≤
      1 / 4194304 := by
  obtain ⟨⟨hMKf, hMKv⟩, -⟩ := scp_consts
  push_cast at hMKv
  have hu : 2 * u = 1 / 4503599627370496 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 198 := by
    unfold η; rw [show (1 : ℝ) / 2 ^ 198 = 2 * 2 ^ (-199 : ℤ) by norm_num]
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-199 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this]
  set MK : Binary64 := ExecFloat.Binary.ofNatBits wcpMK
  set a' := a
  have hAabs : |A| ≤ 2097152 := by rw [abs_of_nonneg hA0]; exact hA20
  have hAMK : |A * (5734161139222659 / 18014398509481984)| ≤ 667581 :=
    (abs_mul_le_const (by norm_num) hAabs).trans (by norm_num)
  obtain ⟨hpf, hpe⟩ := mulM_err m hxdf hMKf (by rw [hxdv, hMKv]; exact fin_le (by linarith only [hAMK]))
  rw [hxdv, hMKv, hu] at hpe
  set p := val (ExecFloat.Binary.mul a MK m) with hp
  have hpe' : |p - A * (5734161139222659 / 18014398509481984)| ≤ 1 / 2 ^ 30 := by
    have h2 : 1 / 4503599627370496 * |A * (5734161139222659 / 18014398509481984)| ≤
        1 / 4503599627370496 * 667581 := mul_le_mul_of_nonneg_left hAMK (by norm_num)
    have : (1 : ℝ) / 2 ^ 198 ≤ 1 / 2 ^ 40 := by norm_num
    linarith only [this, h2, hη, hpe]
  have hpb : |p| ≤ 667582 := by
    have := abs_sub_abs_le_abs_sub p (A * (5734161139222659 / 18014398509481984))
    linarith only [this, hpe', hAMK]
  -- kf = p + C, within 2^-22
  obtain ⟨hkff, hkfv⟩ := addM_spec m hpf hCf' (by
    rw [hCv']; refine fin_le ?_
    have := abs_add_le p (1610612736 + s0)
    rw [abs_of_pos (by linarith only [hs0b.1] : (0 : ℝ) < 1610612736 + s0)] at this
    linarith only [this, hpb, hs0b.2])
  rw [hCv'] at hkfv
  set kf := ExecFloat.Binary.add (ExecFloat.Binary.mul a MK m) C m with hkf
  have hkfn : |val kf - (p + (1610612736 + s0))| ≤ 1 / 4194304 := by
    set z := p + (1610612736 + s0) with hz
    have hz0 : (0 : ℝ) ≤ z := by linarith only [hz, (abs_le.mp hpb).1, hs0b.1]
    have hzb : z ≤ 1610612736 + 667583 := by linarith only [hz, (abs_le.mp hpb).2, hs0b.2]
    set n0 := ⌊z * 4194304⌋ with hn0
    have f0 := Int.floor_le (z * 4194304)
    have f1 := Int.lt_floor_add_one (z * 4194304)
    have hn0b : |n0| < 2 ^ 53 := by
      have : |(n0 : ℝ)| < 2 ^ 53 := by
        rw [abs_lt]; constructor <;> linarith only [f0, f1, hz0, hzb]
      exact_mod_cast this
    have hn1b : |n0 + 1| < 2 ^ 53 := by
      have : |((n0 + 1 : ℤ) : ℝ)| < 2 ^ 53 := by
        push_cast; rw [abs_lt]; constructor <;> linarith only [f0, f1, hz0, hzb]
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
  exact ⟨hkff, hpe', hpb, hkfn⟩

/-- `h = K - s0`, exactly. -/
private theorem scpRed_h (m : Mode) (cos : Bool) {kf : Binary64} {K : ℤ}
    (hKw : (Mathri.Tan.redN kf - 0x20000000#64).toInt = K) (hKb : |K| < 2 ^ 53)
    (hKs : |(K : ℝ)| ≤ 667585) :
    Fin64 (if cos then ExecFloat.Binary.sub (cvt64M m (Mathri.Tan.redN kf - 0x20000000#64))
        (ExecFloat.Binary.ofNatBits wcpHalf) m else cvt64M m (Mathri.Tan.redN kf - 0x20000000#64)) ∧
      val (if cos then ExecFloat.Binary.sub (cvt64M m (Mathri.Tan.redN kf - 0x20000000#64))
        (ExecFloat.Binary.ofNatBits wcpHalf) m else cvt64M m (Mathri.Tan.redN kf - 0x20000000#64)) =
        K - scpS0 cos := by
  obtain ⟨-, -, -, -, -, -, ⟨hHf, hHv⟩⟩ := scp_consts
  push_cast at hHv
  set s0 := scpS0 cos with hs0d
  obtain ⟨hdf, hdv⟩ := cvt64M_exact m (Mathri.Tan.redN kf - 0x20000000#64) (by rw [hKw]; exact hKb)
  rw [hKw] at hdv
  set hd := cvt64M m (Mathri.Tan.redN kf - 0x20000000#64) with hhd
  have hKh1 : |val hd - val (ExecFloat.Binary.ofNatBits wcpHalf : Binary64)| ≤ 2 ^ (1023 : ℤ) := by
    rw [hdv, hHv]; refine fin_le ?_
    have := abs_sub (K : ℝ) (1 / 2)
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)] at this
    linarith only [hKs, this]
  have hKh2 : OnGrid (val hd - val (ExecFloat.Binary.ofNatBits wcpHalf : Binary64)) := by
    rw [hdv, hHv]
    have : |((2 * K - 1 : ℤ) : ℝ)| < 2 ^ 53 := by
      push_cast; rw [abs_le] at hKs; rw [abs_lt]; constructor <;> linarith only [hKs]
    refine ⟨2 * K - 1, -1, ?_, by exact_mod_cast this, by norm_num⟩
    push_cast; norm_num; ring
  rw [hs0d, scpS0]
  cases cos
  · exact ⟨hdf, by simp only [Bool.false_eq_true, ite_false]; rw [hdv]; ring⟩
  · simp only [ite_true]
    obtain ⟨f, v⟩ := subM_exact m hdf hHf hKh1 hKh2
    exact ⟨f, by rw [v, hdv, hHv]⟩

/-- `z = q1 - h`: exact, but for cosf below `1`, where `|U| ≥ 2^-14`. -/
private theorem scpRed_z (m : Mode) {q1 h : Binary64} {A s0 U Z : ℝ} {K : ℤ} (hq1f : Fin64 q1)
    (hq1v : val q1 = A * (170891319 / 536870912)) (hhf : Fin64 h) (hhv : val h = K - s0)
    (hZd : Z = A * (170891319 / 536870912) - (K - s0)) (hA0 : 0 ≤ A) (hgA : F32.OnGrid A)
    (hlo : 1 / 4096 ≤ A) (hs0 : s0 = 0 ∨ s0 = 1 / 2) (hUd : U = A / Real.pi + s0 - K)
    (hUb : |U| ≤ 1 / 2 + 1 / 2 ^ 20) (hZ1 : |Z| < 1)
    (hZU : |Z| ≤ |U| + |A * (-454803117 / 2305843009213693952)| + 1 / 2 ^ 38) :
    ∃ ez : ℝ, Fin64 (ExecFloat.Binary.sub q1 h m) ∧ |val (ExecFloat.Binary.sub q1 h m) - Z| ≤ ez ∧
      ez ≤ 2 * u * |U| + |U| / 2 ^ 70 := by
  have hu : 2 * u = 1 / 4503599627370496 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 198 := by
    unfold η; rw [show (1 : ℝ) / 2 ^ 198 = 2 * 2 ^ (-199 : ℤ) by norm_num]
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-199 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this]
  have hzr : |val q1 - val h| ≤ 2 ^ (1023 : ℤ) := by
    rw [hq1v, hhv, ← hZd]; exact fin_le (by linarith only [hZ1])
  have hez0 : (0 : ℝ) ≤ 2 * u * |U| + |U| / 2 ^ 70 := by positivity
  by_cases hgZ : OnGrid Z
  · obtain ⟨f, v⟩ := subM_exact m hq1f hhf hzr (by rw [hq1v, hhv, ← hZd]; exact hgZ)
    refine ⟨0, f, ?_, hez0⟩
    rw [v, hq1v, hhv, ← hZd, sub_self, abs_zero]
  · obtain ⟨f, e⟩ := subM_err m hq1f hhf hzr
    rw [hq1v, hhv, ← hZd] at e
    refine ⟨_, f, e, ?_⟩
    -- not on the grid: cosf below 1
    have hA1 : A < 1 := by
      by_contra hc
      exact hgZ (hZd ▸ onGrid_z hgA (not_lt.1 hc) s0 hs0 (hZd ▸ hZ1))
    have hM2s : |A * (-454803117 / 2305843009213693952)| ≤ 454803117 / 2305843009213693952 := by
      rw [abs_mul, abs_of_nonneg hA0]
      calc A * |(-454803117 / 2305843009213693952 : ℝ)| ≤ 1 * (454803117 / 2305843009213693952) :=
            mul_le_mul hA1.le (by norm_num [abs_div]) (abs_nonneg _) (by norm_num)
        _ = _ := by ring
    rw [hu]
    have : 1 / 4503599627370496 * (|U| + 454803117 / 2305843009213693952 + 1 / 2 ^ 38) +
        1 / 2 ^ 198 ≤ 1 / 4503599627370496 * |U| + 1 / 2 ^ 84 := by
      have k : (1 : ℝ) / 4503599627370496 * (454803117 / 2305843009213693952 + 1 / 2 ^ 38) +
          1 / 2 ^ 198 ≤ 1 / 2 ^ 84 := by norm_num
      linarith only [k]
    have h2 : 1 / 4503599627370496 * |Z| ≤
        1 / 4503599627370496 * (|U| + 454803117 / 2305843009213693952 + 1 / 2 ^ 38) :=
      mul_le_mul_of_nonneg_left (by linarith only [hZU, hM2s]) (by norm_num)
    have hU14 := scp_U_small hlo hA1 hs0 hUd hUb
    have h3 : 1 / 2 ^ 84 ≤ |U| / 2 ^ 70 := by
      rw [le_div_iff₀ (by norm_num)]; linarith only [hU14]
    linarith only [h2, h3, this]

set_option maxHeartbeats 1000000 in
/-- The last roundings of the fast reduction: `z = a·M1 - h` (exact but for cosf below `1`),
`s = z + a·M2`, `t = s + a·M3`. -/
private theorem scpRed_back (m : Mode) {a h : Binary64} {A s0 U : ℝ} {K : ℤ}
    (hxdf : Fin64 a) (hxdv : val a = A) (hA0 : 0 ≤ A) (hA20 : A ≤ 2097152)
    (hgA : F32.OnGrid A) (hlo : 1 / 4096 ≤ A) (hs0 : s0 = 0 ∨ s0 = 1 / 2)
    (hUd : U = A / Real.pi + s0 - K) (hUb : |U| ≤ 1 / 2 + 1 / 2 ^ 20) (hhf : Fin64 h)
    (hhv : val h = K - s0) :
    Fin64 (ExecFloat.Binary.add (ExecFloat.Binary.add
        (ExecFloat.Binary.sub (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM1) m) h m)
        (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM2) m) m)
        (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM3) m) m) ∧
    |val (ExecFloat.Binary.add (ExecFloat.Binary.add
        (ExecFloat.Binary.sub (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM1) m) h m)
        (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM2) m) m)
        (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM3) m) m) - U| ≤
      (6 * u + 1 / 2 ^ 68) * |U| + 1 / 2 ^ 88 := by
  obtain ⟨-, ⟨hM1f, hM1v⟩, ⟨hM2f, hM2v⟩, ⟨hM3f, hM3v⟩, -⟩ := scp_consts
  push_cast at hM1v hM2v hM3v
  have hip2 := scp_invpi.2
  have hu : 2 * u = 1 / 4503599627370496 := by unfold u; norm_num
  have hAabs : |A| ≤ 2097152 := by rw [abs_of_nonneg hA0]; exact hA20
  -- q1 = a·M1, q2 = a·M2 exactly
  have g1 : OnGrid (A * (170891319 / 536870912)) := by
    have := onGrid_mul29 hgA 170891319 (by norm_num) 29 (by norm_num)
    norm_num at this ⊢; exact this
  have g2 : OnGrid (A * (-454803117 / 2305843009213693952)) := by
    have := onGrid_mul29 hgA (-454803117) (by norm_num) 61 (by norm_num)
    norm_num at this ⊢; exact this
  obtain ⟨hq1f, hq1v⟩ := mulM_exact m hxdf hM1f (by
      rw [hxdv, hM1v]; refine fin_le ((abs_mul_le_const (by norm_num) hAabs).trans ?_); norm_num)
    (by rw [hxdv, hM1v]; exact g1)
  rw [hxdv, hM1v] at hq1v
  obtain ⟨hq2f, hq2v⟩ := mulM_exact m hxdf hM2f (by
      rw [hxdv, hM2v]; refine fin_le ((abs_mul_le_const' hAabs).trans ?_); norm_num)
    (by rw [hxdv, hM2v]; exact g2)
  rw [hxdv, hM2v] at hq2v
  -- Z = a·M1 - h, and U = Z + A·M2 + A·M3 + A·τ
  set τ := 1 / Real.pi - (170891319 / 536870912 + -454803117 / 2305843009213693952 +
      -6772315718691629 / 41538374868278621028243970633760768) with hτd
  set Z := A * (170891319 / 536870912) - (K - s0) with hZd
  have hUZ : U = Z + A * (-454803117 / 2305843009213693952) +
      A * (-6772315718691629 / 41538374868278621028243970633760768) + A * τ := by
    rw [hUd, hZd, hτd]; ring
  have hAM2 : |A * (-454803117 / 2305843009213693952)| ≤ 1 / 2 ^ 11 :=
    (abs_mul_le_const' hAabs).trans (by norm_num)
  have hAM3 : |A * (-6772315718691629 / 41538374868278621028243970633760768)| ≤ 1 / 2 ^ 39 :=
    (abs_mul_le_const' hAabs).trans (by norm_num)
  have hAτ : |A * τ| ≤ 1 / 2 ^ 89 := by
    rw [abs_mul, abs_of_nonneg hA0]
    calc A * |τ| ≤ 2097152 * (1 / 2 ^ 110) := mul_le_mul hA20 hip2 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 89 := by norm_num
  have hZU : |Z| ≤ |U| + |A * (-454803117 / 2305843009213693952)| + 1 / 2 ^ 38 := by
    have e : Z = U - A * (-454803117 / 2305843009213693952) -
        A * (-6772315718691629 / 41538374868278621028243970633760768) - A * τ := by
      rw [hUZ]; ring
    rw [e]
    have k1 := abs_sub (U - A * (-454803117 / 2305843009213693952) -
        A * (-6772315718691629 / 41538374868278621028243970633760768)) (A * τ)
    have k2 := abs_sub (U - A * (-454803117 / 2305843009213693952))
        (A * (-6772315718691629 / 41538374868278621028243970633760768))
    have k3 := abs_sub U (A * (-454803117 / 2305843009213693952))
    linarith only [hAM3, hAτ, k1, k2, k3]
  have hZ1 : |Z| < 1 := by linarith only [hUb, hAM2, hZU]
  obtain ⟨ez, hzf, hze, hez⟩ := scpRed_z m hq1f hq1v hhf hhv hZd hA0 hgA hlo hs0 hUd hUb hZ1 hZU
  set z := ExecFloat.Binary.sub (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM1) m) h m
  have hzb : |val z| ≤ 2 := by
    have := abs_le_of_sub hze; linarith only [hUb, hZ1, hez, this]
  -- s = z + q2
  obtain ⟨hsf, hse⟩ := addM_err m hzf hq2f (by
    rw [hq2v]; refine fin_le ?_
    have := abs_add_le (val z) (A * (-454803117 / 2305843009213693952)); linarith only [hAM2, hzb, this])
  rw [hq2v] at hse
  -- q3 = a·M3
  obtain ⟨hq3f, hq3e⟩ := mulM_err m hxdf hM3f (by
    rw [hxdv, hM3v]; exact fin_le (by linarith only [hAM3]))
  rw [hxdv, hM3v] at hq3e
  have hsb : |val (ExecFloat.Binary.add z (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM2) m) m)| ≤ 4 := by
    have h1 := abs_le_of_sub hse
    have h2 := abs_add_le (val z) (A * (-454803117 / 2305843009213693952))
    rw [hu] at h1; linarith only [hAM2, hzb, h1, h2]
  have hq3b : |val (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM3) m)| ≤ 1 := by
    have := abs_le_of_sub hq3e
    rw [hu] at this; linarith only [hAM3, this]
  obtain ⟨htf, hte⟩ := addM_err m hsf hq3f (by
    refine fin_le ?_
    have := abs_add_le (val (ExecFloat.Binary.add z
      (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM2) m) m))
      (val (ExecFloat.Binary.mul a (ExecFloat.Binary.ofNatBits wcpM3) m))
    linarith only [hsb, hq3b, this])
  exact ⟨htf, scpRed_err hA0 hA20 (by norm_num [abs_div]) hUZ hip2 hze hez hse hq3e hte⟩

set_option maxHeartbeats 2000000 in
/-- **The fast reduction in any mode**, of a binary64 `a` on the binary32 grid with
`2^-12 ≤ a < 2^21`. -/
theorem scpRedA_spec (m : Mode) (cos : Bool) {a : Binary64} {A : ℝ} (hxdf : Fin64 a)
    (hxdv : val a = A) (hgA : F32.OnGrid A) (hlo : 1 / 4096 ≤ A) (hhi : A < 2 ^ 21) :
    ∃ K : ℤ, (scpRedA m cos a).2.toNat % 2 = (K % 2).toNat ∧ Fin64 (scpRedA m cos a).1 ∧
      |(A / Real.pi + scpS0 cos - K)| ≤ 1 / 2 + 1 / 2 ^ 20 ∧
      |val (scpRedA m cos a).1 - (A / Real.pi + scpS0 cos - K)| ≤
        (6 * u + 1 / 2 ^ 68) * |(A / Real.pi + scpS0 cos - K)| + 1 / 2 ^ 88 := by
  obtain ⟨⟨hMKf, hMKv⟩, ⟨hM1f, hM1v⟩, ⟨hM2f, hM2v⟩, ⟨hM3f, hM3v⟩, ⟨hChf, hChv⟩, ⟨hCf, hCv⟩,
    ⟨hHf, hHv⟩⟩ := scp_consts
  push_cast at hMKv hM1v hM2v hM3v hChv hCv hHv
  obtain ⟨hip1, hip2⟩ := scp_invpi
  have hA0 : 0 ≤ A := by linarith only [hlo]
  have hA20 : A ≤ 2097152 := by linarith only [hhi]
  set s0 := scpS0 cos with hs0d
  have hs0 : s0 = 0 ∨ s0 = 1 / 2 := by rw [hs0d, scpS0]; split_ifs <;> simp
  have hs0b : 0 ≤ s0 ∧ s0 ≤ 1 / 2 := by rcases hs0 with h | h <;> rw [h] <;> norm_num
  have hu : 2 * u = 1 / 4503599627370496 := by unfold u; norm_num
  have hη : 2 * η ≤ 1 / 2 ^ 198 := by
    unfold η; rw [show (1 : ℝ) / 2 ^ 198 = 2 * 2 ^ (-199 : ℤ) by norm_num]
    have : (2 : ℝ) ^ (-1075 : ℤ) ≤ 2 ^ (-199 : ℤ) := zpow_le_zpow_right₀ (by norm_num) (by norm_num)
    linarith only [this]
  have hη0 : 0 ≤ η := by positivity
  set MK : Binary64 := ExecFloat.Binary.ofNatBits wcpMK
  set C : Binary64 := ExecFloat.Binary.ofNatBits (scpC cos) with hC
  have hCf' : Fin64 C := by rw [hC, scpC]; split_ifs; exacts [hChf, hCf]
  have hCv' : val C = 1610612736 + s0 := by
    rw [hC, scpC, hs0d, scpS0]; split_ifs
    · rw [hChv]; norm_num
    · rw [hCv]; norm_num
  obtain ⟨hkff, hpe', hpb, hkfn⟩ := scpRed_kf m hxdf hxdv hA0 hA20 hs0b hCf' hCv'
  set kf := ExecFloat.Binary.add (ExecFloat.Binary.mul a MK m) C m with hkf
  set p := val (ExecFloat.Binary.mul a MK m) with hp
  obtain ⟨K, hK, hKw, hKb, hKi⟩ := scpRedN_spec hkff
    (by linarith only [(abs_le.mp hkfn).1, (abs_le.mp hpb).1, hs0b.1])
    (by linarith only [(abs_le.mp hkfn).2, (abs_le.mp hpb).2, hs0b.2])
  refine ⟨K, hKi, ?_⟩
  -- U and its bound
  have hAπ : |A / Real.pi - A * (5734161139222659 / 18014398509481984)| ≤ 1 / 2 ^ 33 := by
    rw [div_eq_mul_one_div, ← mul_sub, abs_mul, abs_of_nonneg hA0]
    calc A * |1 / Real.pi - 5734161139222659 / 18014398509481984| ≤ 2097152 * (1 / 2 ^ 54) :=
          mul_le_mul hA20 hip1 (abs_nonneg _) (by norm_num)
      _ = 1 / 2 ^ 33 := by norm_num
  set U := A / Real.pi + s0 - K with hUd
  have hUb : |U| ≤ 1 / 2 + 1 / 2 ^ 20 := by
    have e : U = (A / Real.pi - A * (5734161139222659 / 18014398509481984)) +
        (A * (5734161139222659 / 18014398509481984) - p) + (p + (1610612736 + s0) - val kf) +
        (val kf - 1610612736 - K) := by rw [hUd]; ring
    rw [e]
    have k1 := abs_add_le ((A / Real.pi - A * (5734161139222659 / 18014398509481984)) +
        (A * (5734161139222659 / 18014398509481984) - p) + (p + (1610612736 + s0) - val kf))
      (val kf - 1610612736 - K)
    have k2 := abs_add_three (A / Real.pi - A * (5734161139222659 / 18014398509481984))
        (A * (5734161139222659 / 18014398509481984) - p) (p + (1610612736 + s0) - val kf)
    rw [abs_sub_comm (A * _) p, abs_sub_comm (p + _) (val kf)] at k2
    have hK' : |val kf - 1610612736 - K| ≤ 1 / 2 := by rw [abs_sub_comm]; exact hK
    have : (1 : ℝ) / 2 ^ 33 + 1 / 2 ^ 30 + 1 / 4194304 ≤ 1 / 2 ^ 20 := by norm_num
    linarith only [hAπ, hpe', hkfn, this, k1, k2, hK']
  -- h = K - s0 exactly
  have hKs : |(K : ℝ)| ≤ 667585 := by
    obtain ⟨k1, k2⟩ := abs_le.mp hK
    obtain ⟨n1, n2⟩ := abs_le.mp hkfn
    obtain ⟨p1, p2⟩ := abs_le.mp hpb
    rw [abs_le]; constructor <;> linarith only [k1, k2, n1, n2, p1, p2, hs0b.1, hs0b.2]
  obtain ⟨hhf, hhv⟩ := scpRed_h m cos hKw hKb hKs
  rw [← hs0d] at hhv
  obtain ⟨htf, hte⟩ := scpRed_back m hxdf hxdv hA0 hA20 hgA hlo hs0 hUd hUb hhf hhv
  exact ⟨htf, hUb, hte⟩

/-- **The fast reduction in any mode**, of `|x|`. -/
theorem scpRedM_spec (m : Mode) (cos : Bool) {x : Binary32} (hx : F32.Fin32 x)
    (hlo : 1 / 4096 ≤ |F32.val x|) (hhi : |F32.val x| < 2 ^ 20) :
    ∃ K : ℤ, (scpRedM m cos x).2.toNat % 2 = (K % 2).toNat ∧ Fin64 (scpRedM m cos x).1 ∧
      |(|F32.val x| / Real.pi + scpS0 cos - K)| ≤ 1 / 2 + 1 / 2 ^ 20 ∧
      |val (scpRedM m cos x).1 - (|F32.val x| / Real.pi + scpS0 cos - K)| ≤
        (6 * u + 1 / 2 ^ 68) * |(|F32.val x| / Real.pi + scpS0 cos - K)| + 1 / 2 ^ 88 := by
  have haf := F32.abs_fin hx
  have hav := F32.val_abs hx
  obtain ⟨hxdf, hxdv⟩ := extM_spec m haf
  rw [hav] at hxdv
  exact scpRedA_spec m cos hxdf hxdv (hav ▸ F32.onGrid_val haf) hlo (by linarith only [hhi])

end Mathri.Sin
